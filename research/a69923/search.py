"""Bounded A069923 counterexample search; probable primes are not certificates."""
import argparse
import json
import math
import pathlib
import signal
import time

import gmpy2


def primes_to(limit):
    marks = bytearray(b'\x01') * (limit + 1)
    marks[:2] = b'\x00\x00'
    for p in range(2, math.isqrt(limit) + 1):
        if marks[p]:
            marks[p * p::p] = bytes((limit - p * p) // p + 1)
    return [i for i, value in enumerate(marks) if value]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--start', type=int, default=5001)
    parser.add_argument('--end', type=int, default=10000)
    parser.add_argument('--seconds', type=int, default=420)
    parser.add_argument('--out', type=pathlib.Path, default=pathlib.Path('results'))
    parser.add_argument('--resume', type=pathlib.Path)
    args = parser.parse_args()
    start = args.start
    if args.resume:
        state = json.loads(args.resume.read_text())
        if state['status'] == 'candidate':
            raise SystemExit('Previous run found a candidate; certify it first.')
        start = max(start, state['next_n'])
    assert 14 <= start <= args.end <= 100000
    assert 1 <= args.seconds <= 450
    args.out.mkdir(parents=True, exist_ok=True)
    beginning = time.monotonic()
    stopped = False

    def stop(_signal, _frame):
        nonlocal stopped
        stopped = True

    signal.signal(signal.SIGTERM, stop)
    signal.signal(signal.SIGINT, stop)
    checkpoint = args.out / 'checkpoint.json'
    state = dict(start=start, end=args.end, next_n=start,
                 last_completed=start - 1, status='running', candidate=None,
                 gmpy2_version=gmpy2.version(), rounds=25)

    def save():
        state['seconds'] = round(time.monotonic() - beginning, 3)
        temporary = checkpoint.with_suffix('.tmp')
        temporary.write_text(json.dumps(state, indent=2) + '\n')
        temporary.replace(checkpoint)

    def expired():
        return stopped or time.monotonic() - beginning >= args.seconds

    save()
    primes = primes_to(max(300000, args.end * 20))
    assert len(primes) >= args.end
    sieve_primes = [p for p in primes if p <= 8192]
    residues = [pow(2, start, p) for p in sieve_primes]
    with (args.out / 'scan.jsonl').open('a', buffering=1) as journal:
        for n in range(start, args.end + 1):
            if expired():
                break
            bound = primes[n - 1]
            available = bytearray(b'\x01') * (bound + 1)
            for p, residue in zip(sieve_primes, residues):
                first = (-residue) % p
                if first <= bound:
                    available[first::p] = bytes((bound - first) // p + 1)
            base = gmpy2.mpz(1) << n
            tested, hit = 0, None
            for offset, flag in enumerate(available):
                if not flag:
                    continue
                if expired():
                    break
                tested += 1
                if gmpy2.is_probab_prime(base + offset, 25):
                    hit = offset
                    break
            else:
                state['candidate'] = n
                state['status'] = 'candidate'
            if hit is None and state['status'] != 'candidate':
                # A partially tested index is repeated on resume.
                break
            row = dict(n=n, nth_prime=bound, probable_prime_offset=hit,
                       tests=tested, elapsed=round(time.monotonic() - beginning, 3))
            journal.write(json.dumps(row) + '\n')
            state['last_completed'] = n
            state['next_n'] = n + 1
            state['last_result'] = row
            save()
            if n == start or n % 10 == 0 or hit is None:
                print(json.dumps(row), flush=True)
            if hit is None:
                print('CANDIDATE: exact compositeness certification required.', flush=True)
                break
            residues = [(2 * residue) % p for p, residue in zip(sieve_primes, residues)]
    if state['status'] != 'candidate':
        state['status'] = 'complete' if state['next_n'] > args.end else 'time_limit'
    save()
    print(json.dumps(state), flush=True)


if __name__ == '__main__':
    main()
