import OMAStatements.S_arxiv_2610_01596

open OMA.S_arxiv_2610_01596

private def cl : ℕ → List Word → List Word
  | 0, s => s
  | k + 1, s => cl k (s ++ s.flatMap sameOrSmaller).eraseDups

private def p0 : Word := [0, 2, 4, 1, 5, 7, 3, 8, 6]
private def orb : List Word := cl 5 [p0]

private instance (p : Word) : Decidable (valid p) := by unfold valid; infer_instance
private instance (p q : Word) : Decidable (step p q) := by unfold step; infer_instance

private def ok (z : Word) : Word → List Word → Bool
  | a, [] => a == z
  | a, b :: l => decide (step a b) && ok z b l

private lemma mkPath {z : Word} : ∀ a l, ok z a l = true → Relation.ReflTransGen step a z
  | a, [], h => by rw [eq_of_beq h]
  | a, b :: l, h => .head (of_decide_eq_true (Bool.and_eq_true_iff.1 h).1) (mkPath b l (Bool.and_eq_true_iff.1 h).2)

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2610_01596.main) := by
  intro h
  have hc : ∀ a ∈ orb, a.length = 9 ∧ ∀ b ∈ sameOrSmaller a, b ∈ orb := by
    simpa using (by decide +kernel : orb.all (fun a => a.length == 9 && (sameOrSmaller a).all orb.contains) = true)
  have hu : Relation.ReflTransGen step p0 [0] := mkPath p0
    [[0,2,4,1,7,9,3,5,6,10,8], [0,2,4,1,6,10,3,5,7,9,8], [0,2,4,1,6,8,3,5,7],
     [0,7,8,3,5,6,1,2,4], [0,3,5,6,1,2,4], [0,3,1,2,4], [0,1,2], [0]] (by decide +kernel)
  have inv {q} (hp : Relation.ReflTransGen (fun a b => step a b ∧ b.length ≤ p0.length) p0 q) : q ∈ orb := by
    induction hp with
    | refl => decide
    | @tail a b _ hab ih =>
      rcases hab with ⟨⟨_, hm | ⟨hl, _⟩⟩, hb⟩
      · exact (hc a ih).2 b hm
      · have := (hc a ih).1; change b.length ≤ 9 at hb; omega
  exact (by decide : ([0] : Word) ∉ orb) (inv (h p0 (by decide) hu))
