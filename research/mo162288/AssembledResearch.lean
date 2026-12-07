import Mathlib
/-
MO162288: acute cones whose facets split orthogonally.
Prepared for AmitPinchasi with Codex (GPT-6), 7 December 2026.
Source: https://mathoverflow.net/questions/162288
The theorem concerns intrinsic dimension at least three.

This file includes convex-hull ordering lemmas adapted from Math Lab:
https://github.com/SilverAsh7/p5-kernel-deficit-lean
commit e62a622ed1ff1a70f4a10a860b4088ee35ee6b68.
Their original notices are preserved below. The full Apache License 2.0
is reproduced here so the single-file submission retains the license.


                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.


-/

section File_BoundaryReflection

/-!
# Boundary reflection for the acute-cone problem MO162288

Prepared for AmitPinchasi using Codex (GPT-6), 7 December 2026.
These are component lemmas, not an `OMA.solution` declaration.

The finite coefficient description `Generated` is the description used by
`ConeGen` in pending statement PR160628. `OrthogonalSupport` records precisely
the generator facts needed from a supporting facet. Existence of a supporting
facet at every boundary point remains a separate geometric obligation.
-/

open scoped BigOperators

namespace MO162288Boundary

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Generated (x : ι → E) (v : E) : Prop :=
  ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ v = ∑ i, c i • x i

abbrev Point (x : ι → E) := {v : E // Generated x v}

noncomputable def coeff {x : ι → E} (v : Point x) : ι → ℝ :=
  Classical.choose v.property

theorem coeff_nonneg {x : ι → E} (v : Point x) (i : ι) :
    0 ≤ coeff v i := (Classical.choose_spec v.property).1 i

theorem point_eq_sum {x : ι → E} (v : Point x) :
    v.val = ∑ i, coeff v i • x i := (Classical.choose_spec v.property).2

def leftPart (x : ι → E) (A : ι → Prop) [DecidablePred A] (c : ι → ℝ) : E :=
  ∑ i, (if A i then c i else 0) • x i

def rightPart (x : ι → E) (A : ι → Prop) [DecidablePred A] (c : ι → ℝ) : E :=
  ∑ i, (if A i then 0 else c i) • x i

theorem parts_add (x : ι → E) (A : ι → Prop) [DecidablePred A] (c : ι → ℝ) :
    leftPart x A c + rightPart x A c = ∑ i, c i • x i := by
  classical
  unfold leftPart rightPart
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : A i <;> simp [hi]

theorem point_eq_parts (x : ι → E) (A : ι → Prop) [DecidablePred A] (v : Point x) :
    v.val = leftPart x A (coeff v) + rightPart x A (coeff v) := by
  rw [parts_add]
  exact point_eq_sum v

def OrthogonalSupport (x : ι → E) (A : ι → Prop) (h : E) : Prop :=
  (∀ i, 0 ≤ inner ℝ h (x i)) ∧
  ∀ i j, A i → ¬ A j → inner ℝ h (x i) = 0 → inner ℝ h (x j) = 0 →
    inner ℝ (x i) (x j) = 0

theorem coefficient_support_zero (x : ι → E) (h : E) (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hh : ∀ i, 0 ≤ inner ℝ h (x i))
    (hz : inner ℝ h (∑ i, c i • x i) = 0) (i : ι) (hi : c i ≠ 0) :
    inner ℝ h (x i) = 0 := by
  classical
  simp only [inner_sum, inner_smul_right] at hz
  have hterm : c i * inner ℝ h (x i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (hc j) (hh j))).mp hz i (Finset.mem_univ i)
  exact (mul_eq_zero.mp hterm).resolve_left hi

/-- Any two color contributions supported on the same orthogonal face are orthogonal. -/
theorem left_right_orthogonal (x : ι → E) (A : ι → Prop) [DecidablePred A]
    (h : E) (hs : OrthogonalSupport x A h) (c d : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 ≤ d i)
    (hcz : inner ℝ h (∑ i, c i • x i) = 0)
    (hdz : inner ℝ h (∑ i, d i • x i) = 0) :
    inner ℝ (leftPart x A c) (rightPart x A d) = 0 := by
  classical
  unfold leftPart rightPart
  rw [sum_inner]
  apply Finset.sum_eq_zero
  intro i _
  rw [inner_sum]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hiA : A i
  · by_cases hjA : A j
    · simp [hjA]
    · by_cases hci : c i = 0
      · simp [hiA, hci]
      · by_cases hdj : d j = 0
        · simp [hjA, hdj]
        · have hi0 := coefficient_support_zero x h c hc hs.1 hcz i hci
          have hj0 := coefficient_support_zero x h d hd hs.1 hdz j hdj
          simp [hiA, hjA, real_inner_smul_left, inner_smul_right,
            hs.2 i j hiA hjA hi0 hj0]
  · simp [hiA]

theorem inner_combinations_nonneg (x : ι → E)
    (hg : ∀ i j, 0 ≤ inner ℝ (x i) (x j)) (c d : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 ≤ d i) :
    0 ≤ inner ℝ (∑ i, c i • x i) (∑ i, d i • x i) := by
  classical
  simp only [sum_inner, inner_sum, real_inner_smul_left, inner_smul_right]
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (hd i)
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (hc j) (hg j i)

theorem left_right_nonneg (x : ι → E) (A : ι → Prop) [DecidablePred A]
    (hg : ∀ i j, 0 ≤ inner ℝ (x i) (x j)) (c d : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 ≤ d i) :
    0 ≤ inner ℝ (leftPart x A c) (rightPart x A d) := by
  apply inner_combinations_nonneg x hg
  · intro i
    split_ifs <;> simp_all
  · intro i
    split_ifs <;> simp_all

theorem orthogonal_split_unique (a b c d : E)
    (hsum : a + b = c + d)
    (hab : inner ℝ a b = 0) (had : inner ℝ a d = 0)
    (hcb : inner ℝ c b = 0) (hcd : inner ℝ c d = 0) :
    a = c ∧ b = d := by
  have heq : a - c = d - b := by
    calc
      a - c = (a + b) - (c + b) := by abel
      _ = (c + d) - (c + b) := by rw [hsum]
      _ = d - b := by abel
  have hac : a = c := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    calc
      inner ℝ (a - c) (a - c) = inner ℝ (a - c) (d - b) :=
        congrArg (fun z => inner ℝ (a - c) z) heq
      _ = 0 := by simp [inner_sub_left, inner_sub_right, hab, had, hcb, hcd]
  refine ⟨hac, ?_⟩
  subst c
  exact add_left_cancel hsum

/-- On an exposed orthogonal face, the color split is independent of the nonnegative coefficients. -/
theorem parts_unique_on_support (x : ι → E) (A : ι → Prop) [DecidablePred A]
    (h : E) (hs : OrthogonalSupport x A h) (c d : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 ≤ d i)
    (heq : (∑ i, c i • x i) = ∑ i, d i • x i)
    (hcz : inner ℝ h (∑ i, c i • x i) = 0) :
    leftPart x A c = leftPart x A d ∧ rightPart x A c = rightPart x A d := by
  have hdz : inner ℝ h (∑ i, d i • x i) = 0 := by rw [← heq]; exact hcz
  apply orthogonal_split_unique
  · simpa only [parts_add] using heq
  · exact left_right_orthogonal x A h hs c c hc hc hcz hcz
  · exact left_right_orthogonal x A h hs c d hc hd hcz hdz
  · exact left_right_orthogonal x A h hs d c hd hc hdz hcz
  · exact left_right_orthogonal x A h hs d d hd hd hdz hdz

noncomputable def reflect (x : ι → E) (A : ι → Prop) [DecidablePred A]
    (v : Point x) : E := leftPart x A (coeff v) - rightPart x A (coeff v)

def Boundary (x : ι → E) (A : ι → Prop) (v : Point x) : Prop :=
  ∃ h, OrthogonalSupport x A h ∧ inner ℝ h v.val = 0

theorem point_parts_orthogonal (x : ι → E) (A : ι → Prop) [DecidablePred A]
    (v : Point x) (hv : Boundary x A v) :
    inner ℝ (leftPart x A (coeff v)) (rightPart x A (coeff v)) = 0 := by
  obtain ⟨h, hs, hz⟩ := hv
  have hz' : inner ℝ h (∑ i, coeff v i • x i) = 0 := by
    rw [← point_eq_sum v]
    exact hz
  exact left_right_orthogonal x A h hs (coeff v) (coeff v)
    (coeff_nonneg v) (coeff_nonneg v) hz' hz'

theorem reflected_difference_identity (a b c d : E) :
    ‖(a - b) - (c - d)‖ ^ 2 - ‖(a + b) - (c + d)‖ ^ 2 =
      4 * (inner ℝ a d + inner ℝ c b - inner ℝ a b - inner ℝ c d) := by
  have hsub : (a - b) - (c - d) = (a - c) - (b - d) := by abel
  have hadd : (a + b) - (c + d) = (a - c) + (b - d) := by abel
  rw [hsub, hadd, norm_sub_sq_real, norm_add_sq_real]
  simp only [inner_sub_left, inner_sub_right]
  ring

/-- The boundary reflection never decreases an ambient distance. -/
theorem reflect_distance_nondecreasing (x : ι → E) (A : ι → Prop) [DecidablePred A]
    (hg : ∀ i j, 0 ≤ inner ℝ (x i) (x j)) (v w : Point x)
    (hv : Boundary x A v) (hw : Boundary x A w) :
    ‖v.val - w.val‖ ≤ ‖reflect x A v - reflect x A w‖ := by
  have h1 := point_parts_orthogonal x A v hv
  have h2 := point_parts_orthogonal x A w hw
  have h3 := left_right_nonneg x A hg (coeff v) (coeff w)
    (coeff_nonneg v) (coeff_nonneg w)
  have h4 := left_right_nonneg x A hg (coeff w) (coeff v)
    (coeff_nonneg w) (coeff_nonneg v)
  have hid := reflected_difference_identity
    (leftPart x A (coeff v)) (rightPart x A (coeff v))
    (leftPart x A (coeff w)) (rightPart x A (coeff w))
  rw [← point_eq_parts x A v, ← point_eq_parts x A w] at hid
  change ‖reflect x A v - reflect x A w‖ ^ 2 - ‖v.val - w.val‖ ^ 2 = _ at hid
  nlinarith [norm_nonneg (v.val - w.val), norm_nonneg (reflect x A v - reflect x A w)]

/-- Points on one common supporting face have exactly the same reflected distance. -/
theorem reflect_distance_eq_on_support (x : ι → E) (A : ι → Prop) [DecidablePred A]
    (v w : Point x) (h : E) (hs : OrthogonalSupport x A h)
    (hv : inner ℝ h v.val = 0) (hw : inner ℝ h w.val = 0) :
    ‖reflect x A v - reflect x A w‖ = ‖v.val - w.val‖ := by
  have hv' : inner ℝ h (∑ i, coeff v i • x i) = 0 := by rw [← point_eq_sum v]; exact hv
  have hw' : inner ℝ h (∑ i, coeff w i • x i) = 0 := by rw [← point_eq_sum w]; exact hw
  have h1 := left_right_orthogonal x A h hs (coeff v) (coeff v)
    (coeff_nonneg v) (coeff_nonneg v) hv' hv'
  have h2 := left_right_orthogonal x A h hs (coeff w) (coeff w)
    (coeff_nonneg w) (coeff_nonneg w) hw' hw'
  have h3 := left_right_orthogonal x A h hs (coeff v) (coeff w)
    (coeff_nonneg v) (coeff_nonneg w) hv' hw'
  have h4 := left_right_orthogonal x A h hs (coeff w) (coeff v)
    (coeff_nonneg w) (coeff_nonneg v) hw' hv'
  have hid := reflected_difference_identity
    (leftPart x A (coeff v)) (rightPart x A (coeff v))
    (leftPart x A (coeff w)) (rightPart x A (coeff w))
  rw [← point_eq_parts x A v, ← point_eq_parts x A w] at hid
  change ‖reflect x A v - reflect x A w‖ ^ 2 - ‖v.val - w.val‖ ^ 2 = _ at hid
  nlinarith [norm_nonneg (v.val - w.val), norm_nonneg (reflect x A v - reflect x A w)]

noncomputable def singleCoeff (i : ι) : ι → ℝ := by
  classical
  exact fun j => if j = i then 1 else 0

theorem singleCoeff_nonneg (i j : ι) : 0 ≤ singleCoeff i j := by
  classical
  unfold singleCoeff
  split_ifs <;> norm_num

theorem sum_singleCoeff (x : ι → E) (i : ι) :
    (∑ j, singleCoeff i j • x j) = x i := by
  classical
  simp [singleCoeff]

noncomputable def generatorPoint (x : ι → E) (i : ι) : Point x :=
  ⟨x i, singleCoeff i, singleCoeff_nonneg i, (sum_singleCoeff x i).symm⟩

theorem leftPart_singleCoeff (x : ι → E) (A : ι → Prop) [DecidablePred A] (i : ι) :
    leftPart x A (singleCoeff i) = if A i then x i else 0 := by
  classical
  unfold leftPart
  rw [Finset.sum_eq_single i]
  · by_cases hi : A i <;> simp [hi, singleCoeff]
  · intro j _ hji
    by_cases hj : A j <;> simp [hj, singleCoeff, hji]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

theorem rightPart_singleCoeff (x : ι → E) (A : ι → Prop) [DecidablePred A] (i : ι) :
    rightPart x A (singleCoeff i) = if A i then 0 else x i := by
  classical
  unfold rightPart
  rw [Finset.sum_eq_single i]
  · by_cases hi : A i <;> simp [hi, singleCoeff]
  · intro j _ hji
    by_cases hj : A j <;> simp [hj, singleCoeff, hji]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- On each supported generator, the boundary reflection agrees with the
original sign flip, independently of the chosen coefficient representation. -/
theorem reflect_generator (x : ι → E) (A : ι → Prop) [DecidablePred A] (i : ι)
    (hv : Boundary x A (generatorPoint x i)) :
    reflect x A (generatorPoint x i) = if A i then x i else -(x i) := by
  obtain ⟨h, hs, hz⟩ := hv
  have heq : (∑ j, coeff (generatorPoint x i) j • x j) =
      ∑ j, singleCoeff i j • x j := by
    rw [← point_eq_sum, sum_singleCoeff]
    rfl
  have hcz : inner ℝ h (∑ j, coeff (generatorPoint x i) j • x j) = 0 := by
    rw [← point_eq_sum]
    exact hz
  obtain ⟨hl, hr⟩ := parts_unique_on_support x A h hs
    (coeff (generatorPoint x i)) (singleCoeff i)
    (coeff_nonneg _) (singleCoeff_nonneg i) heq hcz
  unfold reflect
  rw [hl, hr, leftPart_singleCoeff, rightPart_singleCoeff]
  by_cases hi : A i <;> simp [hi]

theorem leftPart_mul (x : ι → E) (A : ι → Prop) [DecidablePred A]
    (c : ι → ℝ) (t : ℝ) :
    leftPart x A (fun i => t * c i) = t • leftPart x A c := by
  unfold leftPart
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : A i <;> simp [hi, smul_smul]

theorem rightPart_mul (x : ι → E) (A : ι → Prop) [DecidablePred A]
    (c : ι → ℝ) (t : ℝ) :
    rightPart x A (fun i => t * c i) = t • rightPart x A c := by
  unfold rightPart
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : A i <;> simp [hi, smul_smul]

/-- The chosen reflection has the prescribed sign on every nonnegative
multiple of a supported generator, including normalized section vertices. -/
theorem reflect_generator_multiple (x : ι → E) (A : ι → Prop) [DecidablePred A]
    (i : ι) (t : ℝ) (ht : 0 ≤ t) (v : Point x)
    (hv : Boundary x A v) (he : v.val = t • x i) :
    reflect x A v = if A i then t • x i else -(t • x i) := by
  obtain ⟨h, hs, hz⟩ := hv
  have heq : (∑ j, coeff v j • x j) = ∑ j, (t * singleCoeff i j) • x j := by
    rw [← point_eq_sum v, he]
    simp only [← smul_smul, ← Finset.smul_sum, sum_singleCoeff]
  have hcz : inner ℝ h (∑ j, coeff v j • x j) = 0 := by
    rw [← point_eq_sum v]
    exact hz
  obtain ⟨hl, hr⟩ := parts_unique_on_support x A h hs
    (coeff v) (fun j => t * singleCoeff i j)
    (coeff_nonneg v) (fun j => mul_nonneg ht (singleCoeff_nonneg i j)) heq hcz
  unfold reflect
  rw [hl, hr, leftPart_mul, rightPart_mul, leftPart_singleCoeff, rightPart_singleCoeff]
  by_cases hi : A i <;> simp [hi]

end MO162288Boundary

end File_BoundaryReflection

section File_ConeIntersection

/-!
# Finite generators for a cone cut by one linear hyperplane

Prepared for AmitPinchasi using Codex (GPT-6), 7 December 2026.
Zero-level generators are retained, and each positive/negative pair supplies
its nonnegative cancellation vector. This is a component of the planar-section
construction, not a complete `OMA.solution`.
-/

open scoped BigOperators

namespace MO162288Intersection

open MO162288Boundary

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem generated_zero (x : ι → E) : Generated x 0 := by
  exact ⟨0, fun _ => le_rfl, by simp⟩

theorem generated_self (x : ι → E) (i : ι) : Generated x (x i) :=
  (generatorPoint x i).property

theorem generated_smul (x : ι → E) {v : E} (hv : Generated x v)
    {t : ℝ} (ht : 0 ≤ t) : Generated x (t • v) := by
  obtain ⟨c, hc, rfl⟩ := hv
  refine ⟨fun i => t * c i, fun i => mul_nonneg ht (hc i), ?_⟩
  simp [Finset.smul_sum, smul_smul]

theorem generated_add (x : ι → E) {v w : E}
    (hv : Generated x v) (hw : Generated x w) : Generated x (v + w) := by
  obtain ⟨c, hc, rfl⟩ := hv
  obtain ⟨d, hd, rfl⟩ := hw
  refine ⟨fun i => c i + d i, fun i => add_nonneg (hc i) (hd i), ?_⟩
  simp [add_smul, Finset.sum_add_distrib]

theorem generated_sum (x : ι → E) (v : κ → E)
    (hv : ∀ j, Generated x (v j)) : Generated x (∑ j, v j) := by
  classical
  choose c hc he using hv
  refine ⟨fun i => ∑ j, c j i,
    fun i => Finset.sum_nonneg (fun j _ => hc j i), ?_⟩
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => he j)

theorem generated_trans (x : ι → E) (y : κ → E)
    (hy : ∀ i, Generated y (x i)) {v : E} (hv : Generated x v) : Generated y v := by
  obtain ⟨c, hc, rfl⟩ := hv
  exact generated_sum y _ (fun i => generated_smul y (hy i) (hc i))

noncomputable def cutGenerator (x : ι → E) (f : E →ₗ[ℝ] ℝ) : ι ⊕ (ι × ι) → E := by
  classical
  exact fun a => match a with
    | .inl i => if f (x i) = 0 then x i else 0
    | .inr (i,j) => if 0 < f (x i) ∧ f (x j) < 0 then
        (-f (x j)) • x i + f (x i) • x j else 0

theorem cut_generator_mem (x : ι → E) (f : E →ₗ[ℝ] ℝ) (a : ι ⊕ (ι × ι)) :
    Generated x (cutGenerator x f a) := by
  classical
  rcases a with i | ⟨i,j⟩
  · by_cases hi : f (x i) = 0
    · simpa [cutGenerator, hi] using generated_self x i
    · simpa [cutGenerator, hi] using generated_zero x
  · by_cases hij : 0 < f (x i) ∧ f (x j) < 0
    · simpa [cutGenerator, hij] using generated_add x
        (generated_smul x (generated_self x i) (neg_nonneg.mpr hij.2.le))
        (generated_smul x (generated_self x j) hij.1.le)
    · simpa [cutGenerator, hij] using generated_zero x

theorem cut_generator_kernel (x : ι → E) (f : E →ₗ[ℝ] ℝ) (a : ι ⊕ (ι × ι)) :
    f (cutGenerator x f a) = 0 := by
  classical
  rcases a with i | ⟨i,j⟩
  · by_cases hi : f (x i) = 0 <;> simp [cutGenerator, hi]
  · by_cases hij : 0 < f (x i) ∧ f (x j) < 0
    · simp [cutGenerator, hij, map_add, map_smul, smul_eq_mul]
      ring
    · simp [cutGenerator, hij]

/-- The algebraic transport identity for all positive/negative cancellation pairs. -/
theorem pair_sum_identity (x : ι → E) (r p n : ι → ℝ) :
    (∑ i, ∑ j, (p i * n j) • ((-r j) • x i + r i • x j)) =
      (∑ j, n j * (-r j)) • (∑ i, p i • x i) +
      (∑ i, p i * r i) • (∑ j, n j • x j) := by
  classical
  simp_rw [smul_add, smul_smul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul, ← Finset.sum_smul]
    congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · rw [Finset.sum_comm, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_smul, ← Finset.sum_smul]
    congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem generated_cut_of_kernel (x : ι → E) (f : E →ₗ[ℝ] ℝ)
    {v : E} (hv : Generated x v) (hfv : f v = 0) :
    Generated (cutGenerator x f) v := by
  classical
  obtain ⟨c, hc, heq⟩ := hv
  let r : ι → ℝ := fun i => f (x i)
  let p : ι → ℝ := fun i => if 0 < r i then c i else 0
  let n : ι → ℝ := fun i => if r i < 0 then c i else 0
  let z : ι → ℝ := fun i => if r i = 0 then c i else 0
  let T : ℝ := ∑ i, p i * r i
  let U : ℝ := ∑ i, n i * (-r i)
  have hp : ∀ i, 0 ≤ p i := by intro i; dsimp [p]; split_ifs <;> simp_all
  have hn : ∀ i, 0 ≤ n i := by intro i; dsimp [n]; split_ifs <;> simp_all
  have hz : ∀ i, 0 ≤ z i := by intro i; dsimp [z]; split_ifs <;> simp_all
  have hpr : ∀ i, 0 ≤ p i * r i := by
    intro i
    by_cases hi : 0 < r i
    · exact mul_nonneg (hp i) hi.le
    · simp [p, hi]
  have hnr : ∀ i, 0 ≤ n i * (-r i) := by
    intro i
    by_cases hi : r i < 0
    · exact mul_nonneg (hn i) (neg_nonneg.mpr hi.le)
    · simp [n, hi]
  have hT : 0 ≤ T := Finset.sum_nonneg (fun i _ => hpr i)
  have hc_split : ∀ i, c i = p i + n i + z i := by
    intro i
    rcases lt_trichotomy (r i) 0 with hi | hi | hi
    · simp [p, n, z, hi, not_lt.mpr hi.le, ne_of_lt hi]
    · simp [p, n, z, hi]
    · simp [p, n, z, hi, not_lt.mpr hi.le, ne_of_gt hi]
  have scalar_split : ∀ i, c i * r i = p i * r i - n i * (-r i) := by
    intro i
    rcases lt_trichotomy (r i) 0 with hi | hi | hi
    · simp [p, n, hi, not_lt.mpr hi.le]
    · simp [p, n, hi]
    · simp [p, n, hi, not_lt.mpr hi.le]
  have hbalance : T = U := by
    have hs : (∑ i, c i * r i) = 0 := by
      simpa [heq, r, map_sum, map_smul, smul_eq_mul] using hfv
    have hs' : (∑ i, c i * r i) = T - U := by
      simp_rw [scalar_split]
      exact Finset.sum_sub_distrib (f := fun i => p i * r i)
        (g := fun i => n i * (-r i))
    linarith
  have hvsplit : v = (∑ i, z i • x i) + ((∑ i, p i • x i) + ∑ i, n i • x i) := by
    rw [heq]
    conv_lhs => arg 2; ext i; rw [hc_split i]
    simp only [add_smul, Finset.sum_add_distrib]
    abel
  have hzmem : Generated (cutGenerator x f) (∑ i, z i • x i) := by
    apply generated_sum
    intro i
    by_cases hi : r i = 0
    · have hgen := generated_self (cutGenerator x f) (.inl i)
      have hgen' : Generated (cutGenerator x f) (x i) := by
        simpa [cutGenerator, r, hi] using hgen
      exact generated_smul _ hgen' (hz i)
    · simpa [z, hi] using generated_zero (cutGenerator x f)
  let Q : E := ∑ i, ∑ j, (p i * n j) • ((-r j) • x i + r i • x j)
  have hQmem : Generated (cutGenerator x f) Q := by
    apply generated_sum
    intro i
    apply generated_sum
    intro j
    by_cases hi : 0 < r i
    · by_cases hj : r j < 0
      · have hgen := generated_self (cutGenerator x f) (.inr (i,j))
        have hgen' : Generated (cutGenerator x f) ((-r j) • x i + r i • x j) := by
          simpa [cutGenerator, r, hi, hj] using hgen
        exact generated_smul _ hgen' (mul_nonneg (hp i) (hn j))
      · simpa [n, hj] using generated_zero (cutGenerator x f)
    · simpa [p, hi] using generated_zero (cutGenerator x f)
  have hQ : Q = T • ((∑ i, p i • x i) + ∑ i, n i • x i) := by
    change (∑ i, ∑ j, (p i * n j) • ((-r j) • x i + r i • x j)) = _
    rw [pair_sum_identity]
    change U • (∑ i, p i • x i) + T • (∑ i, n i • x i) = _
    rw [← hbalance, smul_add]
  by_cases hT0 : T = 0
  · have hp0 : ∀ i, p i = 0 := by
      intro i
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hpr j)).mp
        hT0 i (Finset.mem_univ i)
      by_cases hi : 0 < r i
      · exact (mul_eq_zero.mp hterm).resolve_right (ne_of_gt hi)
      · simp [p, hi]
    have hn0 : ∀ i, n i = 0 := by
      intro i
      have hU0 : U = 0 := hbalance.symm.trans hT0
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnr j)).mp
        hU0 i (Finset.mem_univ i)
      by_cases hi : r i < 0
      · exact (mul_eq_zero.mp hterm).resolve_right (neg_ne_zero.mpr (ne_of_lt hi))
      · simp [n, hi]
    have : v = ∑ i, z i • x i := by simpa [hp0, hn0] using hvsplit
    rw [this]
    exact hzmem
  · have hinv : 0 ≤ T⁻¹ := inv_nonneg.mpr hT
    have hrecover : T⁻¹ • Q = (∑ i, p i • x i) + ∑ i, n i • x i := by
      rw [hQ]
      exact inv_smul_smul₀ hT0 _
    rw [hvsplit, ← hrecover]
    exact generated_add _ hzmem (generated_smul _ hQmem hinv)

theorem generated_cut_iff (x : ι → E) (f : E →ₗ[ℝ] ℝ) (v : E) :
    Generated (cutGenerator x f) v ↔ Generated x v ∧ f v = 0 := by
  constructor
  · intro hv
    refine ⟨generated_trans _ _ (cut_generator_mem x f) hv, ?_⟩
    obtain ⟨c, hc, rfl⟩ := hv
    simp [map_sum, map_smul, cut_generator_kernel]
  · rintro ⟨hv, hz⟩
    exact generated_cut_of_kernel x f hv hz

theorem generated_reindex (x : ι → E) (e : κ ≃ ι) (v : E) :
    Generated (fun j => x (e j)) v ↔ Generated x v := by
  constructor
  · exact generated_trans _ _ (fun j => generated_self x (e j))
  · intro hv
    apply generated_trans x (fun j => x (e j)) (v := v) _ hv
    intro i
    simpa using generated_self (fun j => x (e j)) (e.symm i)

/-- Any finite system of homogeneous linear equations preserves finite generation. -/
theorem exists_generators_finite_equations (x : ι → E)
    (s : Finset (E →ₗ[ℝ] ℝ)) :
    ∃ n : ℕ, ∃ y : Fin n → E,
      ∀ v, Generated y v ↔ Generated x v ∧ ∀ f ∈ s, f v = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Fintype.card ι, fun j => x ((Fintype.equivFin ι).symm j), ?_⟩
    intro v
    simpa using generated_reindex x (Fintype.equivFin ι).symm v
  | @insert f s hfs ih =>
    obtain ⟨n, y, hy⟩ := ih
    let e := (Fintype.equivFin (Fin n ⊕ (Fin n × Fin n))).symm
    refine ⟨Fintype.card (Fin n ⊕ (Fin n × Fin n)),
      fun j => cutGenerator y f (e j), ?_⟩
    intro v
    rw [generated_reindex, generated_cut_iff, hy]
    simp only [Finset.mem_insert, forall_eq_or_imp]
    tauto

/-- Intersecting a finitely generated cone with any subspace remains finitely generated. -/
theorem exists_generators_subspace [FiniteDimensional ℝ E]
    (x : ι → E) (S : Submodule ℝ E) :
    ∃ n : ℕ, ∃ y : Fin n → E,
      ∀ v, Generated y v ↔ Generated x v ∧ v ∈ S := by
  classical
  let b := Module.finBasis ℝ (E ⧸ S)
  let f : Fin (Module.finrank ℝ (E ⧸ S)) → E →ₗ[ℝ] ℝ :=
    fun i => (b.coord i).comp S.mkQ
  let s : Finset (E →ₗ[ℝ] ℝ) := Finset.univ.image f
  obtain ⟨n, y, hy⟩ := exists_generators_finite_equations x s
  refine ⟨n, y, fun v => (hy v).trans ?_⟩
  apply and_congr_right
  intro _
  have heq : (∀ g ∈ s, g v = 0) ↔ ∀ i, f i v = 0 := by
    simp [s]
  rw [heq]
  constructor
  · intro hv
    have hz : S.mkQ v = 0 := by
      apply b.ext_elem
      intro i
      simpa [f, Module.Basis.coord_apply] using hv i
    exact (Submodule.Quotient.mk_eq_zero S).mp hz
  · intro hv i
    have hz : S.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hv
    simp [f, hz]

end MO162288Intersection

end File_ConeIntersection

section File_Section

/-!
# Positive sections of a finitely generated cone

Prepared for AmitPinchasi using Codex (GPT-6), 7 December 2026.
These are geometric component lemmas for MO162288, not a full solution.
-/

open scoped BigOperators

namespace MO162288Section

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def generated (x : ι → E) : Set E :=
  {v | ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ v = ∑ i, c i • x i}

noncomputable def normalized (x : ι → E) (u : E) (i : ι) : E :=
  (inner ℝ u (x i))⁻¹ • x i

theorem generated_convex (x : ι → E) : Convex ℝ (generated x) := by
  rintro v ⟨c, hc, rfl⟩ w ⟨d, hd, rfl⟩ a b ha hb _
  refine ⟨fun i => a * c i + b * d i,
    fun i => add_nonneg (mul_nonneg ha (hc i)) (mul_nonneg hb (hd i)), ?_⟩
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib, add_smul, mul_smul]

theorem normalized_inner (x : ι → E) (u : E)
    (hp : ∀ i, 0 < inner ℝ u (x i)) (i : ι) :
    inner ℝ u (normalized x u i) = 1 := by
  simp [normalized, inner_smul_right, ne_of_gt (hp i)]

theorem normalized_mem (x : ι → E) (u : E)
    (hp : ∀ i, 0 < inner ℝ u (x i)) (i : ι) :
    normalized x u i ∈ generated x := by
  classical
  refine ⟨fun j => if j = i then (inner ℝ u (x i))⁻¹ else 0, ?_, ?_⟩
  · intro j
    dsimp only
    split_ifs
    · exact inv_nonneg.mpr (hp i).le
    · norm_num
  · simp [normalized]

/-- A strictly positive affine section is exactly the convex hull of the
normalized generators. This also works when the cone is not full-dimensional. -/
theorem section_eq_convexHull (x : ι → E) (u : E)
    (hp : ∀ i, 0 < inner ℝ u (x i)) :
    generated x ∩ {v | inner ℝ u v = 1} =
      convexHull ℝ (Set.range (normalized x u)) := by
  classical
  apply Set.Subset.antisymm
  · rintro v ⟨⟨c, hc, hv⟩, huv⟩
    apply mem_convexHull_of_exists_fintype
      (fun i => c i * inner ℝ u (x i)) (normalized x u)
    · exact fun i => mul_nonneg (hc i) (le_of_lt (hp i))
    · rw [hv] at huv
      change inner ℝ u (∑ i, c i • x i) = 1 at huv
      simpa only [inner_sum, inner_smul_right] using huv
    · intro i
      exact Set.mem_range_self i
    · rw [hv]
      apply Finset.sum_congr rfl
      intro i _
      simp [normalized, smul_smul, ne_of_gt (hp i)]
  · apply convexHull_min
    · rintro v ⟨i, rfl⟩
      exact ⟨normalized_mem x u hp i, normalized_inner x u hp i⟩
    · apply (generated_convex x).inter
      intro v hv w hw a b ha hb hab
      change inner ℝ u (a • v + b • w) = 1
      change inner ℝ u v = 1 at hv
      change inner ℝ u w = 1 at hw
      simpa [inner_add_right, inner_smul_right, hv, hw] using hab

theorem normalized_gram_nonneg (x : ι → E) (u : E)
    (hp : ∀ i, 0 < inner ℝ u (x i))
    (hg : ∀ i j, 0 ≤ inner ℝ (x i) (x j)) (i j : ι) :
    0 ≤ inner ℝ (normalized x u i) (normalized x u j) := by
  simp only [normalized, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  exact mul_nonneg (inv_nonneg.mpr (le_of_lt (hp j)))
    (mul_nonneg (inv_nonneg.mpr (le_of_lt (hp i))) (hg i j))

theorem original_orthogonal_of_normalized (x : ι → E) (u : E)
    (hp : ∀ i, 0 < inner ℝ u (x i)) (i j : ι)
    (hz : inner ℝ (normalized x u i) (normalized x u j) = 0) :
    inner ℝ (x i) (x j) = 0 := by
  simp only [normalized, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hz
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
    (inv_ne_zero (ne_of_gt (hp j))))).resolve_left (inv_ne_zero (ne_of_gt (hp i)))

end MO162288Section

end File_Section

section File_AffineIntersection

/-!
# Finite generators for affine sections of finite convex hulls

Prepared for AmitPinchasi using Codex (GPT-6), 7 December 2026.
Homogenization turns an affine section into a linear section of a finite cone.
-/

open scoped BigOperators
open scoped Classical

namespace MO162288AffineIntersection

open MO162288Boundary MO162288Intersection MO162288Section

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Lifted (E : Type*) := WithLp 2 (ℝ × E)

noncomputable def liftPoint (v : E) : Lifted E := WithLp.toLp 2 (1, v)

noncomputable def first : Lifted E →ₗ[ℝ] ℝ := WithLp.fstₗ 2 ℝ ℝ E
noncomputable def second : Lifted E →ₗ[ℝ] E := WithLp.sndₗ 2 ℝ ℝ E

@[simp] theorem first_liftPoint (v : E) : first (liftPoint v) = 1 := rfl
@[simp] theorem second_liftPoint (v : E) : second (liftPoint v) = v := rfl

theorem liftPoint_convex_combination (v w : E) (a b : ℝ) (hab : a + b = 1) :
    liftPoint (a • v + b • w) = a • liftPoint v + b • liftPoint w := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;> simp [liftPoint, hab]

theorem liftPoint_eq_of_first_one {v : Lifted E} (hv : first v = 1) :
    liftPoint (second v) = v := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · exact hv.symm
  · rfl

theorem generated_lift_iff (p : ι → E) (v : E) :
    Generated (fun i => liftPoint (p i)) (liftPoint v) ↔
      v ∈ convexHull ℝ (Set.range p) := by
  constructor
  · rintro ⟨c, hc, heq⟩
    have hs : ∑ i, c i = 1 := by
      have h := congrArg (fun z => first z) heq
      simpa only [first_liftPoint, map_sum, map_smul, smul_eq_mul, mul_one] using h.symm
    have hv : ∑ i, c i • p i = v := by
      have h := congrArg (fun z => second z) heq
      simpa only [second_liftPoint, map_sum, map_smul] using h.symm
    exact mem_convexHull_of_exists_fintype c p hc hs (fun i => Set.mem_range_self i) hv
  · apply convexHull_min
    · rintro v ⟨i, rfl⟩
      exact generated_self (fun j => liftPoint (p j)) i
    · intro v hv w hw a b ha hb hab
      change Generated (fun i => liftPoint (p i)) (liftPoint (a • v + b • w))
      rw [liftPoint_convex_combination v w a b hab]
      exact generated_add _ (generated_smul _ hv ha) (generated_smul _ hw hb)

theorem generated_lift_first_nonneg (p : ι → E) {v : Lifted E}
    (hv : Generated (fun i => liftPoint (p i)) v) : 0 ≤ first v := by
  obtain ⟨c, hc, rfl⟩ := hv
  simp only [map_sum, map_smul, first_liftPoint, smul_eq_mul, mul_one]
  exact Finset.sum_nonneg (fun i _ => hc i)

theorem generated_lift_first_zero (p : ι → E) {v : Lifted E}
    (hv : Generated (fun i => liftPoint (p i)) v) (hz : first v = 0) : v = 0 := by
  obtain ⟨c, hc, heq⟩ := hv
  have hs : ∑ i, c i = 0 := by
    rw [heq] at hz
    simpa only [map_sum, map_smul, first_liftPoint, smul_eq_mul, mul_one] using hz
  have hc0 : ∀ i, c i = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hc j)).mp hs i (Finset.mem_univ i)
  simp [heq, hc0]

noncomputable def sectionNormal : Lifted E := liftPoint (0 : E)

@[simp] theorem inner_sectionNormal (v : Lifted E) :
    inner ℝ (sectionNormal : Lifted E) v = first v := by
  change inner ℝ (1 : ℝ) (WithLp.fst v) + inner ℝ (0 : E) (WithLp.snd v) = WithLp.fst v
  simp

/-- Removing zero generators does not alter a cone with a nonnegative
height function whose zero set in that cone consists only of the origin. -/
theorem generated_positive_restriction (y : ι → E) (u : E)
    (hn : ∀ i, 0 ≤ inner ℝ u (y i))
    (hz : ∀ i, inner ℝ u (y i) = 0 → y i = 0) (v : E) :
    Generated (fun i : {j // 0 < inner ℝ u (y j)} => y i.val) v ↔ Generated y v := by
  classical
  constructor
  · exact generated_trans _ _
      (fun i : {j // 0 < inner ℝ u (y j)} => generated_self y i.val)
  · intro hv
    apply generated_trans y _ _ hv
    intro i
    by_cases hi : 0 < inner ℝ u (y i)
    · exact generated_self (fun j : {k // 0 < inner ℝ u (y k)} => y j.val) ⟨i, hi⟩
    · have hy0 : y i = 0 := hz i (le_antisymm (not_lt.mp hi) (hn i))
      rw [hy0]
      exact generated_zero _

noncomputable def homogenizedSubspace (A : AffineSubspace ℝ E) (a : E) :
    Submodule ℝ (Lifted E) :=
  A.direction.comap (second - first.smulRight a)

theorem liftPoint_mem_homogenized (A : AffineSubspace ℝ E) {a : E} (ha : a ∈ A)
    (v : E) : liftPoint v ∈ homogenizedSubspace A a ↔ v ∈ A := by
  simp only [homogenizedSubspace, Submodule.mem_comap, LinearMap.sub_apply,
    LinearMap.smulRight_apply, first_liftPoint, second_liftPoint, one_smul]
  constructor
  · intro h
    have hm := AffineSubspace.vadd_mem_of_mem_direction h ha
    simpa using hm
  · intro h
    exact AffineSubspace.vsub_mem_direction h ha

/-- Every affine section of a finite convex hull is itself a finite convex hull. -/
theorem exists_finite_affine_intersection [FiniteDimensional ℝ E]
    (p : ι → E) (A : AffineSubspace ℝ E) :
    ∃ n : ℕ, ∃ q : Fin n → E,
      convexHull ℝ (Set.range q) = convexHull ℝ (Set.range p) ∩ (A : Set E) := by
  classical
  by_cases hA : (A : Set E).Nonempty
  · obtain ⟨a, ha⟩ := hA
    let X : ι → Lifted E := fun i => liftPoint (p i)
    let S := homogenizedSubspace A a
    obtain ⟨n, y, hy⟩ := exists_generators_subspace X S
    have hymem (i : Fin n) : Generated X (y i) ∧ y i ∈ S :=
      (hy (y i)).mp (generated_self y i)
    let u : Lifted E := sectionNormal
    have hn : ∀ i, 0 ≤ inner ℝ u (y i) := by
      intro i
      change 0 ≤ inner ℝ (sectionNormal : Lifted E) (y i)
      rw [inner_sectionNormal]
      exact generated_lift_first_nonneg p (hymem i).1
    have hz : ∀ i, inner ℝ u (y i) = 0 → y i = 0 := by
      intro i hi
      apply generated_lift_first_zero p (hymem i).1
      change inner ℝ (sectionNormal : Lifted E) (y i) = 0 at hi
      rw [inner_sectionNormal] at hi
      exact hi
    let J := {i : Fin n // 0 < inner ℝ u (y i)}
    let z : J → Lifted E := fun i => y i.val
    have hp : ∀ i, 0 < inner ℝ u (z i) := fun i => i.property
    let r : J → Lifted E := normalized z u
    let q : J → E := fun i => second (r i)
    have hcone : generated z = {v | Generated y v} := by
      ext v
      exact generated_positive_restriction y u hn hz v
    have hbase : convexHull ℝ (Set.range r) =
        {v : Lifted E | Generated y v ∧ first v = 1} := by
      rw [← section_eq_convexHull z u hp, hcone]
      ext v
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, u, inner_sectionNormal]
    have hproject : (second : Lifted E →ₗ[ℝ] E) '' convexHull ℝ (Set.range r) =
        convexHull ℝ (Set.range q) := by
      rw [LinearMap.image_convexHull, ← Set.range_comp]
      rfl
    have hresult : convexHull ℝ (Set.range q) =
        convexHull ℝ (Set.range p) ∩ (A : Set E) := by
      rw [← hproject, hbase]
      ext v
      constructor
      · rintro ⟨w, ⟨hw, hfirst⟩, rfl⟩
        obtain ⟨hwX, hwS⟩ := (hy w).mp hw
        have hwl : liftPoint (second w) = w := liftPoint_eq_of_first_one hfirst
        refine ⟨(generated_lift_iff p (second w)).mp ?_, ?_⟩
        · rw [hwl]
          exact hwX
        · apply (liftPoint_mem_homogenized A ha (second w)).mp
          rw [hwl]
          exact hwS
      · rintro ⟨hvp, hvA⟩
        refine ⟨liftPoint v, ⟨?_, first_liftPoint v⟩, second_liftPoint v⟩
        apply (hy (liftPoint v)).mpr
        exact ⟨(generated_lift_iff p v).mpr hvp,
          (liftPoint_mem_homogenized A ha v).mpr hvA⟩
    let e := (Fintype.equivFin J).symm
    refine ⟨Fintype.card J, fun i => q (e i), ?_⟩
    have hrange : Set.range (fun i => q (e i)) = Set.range q := by
      ext v
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨e i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨e.symm i, by simp⟩
    rw [hrange]
    exact hresult
  · refine ⟨0, Fin.elim0, ?_⟩
    have he : (A : Set E) = ∅ := Set.not_nonempty_iff_eq_empty.mp hA
    simp [he]

end MO162288AffineIntersection

end File_AffineIntersection

section File_ExtremeGenerators

/-!
# Extreme generators remain vertices of positive sections

Prepared for AmitPinchasi using Codex (GPT-6), 7 December 2026.
The irredundance hypothesis is the generic form of `AreExtremeRays` in
pending statement PR160628.
-/

open scoped BigOperators
open Set

namespace MO162288Extreme

open MO162288Section

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Irredundant (x : ι → E) : Prop :=
  ∀ i, ¬ ∃ c : ι → ℝ, (∀ j, 0 ≤ c j) ∧ c i = 0 ∧ x i = ∑ j, c j • x j

theorem normalized_irredundant (x : ι → E) (u : E)
    (hp : ∀ i, 0 < inner ℝ u (x i)) (hx : Irredundant x) :
    Irredundant (normalized x u) := by
  intro i hi
  obtain ⟨c, hc, hci, heq⟩ := hi
  apply hx i
  refine ⟨fun j => inner ℝ u (x i) * c j * (inner ℝ u (x j))⁻¹,
    fun j => mul_nonneg (mul_nonneg (hp i).le (hc j)) (inv_nonneg.mpr (hp j).le),
    by simp [hci], ?_⟩
  calc
    x i = inner ℝ u (x i) • normalized x u i := by
      simp [normalized, smul_smul, ne_of_gt (hp i)]
    _ = inner ℝ u (x i) • ∑ j, c j • normalized x u j := congrArg _ heq
    _ = ∑ j, (inner ℝ u (x i) * c j * (inner ℝ u (x j))⁻¹) • x j := by
      simp only [Finset.smul_sum, normalized, smul_smul, mul_assoc]

theorem irredundant_injective (p : ι → E) (hp : Irredundant p) :
    Function.Injective p := by
  classical
  intro i j hij
  by_contra hne
  apply hp i
  refine ⟨fun k => if k = j then 1 else 0, ?_, ?_, ?_⟩
  · intro k
    dsimp only
    split_ifs <;> norm_num
  · simp [hne]
  · simpa using hij

theorem normalized_injective (x : ι → E) (u : E)
    (hp : ∀ i, 0 < inner ℝ u (x i)) (hx : Irredundant x) :
    Function.Injective (normalized x u) :=
  irredundant_injective _ (normalized_irredundant x u hp hx)

/-- For an irredundant family on a unit-height hyperplane, a representation
of a generator has coefficient one at that generator. -/
theorem coefficient_self_eq_one (p : ι → E) (u : E)
    (hu : ∀ i, inner ℝ u (p i) = 1) (hp : Irredundant p)
    (i : ι) (c : ι → ℝ) (hc : ∀ j, 0 ≤ c j)
    (heq : p i = ∑ j, c j • p j) : c i = 1 := by
  classical
  have hsum : ∑ j, c j = 1 := by
    have h := congrArg (fun v => inner ℝ u v) heq
    simpa [inner_sum, inner_smul_right, hu] using h.symm
  have hci : c i ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ i)
  by_contra hne
  have ht : 0 < 1 - c i := sub_pos.mpr (lt_of_le_of_ne hci hne)
  let r : ι → ℝ := fun j => if j = i then 0 else c j
  have hr : ∀ j, 0 ≤ r j := by
    intro j
    dsimp [r]
    split_ifs <;> simp_all
  have hsplit : c i • p i + (∑ j, r j • p j) = ∑ j, c j • p j := by
    calc
      c i • p i + (∑ j, r j • p j) =
          (∑ j, if j = i then c i • p i else 0) + (∑ j, r j • p j) := by simp
      _ = ∑ j, ((if j = i then c i • p i else 0) + r j • p j) :=
        (Finset.sum_add_distrib).symm
      _ = ∑ j, c j • p j := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hji : j = i <;> simp [r, hji]
  have hrem : (∑ j, r j • p j) = (1 - c i) • p i := by
    rw [sub_smul, one_smul]
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm, hsplit, ← heq]
  apply hp i
  refine ⟨fun j => (1 - c i)⁻¹ * r j,
    fun j => mul_nonneg (inv_nonneg.mpr ht.le) (hr j), by simp [r], ?_⟩
  symm
  calc
    (∑ j, ((1 - c i)⁻¹ * r j) • p j) =
        (1 - c i)⁻¹ • (∑ j, r j • p j) := by
      simp only [Finset.smul_sum, smul_smul]
    _ = p i := by rw [hrem, inv_smul_smul₀ (ne_of_gt ht)]

theorem sum_eq_point_of_coefficient_one (p : ι → E) (c : ι → ℝ)
    (hc : ∀ j, 0 ≤ c j) (hs : ∑ j, c j = 1) (i : ι) (hi : c i = 1) :
    (∑ j, c j • p j) = p i := by
  classical
  have he : ∑ j ∈ Finset.univ.erase i, c j = 0 := by
    have h := Finset.add_sum_erase Finset.univ c (Finset.mem_univ i)
    rw [hs, hi] at h
    linarith
  have hz : ∀ j, j ≠ i → c j = 0 := by
    intro j hji
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hc k)).mp he j
      (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
  rw [Finset.sum_eq_single i]
  · simp [hi]
  · intro j _ hji
    simp [hz j hji]
  · intro hi'
    exact (hi' (Finset.mem_univ i)).elim

theorem hull_coefficients (p : ι → E) (u : E)
    (hu : ∀ i, inner ℝ u (p i) = 1) {v : E}
    (hv : v ∈ convexHull ℝ (Set.range p)) :
    ∃ c : ι → ℝ, (∀ j, 0 ≤ c j) ∧ (∑ j, c j = 1) ∧ v = ∑ j, c j • p j := by
  have hp : ∀ i, 0 < inner ℝ u (p i) := by intro i; rw [hu]; norm_num
  have hn : normalized p u = p := by
    funext i
    simp [normalized, hu]
  have hsection : v ∈ generated p ∩ {w | inner ℝ u w = 1} := by
    rw [section_eq_convexHull p u hp, hn]
    exact hv
  obtain ⟨c, hc, heq⟩ := hsection.1
  refine ⟨c, hc, ?_, heq⟩
  have h := hsection.2
  rw [heq] at h
  simpa [inner_sum, inner_smul_right, hu] using h

theorem irredundant_mem_extremePoints (p : ι → E) (u : E)
    (hu : ∀ i, inner ℝ u (p i) = 1) (hp : Irredundant p) (i : ι) :
    p i ∈ extremePoints ℝ (convexHull ℝ (Set.range p)) := by
  apply mem_extremePoints_iff_left.mpr
  refine ⟨subset_convexHull ℝ _ (Set.mem_range_self i), ?_⟩
  intro y hy z hz hseg
  obtain ⟨a, b, ha, hb, hab, heq⟩ := hseg
  obtain ⟨c, hc, hcs, hyc⟩ := hull_coefficients p u hu hy
  obtain ⟨d, hd, hds, hzd⟩ := hull_coefficients p u hu hz
  have hm : p i = ∑ j, (a * c j + b * d j) • p j := by
    rw [← heq, hyc, hzd]
    simp only [Finset.smul_sum, add_smul, smul_smul, Finset.sum_add_distrib]
  have hmix := coefficient_self_eq_one p u hu hp i (fun j => a * c j + b * d j)
    (fun j => add_nonneg (mul_nonneg ha.le (hc j)) (mul_nonneg hb.le (hd j))) hm
  have hci : c i ≤ 1 := by
    rw [← hcs]
    exact Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ i)
  have hdi : d i ≤ 1 := by
    rw [← hds]
    exact Finset.single_le_sum (fun j _ => hd j) (Finset.mem_univ i)
  have hbd : b * d i ≤ b := by simpa using mul_le_mul_of_nonneg_left hdi hb.le
  have hc1 : c i = 1 := by nlinarith
  rw [hyc]
  exact sum_eq_point_of_coefficient_one p c hc hcs i hc1

theorem normalized_mem_extremePoints (x : ι → E) (u : E)
    (hp : ∀ i, 0 < inner ℝ u (x i)) (hx : Irredundant x) (i : ι) :
    normalized x u i ∈ extremePoints ℝ (convexHull ℝ (Set.range (normalized x u))) :=
  irredundant_mem_extremePoints _ u (normalized_inner x u hp)
    (normalized_irredundant x u hp hx) i

/-- An original normalized generator stays extreme in any section containing it.
No affine hypothesis on the intersecting set is needed. -/
theorem normalized_mem_extremePoints_inter (x : ι → E) (u : E)
    (hp : ∀ i, 0 < inner ℝ u (x i)) (hx : Irredundant x)
    (S : Set E) (i : ι) (hi : normalized x u i ∈ S) :
    normalized x u i ∈ extremePoints ℝ
      (convexHull ℝ (Set.range (normalized x u)) ∩ S) := by
  have he := normalized_mem_extremePoints x u hp hx i
  exact inter_extremePoints_subset_extremePoints_of_subset Set.inter_subset_left
    ⟨⟨he.1, hi⟩, he⟩

end MO162288Extreme

end File_ExtremeGenerators

section File_FacetBridge

/-!
# Extending a proper exposed face to a facet of a finite cone

Prepared for AmitPinchasi using Codex (GPT-6), 7 December 2026.
The construction maximizes the finite set of zero generators and perturbs a
supporting functional when its zero generators do not span its relative kernel.
No external polyhedral library is imported.
-/

open scoped BigOperators
open Module

namespace MO162288Facet

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def generatorSpan (x : ι → E) : Submodule ℝ E := Submodule.span ℝ (Set.range x)

def zeroSpan (x : ι → E) (f : E →ₗ[ℝ] ℝ) : Submodule ℝ E :=
  Submodule.span ℝ (x '' {i | f (x i) = 0})

noncomputable def zeroIndices (x : ι → E) (f : E →ₗ[ℝ] ℝ) : Finset ι :=
  Finset.univ.filter (fun i => f (x i) = 0)

def Supporting (x : ι → E) (f : E →ₗ[ℝ] ℝ) : Prop := ∀ i, 0 ≤ f (x i)

def Proper (x : ι → E) (f : E →ₗ[ℝ] ℝ) : Prop := ∃ i, 0 < f (x i)

theorem generator_mem (x : ι → E) (i : ι) : x i ∈ generatorSpan x :=
  Submodule.subset_span ⟨i, rfl⟩

theorem zeroSpan_le (x : ι → E) (f : E →ₗ[ℝ] ℝ) :
    zeroSpan x f ≤ LinearMap.ker f ⊓ generatorSpan x := by
  apply Submodule.span_le.mpr
  rintro v ⟨i, hi, rfl⟩
  exact ⟨hi, generator_mem x i⟩

theorem exists_generator_ne_zero (x : ι → E) (f : E →ₗ[ℝ] ℝ)
    {v : E} (hv : v ∈ generatorSpan x) (hn : f v ≠ 0) : ∃ i, f (x i) ≠ 0 := by
  by_contra! h
  have hs : generatorSpan x ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact h i
  exact hn (hs hv)

/-- Move in a zero-preserving direction until a new coordinate first reaches zero. -/
theorem finite_perturbation (f g : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hzero : ∀ i, f i = 0 → g i = 0)
    (hneg : ∃ i, g i < 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ i, 0 ≤ f i + t * g i) ∧
      (∀ i, f i = 0 → f i + t * g i = 0) ∧
      ∃ j, 0 < f j ∧ f j + t * g j = 0 := by
  classical
  let S : Finset ι := Finset.univ.filter (fun i => g i < 0)
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hneg
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨j, hj, hmin⟩ := S.exists_min_image (fun i => f i / (-g i)) hS
  have hjg : g j < 0 := (Finset.mem_filter.mp hj).2
  have hjf : 0 < f j := by
    have hn : f j ≠ 0 := fun h => (ne_of_lt hjg) (hzero j h)
    exact lt_of_le_of_ne (hf j) (Ne.symm hn)
  let t := f j / (-g j)
  have ht : 0 < t := div_pos hjf (neg_pos.mpr hjg)
  refine ⟨t, ht, ?_, ?_, j, hjf, ?_⟩
  · intro i
    by_cases hi : g i < 0
    · have hle : t ≤ f i / (-g i) :=
        hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      have hm := (le_div_iff₀ (neg_pos.mpr hi)).mp hle
      nlinarith
    · exact add_nonneg (hf i) (mul_nonneg ht.le (le_of_not_gt hi))
  · intro i hi
    simp [hi, hzero i hi]
  · have hmul : t * (-g j) = f j := div_mul_cancel₀ _ (neg_ne_zero.mpr (ne_of_lt hjg))
    nlinarith

theorem exists_maximal_zero_support (x : ι → E) (f : E →ₗ[ℝ] ℝ)
    (hf : Supporting x f) (hproper : Proper x f) :
    ∃ g : E →ₗ[ℝ] ℝ, Supporting x g ∧ Proper x g ∧
      zeroIndices x f ⊆ zeroIndices x g ∧
      ∀ h : E →ₗ[ℝ] ℝ, Supporting x h → Proper x h →
        zeroIndices x g ⊆ zeroIndices x h → zeroIndices x h ⊆ zeroIndices x g := by
  classical
  let T : Set (E →ₗ[ℝ] ℝ) :=
    {g | Supporting x g ∧ Proper x g ∧ zeroIndices x f ⊆ zeroIndices x g}
  have hT : T.Nonempty := ⟨f, hf, hproper, fun _ hi => hi⟩
  obtain ⟨g, hg, hmax⟩ := Set.Finite.exists_maximalFor'
    (zeroIndices x) T (Set.toFinite _) hT
  refine ⟨g, hg.1, hg.2.1, hg.2.2, ?_⟩
  intro h hhs hhp hsub
  exact hmax ⟨hhs, hhp, hg.2.2.trans hsub⟩ hsub

/-- A supporting functional with a maximal proper zero set has all of its
relative kernel spanned by the zero generators. -/
theorem maximal_zero_span_eq (x : ι → E) (f : E →ₗ[ℝ] ℝ)
    (hf : Supporting x f)
    (hmax : ∀ h : E →ₗ[ℝ] ℝ, Supporting x h → Proper x h →
      zeroIndices x f ⊆ zeroIndices x h → zeroIndices x h ⊆ zeroIndices x f) :
    zeroSpan x f = LinearMap.ker f ⊓ generatorSpan x := by
  classical
  apply le_antisymm (zeroSpan_le x f)
  intro v hv
  by_contra hvz
  obtain ⟨g, hgv, hker⟩ := Submodule.exists_le_ker_of_notMem hvz
  obtain ⟨i, hi⟩ := exists_generator_ne_zero x g hv.2 hgv
  have hdir : ∃ g' : E →ₗ[ℝ] ℝ, g' v ≠ 0 ∧
      zeroSpan x f ≤ LinearMap.ker g' ∧ ∃ i, g' (x i) < 0 := by
    rcases lt_or_gt_of_ne hi with hneg | hpos
    · exact ⟨g, hgv, hker, i, hneg⟩
    · refine ⟨-g, ?_, ?_, i, ?_⟩
      · simpa using hgv
      · intro z hz
        simpa using hker hz
      · simpa using neg_neg_of_pos hpos
  obtain ⟨g', hgv', hker', hnegative⟩ := hdir
  have hz : ∀ i, f (x i) = 0 → g' (x i) = 0 := by
    intro i hi
    exact hker' (Submodule.subset_span ⟨i, hi, rfl⟩)
  obtain ⟨t, ht, hnonneg, hzero, j, hjpos, hjzero⟩ :=
    finite_perturbation (fun i => f (x i)) (fun i => g' (x i)) hf hz hnegative
  let h : E →ₗ[ℝ] ℝ := f + t • g'
  have hh : Supporting x h := by
    intro i
    simpa [h] using hnonneg i
  have hhv : h v ≠ 0 := by
    have hfv : f v = 0 := hv.1
    simpa [h, hfv] using mul_ne_zero (ne_of_gt ht) hgv'
  obtain ⟨k, hk⟩ := exists_generator_ne_zero x h hv.2 hhv
  have hhp : Proper x h := ⟨k, lt_of_le_of_ne (hh k) (Ne.symm hk)⟩
  have hincl : zeroIndices x f ⊆ zeroIndices x h := by
    intro i hi
    simp only [zeroIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    simpa [h] using hzero i hi
  have hjh : j ∈ zeroIndices x h := by
    simp only [zeroIndices, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [h] using hjzero
  have hjf := hmax h hh hhp hincl hjh
  simp only [zeroIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hjf
  exact (ne_of_gt hjpos) hjf

theorem relative_kernel_finrank [FiniteDimensional ℝ E]
    (x : ι → E) (f : E →ₗ[ℝ] ℝ) (hp : Proper x f) :
    finrank ℝ (LinearMap.ker f ⊓ generatorSpan x : Submodule ℝ E) + 1 =
      finrank ℝ (generatorSpan x) := by
  let S := generatorSpan x
  let r : S →ₗ[ℝ] ℝ := f.comp S.subtype
  have hr : r ≠ 0 := by
    obtain ⟨i, hi⟩ := hp
    intro hz
    have hv := congrArg (fun g : S →ₗ[ℝ] ℝ => g ⟨x i, generator_mem x i⟩) hz
    have : f (x i) = 0 := by simpa [r] using hv
    exact (ne_of_gt hi) this
  have heq : (LinearMap.ker r).map S.subtype = LinearMap.ker f ⊓ S := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hw, w.property⟩
    · intro hv
      exact ⟨⟨v, hv.2⟩, hv.1, rfl⟩
  rw [← heq, Submodule.finrank_map_subtype_eq]
  exact Module.Dual.finrank_ker_add_one_of_ne_zero hr

/-- Every proper exposed generator face is contained in a proper exposed
generator face whose span has codimension one in the cone's span. -/
theorem exists_facet_functional [FiniteDimensional ℝ E]
    (x : ι → E) (f : E →ₗ[ℝ] ℝ) (hf : Supporting x f) (hp : Proper x f) :
    ∃ g : E →ₗ[ℝ] ℝ, Supporting x g ∧ Proper x g ∧
      (∀ i, f (x i) = 0 → g (x i) = 0) ∧
      finrank ℝ (zeroSpan x g) + 1 = finrank ℝ (generatorSpan x) := by
  classical
  obtain ⟨g, hg, hgp, hsub, hmax⟩ := exists_maximal_zero_support x f hf hp
  refine ⟨g, hg, hgp, ?_, ?_⟩
  · intro i hi
    have hm : i ∈ zeroIndices x f := by simp [zeroIndices, hi]
    simpa [zeroIndices] using hsub hm
  · rw [maximal_zero_span_eq x g hg hmax]
    exact relative_kernel_finrank x g hgp

open MO162288Boundary

def faceSet (x : ι → E) (f : E →ₗ[ℝ] ℝ) : Set E :=
  {v | Generated x v ∧ f v = 0}

theorem generated_generator (x : ι → E) (i : ι) : Generated x (x i) := by
  classical
  refine ⟨fun j => if j = i then 1 else 0, ?_, ?_⟩
  · intro j
    dsimp only
    split_ifs <;> norm_num
  · simp

theorem generated_span_eq (x : ι → E) :
    Submodule.span ℝ {v | Generated x v} = generatorSpan x := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨c, hc, rfl⟩
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (generator_mem x i))
  · apply Submodule.span_le.mpr
    rintro v ⟨i, rfl⟩
    exact Submodule.subset_span (generated_generator x i)

theorem functional_nonneg_on_generated (x : ι → E) (f : E →ₗ[ℝ] ℝ)
    (hf : Supporting x f) {v : E} (hv : Generated x v) : 0 ≤ f v := by
  obtain ⟨c, hc, rfl⟩ := hv
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (hf i)

theorem proper_of_exists_generated_nonzero (x : ι → E) (f : E →ₗ[ℝ] ℝ)
    (hf : Supporting x f) (hp : ∃ v, Generated x v ∧ f v ≠ 0) : Proper x f := by
  obtain ⟨v, hv, hfv⟩ := hp
  have hvspan : v ∈ generatorSpan x := by
    rw [← generated_span_eq]
    exact Submodule.subset_span hv
  obtain ⟨i, hi⟩ := exists_generator_ne_zero x f hvspan hfv
  exact ⟨i, lt_of_le_of_ne (hf i) (Ne.symm hi)⟩

theorem face_span_eq (x : ι → E) (f : E →ₗ[ℝ] ℝ) (hf : Supporting x f) :
    Submodule.span ℝ (faceSet x f) = zeroSpan x f := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨⟨c, hc, heq⟩, hv0⟩
    rw [heq] at hv0 ⊢
    simp only [map_sum, map_smul, smul_eq_mul] at hv0
    have hz : ∀ i, c i * f (x i) = 0 :=
      fun i => (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (hc j) (hf j))).mp hv0 i (Finset.mem_univ i)
    apply Submodule.sum_mem
    intro i _
    by_cases hi : c i = 0
    · simp [hi]
    · have hfi : f (x i) = 0 := (mul_eq_zero.mp (hz i)).resolve_left hi
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hfi, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro v ⟨i, hi, rfl⟩
    exact Submodule.subset_span ⟨generated_generator x i, hi⟩

theorem face_subset_of_zero_generators (x : ι → E) (f g : E →ₗ[ℝ] ℝ)
    (hf : Supporting x f) (hz : ∀ i, f (x i) = 0 → g (x i) = 0) :
    faceSet x f ⊆ faceSet x g := by
  intro v hv
  refine ⟨hv.1, ?_⟩
  have hspan : zeroSpan x f ≤ LinearMap.ker g := by
    apply Submodule.span_le.mpr
    rintro z ⟨i, hi, rfl⟩
    exact hz i hi
  apply hspan
  rw [← face_span_eq x f hf]
  exact Submodule.subset_span hv

/-- Exact set-and-finrank form of the facet extension, with supporting
functionals. -/
theorem exists_facet_set [FiniteDimensional ℝ E]
    (x : ι → E) (f : E →ₗ[ℝ] ℝ) (hf : Supporting x f) (hp : Proper x f) :
    ∃ g : E →ₗ[ℝ] ℝ, Supporting x g ∧ Proper x g ∧
      faceSet x f ⊆ faceSet x g ∧
      finrank ℝ (Submodule.span ℝ (faceSet x g)) + 1 =
        finrank ℝ (Submodule.span ℝ {v | Generated x v}) := by
  obtain ⟨g, hg, hgp, hz, hdim⟩ := exists_facet_functional x f hf hp
  refine ⟨g, hg, hgp, face_subset_of_zero_generators x f g hf hz, ?_⟩
  rw [face_span_eq x g hg, generated_span_eq]
  exact hdim

/-- Inner-product normal form matching the exposed-facet definition in
pending statement PR160628. -/
theorem exists_facet_normal [FiniteDimensional ℝ E]
    (x : ι → E) (h : E)
    (hn : ∀ i, 0 ≤ inner ℝ h (x i)) (hp : ∃ i, 0 < inner ℝ h (x i)) :
    ∃ k : E, (∀ v, Generated x v → 0 ≤ inner ℝ k v) ∧
      (∀ v, Generated x v → inner ℝ h v = 0 → inner ℝ k v = 0) ∧
      finrank ℝ (Submodule.span ℝ {v | Generated x v ∧ inner ℝ k v = 0}) + 1 =
        finrank ℝ (Submodule.span ℝ {v | Generated x v}) := by
  let f : E →ₗ[ℝ] ℝ := innerₗ E h
  have hf : Supporting x f := hn
  have hfp : Proper x f := hp
  obtain ⟨g, hg, hgp, hsub, hdim⟩ := exists_facet_set x f hf hfp
  let k : E := (InnerProductSpace.toDual ℝ E).symm g.toContinuousLinearMap
  have hk : ∀ v, inner ℝ k v = g v := by
    intro v
    exact InnerProductSpace.toDual_symm_apply
  refine ⟨k, ?_, ?_, ?_⟩
  · intro v hv
    rw [hk]
    exact functional_nonneg_on_generated x g hg hv
  · intro v hv hvh
    rw [hk]
    exact (hsub ⟨hv, hvh⟩).2
  · have heq : {v | Generated x v ∧ inner ℝ k v = 0} = faceSet x g := by
      ext v
      simp only [Set.mem_setOf_eq, faceSet, hk]
    rw [heq]
    exact hdim

end MO162288Facet

end File_FacetBridge

section File_BoundarySupport

/-!
# Supporting facets at the boundary of a spanning finite cone

Prepared for AmitPinchasi with Codex (GPT-6), 7 December 2026.
The main bridge uses geometric Hahn–Banach and the verified finite facet
extension, with no closedness assumption needed.
-/

open scoped BigOperators
open Set
namespace MO162288Support

open MO162288Boundary MO162288Facet

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem generated_zero (x : ι → E) : Generated x 0 := by
  exact ⟨fun _ => 0, fun _ => le_rfl, by simp⟩

theorem generated_smul (x : ι → E) {v : E} (hv : Generated x v)
    {a : ℝ} (ha : 0 ≤ a) : Generated x (a • v) := by
  obtain ⟨c, hc, rfl⟩ := hv
  exact ⟨fun i => a * c i, fun i => mul_nonneg ha (hc i),
    by simp [Finset.smul_sum, mul_smul]⟩

theorem generated_interior_nonempty (x : ι → E)
    (hspan : Submodule.span ℝ (Set.range x) = ⊤) :
    (interior {v | Generated x v}).Nonempty := by
  have hA : affineSpan ℝ (insert 0 (Set.range x)) = ⊤ := by
    apply SetLike.coe_injective
    rw [affineSpan_insert_zero, hspan]
    rfl
  have hI : (interior (convexHull ℝ (insert 0 (Set.range x)))).Nonempty :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hA
  apply hI.mono
  apply interior_mono
  apply convexHull_min
  · intro v hv
    rcases hv with rfl | ⟨i, rfl⟩
    · exact generated_zero x
    · exact generated_generator x i
  · exact MO162288Section.generated_convex x

/-- Every point of a spanning cone outside its interior admits a proper
nonnegative supporting functional that vanishes at that point. -/
theorem boundary_support (x : ι → E)
    (hspan : Submodule.span ℝ (Set.range x) = ⊤)
    {z : E} (hz : Generated x z) (hzi : z ∉ interior {v | Generated x v}) :
    ∃ f : E →ₗ[ℝ] ℝ, Supporting x f ∧ Proper x f ∧ f z = 0 := by
  obtain ⟨f, hfne, hf⟩ := geometric_hahn_banach_of_nonempty_interior_point
    (MO162288Section.generated_convex x) hzi (generated_interior_nonempty x hspan)
  have hfz : f z = 0 := by
    have h0 := hf 0 (generated_zero x)
    have h2 := hf (2 • z) (generated_smul x hz (by norm_num : (0 : ℝ) ≤ 2))
    simp only [map_zero, map_smul, smul_eq_mul] at h0 h2
    linarith
  let g : E →ₗ[ℝ] ℝ := -f.toLinearMap
  have hg : Supporting x g := by
    intro i
    have hi := hf (x i) (generated_generator x i)
    change 0 ≤ -f (x i)
    rw [hfz] at hi
    linarith
  have hgp : Proper x g := by
    by_contra hn
    have hzero : ∀ i, g (x i) = 0 := by
      intro i
      exact le_antisymm (le_of_not_gt (fun hi => hn ⟨i, hi⟩)) (hg i)
    have hker : Submodule.span ℝ (Set.range x) ≤ LinearMap.ker g := by
      apply Submodule.span_le.mpr
      rintro v ⟨i, rfl⟩
      exact hzero i
    have hgzero : g = 0 := LinearMap.ker_eq_top.mp (by
      apply top_unique
      simpa [hspan] using hker)
    apply hfne
    ext v
    have hv := LinearMap.congr_fun hgzero v
    change -f v = 0 at hv
    simpa using hv
  exact ⟨g, hg, hgp, by change -f z = 0; rw [hfz]; simp⟩

/-- The supporting functional can be enlarged to an actual codimension-one
facet, in the exact dimension convention of the pending problem statement. -/
theorem boundary_facet (x : ι → E)
    (hspan : Submodule.span ℝ (Set.range x) = ⊤)
    {z : E} (hz : Generated x z) (hzi : z ∉ interior {v | Generated x v}) :
    ∃ g : E →ₗ[ℝ] ℝ, Supporting x g ∧ Proper x g ∧ g z = 0 ∧
      Module.finrank ℝ (Submodule.span ℝ (faceSet x g)) + 1 =
        Module.finrank ℝ (Submodule.span ℝ {v | Generated x v}) := by
  obtain ⟨f, hf, hfp, hfz⟩ := boundary_support x hspan hz hzi
  obtain ⟨g, hg, hgp, hsub, hdim⟩ := exists_facet_set x f hf hfp
  exact ⟨g, hg, hgp, (hsub ⟨hz, hfz⟩).2, hdim⟩

end MO162288Support

end File_BoundarySupport

section File_InteriorSection

/-!
# Interior points for a positive cone section

Prepared for AmitPinchasi with Codex (GPT-6), 7 December 2026.
-/

open scoped BigOperators
open Set
open MO162288Boundary MO162288Facet MO162288Support

namespace MO162288Interior

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem positive_on_generated (x : ι → E) (u : E)
    (hp : ∀ i, 0 < inner ℝ u (x i)) {v : E}
    (hv : Generated x v) (hvne : v ≠ 0) : 0 < inner ℝ u v := by
  obtain ⟨c, hc, rfl⟩ := hv
  rw [inner_sum]
  simp only [inner_smul_right]
  have hn : ∀ i, 0 ≤ c i * inner ℝ u (x i) :=
    fun i => mul_nonneg (hc i) (hp i).le
  have hs : 0 ≤ ∑ i, c i * inner ℝ u (x i) :=
    Finset.sum_nonneg fun i _ => hn i
  apply lt_of_le_of_ne hs
  intro heq
  have hz : ∀ i, c i = 0 := by
    intro i
    have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp
      heq.symm i (Finset.mem_univ i)
    exact (mul_eq_zero.mp ht).resolve_right (ne_of_gt (hp i))
  apply hvne
  simp [hz]

theorem smul_interior_generated (x : ι → E) {v : E}
    (hv : v ∈ interior {v | Generated x v}) {a : ℝ} (ha : 0 < a) :
    a • v ∈ interior {v | Generated x v} := by
  have hm : Set.MapsTo (fun v : E => a • v) {v | Generated x v}
      {v | Generated x v} := fun _ hw => generated_smul x hw ha.le
  exact (isOpenMap_smul₀ (ne_of_gt ha)).mapsTo_interior hm hv

theorem exists_interior_outside (x : ι → E)
    (hspan : Submodule.span ℝ (Set.range x) = ⊤)
    (S : Submodule ℝ E) (hS : S ≠ ⊤) :
    ∃ v : E, v ∈ interior {v | Generated x v} ∧ v ∉ S := by
  have hne := generated_interior_nonempty x hspan
  by_contra hno
  have hsub : interior {v | Generated x v} ⊆ S := by
    intro v hv
    by_contra hvS
    exact hno ⟨v, hv, hvS⟩
  have hsubi : interior {v | Generated x v} ⊆ interior (S : Set E) := by
    simpa only [interior_interior] using interior_mono hsub
  exact hS (S.eq_top_of_nonempty_interior' (hne.mono hsubi))

/-- A positive hyperplane section meets the interior away from every proper
linear subspace. This lets us select a genuine two-dimensional section
through any two distinct normalized extreme rays. -/
theorem exists_normalized_interior_outside (x : ι → E) (u : E)
    (hp : ∀ i, 0 < inner ℝ u (x i))
    (hspan : Submodule.span ℝ (Set.range x) = ⊤)
    (S : Submodule ℝ E) (hS : S ≠ ⊤) :
    ∃ v : E, v ∈ interior {v | Generated x v} ∧
      inner ℝ u v = 1 ∧ v ∉ S := by
  obtain ⟨v, hv, hvS⟩ := exists_interior_outside x hspan S hS
  have hvne : v ≠ 0 := by intro hz; exact hvS (hz ▸ S.zero_mem)
  have hvgen : v ∈ {w | Generated x w} := interior_subset hv
  have hpos := positive_on_generated x u hp hvgen hvne
  let a : ℝ := (inner ℝ u v)⁻¹
  have ha : 0 < a := inv_pos.mpr hpos
  refine ⟨a • v, smul_interior_generated x hv ha, ?_, ?_⟩
  · simp [a, inner_smul_right, ne_of_gt hpos]
  · intro hm
    apply hvS
    have := S.smul_mem a⁻¹ hm
    simpa [smul_smul, ne_of_gt ha] using this

end MO162288Interior

end File_InteriorSection

section File_PlanarCoordinates

/-!
# Isometric coordinates for two-dimensional affine sections

Prepared for AmitPinchasi with Codex (GPT-6), 7 December 2026.
-/

open Set
namespace MO162288Coordinates

abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Every affine plane has ordinary Euclidean planar coordinates. -/
theorem exists_plane_coordinates (A : AffineSubspace ℝ E)
    (o : E) (ho : o ∈ A) (hdim : Module.finrank ℝ A.direction = 2) :
    ∃ φ : Plane →ᵃⁱ[ℝ] E, Set.range φ = A ∧ φ 0 = o := by
  letI : Nonempty A := ⟨⟨o, ho⟩⟩
  let b : OrthonormalBasis (Fin 2) ℝ A.direction :=
    (stdOrthonormalBasis ℝ A.direction).reindex (finCongr hdim)
  let e : Plane ≃ᵃⁱ[ℝ] A := b.repr.symm.toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.vaddConst ℝ (⟨o, ho⟩ : A))
  let φ : Plane →ᵃⁱ[ℝ] E := A.subtypeₐᵢ.comp e.toAffineIsometry
  refine ⟨φ, ?_, ?_⟩
  · ext v
    constructor
    · rintro ⟨p, rfl⟩
      exact (e p).property
    · intro hv
      refine ⟨e.symm ⟨v, hv⟩, ?_⟩
      change ((e (e.symm ⟨v, hv⟩) : A) : E) = v
      rw [e.apply_symm_apply]
  · change ((e 0 : A) : E) = o
    simp [e]

/-- A finite hull contained in an affine isometric plane pulls back to a
finite planar hull, without choosing an ambient inverse map. -/
theorem finite_hull_preimage {ι : Type*} [Fintype ι]
    (φ : Plane →ᵃⁱ[ℝ] E) (q : ι → E) (hq : ∀ i, q i ∈ Set.range φ) :
    ∃ p : ι → Plane, (∀ i, φ (p i) = q i) ∧
      φ ⁻¹' convexHull ℝ (Set.range q) = convexHull ℝ (Set.range p) := by
  choose p hp using hq
  refine ⟨p, hp, ?_⟩
  have hr : φ '' Set.range p = Set.range q := by
    ext v
    constructor
    · rintro ⟨z, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (hp i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨p i, ⟨i, rfl⟩, hp i⟩
  have hh := φ.toAffineMap.image_convexHull (Set.range p)
  change φ '' convexHull ℝ (Set.range p) = convexHull ℝ (φ '' Set.range p) at hh
  rw [hr] at hh
  rw [← hh]
  exact Set.preimage_image_eq _ φ.injective

/-- An ambient interior point on the coordinate plane gives a nonempty
interior in the planar preimage. -/
theorem interior_preimage_nonempty (φ : Plane →ᵃⁱ[ℝ] E) (K : Set E)
    (ho : φ 0 ∈ interior K) : (interior (φ ⁻¹' K)).Nonempty := by
  have hopen : IsOpen (φ ⁻¹' interior K) := isOpen_interior.preimage φ.continuous
  have hz : (0 : Plane) ∈ interior (φ ⁻¹' interior K) := by
    rw [hopen.interior_eq]
    exact ho
  exact ⟨0, interior_mono (Set.preimage_mono interior_subset) hz⟩

end MO162288Coordinates

end File_PlanarCoordinates

section File_PlaneChoice

/-!
# Choosing a genuine planar section through two normalized rays

Prepared for AmitPinchasi with Codex (GPT-6), 7 December 2026.
-/

open Set
open MO162288Boundary MO162288Interior MO162288Coordinates

namespace MO162288Plane

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_section_plane (x : ι → E) (u : E)
    (hp : ∀ i, 0 < inner ℝ u (x i))
    (hspan : Submodule.span ℝ (Set.range x) = ⊤)
    (hdim : 3 ≤ Module.finrank ℝ E)
    (p q : E) (hpq : p ≠ q)
    (hup : inner ℝ u p = 1) (huq : inner ℝ u q = 1) :
    ∃ (A : AffineSubspace ℝ E) (φ : Plane →ᵃⁱ[ℝ] E),
      Set.range φ = A ∧ p ∈ A ∧ q ∈ A ∧
      (∀ v ∈ A, inner ℝ u v = 1) ∧
      φ 0 ∈ interior {v | Generated x v} := by
  classical
  let S : Submodule ℝ E := Submodule.span ℝ (Set.range ![p, q])
  have hSrank : Module.finrank ℝ S ≤ 2 := by
    simpa [S] using (finrank_range_le_card (R := ℝ) ![p, q])
  have hS : S ≠ ⊤ := by
    intro heq
    rw [heq, finrank_top] at hSrank
    omega
  obtain ⟨v, hvi, huv, hvS⟩ := exists_normalized_interior_outside x u hp hspan S hS
  have hpS : p ∈ S := Submodule.subset_span ⟨0, by simp⟩
  have hqS : q ∈ S := Submodule.subset_span ⟨1, by simp⟩
  have hAI : AffineIndependent ℝ ![p, q, v] :=
    affineIndependent_of_ne_of_mem_of_mem_of_notMem
      (s := S.toAffineSubspace) hpq hpS hqS hvS
  let A : AffineSubspace ℝ E := affineSpan ℝ (Set.range ![p, q, v])
  have hpA : p ∈ A := subset_affineSpan ℝ _ ⟨0, by simp⟩
  have hqA : q ∈ A := subset_affineSpan ℝ _ ⟨1, by simp⟩
  have hvA : v ∈ A := subset_affineSpan ℝ _ ⟨2, by simp⟩
  have hAdim : Module.finrank ℝ A.direction = 2 := by
    have h := hAI.finrank_vectorSpan
    simp only [Fintype.card_fin] at h
    change Module.finrank ℝ (affineSpan ℝ (Set.range ![p, q, v])).direction = 2
    rw [AffineSubspace.direction_affineSpan]
    omega
  let f : E →ₗ[ℝ] ℝ := innerₗ E u
  let H : AffineSubspace ℝ E := AffineSubspace.mk' p (LinearMap.ker f)
  have hH (z : E) : z ∈ H ↔ inner ℝ u z = 1 := by
    change z ∈ AffineSubspace.mk' p (LinearMap.ker f) ↔ _
    rw [AffineSubspace.mem_mk', LinearMap.mem_ker]
    change inner ℝ u (z - p) = 0 ↔ inner ℝ u z = 1
    rw [inner_sub_right, hup]
    exact sub_eq_zero
  have hAH : A ≤ H := by
    apply affineSpan_le.mpr
    rintro z ⟨i, rfl⟩
    apply (hH _).mpr
    fin_cases i <;> simp [hup, huq, huv]
  obtain ⟨φ, hrange, hzero⟩ := exists_plane_coordinates A v hvA hAdim
  refine ⟨A, φ, hrange, hpA, hqA, ?_, ?_⟩
  · intro z hz
    exact (hH z).mp (hAH hz)
  · rw [hzero]
    exact hvi

end MO162288Plane

end File_PlaneChoice

section File_HullSupport
/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license; see POLYGON_REFERENCE_LICENSE.
Authors: Math Lab formalization track

Extracted and namespaced for MO162288 by Codex for AmitPinchasi.
Upstream: https://github.com/SilverAsh7/p5-kernel-deficit-lean
Pinned commit: e62a622ed1ff1a70f4a10a860b4088ee35ee6b68
Sources: B91Scratch.lean, PolygonHullRadialSpokeScratch.lean,
ExtremeRadialArgInjectiveScratch.lean, PlanarArea.lean,
PolygonRearrangement.lean.

Only the standalone finite convex-hull support proofs are extracted.
Their mathematical content and authorship remain upstream's.
No MO162288 solution theorem is asserted here.
-/

noncomputable section
open Set
namespace MO162288Hull

abbrev E := EuclideanSpace ℝ (Fin 2)
namespace PlanarArea
def det2 (u v : E) : ℝ := u 0 * v 1 - u 1 * v 0
end PlanarArea
def edgeVec {n : ℕ} (Q : Polygon E n) (i : Fin n) : E :=
  Q (finRotate n i) - Q i

theorem ray_parameter_le_one_of_extreme {K : Set E} {o p : E}
    (ho : o ∈ K) (hp : p ∈ extremePoints ℝ K) (hop : o ≠ p)
    {t : ℝ} (ht : 0 < t) (hmem : o + t • (p - o) ∈ K) :
    t ≤ 1 := by
  by_contra hnot
  have ht1 : 1 < t := lt_of_not_ge hnot
  let y : E := o + t • (p - o)
  have hpOpen : p ∈ openSegment ℝ o y := by
    refine ⟨1 - t⁻¹, t⁻¹, ?_, ?_, ?_, ?_⟩
    · have hinv : t⁻¹ < 1 := (inv_lt_one₀ ht).2 ht1
      linarith
    · positivity
    · ring
    · dsimp only [y]
      rw [smul_add, smul_smul]
      rw [inv_mul_cancel₀ (ne_of_gt ht)]
      module
  have hoEq : o = p := hp.2 ho hmem hpOpen
  exact hop hoEq

/-- Strict form of `ray_parameter_le_one_of_extreme`: every point strictly
beyond an extreme point on the ray from `o` lies outside the set. -/
theorem ray_beyond_extreme_not_mem {K : Set E} {o p : E}
    (ho : o ∈ K) (hp : p ∈ extremePoints ℝ K) (hop : o ≠ p)
    {t : ℝ} (ht : 1 < t) :
    o + t • (p - o) ∉ K := by
  intro hmem
  have := ray_parameter_le_one_of_extreme ho hp hop (t := t)
    (lt_trans zero_lt_one ht) hmem
  linarith

/-- Positive radial directions from an interior/base point to distinct
extreme points are distinct.  The proof uses only that the base point and
both extreme points belong to the same set. -/
theorem extreme_eq_of_positive_smul_sub_eq_smul_sub {K : Set E} {o p q : E}
    (ho : o ∈ K) (hp : p ∈ extremePoints ℝ K)
    (hq : q ∈ extremePoints ℝ K) (hop : o ≠ p) (hoq : o ≠ q)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (heq : t • (p - o) = s • (q - o)) :
    p = q := by
  rcases lt_trichotomy t s with hts | hts | hst
  · have hratio : 1 < s / t := (one_lt_div ht).2 hts
    have hpRay : p = o + (s / t) • (q - o) := by
      have hscaled : p - o = (s / t) • (q - o) := by
        calc
          p - o = t⁻¹ • (t • (p - o)) := by
            rw [smul_smul, inv_mul_cancel₀ (ne_of_gt ht), one_smul]
          _ = t⁻¹ • (s • (q - o)) := by rw [heq]
          _ = (s / t) • (q - o) := by
            rw [smul_smul]
            congr 1
            field_simp
      rw [← hscaled]
      module
    exact False.elim
      ((ray_beyond_extreme_not_mem ho hq hoq hratio) (hpRay ▸ hp.1))
  · have hsub : p - o = q - o := by
      have heq' : t • (p - o) = t • (q - o) := by
        simpa only [hts] using heq
      have hcancel := congrArg (fun z : E => t⁻¹ • z) heq'
      simpa only [smul_smul, inv_mul_cancel₀ (ne_of_gt ht), one_smul]
        using hcancel
    exact sub_left_injective hsub
  · have hratio : 1 < t / s := (one_lt_div hs).2 hst
    have hqRay : q = o + (t / s) • (p - o) := by
      have hscaled : q - o = (t / s) • (p - o) := by
        calc
          q - o = s⁻¹ • (s • (q - o)) := by
            rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hs), one_smul]
          _ = s⁻¹ • (t • (p - o)) := by rw [heq]
          _ = (t / s) • (p - o) := by
            rw [smul_smul]
            congr 1
            field_simp
      rw [← hscaled]
      module
    exact False.elim
      ((ray_beyond_extreme_not_mem ho hp hop hratio) (hqRay ▸ hq.1))

def planeComplex : E ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

/-- Polar argument is injective on an injectively indexed family of extreme
points viewed from a point of their convex set. -/
theorem radialArg_injective_of_extreme {m : ℕ} {K : Set E}
    (P : Polygon E m) (o : E) (ho : o ∈ K)
    (hExtreme : ∀ i : Fin m, P i ∈ extremePoints ℝ K)
    (hoVertex : ∀ i : Fin m, o ≠ P i)
    (hPInjective : Function.Injective P.vertices) :
    Function.Injective (fun i : Fin m =>
      Complex.arg (planeComplex (NormedSpace.normalize (P i - o)))) := by
  let ray : Fin m → E := fun i => P i - o
  have hray_ne (i : Fin m) : ray i ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm (hoVertex i))
  let direction : Fin m → Circle := fun i =>
    ⟨planeComplex (NormedSpace.normalize (ray i)), by
      change planeComplex (NormedSpace.normalize (ray i)) ∈
        Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      exact NormedSpace.norm_normalize (hray_ne i)⟩
  have hdirection : Function.Injective direction := by
    intro i j hij
    have hnormalize : NormedSpace.normalize (ray i) =
        NormedSpace.normalize (ray j) := by
      apply planeComplex.injective
      exact congrArg Subtype.val hij
    have hscaled : ‖ray i‖⁻¹ • ray i = ‖ray j‖⁻¹ • ray j := by
      simpa only [NormedSpace.normalize] using hnormalize
    have hvertex : P i = P j := by
      apply extreme_eq_of_positive_smul_sub_eq_smul_sub
        ho (hExtreme i) (hExtreme j) (hoVertex i) (hoVertex j)
        (inv_pos.mpr (norm_pos_iff.mpr (hray_ne i)))
        (inv_pos.mpr (norm_pos_iff.mpr (hray_ne j)))
      simpa only [ray] using hscaled
    exact hPInjective hvertex
  intro i j hij
  apply hdirection
  apply Circle.argEquiv.injective
  apply Subtype.ext
  change Complex.arg ((direction i : Circle) : ℂ) =
    Complex.arg ((direction j : Circle) : ℂ)
  simpa only [direction, ray] using hij

def ExtremeOneTurnChordSupportStatement : Prop :=
  ∀ {m : ℕ} (P : Polygon E m) (o : E),
    3 ≤ m →
    Function.Injective P.vertices →
    Set.range P.vertices =
      extremePoints ℝ (convexHull ℝ (Set.range P.vertices)) →
    o ∈ interior (convexHull ℝ (Set.range P.vertices)) →
    (let planeComplex : E ≃ₗᵢ[ℝ] ℂ :=
        Complex.orthonormalBasisOneI.repr.symm
      let radialArg : Fin m → ℝ := fun i =>
        Complex.arg (planeComplex (NormedSpace.normalize (P i - o)))
      ∃ cut : ℕ, ∀ p q : Fin m, p < q →
        radialArg (((finRotate m) ^ cut) p) <
          radialArg (((finRotate m) ^ cut) q)) →
    ∀ i r : Fin m,
      0 ≤ PlanarArea.det2 (edgeVec P i) (P r - P i)

theorem extremeOneTurn_chordSupport :
    ExtremeOneTurnChordSupportStatement := by
  classical
  rw [ExtremeOneTurnChordSupportStatement]
  intro m P o hm hP_injective hExtremeRange hoKint hOneTurn
  let K : Set E := convexHull ℝ (Set.range P.vertices)
  let ray : Fin m → E := fun i => P i - o
  have hvertexK (i : Fin m) : P i ∈ K := by
    dsimp only [K]
    exact subset_convexHull ℝ _ ⟨i, rfl⟩
  have hvertexExtreme (i : Fin m) : P i ∈ extremePoints ℝ K := by
    dsimp only [K]
    rw [← hExtremeRange]
    exact ⟨i, rfl⟩
  have hray_ne (i : Fin m) : ray i ≠ 0 := by
    intro hi
    have hio : P i = o := sub_eq_zero.mp hi
    have hdisj := disjoint_interior_extremePoints K
    exact Set.disjoint_left.mp hdisj (hio ▸ hoKint) (hvertexExtreme i)
  let planeComplex : E ≃ₗᵢ[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm
  let direction (i : Fin m) : Circle :=
    ⟨planeComplex (NormedSpace.normalize (ray i)), by
      change planeComplex (NormedSpace.normalize (ray i)) ∈
        Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      exact NormedSpace.norm_normalize (hray_ne i)⟩
  let rayArg : Fin m → ℝ := fun i =>
    Complex.arg (((direction i : Circle) : ℂ))
  have hOneTurn' : ∃ cut : ℕ, ∀ p q : Fin m, p < q →
      rayArg (((finRotate m) ^ cut) p) <
        rayArg (((finRotate m) ^ cut) q) := by
    simpa only [rayArg, direction, ray, planeComplex] using hOneTurn
  obtain ⟨cut, horder⟩ := hOneTurn'
  have hrayArg_injective : Function.Injective rayArg := by
    intro i j hij
    let ρ : Equiv.Perm (Fin m) := (finRotate m) ^ cut
    let p : Fin m := ρ.symm i
    let q : Fin m := ρ.symm j
    have hpmap : ρ p = i := ρ.apply_symm_apply i
    have hqmap : ρ q = j := ρ.apply_symm_apply j
    by_contra hijIndex
    have hpq : p ≠ q := by
      intro hpq
      apply hijIndex
      rw [← hpmap, ← hqmap, hpq]
    rcases lt_or_gt_of_ne hpq with hpq | hqp
    · have hlt := horder p q hpq
      rw [show ((finRotate m) ^ cut) p = i by exact hpmap,
        show ((finRotate m) ^ cut) q = j by exact hqmap] at hlt
      exact (ne_of_lt hlt) hij
    · have hlt := horder q p hqp
      rw [show ((finRotate m) ^ cut) q = j by exact hqmap,
        show ((finRotate m) ^ cut) p = i by exact hpmap] at hlt
      exact (ne_of_gt hlt) hij
  have hdirection_injective : Function.Injective direction := by
    intro i j hij
    apply hrayArg_injective
    exact congrArg (fun z : Circle => Complex.arg ((z : Circle) : ℂ)) hij
  have hplaneComplex_det (u v : E) :
      PlanarArea.det2 u v =
        (star (planeComplex u) * planeComplex v).im := by
    dsimp only [planeComplex]
    rw [Complex.orthonormalBasisOneI_repr_symm_apply,
      Complex.orthonormalBasisOneI_repr_symm_apply]
    simp only [PlanarArea.det2, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, add_zero, zero_add, neg_mul]
    ring
  have hconj_mul_angleDiff (a b : Circle) :
      star (a : ℂ) * (b : ℂ) =
        ((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) := by
    have hab := congrArg Subtype.val
      (Circle.exp_angleDiff_mul (x := a) (y := b))
    rw [← hab]
    calc
      star (a : ℂ) *
          (((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) * (a : ℂ)) =
          (((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) *
            (star (a : ℂ) * (a : ℂ))) := by ring
      _ = ((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Circle.norm_coe]
        norm_num
  have hdet_direction (i j : Fin m) :
      PlanarArea.det2 (NormedSpace.normalize (ray i))
          (NormedSpace.normalize (ray j)) =
        Real.sin (Circle.angleDiff (direction i) (direction j)) := by
    rw [hplaneComplex_det]
    change
      (star (((direction i : Circle) : ℂ)) *
        (((direction j : Circle) : ℂ))).im = _
    rw [hconj_mul_angleDiff]
    simp only [Circle.coe_exp, Complex.exp_mul_I, Complex.add_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.cos_ofReal_im,
      Complex.sin_ofReal_im, Complex.sin_ofReal_re, zero_mul, zero_add,
      add_zero, mul_one]
  have hdet_scale_left (r x : E) :
      PlanarArea.det2 r x =
        ‖r‖ * PlanarArea.det2 (NormedSpace.normalize r) x := by
    conv_lhs => rw [← NormedSpace.norm_smul_normalize r]
    simp only [PlanarArea.det2, PiLp.smul_apply, smul_eq_mul]
    ring
  have hdet_scale_right (x r : E) :
      PlanarArea.det2 x r =
        ‖r‖ * PlanarArea.det2 x (NormedSpace.normalize r) := by
    conv_lhs => rw [← NormedSpace.norm_smul_normalize r]
    simp only [PlanarArea.det2, PiLp.smul_apply, smul_eq_mul]
    ring
  have hcard : 3 ≤ m := hm
  have hinjective : Function.Injective P.vertices := hP_injective
  have hextreme : Set.range P.vertices =
      extremePoints ℝ (convexHull ℝ (Set.range P.vertices)) :=
    hExtremeRange
  have hinterior :
      o ∈ interior (convexHull ℝ (Set.range P.vertices)) := hoKint
  have honeTurn :=
    hOneTurn
  have hAngular :
      ∀ i : Fin m,
        0 < PlanarArea.det2 (P i - o) (P (finRotate m i) - o) ∧
        ∀ k : Fin m, k ≠ i → k ≠ finRotate m i →
          ¬(0 < PlanarArea.det2 (P i - o) (P k - o) ∧
            0 < PlanarArea.det2 (P k - o)
              (P (finRotate m i) - o)) := by
    classical
    letI : NeZero m := ⟨by omega⟩
    let K : Set E := convexHull ℝ (Set.range P.vertices)
    let ray : Fin m → E := fun i => P i - o
    have hray_ne (i : Fin m) : ray i ≠ 0 := by
      intro hi
      have hPi : P i = o := sub_eq_zero.mp hi
      have hiExtreme : P i ∈ extremePoints ℝ K := by
        dsimp only [K]
        rw [← hextreme]
        exact ⟨i, rfl⟩
      have hoExtreme : o ∈ extremePoints ℝ K := hPi ▸ hiExtreme
      exact Set.disjoint_left.mp (disjoint_interior_extremePoints K)
        hinterior hoExtreme
    let planeComplex : E ≃ₗᵢ[ℝ] ℂ :=
      Complex.orthonormalBasisOneI.repr.symm
    let direction (i : Fin m) : Circle :=
      ⟨planeComplex (NormedSpace.normalize (ray i)), by
        change planeComplex (NormedSpace.normalize (ray i)) ∈
          Metric.sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
        exact NormedSpace.norm_normalize (hray_ne i)⟩
    let radialArg : Fin m → ℝ := fun i =>
      Complex.arg ((direction i : Circle) : ℂ)
    change ∃ cut : ℕ, ∀ p q : Fin m, p < q →
      radialArg (((finRotate m) ^ cut) p) <
        radialArg (((finRotate m) ^ cut) q) at honeTurn
    obtain ⟨cut, hordered⟩ := honeTurn
    let ρ : Equiv.Perm (Fin m) := (finRotate m) ^ cut
    have harg_strict : StrictMono (fun p : Fin m => radialArg (ρ p)) := by
      intro p q hpq
      exact hordered p q hpq
    have hdir_rot_injective :
        Function.Injective (fun p : Fin m => direction (ρ p)) := by
      intro p q hpq
      apply harg_strict.injective
      exact congrArg (fun z : Circle => Complex.arg ((z : Circle) : ℂ)) hpq
    have hrotate_comm (p : Fin m) :
        ρ (finRotate m p) = finRotate m (ρ p) := by
      dsimp only [ρ]
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
        (Commute.self_pow (finRotate m) cut).eq]
    have hnegOneEqLast : (-1 : Fin m) = ⟨m - 1, by omega⟩ := by
      apply Fin.ext
      simp [Fin.val_neg', Nat.mod_eq_of_lt (by omega : 1 < m)]
    have hrotate_ne (p : Fin m) : finRotate m p ≠ p := by
      by_cases hp : p = -1
      · subst p
        have hzero : finRotate m (-1) = 0 := by
          rw [finRotate_apply]
          simp
        rw [hzero, hnegOneEqLast]
        intro h
        have hv := congrArg Fin.val h
        change 0 = m - 1 at hv
        omega
      · exact ne_of_gt ((lt_finRotate_iff_ne_neg_one p).2 hp)
    have hplaneComplex_det (u v : E) :
        PlanarArea.det2 u v =
          (star (planeComplex u) * planeComplex v).im := by
      dsimp only [planeComplex]
      rw [Complex.orthonormalBasisOneI_repr_symm_apply,
        Complex.orthonormalBasisOneI_repr_symm_apply]
      simp only [PlanarArea.det2, Complex.mul_re, Complex.mul_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, mul_one, add_zero, zero_add, neg_mul]
      ring
    have hconj_mul_angleDiff (a b : Circle) :
        star (a : ℂ) * (b : ℂ) =
          ((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) := by
      have hab := congrArg Subtype.val
        (Circle.exp_angleDiff_mul (x := a) (y := b))
      rw [← hab]
      calc
        star (a : ℂ) *
            (((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) * (a : ℂ)) =
            (((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) *
              (star (a : ℂ) * (a : ℂ))) := by ring
        _ = ((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', Circle.norm_coe]
          norm_num
    have hdet_direction (i j : Fin m) :
        PlanarArea.det2 (NormedSpace.normalize (ray i))
            (NormedSpace.normalize (ray j)) =
          Real.sin (Circle.angleDiff (direction i) (direction j)) := by
      rw [hplaneComplex_det]
      change
        (star (((direction i : Circle) : ℂ)) *
          (((direction j : Circle) : ℂ))).im = _
      rw [hconj_mul_angleDiff]
      simp only [Circle.coe_exp, Complex.exp_mul_I, Complex.add_im,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.cos_ofReal_im,
        Complex.sin_ofReal_im, Complex.sin_ofReal_re, zero_mul, zero_add,
        add_zero, mul_one]
    have hdet_ray (i j : Fin m) :
        PlanarArea.det2 (ray i) (ray j) =
          (‖ray i‖ * ‖ray j‖) *
            Real.sin (Circle.angleDiff (direction i) (direction j)) := by
      conv_lhs =>
        rw [← NormedSpace.norm_smul_normalize (ray i),
          ← NormedSpace.norm_smul_normalize (ray j)]
      rw [show PlanarArea.det2 (‖ray i‖ • NormedSpace.normalize (ray i))
            (‖ray j‖ • NormedSpace.normalize (ray j)) =
          (‖ray i‖ * ‖ray j‖) *
            PlanarArea.det2 (NormedSpace.normalize (ray i))
              (NormedSpace.normalize (ray j)) by
        simp only [PlanarArea.det2, PiLp.smul_apply, smul_eq_mul]
        ring]
      rw [hdet_direction]
    have hangle_lt_pi_of_det_pos (i j : Fin m)
        (hij : 0 < PlanarArea.det2 (ray i) (ray j)) :
        Circle.angleDiff (direction i) (direction j) < Real.pi := by
      have hnorms : 0 < ‖ray i‖ * ‖ray j‖ :=
        mul_pos (norm_pos_iff.mpr (hray_ne i))
          (norm_pos_iff.mpr (hray_ne j))
      have hmul : 0 < (‖ray i‖ * ‖ray j‖) *
          Real.sin (Circle.angleDiff (direction i) (direction j)) := by
        rwa [← hdet_ray]
      have hsin : 0 < Real.sin
          (Circle.angleDiff (direction i) (direction j)) := by
        rcases (mul_pos_iff.mp hmul) with hpos | hneg
        · exact hpos.2
        · exact (not_lt_of_ge hnorms.le hneg.1).elim
      have hlt2pi := Circle.angleDiff_lt_two_pi (direction i) (direction j)
      by_contra hpi
      have hnonpos : Real.sin
          (Circle.angleDiff (direction i) (direction j)) ≤ 0 := by
        have hsub_nonpos :
            Circle.angleDiff (direction i) (direction j) -
                2 * Real.pi ≤ 0 := by linarith
        have hnegpi_le :
            -Real.pi ≤ Circle.angleDiff (direction i) (direction j) -
              2 * Real.pi := by linarith [Real.pi_pos]
        rw [← Real.sin_periodic.sub_eq]
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le hsub_nonpos hnegpi_le
      exact (not_lt_of_ge hnonpos) hsin
    have hno_closed_halfplane (v : E) (hv : v ≠ 0)
        (hside : ∀ r : Fin m, 0 ≤ PlanarArea.det2 v (ray r)) : False := by
      let g : E →L[ℝ] ℝ :=
        v 0 • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1) -
          v 1 • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0)
      have hg_apply (x : E) : g x = PlanarArea.det2 v x := by
        simp [g, PlanarArea.det2]
      have hg_ne : g ≠ 0 := by
        intro hg
        have h0 := congrArg
          (fun f : E →L[ℝ] ℝ => f (!₂[(1 : ℝ), 0])) hg
        have h1 := congrArg
          (fun f : E →L[ℝ] ℝ => f (!₂[(0 : ℝ), 1])) hg
        have hv0 : v 0 = 0 := by simpa [g] using h1
        have hv1neg : -v 1 = 0 := by simpa [g] using h0
        have hv1 : v 1 = 0 := neg_eq_zero.mp hv1neg
        apply hv
        ext c
        fin_cases c
        · exact hv0
        · exact hv1
      have hgenerators : Set.range P.vertices ⊆ {x | g o ≤ g x} := by
        rintro x ⟨r, rfl⟩
        change g o ≤ g (P r)
        rw [← sub_nonneg, ← g.map_sub, hg_apply]
        exact hside r
      have hKside : K ⊆ {x | g o ≤ g x} := by
        dsimp only [K]
        exact convexHull_min hgenerators
          (convex_halfSpace_ge g.isLinear (g o))
      have hopen : IsOpen (g '' interior K) :=
        g.isOpenMap_of_ne_zero hg_ne _ isOpen_interior
      have himageSubset : g '' interior K ⊆ Set.Ici (g o) := by
        rintro y ⟨x, hx, rfl⟩
        exact hKside (interior_subset hx)
      have hgoImage : g o ∈ g '' interior K := ⟨o, hinterior, rfl⟩
      have hgoInterior : g o ∈ interior (Set.Ici (g o)) :=
        interior_maximal himageSubset hopen hgoImage
      rw [interior_Ici, Set.mem_Ioi] at hgoInterior
      exact (lt_irrefl _ hgoInterior)
    let a : Fin m → ℝ := fun p => radialArg (ρ p)
    have ha_strict : StrictMono a := harg_strict
    have ha_mono : Monotone a := ha_strict.monotone
    have hangleDiff_eq (p q : Fin m) :
        Circle.angleDiff (direction (ρ p)) (direction (ρ q)) =
          if a p ≤ a q then a q - a p else 2 * Real.pi + a q - a p := by
      rfl
    have hdir_adj_ne (p : Fin m) :
        direction (ρ p) ≠ direction (ρ (finRotate m p)) := by
      intro hp
      have hpidx : p = finRotate m p := hdir_rot_injective hp
      exact hrotate_ne p hpidx.symm
    have honeval : ((1 : Fin m) : ℕ) = 1 := by
      change 1 % m = 1
      rw [Nat.mod_eq_of_lt (by omega)]
    have hrotate_val_of_ne_neg_one (p : Fin m) (hp : p ≠ -1) :
        ((finRotate m p : Fin m) : ℕ) = (p : ℕ) + 1 := by
      have hpval_ne : (p : ℕ) ≠ m - 1 := by
        intro hpval
        apply hp
        rw [hnegOneEqLast]
        exact Fin.ext hpval
      have hpnext : (p : ℕ) + 1 < m := by omega
      rw [finRotate_apply]
      simp only [Fin.add_def, Fin.val_mk]
      rw [honeval, Nat.mod_eq_of_lt hpnext]
    have hgap_rot (p : Fin m) :
        0 < Circle.angleDiff (direction (ρ p))
            (direction (ρ (finRotate m p))) ∧
          Circle.angleDiff (direction (ρ p))
            (direction (ρ (finRotate m p))) < Real.pi := by
      constructor
      · exact Circle.angleDiff_pos (hdir_adj_ne p)
      · by_contra hgap
        have hgap_ge : Real.pi ≤ Circle.angleDiff (direction (ρ p))
            (direction (ρ (finRotate m p))) := le_of_not_gt hgap
        have hcomplement_le :
            Circle.angleDiff (direction (ρ (finRotate m p)))
                (direction (ρ p)) ≤ Real.pi := by
          have hsum := Circle.angleDiff_add_angleDiff (hdir_adj_ne p)
          linarith
        apply hno_closed_halfplane
          (ray (ρ (finRotate m p))) (hray_ne (ρ (finRotate m p)))
        intro r
        let q : Fin m := ρ.symm r
        have hrho : ρ q = r := ρ.apply_symm_apply r
        rw [← hrho]
        have hangle_le :
            Circle.angleDiff (direction (ρ (finRotate m p)))
                (direction (ρ q)) ≤ Real.pi := by
          apply le_trans _ hcomplement_le
          by_cases hp : p = -1
          · have hs0 : finRotate m p = 0 := by
              rw [hp, finRotate_apply]
              simp
            have hsq : a (finRotate m p) ≤ a q := by
              rw [hs0]
              exact ha_mono (Fin.zero_le q)
            have hqp : a q ≤ a p := by
              have hqLast : q ≤ (-1 : Fin m) := by
                rw [hnegOneEqLast]
                change (q : ℕ) ≤ m - 1
                omega
              rw [hp]
              exact ha_mono hqLast
            have hsp : a (finRotate m p) ≤ a p := hsq.trans hqp
            rw [hangleDiff_eq, if_pos hsq, hangleDiff_eq, if_pos hsp]
            linarith
          · have hps : p < finRotate m p :=
              (lt_finRotate_iff_ne_neg_one p).2 hp
            have haps : a p < a (finRotate m p) := ha_strict hps
            by_cases hqp : q ≤ p
            · have haq : a q ≤ a p := ha_mono hqp
              have haqs : a q < a (finRotate m p) := haq.trans_lt haps
              rw [hangleDiff_eq, if_neg (not_le.mpr haqs),
                hangleDiff_eq, if_neg (not_le.mpr haps)]
              linarith
            · have hpq : (p : ℕ) < (q : ℕ) := by
                exact_mod_cast lt_of_not_ge hqp
              have hsval := hrotate_val_of_ne_neg_one p hp
              have hsq : finRotate m p ≤ q := by
                change ((finRotate m p : Fin m) : ℕ) ≤ (q : ℕ)
                omega
              have hasq : a (finRotate m p) ≤ a q := ha_mono hsq
              have haqpi := Complex.arg_le_pi
                (((direction (ρ q) : Circle) : ℂ))
              have hapneg := Complex.neg_pi_lt_arg
                (((direction (ρ p) : Circle) : ℂ))
              change a q ≤ Real.pi at haqpi
              change -Real.pi < a p at hapneg
              rw [hangleDiff_eq, if_pos hasq,
                hangleDiff_eq, if_neg (not_le.mpr haps)]
              linarith
        rw [hdet_ray]
        exact mul_nonneg
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (Real.sin_nonneg_of_nonneg_of_le_pi
            (Circle.angleDiff_nonneg _ _) hangle_le)
    have hdet_pos_rot (p : Fin m) :
        0 < PlanarArea.det2 (ray (ρ p))
          (ray (ρ (finRotate m p))) := by
      rw [hdet_ray]
      exact mul_pos
        (mul_pos (norm_pos_iff.mpr (hray_ne (ρ p)))
          (norm_pos_iff.mpr (hray_ne (ρ (finRotate m p)))))
        (Real.sin_pos_of_pos_of_lt_pi (hgap_rot p).1 (hgap_rot p).2)
    have hno_third_rot (p k : Fin m) (hkp : k ≠ p)
        (hks : k ≠ finRotate m p) :
        ¬(0 < PlanarArea.det2 (ray (ρ p)) (ray (ρ k)) ∧
          0 < PlanarArea.det2 (ray (ρ k))
            (ray (ρ (finRotate m p)))) := by
      rintro ⟨hpk, hksDet⟩
      have hpk_lt_pi := hangle_lt_pi_of_det_pos (ρ p) (ρ k) hpk
      have hks_lt_pi :=
        hangle_lt_pi_of_det_pos (ρ k) (ρ (finRotate m p)) hksDet
      by_cases hp : p = -1
      · have hs0 : finRotate m p = 0 := by
          rw [hp, finRotate_apply]
          simp
        have hzero_lt_k : (0 : Fin m) < k := by
          apply lt_of_le_of_ne (Fin.zero_le k)
          intro hk0
          apply hks
          rw [hs0, hk0]
        have hk_lt_last : k < (-1 : Fin m) := by
          have hkLast : k ≤ (-1 : Fin m) := by
            rw [hnegOneEqLast]
            change (k : ℕ) ≤ m - 1
            omega
          have hkneLast : k ≠ (-1 : Fin m) := by simpa [hp] using hkp
          exact lt_of_le_of_ne hkLast hkneLast
        have hask : a (finRotate m p) < a k := by
          rw [hs0]
          exact ha_strict hzero_lt_k
        have hakp : a k < a p := by
          rw [hp]
          exact ha_strict hk_lt_last
        have hasp : a (finRotate m p) < a p := hask.trans hakp
        have hgap_pos := (hgap_rot p).1
        rw [hangleDiff_eq, if_neg (not_le.mpr hakp)] at hpk_lt_pi
        rw [hangleDiff_eq, if_neg (not_le.mpr hask)] at hks_lt_pi
        rw [hangleDiff_eq, if_neg (not_le.mpr hasp)] at hgap_pos
        linarith
      · have hps : p < finRotate m p :=
          (lt_finRotate_iff_ne_neg_one p).2 hp
        have haps : a p < a (finRotate m p) := ha_strict hps
        by_cases hkle : k ≤ p
        · have hkp_lt : k < p := lt_of_le_of_ne hkle hkp
          have hakp : a k < a p := ha_strict hkp_lt
          have haks : a k < a (finRotate m p) := hakp.trans haps
          rw [hangleDiff_eq, if_neg (not_le.mpr hakp)] at hpk_lt_pi
          rw [hangleDiff_eq, if_pos haks.le] at hks_lt_pi
          linarith
        · have hpkval : (p : ℕ) < (k : ℕ) := by
            exact_mod_cast lt_of_not_ge hkle
          have hsval := hrotate_val_of_ne_neg_one p hp
          have hsk : finRotate m p ≤ k := by
            change ((finRotate m p : Fin m) : ℕ) ≤ (k : ℕ)
            omega
          have hsk_lt : finRotate m p < k := lt_of_le_of_ne hsk hks.symm
          have hask : a (finRotate m p) < a k := ha_strict hsk_lt
          have hapk : a p < a k := haps.trans hask
          rw [hangleDiff_eq, if_pos hapk.le] at hpk_lt_pi
          rw [hangleDiff_eq, if_neg (not_le.mpr hask)] at hks_lt_pi
          linarith
    intro i
    change 0 < PlanarArea.det2 (ray i) (ray (finRotate m i)) ∧
      ∀ k : Fin m, k ≠ i → k ≠ finRotate m i →
        ¬(0 < PlanarArea.det2 (ray i) (ray k) ∧
          0 < PlanarArea.det2 (ray k) (ray (finRotate m i)))
    let p : Fin m := ρ.symm i
    have hpi : ρ p = i := ρ.apply_symm_apply i
    have hps : ρ (finRotate m p) = finRotate m i := by
      rw [hrotate_comm, hpi]
    constructor
    · simpa only [hpi, hps] using hdet_pos_rot p
    · intro k hki hks
      let q : Fin m := ρ.symm k
      have hqk : ρ q = k := ρ.apply_symm_apply k
      have hqp : q ≠ p := by
        intro hqp
        apply hki
        calc
          k = ρ q := hqk.symm
          _ = ρ p := congrArg ρ hqp
          _ = i := hpi
      have hqs : q ≠ finRotate m p := by
        intro hqs'
        apply hks
        calc
          k = ρ q := hqk.symm
          _ = ρ (finRotate m p) := congrArg ρ hqs'
          _ = finRotate m i := hps
      intro hcone
      apply hno_third_rot p q hqp hqs
      simpa only [hpi, hps, hqk] using hcone
  have hradial : ∀ i : Fin m,
      0 < PlanarArea.det2 (ray i) (ray (finRotate m i)) := by
    intro i
    simpa only [ray] using (hAngular i).1
  have hNoCone : ∀ i r : Fin m,
      ¬(0 < PlanarArea.det2 (ray i) (ray r) ∧
        0 < PlanarArea.det2 (ray r) (ray (finRotate m i))) := by
    intro i r
    by_cases hri : r = i
    · subst r
      intro hcone
      have hself : PlanarArea.det2 (ray i) (ray i) = 0 := by
        simp only [PlanarArea.det2]
        ring
      rw [hself] at hcone
      exact (lt_irrefl 0) hcone.1
    by_cases hrs : r = finRotate m i
    · subst r
      intro hcone
      have hself : PlanarArea.det2 (ray (finRotate m i))
          (ray (finRotate m i)) = 0 := by
        simp only [PlanarArea.det2]
        ring
      rw [hself] at hcone
      exact (lt_irrefl 0) hcone.2
    simpa only [ray] using (hAngular i).2 r hri hrs
  have hcramer (x u v : E) (hD : PlanarArea.det2 u v ≠ 0) :
      x = (PlanarArea.det2 x v / PlanarArea.det2 u v) • u +
        (PlanarArea.det2 u x / PlanarArea.det2 u v) • v := by
    ext c
    fin_cases c
    · change x 0 =
        (PlanarArea.det2 x v / PlanarArea.det2 u v) * u 0 +
          (PlanarArea.det2 u x / PlanarArea.det2 u v) * v 0
      field_simp [hD]
      simp only [PlanarArea.det2]
      ring
    · change x 1 =
        (PlanarArea.det2 x v / PlanarArea.det2 u v) * u 1 +
          (PlanarArea.det2 u x / PlanarArea.det2 u v) * v 1
      field_simp [hD]
      simp only [PlanarArea.det2]
      ring
  have hnot_coeff (C : Set E) (hCconvex : Convex ℝ C)
      {base x other endpoint : E}
      (hbaseC : base ∈ C) (hxC : x ∈ C) (hotherC : other ∈ C)
      (hendpoint : endpoint ∈ extremePoints ℝ C)
      (hbase_ne_endpoint : base ≠ endpoint)
      {a b : ℝ}
      (hxcomb : x - base =
        a • (other - base) + b • (endpoint - base))
      (hsum : 1 < a + b) (ha : a ≤ 0) : False := by
    have hdpos : 0 < 1 - a := by linarith
    have hbpos : 0 < b := by linarith
    have hdb : 1 - a < b := by linarith
    let y : E :=
      (1 / (1 - a)) • x + (-a / (1 - a)) • other
    have hyC : y ∈ C := by
      apply hCconvex hxC hotherC
      · exact div_nonneg zero_le_one hdpos.le
      · exact div_nonneg (neg_nonneg.mpr ha) hdpos.le
      · field_simp [ne_of_gt hdpos]
        ring
    let t : ℝ := (1 - a) / b
    have htpos : 0 < t := div_pos hdpos hbpos
    have htlt : t < 1 := (div_lt_one hbpos).2 hdb
    have hxcoord (c : Fin 2) :
        x c - base c =
          a * (other c - base c) + b * (endpoint c - base c) := by
      have h := congrArg (fun z : E => z c) hxcomb
      simpa only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul] using h
    have hseg : endpoint ∈ openSegment ℝ base y := by
      refine ⟨1 - t, t, by linarith, htpos, by ring, ?_⟩
      ext c
      fin_cases c
      · change (1 - t) * base 0 + t *
          ((1 / (1 - a)) * x 0 +
            (-a / (1 - a)) * other 0) = endpoint 0
        have hc := hxcoord (0 : Fin 2)
        dsimp only [t, y]
        field_simp [ne_of_gt hdpos, ne_of_gt hbpos]
        nlinarith
      · change (1 - t) * base 1 + t *
          ((1 / (1 - a)) * x 1 +
            (-a / (1 - a)) * other 1) = endpoint 1
        have hc := hxcoord (1 : Fin 2)
        dsimp only [t, y]
        field_simp [ne_of_gt hdpos, ne_of_gt hbpos]
        nlinarith
    have hbase_eq : base = endpoint :=
      (mem_extremePoints.mp hendpoint).2 base hbaseC y hyC hseg |>.1
    exact hbase_ne_endpoint hbase_eq
  have hchord_det (base p q x : E) (A B : ℝ)
      (hxcomb : x - base =
        A • (p - base) + B • (q - base)) :
      PlanarArea.det2 (q - p) (x - p) =
        PlanarArea.det2 (p - base) (q - base) * (1 - A - B) := by
    rw [show q - p = (q - base) - (p - base) by abel,
      show x - p = (x - base) - (p - base) by abel, hxcomb]
    simp only [PlanarArea.det2, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring
  intro i r
  let j : Fin m := finRotate m i
  let p : E := P i
  let q : E := P j
  let x : E := P r
  let u : E := p - o
  let v : E := q - o
  let D : ℝ := PlanarArea.det2 u v
  have hKconvex : Convex ℝ K := by
    dsimp only [K]
    exact convex_convexHull ℝ _
  have hpExtreme : p ∈ extremePoints ℝ K := by
    simpa only [p] using hvertexExtreme i
  have hqExtreme : q ∈ extremePoints ℝ K := by
    simpa only [q, j] using hvertexExtreme (finRotate m i)
  have hxExtreme : x ∈ extremePoints ℝ K := by
    simpa only [x] using hvertexExtreme r
  have hpK : p ∈ K := extremePoints_subset hpExtreme
  have hqK : q ∈ K := extremePoints_subset hqExtreme
  have hxK : x ∈ K := extremePoints_subset hxExtreme
  have hoK : o ∈ K := interior_subset hoKint
  have hDpos : 0 < D := by
    simpa only [D, u, v, p, q, j, ray] using hradial i
  have hDne : D ≠ 0 := ne_of_gt hDpos
  have ho_ne_p : o ≠ p := by
    intro hop
    have hu : u = 0 := by simp [u, hop]
    have hDz : D = 0 := by simp [D, hu, PlanarArea.det2]
    exact hDne hDz
  have ho_ne_q : o ≠ q := by
    intro hoq
    have hv : v = 0 := by simp [v, hoq]
    have hDz : D = 0 := by simp [D, hv, PlanarArea.det2]
    exact hDne hDz
  change 0 ≤ PlanarArea.det2 (q - p) (x - p)
  by_contra hsupport
  have hsneg : PlanarArea.det2 (q - p) (x - p) < 0 :=
    lt_of_not_ge hsupport
  let A : ℝ := PlanarArea.det2 (x - o) v / D
  let B : ℝ := PlanarArea.det2 u (x - o) / D
  have hxcomb : x - o = A • u + B • v := by
    simpa only [A, B, D] using hcramer (x - o) u v hDne
  have hsformula : PlanarArea.det2 (q - p) (x - p) =
      D * (1 - A - B) := by
    simpa only [D, u, v] using hchord_det o p q x A B hxcomb
  have hsum : 1 < A + B := by
    rw [hsformula] at hsneg
    nlinarith
  by_cases hApos : 0 < A
  · by_cases hBpos : 0 < B
    · apply hNoCone i r
      have hleft : PlanarArea.det2 u (x - o) = B * D := by
        rw [hxcomb]
        dsimp only [D]
        simp only [PlanarArea.det2, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
        ring
      have hright : PlanarArea.det2 (x - o) v = A * D := by
        rw [hxcomb]
        dsimp only [D]
        simp only [PlanarArea.det2, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
        ring
      constructor
      · simpa only [u, x, p, ray] using
          (show 0 < PlanarArea.det2 u (x - o) by
            rw [hleft]
            exact mul_pos hBpos hDpos)
      · simpa only [v, x, q, j, ray] using
          (show 0 < PlanarArea.det2 (x - o) v by
            rw [hright]
            exact mul_pos hApos hDpos)
    · have hBle : B ≤ 0 := le_of_not_gt hBpos
      have hxcomb' : x - o =
          B • (q - o) + A • (p - o) := by
        simpa only [u, v, add_comm] using hxcomb
      exact hnot_coeff K hKconvex hoK hxK hqK hpExtreme
        ho_ne_p hxcomb' (by linarith) hBle
  · have hAle : A ≤ 0 := le_of_not_gt hApos
    have hxcomb' : x - o =
        A • (p - o) + B • (q - o) := by
      simpa only [u, v] using hxcomb
    exact hnot_coeff K hKconvex hoK hxK hpK hqExtreme
      ho_ne_q hxcomb' hsum hAle

end MO162288Hull
end
end File_HullSupport

section File_EdgeOrder
/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license; see POLYGON_REFERENCE_LICENSE.
Authors: Math Lab formalization track
Extracted from MathLab/Geometry/PolygonRearrangement.lean and
MathLab/Geometry/ExtremeBlockHeadCyclicOrderProofScratch.lean at
https://github.com/SilverAsh7/p5-kernel-deficit-lean
commit e62a622ed1ff1a70f4a10a860b4088ee35ee6b68.
Only namespace and import changes for MO162288 integration by Codex.
-/
noncomputable section
open Set
open scoped BigOperators
namespace MO162288Hull

def inUpperHalf (v : E) : Prop :=
  0 < v 1 ∨ (v 1 = 0 ∧ 0 ≤ v 0)

/-- Linear polar-angle comparison using the positive horizontal ray as a cut.
For nonzero vectors in the same open/closed half, the determinant tests the
counterclockwise order.  Codirected vectors compare in both directions. -/
def polarLE (u v : E) : Prop :=
  (inUpperHalf u ∧ ¬inUpperHalf v) ∨
    ((inUpperHalf u ↔ inUpperHalf v) ∧ 0 ≤ PlanarArea.det2 u v)

/-- Polar comparison after ignoring zero directed edges.  Zero edges are
boundary repetitions and carry no direction or signed area. -/
def polarLEIgnoringZero (u v : E) : Prop :=
  u = 0 ∨ v = 0 ∨ polarLE u v

structure ClosedWalk (n : ℕ) where
  /-- Directed edges in traversal order. -/
  edge : Fin n → E
  /-- The edge vectors sum to zero, exactly the endpoint-closure condition. -/
  sum_edge_eq_zero : ∑ i, edge i = 0

namespace ClosedWalk

def IsCyclicCCWEdgeSort {n : ℕ} (Q : ClosedWalk n) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ k : ℕ, ∀ p : Fin n × Fin n, p.1 < p.2 →
    polarLEIgnoringZero
      (Q.edge (σ (((finRotate n) ^ k) p.1)))
      (Q.edge (σ (((finRotate n) ^ k) p.2)))

end ClosedWalk

theorem sum_edgeVec_eq_zero {n : ℕ} (Q : Polygon E n) :
    ∑ i, edgeVec Q i = 0 := by
  rw [show ∑ i, edgeVec Q i = (∑ i, Q (finRotate n i)) - ∑ i, Q i by
    simp only [edgeVec, Finset.sum_sub_distrib]]
  rw [Equiv.sum_comp]
  exact sub_self _

/-- Forget the base point of a polygonal walk and retain its closed directed
edge list. -/
def closedWalkOfPolygon {n : ℕ} (Q : Polygon E n) : ClosedWalk n where
  edge := edgeVec Q
  sum_edge_eq_zero := sum_edgeVec_eq_zero Q

@[simp] theorem edge_closedWalkOfPolygon {n : ℕ} (Q : Polygon E n) (i : Fin n) :
    (closedWalkOfPolygon Q).edge i = edgeVec Q i := rfl

/-- A cyclic list of at least three distinct vertices whose consecutive rays
about one center turn strictly counterclockwise, and whose displayed edges
weakly support every displayed vertex on their left, is cyclically weakly
polar-sorted.  This is the production form of the independently audited B97
radial/support edge-order bridge. -/
theorem isCyclicCCWEdgeSort_refl_of_injective_strictRadial_support
    {n : ℕ} (F : Polygon E n) (o : E)
    (hn : 3 ≤ n) (hF_injective : Function.Injective F.vertices)
    (hRadial : ∀ i : Fin n,
      0 < MO162288Hull.PlanarArea.det2 (F i - o) (F (finRotate n i) - o))
    (hSupport : ∀ i r : Fin n,
      0 ≤ MO162288Hull.PlanarArea.det2
        (MO162288Hull.edgeVec F i) (F r - F i)) :
    (MO162288Hull.closedWalkOfPolygon F).IsCyclicCCWEdgeSort
      (Equiv.refl (Fin n)) := by
  letI : NeZero n := ⟨by omega⟩
  have hNegOneEqLast : (-1 : Fin n) = ⟨n - 1, by omega⟩ := by
    apply Fin.ext
    simp [Fin.val_neg', Nat.mod_eq_of_lt (by omega : 1 < n)]
  have hRotateNe (i : Fin n) : finRotate n i ≠ i := by
    by_cases hi : i = -1
    · subst i
      have hzero : finRotate n (-1) = 0 := by
        rw [finRotate_apply]
        simp
      rw [hzero, hNegOneEqLast]
      intro h
      have hv := congrArg Fin.val h
      change 0 = n - 1 at hv
      omega
    · exact ne_of_gt ((lt_finRotate_iff_ne_neg_one i).2 hi)
  have hEdgeNe (i : Fin n) :
      MO162288Hull.edgeVec F i ≠ 0 := by
    intro he
    apply hRotateNe i
    apply hF_injective
    change F (finRotate n i) - F i = 0 at he
    exact sub_eq_zero.mp he
  have hRayNe (i : Fin n) : F i - o ≠ 0 := by
    intro hi
    have h := hRadial i
    rw [hi] at h
    simp [MO162288Hull.PlanarArea.det2] at h
  have hCenterStrict (i : Fin n) :
      0 < MO162288Hull.PlanarArea.det2
        (MO162288Hull.edgeVec F i) (o - F i) := by
    have h := hRadial i
    simp only [MO162288Hull.edgeVec,
      MO162288Hull.PlanarArea.det2, PiLp.sub_apply] at h ⊢
    linarith
  have hConsecutiveTurn (i : Fin n) :
      0 ≤ MO162288Hull.PlanarArea.det2
        (MO162288Hull.edgeVec F i)
        (MO162288Hull.edgeVec F (finRotate n i)) := by
    have h := hSupport i (finRotate n (finRotate n i))
    simp only [MO162288Hull.edgeVec,
      MO162288Hull.PlanarArea.det2, PiLp.sub_apply] at h ⊢
    linarith
  have hCoordZero {x : E} (hx0 : x 0 = 0) (hx1 : x 1 = 0) : x = 0 := by
    ext c
    fin_cases c
    · exact hx0
    · exact hx1
  have hUpperY {x : E}
      (hx : MO162288Hull.inUpperHalf x) : 0 ≤ x 1 := by
    rcases hx with hx | ⟨hx, -⟩ <;> linarith
  have hLowerY {x : E}
      (hx : ¬MO162288Hull.inUpperHalf x) : x 1 ≤ 0 := by
    by_contra h
    exact hx (Or.inl (lt_of_not_ge h))
  have hUpperX {x : E}
      (hx : MO162288Hull.inUpperHalf x) (hy : x 1 = 0) :
      0 ≤ x 0 := by
    rcases hx with hx | ⟨-, hx⟩
    · linarith
    · exact hx
  have hLowerX {x : E}
      (hx : ¬MO162288Hull.inUpperHalf x) (hy : x 1 = 0) :
      x 0 < 0 :=
    lt_of_not_ge (fun h => hx (Or.inr ⟨hy, h⟩))
  have hUpperNegIff (x : E) (hx0 : x ≠ 0) :
      MO162288Hull.inUpperHalf (-x) ↔
        ¬MO162288Hull.inUpperHalf x := by
    constructor
    · intro hnx hx
      have hxy := hUpperY hx
      have hnxy := hUpperY hnx
      have hx1 : x 1 = 0 := by
        simp only [PiLp.neg_apply] at hnxy
        linarith
      have hxx := hUpperX hx hx1
      have hnxx := hUpperX hnx (by simp [hx1])
      simp only [PiLp.neg_apply] at hnxx
      have hx0' : x 0 = 0 := by linarith
      exact hx0 (hCoordZero hx0' hx1)
    · intro hx
      have hxy := hLowerY hx
      by_cases hy : x 1 = 0
      · have hxx := hLowerX hx hy
        exact Or.inr ⟨by simp [hy], by simp only [PiLp.neg_apply]; linarith⟩
      · exact Or.inl (by
          simp only [PiLp.neg_apply]
          exact neg_pos.mpr (lt_of_le_of_ne hxy hy))
  have hUpperPosSMulIff (t : ℝ) (ht : 0 < t) (x : E) :
      MO162288Hull.inUpperHalf (t • x) ↔
        MO162288Hull.inUpperHalf x := by
    simp only [MO162288Hull.inUpperHalf,
      PiLp.smul_apply, smul_eq_mul]
    constructor
    · rintro (hy | ⟨hy, hx⟩)
      · exact Or.inl (by nlinarith)
      · exact Or.inr ⟨by
          rcases mul_eq_zero.mp hy with h | h
          · exact (ht.ne' h).elim
          · exact h, by nlinarith⟩
    · rintro (hy | ⟨hy, hx⟩)
      · exact Or.inl (mul_pos ht hy)
      · exact Or.inr ⟨by simp [hy], mul_nonneg ht.le hx⟩
  have hScalarOfDetZero (u v : E) (hu : u ≠ 0)
      (hdet : MO162288Hull.PlanarArea.det2 u v = 0) :
      ∃ t : ℝ, v = t • u := by
    by_cases hu0 : u 0 = 0
    · have hu1 : u 1 ≠ 0 := by
        intro hu1
        exact hu (hCoordZero hu0 hu1)
      refine ⟨v 1 / u 1, ?_⟩
      ext c
      fin_cases c
      · have hv0 : v 0 = 0 := by
          simp only [MO162288Hull.PlanarArea.det2, hu0, zero_mul, sub_zero] at hdet
          have huv : u 1 * v 0 = 0 := by linarith
          exact (mul_eq_zero.mp huv).resolve_left hu1
        simp [hv0, hu0]
      · change v 1 = (v 1 / u 1) * u 1
        field_simp
    · refine ⟨v 0 / u 0, ?_⟩
      ext c
      fin_cases c
      · change v 0 = (v 0 / u 0) * u 0
        field_simp
      · simp only [MO162288Hull.PlanarArea.det2] at hdet
        change v 1 = (v 0 / u 0) * u 1
        field_simp
        linarith
  have hNoSameRadialDirection (i r : Fin n) (hir : i ≠ r)
      (hsame : MO162288Hull.inUpperHalf (F i - o) ↔
        MO162288Hull.inUpperHalf (F r - o))
      (hdet : MO162288Hull.PlanarArea.det2 (F i - o) (F r - o) = 0) : False := by
    obtain ⟨t, ht⟩ := hScalarOfDetZero (F i - o) (F r - o) (hRayNe i) hdet
    have htpos : 0 < t := by
      have ht0 : t ≠ 0 := by
        intro ht0
        rw [ht0, zero_smul] at ht
        exact hRayNe r ht
      rcases lt_or_gt_of_ne ht0 with htneg | htpos
      · have hrewrite : F r - o = (-t) • (-(F i - o)) := by
          rw [ht]
          module
        have hnegpos : 0 < -t := neg_pos.mpr htneg
        have hrHalf :
            MO162288Hull.inUpperHalf (F r - o) ↔
              MO162288Hull.inUpperHalf (-(F i - o)) := by
          rw [hrewrite]
          exact hUpperPosSMulIff (-t) hnegpos (-(F i - o))
        have hcontra :
            MO162288Hull.inUpperHalf (F i - o) ↔
              ¬MO162288Hull.inUpperHalf (F i - o) :=
          hsame.trans (hrHalf.trans (hUpperNegIff _ (hRayNe i)))
        by_cases hiHalf : MO162288Hull.inUpperHalf (F i - o)
        · exfalso
          exact (hcontra.mp hiHalf) hiHalf
        · exfalso
          exact hiHalf (hcontra.mpr hiHalf)
      · exact htpos
    have htne : t ≠ 1 := by
      intro ht1
      apply hir
      apply hF_injective
      have hsub : F r - o = F i - o := by simpa [ht1] using ht
      simpa only [sub_add_cancel] using (congrArg (· + o) hsub).symm
    rcases lt_or_gt_of_ne htne with htlt | htgt
    · have hsupp := hSupport r i
      have hcenter := hCenterStrict r
      have hFr : F r = t • (F i - o) + o := (sub_eq_iff_eq_add).mp ht
      rw [hFr] at hsupp hcenter
      simp only [MO162288Hull.edgeVec,
        MO162288Hull.PlanarArea.det2, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul] at hsupp hcenter
      nlinarith [mul_pos htpos (sub_pos.mpr htlt)]
    · have hsupp := hSupport i r
      have hcenter := hCenterStrict i
      have hFr : F r = t • (F i - o) + o := (sub_eq_iff_eq_add).mp ht
      rw [hFr] at hsupp
      simp only [MO162288Hull.edgeVec,
        MO162288Hull.PlanarArea.det2, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul] at hsupp hcenter
      nlinarith [sub_pos.mpr htgt]
  have hConsecutiveCodirected (i : Fin n)
      (hdet : MO162288Hull.PlanarArea.det2
        (MO162288Hull.edgeVec F i)
        (MO162288Hull.edgeVec F (finRotate n i)) = 0) :
      ∃ t : ℝ, 0 < t ∧
        MO162288Hull.edgeVec F (finRotate n i) =
          t • MO162288Hull.edgeVec F i := by
    obtain ⟨t, ht⟩ := hScalarOfDetZero
      (MO162288Hull.edgeVec F i)
      (MO162288Hull.edgeVec F (finRotate n i))
      (hEdgeNe i) hdet
    refine ⟨t, ?_, ht⟩
    have hc := hCenterStrict (finRotate n i)
    rw [ht] at hc
    have hfactor :
        MO162288Hull.PlanarArea.det2
            (t • MO162288Hull.edgeVec F i)
            (o - F (finRotate n i)) =
          t * MO162288Hull.PlanarArea.det2
            (MO162288Hull.edgeVec F i) (o - F i) := by
      simp only [MO162288Hull.edgeVec,
        MO162288Hull.PlanarArea.det2, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul]
      ring
    rw [hfactor] at hc
    rcases (mul_pos_iff.mp hc) with h | h
    · exact h.1
    · exact (not_lt_of_ge (hCenterStrict i).le h.2).elim
  have hNoEdgeStrictlyBetweenConsecutive (i j : Fin n) :
      ¬(0 < MO162288Hull.PlanarArea.det2
          (MO162288Hull.edgeVec F i)
          (MO162288Hull.edgeVec F j) ∧
        0 < MO162288Hull.PlanarArea.det2
          (MO162288Hull.edgeVec F j)
          (MO162288Hull.edgeVec F (finRotate n i))) := by
    rintro ⟨hax, hxb⟩
    have hdpos : 0 < MO162288Hull.PlanarArea.det2
        (MO162288Hull.edgeVec F i)
        (MO162288Hull.edgeVec F (finRotate n i)) := by
      have hdnonneg := hConsecutiveTurn i
      refine lt_of_le_of_ne hdnonneg ?_
      intro hd
      obtain ⟨t, htpos, ht⟩ := hConsecutiveCodirected i hd.symm
      rw [ht] at hxb
      simp only [MO162288Hull.PlanarArea.det2, PiLp.smul_apply,
        smul_eq_mul] at hax hxb
      nlinarith [mul_pos htpos hax]
    let a := MO162288Hull.edgeVec F i
    let b := MO162288Hull.edgeVec F (finRotate n i)
    let x := MO162288Hull.edgeVec F j
    let α : ℝ := MO162288Hull.PlanarArea.det2 x b / MO162288Hull.PlanarArea.det2 a b
    let β : ℝ := MO162288Hull.PlanarArea.det2 a x / MO162288Hull.PlanarArea.det2 a b
    have hα : 0 < α := div_pos hxb hdpos
    have hβ : 0 < β := div_pos hax hdpos
    have hxlin : x = α • a + β • b := by
      ext c
      fin_cases c
      · change x 0 = α * a 0 + β * b 0
        simp only [α, β]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
        apply (eq_div_iff (ne_of_gt hdpos)).2
        simp only [MO162288Hull.PlanarArea.det2]
        ring
      · change x 1 = α * a 1 + β * b 1
        simp only [α, β]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
        apply (eq_div_iff (ne_of_gt hdpos)).2
        simp only [MO162288Hull.PlanarArea.det2]
        ring
    let z := F j - F (finRotate n i)
    have haz : 0 ≤ MO162288Hull.PlanarArea.det2 a z := by
      have h := hSupport i j
      simp only [a, z, MO162288Hull.edgeVec,
        MO162288Hull.PlanarArea.det2, PiLp.sub_apply] at h ⊢
      linarith
    have hbz : 0 ≤ MO162288Hull.PlanarArea.det2 b z := by
      simpa only [b, z] using hSupport (finRotate n i) j
    have hxz : MO162288Hull.PlanarArea.det2 x z ≤ 0 := by
      have h := hSupport j (finRotate n i)
      simp only [x, z, MO162288Hull.PlanarArea.det2, PiLp.sub_apply] at h ⊢
      linarith
    have hxz_expand : MO162288Hull.PlanarArea.det2 x z =
        α * MO162288Hull.PlanarArea.det2 a z +
          β * MO162288Hull.PlanarArea.det2 b z := by
      rw [hxlin]
      simp only [MO162288Hull.PlanarArea.det2, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      ring
    have hαaz : 0 ≤ α * MO162288Hull.PlanarArea.det2 a z :=
      mul_nonneg hα.le haz
    have hβbz : 0 ≤ β * MO162288Hull.PlanarArea.det2 b z :=
      mul_nonneg hβ.le hbz
    have haz0 : MO162288Hull.PlanarArea.det2 a z = 0 := by
      have : α * MO162288Hull.PlanarArea.det2 a z = 0 := by
        rw [hxz_expand] at hxz
        linarith
      exact (mul_eq_zero.mp this).resolve_left hα.ne'
    have hbz0 : MO162288Hull.PlanarArea.det2 b z = 0 := by
      have : β * MO162288Hull.PlanarArea.det2 b z = 0 := by
        rw [hxz_expand] at hxz
        linarith
      exact (mul_eq_zero.mp this).resolve_left hβ.ne'
    obtain ⟨s, hzs⟩ := hScalarOfDetZero a z (by simpa only [a] using hEdgeNe i) haz0
    have hs : s = 0 := by
      have hprod : s * MO162288Hull.PlanarArea.det2 b a = 0 := by
        calc
          s * MO162288Hull.PlanarArea.det2 b a =
              MO162288Hull.PlanarArea.det2 b (s • a) := by
                simp only [MO162288Hull.PlanarArea.det2, PiLp.smul_apply,
                  smul_eq_mul]
                ring
          _ = 0 := by simpa only [hzs] using hbz0
      exact (mul_eq_zero.mp hprod).resolve_right (by
        simp only [MO162288Hull.PlanarArea.det2] at hdpos ⊢
        nlinarith)
    have hz0 : z = 0 := by simp [hzs, hs]
    have hj : j = finRotate n i := by
      apply hF_injective
      exact sub_eq_zero.mp hz0
    subst j
    simp only [MO162288Hull.PlanarArea.det2] at hxb
    nlinarith
  have hUniqueStrictExit (i j : Fin n) (t : ℝ) (htpos : 0 < t)
      (hcodir : MO162288Hull.edgeVec F j =
        t • MO162288Hull.edgeVec F i)
      (hiturn : 0 < MO162288Hull.PlanarArea.det2
        (MO162288Hull.edgeVec F i)
        (MO162288Hull.edgeVec F (finRotate n i)))
      (hjturn : 0 < MO162288Hull.PlanarArea.det2
        (MO162288Hull.edgeVec F j)
        (MO162288Hull.edgeVec F (finRotate n j))) :
      i = j := by
    let a := MO162288Hull.edgeVec F i
    let bi := MO162288Hull.edgeVec F (finRotate n i)
    let bj := MO162288Hull.edgeVec F (finRotate n j)
    let z := F j - F i
    have haz : 0 ≤ MO162288Hull.PlanarArea.det2 a z := by
      simpa only [a, z] using hSupport i j
    have htaz_nonpos : t * MO162288Hull.PlanarArea.det2 a z ≤ 0 := by
      have h := hSupport j i
      rw [hcodir] at h
      simp only [a, z, MO162288Hull.PlanarArea.det2, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul] at h ⊢
      nlinarith
    have haz_le : MO162288Hull.PlanarArea.det2 a z ≤ 0 := by
      by_contra h
      have hazpos : 0 < MO162288Hull.PlanarArea.det2 a z := lt_of_not_ge h
      exact (not_lt_of_ge htaz_nonpos) (mul_pos htpos hazpos)
    have haz0 : MO162288Hull.PlanarArea.det2 a z = 0 := le_antisymm haz_le haz
    obtain ⟨s, hzs⟩ := hScalarOfDetZero a z
      (by simpa only [a] using hEdgeNe i) haz0
    have hFj : F j = s • a + F i := (sub_eq_iff_eq_add).mp hzs
    have hFnj : F (finRotate n j) = t • a + F j := by
      apply (sub_eq_iff_eq_add).mp
      simpa only [a, MO162288Hull.edgeVec] using hcodir
    have hFni : F (finRotate n i) = a + F i := by
      apply (sub_eq_iff_eq_add).mp
      rfl
    let δ : ℝ := s + t - 1
    have hdiff : F (finRotate n j) - F (finRotate n i) = δ • a := by
      rw [hFnj, hFj, hFni]
      simp only [δ]
      module
    have hbi_a : MO162288Hull.PlanarArea.det2 bi a < 0 := by
      simp only [bi, a, MO162288Hull.PlanarArea.det2] at hiturn ⊢
      nlinarith
    have hδle : δ ≤ 0 := by
      have h := hSupport (finRotate n i) (finRotate n j)
      rw [hdiff] at h
      have hfactor : MO162288Hull.PlanarArea.det2 bi (δ • a) =
          δ * MO162288Hull.PlanarArea.det2 bi a := by
        simp only [MO162288Hull.PlanarArea.det2, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hfactor] at h
      exact le_of_not_gt (fun hδpos =>
        (not_lt_of_ge h) (mul_neg_of_pos_of_neg hδpos hbi_a))
    have habj : 0 < MO162288Hull.PlanarArea.det2 a bj := by
      rw [hcodir] at hjturn
      have hfactor : MO162288Hull.PlanarArea.det2 (t • a) bj =
          t * MO162288Hull.PlanarArea.det2 a bj := by
        simp only [MO162288Hull.PlanarArea.det2, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hfactor] at hjturn
      rcases (mul_pos_iff.mp hjturn) with h | h
      · exact h.2
      · exact (not_lt_of_ge htpos.le h.1).elim
    have hdiff' : F (finRotate n i) - F (finRotate n j) = (-δ) • a := by
      rw [← neg_sub, hdiff]
      module
    have hδge : 0 ≤ δ := by
      have h := hSupport (finRotate n j) (finRotate n i)
      rw [hdiff'] at h
      have hfactor : MO162288Hull.PlanarArea.det2 bj ((-δ) • a) =
          δ * MO162288Hull.PlanarArea.det2 a bj := by
        simp only [MO162288Hull.PlanarArea.det2, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hfactor] at h
      exact le_of_not_gt (fun hδneg =>
        (not_lt_of_ge h) (mul_neg_of_neg_of_pos hδneg habj))
    have hδ : δ = 0 := le_antisymm hδle hδge
    have hv : F (finRotate n j) = F (finRotate n i) := by
      apply sub_eq_zero.mp
      rw [hdiff, hδ, zero_smul]
    apply (finRotate n).injective
    exact (hF_injective hv).symm
  let e : Fin n → E := fun i => MO162288Hull.edgeVec F i
  let bad : Fin n → Prop := fun i =>
    ¬MO162288Hull.inUpperHalf (e i) ∧
      MO162288Hull.inUpperHalf (e (finRotate n i))
  have hBadTurn (i : Fin n) (hi : bad i) :
      0 < MO162288Hull.PlanarArea.det2 (e i) (e (finRotate n i)) := by
    have hdne : 0 ≠ MO162288Hull.PlanarArea.det2 (e i) (e (finRotate n i)) := by
      intro hd
      obtain ⟨t, htpos, ht⟩ := hConsecutiveCodirected i (by simpa only [e] using hd.symm)
      have hhalf : MO162288Hull.inUpperHalf (e (finRotate n i)) ↔
          MO162288Hull.inUpperHalf (e i) := by
        rw [show e (finRotate n i) = t • e i by simpa only [e] using ht]
        exact hUpperPosSMulIff t htpos (e i)
      exact hi.1 (hhalf.mp hi.2)
    exact lt_of_le_of_ne (by simpa only [e] using hConsecutiveTurn i) hdne
  have hLowerSectorTrans (u v w : E)
      (hu : ¬MO162288Hull.inUpperHalf u)
      (hv : ¬MO162288Hull.inUpperHalf v)
      (hw : MO162288Hull.inUpperHalf w) (hw0 : w ≠ 0)
      (huw : 0 < MO162288Hull.PlanarArea.det2 u w)
      (huv : 0 < MO162288Hull.PlanarArea.det2 u v) :
      0 < MO162288Hull.PlanarArea.det2 v w := by
    have huy := hLowerY hu
    have hvy := hLowerY hv
    have hwy := hUpperY hw
    by_cases hwy0 : w 1 = 0
    · have hwx := hUpperX hw hwy0
      have hwxne : w 0 ≠ 0 := by
        intro hwx0
        exact hw0 (hCoordZero hwx0 hwy0)
      have hwxpos : 0 < w 0 := lt_of_le_of_ne hwx (Ne.symm hwxne)
      have hvyneg : v 1 < 0 := by
        refine lt_of_le_of_ne hvy ?_
        intro hvy0
        have hvx := hLowerX hv hvy0
        simp only [MO162288Hull.PlanarArea.det2, hvy0, mul_zero, sub_zero] at huv
        nlinarith [mul_nonneg_of_nonpos_of_nonpos huy hvx.le]
      simp only [MO162288Hull.PlanarArea.det2, hwy0, mul_zero, sub_zero]
      nlinarith [mul_pos (neg_pos.mpr hvyneg) hwxpos]
    · have hwypos : 0 < w 1 := lt_of_le_of_ne hwy (Ne.symm hwy0)
      by_contra h
      have hvwle : MO162288Hull.PlanarArea.det2 v w ≤ 0 := le_of_not_gt h
      have hid : v 1 * MO162288Hull.PlanarArea.det2 u w =
          w 1 * MO162288Hull.PlanarArea.det2 u v +
            u 1 * MO162288Hull.PlanarArea.det2 v w := by
        simp only [MO162288Hull.PlanarArea.det2]
        ring
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hvy huw.le,
        mul_pos hwypos huv,
        mul_nonneg_of_nonpos_of_nonpos huy hvwle]
  have hBadUnique (i j : Fin n) (hi : bad i) (hj : bad j) : i = j := by
    have hiturn := hBadTurn i hi
    have hjturn := hBadTurn j hj
    have hijle : MO162288Hull.PlanarArea.det2 (e i) (e j) ≤ 0 := by
      apply le_of_not_gt
      intro hijpos
      apply hNoEdgeStrictlyBetweenConsecutive i j
      constructor
      · simpa only [e] using hijpos
      · simpa only [e] using (hLowerSectorTrans (e i) (e j)
          (e (finRotate n i)) hi.1 hj.1 hi.2
          (by simpa only [e] using hEdgeNe (finRotate n i)) hiturn hijpos)
    have hjile : MO162288Hull.PlanarArea.det2 (e j) (e i) ≤ 0 := by
      apply le_of_not_gt
      intro hjipos
      apply hNoEdgeStrictlyBetweenConsecutive j i
      constructor
      · simpa only [e] using hjipos
      · simpa only [e] using (hLowerSectorTrans (e j) (e i)
          (e (finRotate n j)) hj.1 hi.1 hj.2
          (by simpa only [e] using hEdgeNe (finRotate n j)) hjturn hjipos)
    have hij0 : MO162288Hull.PlanarArea.det2 (e i) (e j) = 0 := by
      have hanti : MO162288Hull.PlanarArea.det2 (e j) (e i) =
          -MO162288Hull.PlanarArea.det2 (e i) (e j) := by
        simp only [MO162288Hull.PlanarArea.det2]
        ring
      rw [hanti] at hjile
      linarith
    obtain ⟨t, ht⟩ := hScalarOfDetZero (e i) (e j)
      (by simpa only [e] using hEdgeNe i) hij0
    have htpos : 0 < t := by
      have ht0 : t ≠ 0 := by
        intro ht0
        rw [ht0, zero_smul] at ht
        have hej0 : e j ≠ 0 := by simpa only [e] using hEdgeNe j
        exact hej0 ht
      rcases lt_or_gt_of_ne ht0 with htneg | htpos
      · have hrewrite : e j = (-t) • (-(e i)) := by
          rw [ht]
          module
        have hjupper : MO162288Hull.inUpperHalf (e j) := by
          rw [hrewrite]
          apply (hUpperPosSMulIff (-t) (neg_pos.mpr htneg) (-(e i))).mpr
          exact (hUpperNegIff (e i) (by simpa only [e] using hEdgeNe i)).2 hi.1
        exact (hj.1 hjupper).elim
      · exact htpos
    exact hUniqueStrictExit i j t htpos (by simpa only [e] using ht)
      (by simpa only [e] using hiturn) (by simpa only [e] using hjturn)
  have hPolarTrans (u v w : E) (hu0 : u ≠ 0) (hv0 : v ≠ 0)
      (hw0 : w ≠ 0)
      (huv : MO162288Hull.polarLE u v)
      (hvw : MO162288Hull.polarLE v w) :
      MO162288Hull.polarLE u w := by
    have hdetTransSame
        (huvHalf : MO162288Hull.inUpperHalf u ↔
          MO162288Hull.inUpperHalf v)
        (hvwHalf : MO162288Hull.inUpperHalf v ↔
          MO162288Hull.inUpperHalf w)
        (hdetuv : 0 ≤ MO162288Hull.PlanarArea.det2 u v)
        (hdetvw : 0 ≤ MO162288Hull.PlanarArea.det2 v w) :
        0 ≤ MO162288Hull.PlanarArea.det2 u w := by
      have hid : v 1 * MO162288Hull.PlanarArea.det2 u w =
          w 1 * MO162288Hull.PlanarArea.det2 u v +
            u 1 * MO162288Hull.PlanarArea.det2 v w := by
        simp only [MO162288Hull.PlanarArea.det2]
        ring
      rcases lt_trichotomy (v 1) 0 with hvneg | hvzero | hvpos
      · have hvHalf : ¬MO162288Hull.inUpperHalf v := by
          intro hvHalf
          exact (not_lt_of_ge (hUpperY hvHalf)) hvneg
        have huHalf : ¬MO162288Hull.inUpperHalf u :=
          fun h => hvHalf (huvHalf.mp h)
        have hwHalf : ¬MO162288Hull.inUpperHalf w :=
          fun h => hvHalf (hvwHalf.mpr h)
        have huy := hLowerY huHalf
        have hwy := hLowerY hwHalf
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hwy hdetuv,
          mul_nonpos_of_nonpos_of_nonneg huy hdetvw]
      · by_cases hvHalf : MO162288Hull.inUpperHalf v
        · have huHalf : MO162288Hull.inUpperHalf u :=
            huvHalf.mpr hvHalf
          have hwHalf : MO162288Hull.inUpperHalf w :=
            hvwHalf.mp hvHalf
          have hvx := hUpperX hvHalf hvzero
          have hvxne : v 0 ≠ 0 := by
            intro h
            exact hv0 (hCoordZero h hvzero)
          have hvxpos : 0 < v 0 := lt_of_le_of_ne hvx (Ne.symm hvxne)
          have huyzero : u 1 = 0 := by
            have huy := hUpperY huHalf
            simp only [MO162288Hull.PlanarArea.det2, hvzero, mul_zero] at hdetuv
            nlinarith
          have hux := hUpperX huHalf huyzero
          have hwy := hUpperY hwHalf
          simp only [MO162288Hull.PlanarArea.det2, huyzero, zero_mul, sub_zero]
          exact mul_nonneg hux hwy
        · have huHalf : ¬MO162288Hull.inUpperHalf u :=
            fun h => hvHalf (huvHalf.mp h)
          have hwHalf : ¬MO162288Hull.inUpperHalf w :=
            fun h => hvHalf (hvwHalf.mpr h)
          have hvx := hLowerX hvHalf hvzero
          have huyzero : u 1 = 0 := by
            have huy := hLowerY huHalf
            simp only [MO162288Hull.PlanarArea.det2, hvzero, mul_zero] at hdetuv
            nlinarith
          have hux := (hLowerX huHalf huyzero).le
          have hwy := hLowerY hwHalf
          simp only [MO162288Hull.PlanarArea.det2, huyzero, zero_mul, sub_zero]
          exact mul_nonneg_of_nonpos_of_nonpos hux hwy
      · have hvHalf : MO162288Hull.inUpperHalf v := Or.inl hvpos
        have huHalf : MO162288Hull.inUpperHalf u :=
          huvHalf.mpr hvHalf
        have hwHalf : MO162288Hull.inUpperHalf w :=
          hvwHalf.mp hvHalf
        have huy := hUpperY huHalf
        have hwy := hUpperY hwHalf
        nlinarith [mul_nonneg hwy hdetuv, mul_nonneg huy hdetvw]
    unfold MO162288Hull.polarLE at huv hvw ⊢
    rcases huv with ⟨hu, hnv⟩ | ⟨huvHalf, hdetuv⟩
    · rcases hvw with ⟨hv, hnw⟩ | ⟨hvwHalf, hdetvw⟩
      · exact (hnv hv).elim
      · exact Or.inl ⟨hu, fun hw => hnv (hvwHalf.mpr hw)⟩
    · rcases hvw with ⟨hv, hnw⟩ | ⟨hvwHalf, hdetvw⟩
      · exact Or.inl ⟨huvHalf.mpr hv, hnw⟩
      · exact Or.inr
          ⟨huvHalf.trans hvwHalf, hdetTransSame huvHalf hvwHalf hdetuv hdetvw⟩
  have hPolarAdjacentOfNotBad (i : Fin n) (hi : ¬bad i) :
      MO162288Hull.polarLE (e i) (e (finRotate n i)) := by
    unfold MO162288Hull.polarLE
    by_cases hui : MO162288Hull.inUpperHalf (e i)
    · by_cases hv : MO162288Hull.inUpperHalf (e (finRotate n i))
      · exact Or.inr ⟨⟨fun _ => hv, fun _ => hui⟩,
          by simpa only [e] using hConsecutiveTurn i⟩
      · exact Or.inl ⟨hui, hv⟩
    · by_cases hv : MO162288Hull.inUpperHalf (e (finRotate n i))
      · exact (hi ⟨hui, hv⟩).elim
      · exact Or.inr ⟨⟨fun h => (hui h).elim, fun h => (hv h).elim⟩,
          by simpa only [e] using hConsecutiveTurn i⟩
  let r : Fin n → Fin n → Prop := fun i j =>
    MO162288Hull.polarLE (e i) (e j)
  letI : IsTrans (Fin n) r := ⟨by
    intro i j k hij hjk
    exact hPolarTrans (e i) (e j) (e k)
      (by simpa only [e] using hEdgeNe i)
      (by simpa only [e] using hEdgeNe j)
      (by simpa only [e] using hEdgeNe k) hij hjk⟩
  have hLinearSortOfMap (f : Fin n → Fin n)
      (hstep : ∀ (q : ℕ) (hq : q + 1 < n),
        f ⟨q + 1, hq⟩ = finRotate n (f ⟨q, by omega⟩))
      (hnobad : ∀ (q : ℕ) (hq : q + 1 < n), ¬bad (f ⟨q, by omega⟩)) :
      ∀ p : Fin n × Fin n, p.1 < p.2 → r (f p.1) (f p.2) := by
    have hchain : (List.ofFn f).IsChain r := by
      rw [List.isChain_ofFn]
      intro q hq
      rw [hstep q hq]
      exact hPolarAdjacentOfNotBad _ (hnobad q hq)
    have hpw : (List.ofFn f).Pairwise r :=
      List.isChain_iff_pairwise.mp hchain
    rw [List.pairwise_ofFn] at hpw
    rintro ⟨p, q⟩ hpq
    exact hpw hpq
  by_cases hcut : ∃ i : Fin n, bad i
  · obtain ⟨i, hi⟩ := hcut
    let s : Fin n := finRotate n i
    let f : Fin n → Fin n := finCycle s
    have hstep : ∀ (q : ℕ) (hq : q + 1 < n),
        f ⟨q + 1, hq⟩ = finRotate n (f ⟨q, by omega⟩) := by
      intro q hq
      change (⟨q + 1, hq⟩ : Fin n) + s =
        finRotate n ((⟨q, by omega⟩ : Fin n) + s)
      rw [finRotate_apply]
      have hsucc : (⟨q + 1, hq⟩ : Fin n) =
          (⟨q, by omega⟩ : Fin n) + 1 := by
        apply Fin.ext
        simp [Fin.add_def, Nat.mod_eq_of_lt (by omega : 1 < n),
          Nat.mod_eq_of_lt hq]
      rw [hsucc]
      abel
    have hnobad : ∀ (q : ℕ) (hq : q + 1 < n),
        ¬bad (f ⟨q, by omega⟩) := by
      intro q hq hqbad
      have heq : f ⟨q, by omega⟩ = i := hBadUnique _ _ hqbad hi
      have hs : s = i + 1 := by
        simp only [s, finRotate_apply]
      have hcalc : ((⟨q, by omega⟩ : Fin n) + 1) + i = i := by
        calc
          ((⟨q, by omega⟩ : Fin n) + 1) + i =
              (⟨q, by omega⟩ : Fin n) + (i + 1) := by abel
          _ = (⟨q, by omega⟩ : Fin n) + s := by rw [← hs]
          _ = f ⟨q, by omega⟩ := rfl
          _ = i := heq
      have hzero : (⟨q, by omega⟩ : Fin n) + 1 = 0 := by
        apply add_right_cancel (b := i)
        simpa using hcalc
      have hval := congrArg Fin.val hzero
      simp only [Fin.add_def, Fin.val_mk, Fin.val_one, Fin.val_zero] at hval
      have hone : (1 : Fin n).val = 1 := by
        change 1 % n = 1
        rw [Nat.mod_eq_of_lt (by omega)]
      rw [hone, Nat.mod_eq_of_lt hq] at hval
      omega
    have hlin := hLinearSortOfMap f hstep hnobad
    have hfPow (p : Fin n) : ((finRotate n) ^ s.val) p = f p := by
      change ((finRotate n)^[s.val]) p = f p
      rw [← finCycle_eq_finRotate_iterate]
    refine ⟨s.val, ?_⟩
    intro p hp
    simp only [Equiv.refl_apply]
    unfold MO162288Hull.polarLEIgnoringZero
    right
    right
    rw [hfPow p.1, hfPow p.2]
    exact hlin p hp
  · have hstep : ∀ (q : ℕ) (hq : q + 1 < n),
        (⟨q + 1, hq⟩ : Fin n) = finRotate n ⟨q, by omega⟩ := by
      intro q hq
      apply Fin.ext
      simp [finRotate_apply, Fin.add_def, Nat.mod_eq_of_lt hq]
    have hnobad : ∀ (q : ℕ) (hq : q + 1 < n),
        ¬bad ((fun x : Fin n => x) ⟨q, by omega⟩) := by
      intro q hq
      exact fun h => hcut ⟨⟨q, by omega⟩, h⟩
    have hlin := hLinearSortOfMap (fun x : Fin n => x) hstep hnobad
    refine ⟨0, ?_⟩
    intro p hp
    simp only [pow_zero, Equiv.Perm.one_apply, Equiv.refl_apply]
    unfold MO162288Hull.polarLEIgnoringZero
    exact Or.inr (Or.inr (hlin p hp))

theorem strictRadial_of_support_of_interior {m : ℕ} (P : Polygon E m) (o : E)
    (hcard : 3 ≤ m) (hPInjective : Function.Injective P.vertices)
    (hPInterior : o ∈ interior (convexHull ℝ (Set.range P.vertices)))
    (hSupportP : ∀ i r : Fin m,
      0 ≤ PlanarArea.det2 (edgeVec P i) (P r - P i)) :
    ∀ i : Fin m,
      0 < PlanarArea.det2 (P i - o) (P (finRotate m i) - o) := by
  letI : NeZero m := ⟨by omega⟩
  have hPnext_ne (i : Fin m) : finRotate m i ≠ i := by
    have hnegOneEqLast : (-1 : Fin m) = ⟨m - 1, by omega⟩ := by
      apply Fin.ext
      simp [Fin.val_neg', Nat.mod_eq_of_lt (by omega : 1 < m)]
    by_cases hi : i = -1
    · subst i
      have hzero : finRotate m (-1) = 0 := by
        rw [finRotate_apply]
        simp
      rw [hzero, hnegOneEqLast]
      intro h
      have hv := congrArg Fin.val h
      change 0 = m - 1 at hv
      omega
    · exact ne_of_gt ((lt_finRotate_iff_ne_neg_one i).2 hi)
  intro i
  let e : E := edgeVec P i
  let N : E := !₂[e 1, -e 0]
  let g : StrongDual ℝ E := innerSL ℝ N
  have hedge_ne : e ≠ 0 := by
    dsimp only [e, edgeVec]
    apply sub_ne_zero.mpr
    intro hEq
    exact hPnext_ne i (hPInjective hEq)
  have hNne : N ≠ 0 := by
    intro h
    have h0 := congrArg (fun z : E => z 0) h
    have h1 := congrArg (fun z : E => z 1) h
    simp only [N, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply, neg_eq_zero] at h0 h1
    apply hedge_ne
    ext q
    fin_cases q
    · exact neg_eq_zero.mp h1
    · exact h0
  have hg (x : E) : g x = PlanarArea.det2 x e := by
    dsimp only [g]
    simp only [innerSL_apply_apply]
    simp only [N, PlanarArea.det2, PiLp.inner_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.tail_cons, Real.inner_apply]
    ring
  have hvertexSide (r : Fin m) : g (P r) ≤ g (P i) := by
    have hs := hSupportP i r
    rw [hg, hg]
    dsimp only [e, edgeVec] at hs ⊢
    simp only [PlanarArea.det2, PiLp.sub_apply] at hs ⊢
    nlinarith
  have hside (x : E) (hx : x ∈ convexHull ℝ (Set.range P.vertices)) :
      g x ≤ g (P i) := by
    have hsubset : Set.range P.vertices ⊆ {y | g y ≤ g (P i)} := by
      rintro y ⟨r, rfl⟩
      exact hvertexSide r
    have hhalfspace : Convex ℝ {y : E | g y ≤ g (P i)} :=
      convex_halfSpace_le (.mk g.map_add g.map_smul) _
    exact (convexHull_min hsubset hhalfspace) hx
  have hstrict : g o < g (P i) := by
    have hoi := hside o (interior_subset hPInterior)
    apply lt_of_le_of_ne hoi
    intro heq
    obtain ⟨ε, hε, hball⟩ :=
      Metric.isOpen_iff.mp isOpen_interior o hPInterior
    have hNnorm : 0 < ‖N‖ := norm_pos_iff.mpr hNne
    let t : ℝ := ε / (2 * ‖N‖)
    have ht : 0 < t := by
      dsimp only [t]
      positivity
    let y : E := o + t • N
    have hyball : y ∈ Metric.ball o ε := by
      rw [Metric.mem_ball]
      change dist (o + t • N) o < ε
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos ht]
      dsimp only [t]
      field_simp
      nlinarith
    have hyHull : y ∈ convexHull ℝ (Set.range P.vertices) :=
      interior_subset (hball hyball)
    have hySide := hside y hyHull
    have hgNpos : 0 < g N := by
      dsimp only [g]
      rw [innerSL_apply_apply]
      exact real_inner_self_pos.mpr hNne
    have hgy : g y = g o + t * g N := by
      dsimp only [y]
      simp only [map_add, map_smul]
      rfl
    rw [hgy] at hySide
    nlinarith
  have hdetPE : 0 < PlanarArea.det2 (P i - o) e := by
    rw [hg, hg] at hstrict
    simp only [PlanarArea.det2, PiLp.sub_apply] at hstrict ⊢
    nlinarith
  have heq :
      PlanarArea.det2 (P i - o) (P (finRotate m i) - o) =
        PlanarArea.det2 (P i - o) e := by
    dsimp only [e, edgeVec]
    simp only [PlanarArea.det2, PiLp.sub_apply]
    ring
  rw [heq]
  exact hdetPE

end MO162288Hull
end
end File_EdgeOrder

section File_HullEnumeration

/-!
# Ordering a finite planar hull

Prepared for AmitPinchasi with Codex (GPT-6), 7 December 2026.
The supporting-edge theorem is the attributed Apache-2.0 proof extracted in
HullSupport. This file connects its hypotheses to finite sorting.
-/

noncomputable section
open Set
namespace MO162288Hull

theorem exists_strictMono_reindex {n : ℕ} (f : Fin n → ℝ)
    (hf : Function.Injective f) :
    ∃ e : Fin n ≃ Fin n, StrictMono (f ∘ e) := by
  classical
  let s : Finset ℝ := Finset.univ.image f
  have hs : s.card = n := by
    simpa [s] using Finset.card_image_of_injective Finset.univ hf
  let g : Fin n ↪o ℝ := s.orderEmbOfFin hs
  have hg : ∀ i, ∃ j, f j = g i := by
    intro i
    have hm := s.orderEmbOfFin_mem hs i
    change g i ∈ s at hm
    simpa only [s, Finset.mem_image, Finset.mem_univ, true_and] using hm
  choose a ha using hg
  have hai : Function.Injective a := by
    intro i j hij
    apply g.injective
    rw [← ha i, ← ha j, hij]
  let e : Fin n ≃ Fin n :=
    Equiv.ofBijective a ⟨hai, Finite.surjective_of_injective hai⟩
  refine ⟨e, ?_⟩
  intro i j hij
  change f (a i) < f (a j)
  rw [ha i, ha j]
  exact g.strictMono hij

/-- Any injective enumeration of all extreme points can be reordered to a
supporting cyclic polygon, and its edge directions are cyclically sorted. -/
theorem exists_supporting_order {n : ℕ} (P : Polygon E n) (o : E)
    (hn : 3 ≤ n) (hPi : Function.Injective P.vertices)
    (hPe : Set.range P.vertices =
      extremePoints ℝ (convexHull ℝ (Set.range P.vertices)))
    (ho : o ∈ interior (convexHull ℝ (Set.range P.vertices))) :
    ∃ Q : Polygon E n,
      Function.Injective Q.vertices ∧
      Set.range Q.vertices = Set.range P.vertices ∧
      (∀ i r : Fin n, 0 ≤ PlanarArea.det2 (edgeVec Q i) (Q r - Q i)) ∧
      (closedWalkOfPolygon Q).IsCyclicCCWEdgeSort (Equiv.refl (Fin n)) := by
  let K : Set E := convexHull ℝ (Set.range P.vertices)
  have hExt : ∀ i, P i ∈ extremePoints ℝ K := by
    intro i
    rw [← hPe]
    exact ⟨i, rfl⟩
  have hoV : ∀ i, o ≠ P i := by
    intro i hoi
    exact Set.disjoint_left.mp (disjoint_interior_extremePoints K)
      (hoi ▸ ho) (hExt i)
  let key : Fin n → ℝ := fun i =>
    Complex.arg (planeComplex (NormedSpace.normalize (P i - o)))
  have hkey : Function.Injective key :=
    radialArg_injective_of_extreme P o (interior_subset ho) hExt hoV hPi
  obtain ⟨e, he⟩ := exists_strictMono_reindex key hkey
  let Q : Polygon E n := ⟨fun i => P (e i)⟩
  have hQi : Function.Injective Q.vertices := by
    intro i j hij
    exact e.injective (hPi hij)
  have hQr : Set.range Q.vertices = Set.range P.vertices := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨e.symm i, by simp [Q]⟩
  have hQe : Set.range Q.vertices =
      extremePoints ℝ (convexHull ℝ (Set.range Q.vertices)) := by
    rw [hQr]
    exact hPe
  have hoQ : o ∈ interior (convexHull ℝ (Set.range Q.vertices)) := by
    rw [hQr]
    exact ho
  have hsupport : ∀ i r : Fin n,
      0 ≤ PlanarArea.det2 (edgeVec Q i) (Q r - Q i) := by
    apply extremeOneTurn_chordSupport Q o hn hQi hQe hoQ
    refine ⟨0, ?_⟩
    intro i j hij
    simpa only [pow_zero, Equiv.Perm.one_apply, Q, key, planeComplex,
      Function.comp_apply] using he hij
  refine ⟨Q, hQi, hQr, hsupport, ?_⟩
  exact isCyclicCCWEdgeSort_refl_of_injective_strictRadial_support Q o hn hQi
    (strictRadial_of_support_of_interior Q o hn hQi hoQ hsupport) hsupport

/-- A planar finite hull with interior has at least three generators.
The dimension argument follows the Apache-2.0 Math Lab helper in
`B99PackagingScratch.lean`, at the commit cited in EdgeOrder. -/
theorem three_le_of_hull_interior {n : ℕ} (P : Polygon E n)
    (hint : (interior (convexHull ℝ (Set.range P.vertices))).Nonempty) :
    3 ≤ n := by
  have hspan : affineSpan ℝ (Set.range P.vertices) = ⊤ :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.mp hint
  have hn : 0 < n := by
    simpa using AffineSubspace.card_pos_of_affineSpan_eq_top ℝ E E hspan
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hvspan : vectorSpan ℝ (Set.range P.vertices) = ⊤ :=
    AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ E E hspan
  have hle := finrank_vectorSpan_range_add_one_le ℝ P.vertices
  rw [hvspan, finrank_top, finrank_euclideanSpace,
    Fintype.card_fin, Fintype.card_fin] at hle
  exact hle

/-- A finite planar convex hull with nonempty interior admits an injective
enumeration of all its extreme points with supporting, sorted boundary edges. -/
theorem finite_hull_ordered_boundary (s : Finset E)
    (hint : (interior (convexHull ℝ (s : Set E))).Nonempty) :
    ∃ (n : ℕ) (Q : Polygon E n),
      3 ≤ n ∧ Function.Injective Q.vertices ∧
      Set.range Q.vertices = extremePoints ℝ (convexHull ℝ (s : Set E)) ∧
      convexHull ℝ (Set.range Q.vertices) = convexHull ℝ (s : Set E) ∧
      (∀ i r : Fin n, 0 ≤ PlanarArea.det2 (edgeVec Q i) (Q r - Q i)) ∧
      (closedWalkOfPolygon Q).IsCyclicCCWEdgeSort (Equiv.refl (Fin n)) := by
  classical
  let K : Set E := convexHull ℝ (s : Set E)
  have hKcp : IsCompact K := s.finite_toSet.isCompact_convexHull ℝ
  have hKcv : Convex ℝ K := convex_convexHull ℝ _
  have hExtF : (extremePoints ℝ K).Finite :=
    s.finite_toSet.subset extremePoints_convexHull_subset
  let W : Finset E := hExtF.toFinset
  have hW : (W : Set E) = extremePoints ℝ K := by simp [W]
  have hHull : convexHull ℝ (W : Set E) = K := by
    have hkm := closure_convexHull_extremePoints hKcp hKcv
    rw [(hExtF.isClosed_convexHull ℝ).closure_eq] at hkm
    rw [hW]
    exact hkm
  let P : Polygon E W.card := ⟨fun i => (W.equivFin.symm i).val⟩
  have hPi : Function.Injective P.vertices := by
    intro i j hij
    exact W.equivFin.symm.injective (Subtype.ext hij)
  have hPr : Set.range P.vertices = (W : Set E) := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact (W.equivFin.symm i).property
    · intro hv
      refine ⟨W.equivFin ⟨v, hv⟩, ?_⟩
      simp [P]
  have hPHull : convexHull ℝ (Set.range P.vertices) = K := by
    rw [hPr]
    exact hHull
  have hPe : Set.range P.vertices =
      extremePoints ℝ (convexHull ℝ (Set.range P.vertices)) := by
    rw [hPr, hHull]
    exact hW
  have hPint : (interior (convexHull ℝ (Set.range P.vertices))).Nonempty := by
    rw [hPHull]
    exact hint
  have hn := three_le_of_hull_interior P hPint
  obtain ⟨o, ho⟩ := hPint
  obtain ⟨Q, hQi, hQr, hQs, hQo⟩ := exists_supporting_order P o hn hPi hPe ho
  refine ⟨W.card, Q, hn, hQi, ?_, ?_, hQs, hQo⟩
  · rw [hQr, hPr]
    exact hW
  · rw [hQr]
    exact hPHull

end MO162288Hull

end
end File_HullEnumeration

section File_FiniteSection

/-!
# A finite supporting polygon through two original extreme rays

Prepared for AmitPinchasi using Codex (GPT-6), 7 December 2026.
This integrates positive cone sections, affine-plane coordinates and finite
convex-hull boundary ordering. The imported polygon support theorem carries
the Math Lab attribution recorded in HullSupport and EdgeOrder.
-/

open Set
open MO162288Boundary MO162288Section MO162288Extreme
open MO162288Coordinates MO162288Plane MO162288AffineIntersection

namespace MO162288FiniteSection

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem extreme_preimage (φ : Plane →ᵃⁱ[ℝ] E) (K : Set E) (v : Plane)
    (hv : φ v ∈ extremePoints ℝ K) : v ∈ extremePoints ℝ (φ ⁻¹' K) := by
  refine ⟨hv.1, ?_⟩
  intro y hy z hz hseg
  apply φ.injective
  apply hv.2 hy hz
  rw [← image_openSegment ℝ φ.toAffineMap y z]
  exact ⟨v, hseg, rfl⟩

/-- A full-dimensional acute-cone input admits a finite supporting planar
polygon whose lifted vertices include any two specified distinct rays. -/
theorem exists_finite_section (x : ι → E) (u : E)
    (hp : ∀ i, 0 < inner ℝ u (x i))
    (hspan : Submodule.span ℝ (Set.range x) = ⊤)
    (hdim : 3 ≤ Module.finrank ℝ E) (hx : Irredundant x)
    (i j : ι) (hij : i ≠ j) :
    ∃ (φ : Plane →ᵃⁱ[ℝ] E) (n : ℕ) (Q : Polygon Plane n),
      3 ≤ n ∧ Function.Injective Q.vertices ∧
      φ ⁻¹' {v | Generated x v} = convexHull ℝ (Set.range Q.vertices) ∧
      (∀ v, inner ℝ u (φ v) = 1) ∧
      φ 0 ∈ interior {v | Generated x v} ∧
      (∀ a b : Fin n, 0 ≤ MO162288Hull.PlanarArea.det2
        (MO162288Hull.edgeVec Q a) (Q b - Q a)) ∧
      (MO162288Hull.closedWalkOfPolygon Q).IsCyclicCCWEdgeSort
        (Equiv.refl (Fin n)) ∧
      ∃ a b : Fin n, φ (Q a) = normalized x u i ∧ φ (Q b) = normalized x u j := by
  classical
  let p := normalized x u
  have hpij : p i ≠ p j := fun h => hij ((normalized_injective x u hp hx) h)
  obtain ⟨A, φ, hrange, hpi, hpj, hheight, hzero⟩ :=
    exists_section_plane x u hp hspan hdim (p i) (p j) hpij
      (normalized_inner x u hp i) (normalized_inner x u hp j)
  have hφA (v : Plane) : φ v ∈ A := by
    rw [← hrange]
    exact Set.mem_range_self v
  have hφheight (v : Plane) : inner ℝ u (φ v) = 1 := hheight _ (hφA v)
  have hbase := section_eq_convexHull x u hp
  have hprebase : φ ⁻¹' convexHull ℝ (Set.range p) = φ ⁻¹' {v | Generated x v} := by
    ext v
    constructor
    · intro hv
      have hm : φ v ∈ generated x ∩ {w | inner ℝ u w = 1} := by
        rw [hbase]
        exact hv
      exact hm.1
    · intro hv
      have hm : φ v ∈ generated x ∩ {w | inner ℝ u w = 1} := ⟨hv, hφheight v⟩
      rw [hbase] at hm
      exact hm
  obtain ⟨k, q, hq⟩ := exists_finite_affine_intersection p A
  have hqrange (a : Fin k) : q a ∈ Set.range φ := by
    rw [hrange]
    have hm := subset_convexHull ℝ (Set.range q) (Set.mem_range_self a)
    rw [hq] at hm
    exact hm.2
  obtain ⟨r, hr, hrhull⟩ := finite_hull_preimage φ q hqrange
  have hfinite : φ ⁻¹' {v | Generated x v} = convexHull ℝ (Set.range r) := by
    rw [← hrhull, hq, Set.preimage_inter, hprebase]
    have hpreA : φ ⁻¹' (A : Set E) = Set.univ := Set.eq_univ_of_forall hφA
    rw [hpreA, Set.inter_univ]
  let s : Finset Plane := Finset.univ.image r
  have hs : (s : Set Plane) = Set.range r := by simp [s]
  have hint : (interior (convexHull ℝ (s : Set Plane))).Nonempty := by
    rw [hs, ← hfinite]
    exact interior_preimage_nonempty φ _ hzero
  obtain ⟨n, Q, hn, hQi, hQe, hQh, hQs, hQo⟩ :=
    MO162288Hull.finite_hull_ordered_boundary s hint
  have hpreQ : φ ⁻¹' {v | Generated x v} = convexHull ℝ (Set.range Q.vertices) := by
    rw [hQh, hs]
    exact hfinite
  have hvertex (a : ι) (ha : p a ∈ A) : ∃ t : Fin n, φ (Q t) = p a := by
    have hm : p a ∈ Set.range φ := by rw [hrange]; exact ha
    obtain ⟨v, hv⟩ := hm
    have he : φ v ∈ extremePoints ℝ (convexHull ℝ (Set.range p)) := by
      rw [hv]
      exact normalized_mem_extremePoints x u hp hx a
    have hev := extreme_preimage φ (convexHull ℝ (Set.range p)) v he
    rw [hprebase, hfinite, ← hs] at hev
    rw [← hQe] at hev
    obtain ⟨t, ht⟩ := hev
    exact ⟨t, by rw [ht, hv]⟩
  obtain ⟨a, ha⟩ := hvertex i hpi
  obtain ⟨b, hb⟩ := hvertex j hpj
  exact ⟨φ, n, Q, hn, hQi, hpreQ, hφheight, hzero, hQs, hQo, a, b, ha, hb⟩

end MO162288FiniteSection

end File_FiniteSection

section File_SectionFacets

/-!
# A supporting edge of a planar section lies in an ambient cone facet

Prepared for AmitPinchasi with Codex (GPT-6), 7 December 2026.
-/

open Set
open MO162288Boundary MO162288Facet MO162288Support

namespace MO162288SectionFacets

abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem edge_midpoint_not_interior {n : ℕ} (Q : Polygon Plane n)
    (hn : 3 ≤ n) (hQi : Function.Injective Q.vertices)
    (hs : ∀ i r : Fin n, 0 ≤ MO162288Hull.PlanarArea.det2
      (MO162288Hull.edgeVec Q i) (Q r - Q i)) (i : Fin n) :
    midpoint ℝ (Q i) (Q (finRotate n i)) ∉
      interior (convexHull ℝ (Set.range Q.vertices)) := by
  intro hm
  have h := MO162288Hull.strictRadial_of_support_of_interior Q
    (midpoint ℝ (Q i) (Q (finRotate n i))) hn hQi hm hs i
  have hz : MO162288Hull.PlanarArea.det2
      (Q i - midpoint ℝ (Q i) (Q (finRotate n i)))
      (Q (finRotate n i) - midpoint ℝ (Q i) (Q (finRotate n i))) = 0 := by
    simp only [midpoint_eq_smul_add, MO162288Hull.PlanarArea.det2,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    norm_num [invOf_eq_inv] <;> ring
  rw [hz] at h
  exact (lt_irrefl 0) h

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- This is the exact facet bridge for a two-dimensional affine slice:
both endpoints of every supporting section edge lie on one ambient facet. -/
theorem section_edge_facet (x : ι → E)
    (hspan : Submodule.span ℝ (Set.range x) = ⊤)
    (φ : Plane →ᵃⁱ[ℝ] E) {n : ℕ} (Q : Polygon Plane n)
    (hn : 3 ≤ n) (hQi : Function.Injective Q.vertices)
    (hHull : φ ⁻¹' {v | Generated x v} = convexHull ℝ (Set.range Q.vertices))
    (hs : ∀ i r : Fin n, 0 ≤ MO162288Hull.PlanarArea.det2
      (MO162288Hull.edgeVec Q i) (Q r - Q i)) (i : Fin n) :
    ∃ g : E →ₗ[ℝ] ℝ, Supporting x g ∧ Proper x g ∧
      g (φ (Q i)) = 0 ∧ g (φ (Q (finRotate n i))) = 0 ∧
      Module.finrank ℝ (Submodule.span ℝ (faceSet x g)) + 1 =
        Module.finrank ℝ (Submodule.span ℝ {v | Generated x v}) := by
  have hgen : ∀ j : Fin n, Generated x (φ (Q j)) := by
    intro j
    change Q j ∈ φ ⁻¹' {v | Generated x v}
    rw [hHull]
    exact subset_convexHull ℝ _ ⟨j, rfl⟩
  let m : Plane := midpoint ℝ (Q i) (Q (finRotate n i))
  have hm : Generated x (φ m) := by
    change m ∈ φ ⁻¹' {v | Generated x v}
    rw [hHull]
    apply Convex.midpoint_mem (convex_convexHull ℝ _)
    · exact subset_convexHull ℝ _ ⟨i, rfl⟩
    · exact subset_convexHull ℝ _ ⟨finRotate n i, rfl⟩
  have hmi : φ m ∉ interior {v | Generated x v} := by
    intro hin
    have hop : IsOpen (φ ⁻¹' interior {v | Generated x v}) :=
      isOpen_interior.preimage φ.continuous
    have hsub : φ ⁻¹' interior {v | Generated x v} ⊆
        convexHull ℝ (Set.range Q.vertices) := by
      rw [← hHull]
      exact Set.preimage_mono interior_subset
    have hmopen : m ∈ interior (φ ⁻¹' interior {v | Generated x v}) := by
      rw [hop.interior_eq]
      exact hin
    exact edge_midpoint_not_interior Q hn hQi hs i (interior_mono hsub hmopen)
  obtain ⟨g, hg, hgp, hgm, hdim⟩ := boundary_facet x hspan hm hmi
  have ha : 0 ≤ g (φ (Q i)) := functional_nonneg_on_generated x g hg (hgen i)
  have hb : 0 ≤ g (φ (Q (finRotate n i))) :=
    functional_nonneg_on_generated x g hg (hgen (finRotate n i))
  have hmid : φ m = midpoint ℝ (φ (Q i)) (φ (Q (finRotate n i))) :=
    φ.toAffineMap.map_midpoint _ _
  rw [hmid, midpoint_eq_smul_add, map_smul, map_add] at hgm
  norm_num [smul_eq_mul] at hgm
  rw [← finRotate_apply i] at hgm
  exact ⟨g, hg, hgp, by linarith, by linarith, hdim⟩

end MO162288SectionFacets

end File_SectionFacets

section File_FacetCondition

/-!
# Functional formulation of the facet orthogonality hypothesis

Prepared for AmitPinchasi with Codex (GPT-6), 7 December 2026.
-/

open MO162288Boundary MO162288Facet
namespace MO162288Condition

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Orthogonality on each genuine supporting facet. Colors are complementary;
the source statement's disjoint exhaustive A/B sets give this predicate. -/
def FacetOrthogonal (x : ι → E) (A : ι → Prop) : Prop :=
  ∀ f : E →ₗ[ℝ] ℝ, Supporting x f → Proper x f →
    Module.finrank ℝ (Submodule.span ℝ (faceSet x f)) + 1 =
      Module.finrank ℝ (Submodule.span ℝ {v | Generated x v}) →
    ∀ i j, A i → ¬ A j → f (x i) = 0 → f (x j) = 0 →
      inner ℝ (x i) (x j) = 0

theorem orthogonalSupport_of_facet (x : ι → E) (A : ι → Prop)
    (horth : FacetOrthogonal x A) (f : E →ₗ[ℝ] ℝ)
    (hf : Supporting x f) (hfp : Proper x f)
    (hdim : Module.finrank ℝ (Submodule.span ℝ (faceSet x f)) + 1 =
      Module.finrank ℝ (Submodule.span ℝ {v | Generated x v})) :
    ∃ h : E, OrthogonalSupport x A h ∧ ∀ v, inner ℝ h v = f v := by
  let h : E := (InnerProductSpace.toDual ℝ E).symm f.toContinuousLinearMap
  have hh : ∀ v, inner ℝ h v = f v := by
    intro v
    exact InnerProductSpace.toDual_symm_apply
  refine ⟨h, ⟨?_, ?_⟩, hh⟩
  · intro i
    rw [hh]
    exact hf i
  · intro i j hi hj hzi hzj
    rw [hh] at hzi hzj
    exact horth f hf hfp hdim i j hi hj hzi hzj

end MO162288Condition

end File_FacetCondition

section File_SectionReflection

/-!
# Reflection of the complete boundary of a planar cone section

Prepared for AmitPinchasi with Codex (GPT-6), 7 December 2026.
-/

open Set
open MO162288Boundary MO162288Facet MO162288Condition MO162288SectionFacets

namespace MO162288SectionReflection

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem section_reflection_metric (x : ι → E) (A : ι → Prop) [DecidablePred A]
    (hspan : Submodule.span ℝ (Set.range x) = ⊤)
    (hgram : ∀ i j, 0 ≤ inner ℝ (x i) (x j))
    (horth : FacetOrthogonal x A)
    (φ : Plane →ᵃⁱ[ℝ] E) {n : ℕ} (Q : Polygon Plane n)
    (hn : 3 ≤ n) (hQi : Function.Injective Q.vertices)
    (hHull : φ ⁻¹' {v | Generated x v} = convexHull ℝ (Set.range Q.vertices))
    (hs : ∀ i r : Fin n, 0 ≤ MO162288Hull.PlanarArea.det2
      (MO162288Hull.edgeVec Q i) (Q r - Q i)) :
    ∃ p : Fin n → Point x,
      (∀ i, (p i).val = φ (Q i)) ∧
      (∀ i, Boundary x A (p i)) ∧
      (∀ i j, ‖Q i - Q j‖ ≤ ‖reflect x A (p i) - reflect x A (p j)‖) ∧
      (∀ i, ‖reflect x A (p i) - reflect x A (p (finRotate n i))‖ =
        ‖Q i - Q (finRotate n i)‖) := by
  have hgen : ∀ i, Generated x (φ (Q i)) := by
    intro i
    change Q i ∈ φ ⁻¹' {v | Generated x v}
    rw [hHull]
    exact subset_convexHull ℝ _ ⟨i, rfl⟩
  let p : Fin n → Point x := fun i => ⟨φ (Q i), hgen i⟩
  have hsupport : ∀ i, ∃ h : E, OrthogonalSupport x A h ∧
      inner ℝ h (p i).val = 0 ∧ inner ℝ h (p (finRotate n i)).val = 0 := by
    intro i
    obtain ⟨f, hf, hfp, hfi, hfj, hdim⟩ := section_edge_facet x hspan φ Q hn hQi hHull hs i
    obtain ⟨h, hh, heq⟩ := orthogonalSupport_of_facet x A horth f hf hfp hdim
    exact ⟨h, hh, by rw [heq]; exact hfi, by rw [heq]; exact hfj⟩
  have hb : ∀ i, Boundary x A (p i) := by
    intro i
    obtain ⟨h, hh, hi, _⟩ := hsupport i
    exact ⟨h, hh, hi⟩
  have hdist : ∀ i j, ‖(p i).val - (p j).val‖ = ‖Q i - Q j‖ := by
    intro i j
    simpa only [dist_eq_norm] using φ.dist_map (Q i) (Q j)
  refine ⟨p, fun _ => rfl, hb, ?_, ?_⟩
  · intro i j
    rw [← hdist]
    exact reflect_distance_nondecreasing x A hgram (p i) (p j) (hb i) (hb j)
  · intro i
    obtain ⟨h, hh, hi, hj⟩ := hsupport i
    rw [reflect_distance_eq_on_support x A (p i) (p (finRotate n i)) h hh hi hj]
    exact hdist i (finRotate n i)

end MO162288SectionReflection

end File_SectionReflection

section File_Fenchel

/-!
# The polygonal Fenchel inequality

The cyclic turning angles of a nonempty closed list of nonzero vectors sum
to at least `2 * Real.pi`. The proof merges consecutive vectors, using only
the triangle inequality for angles and the angle addition formula.

This is a reusable geometric lemma for the MO162288 research effort. It is
not, by itself, a proof of the cone decomposition conjecture.
-/

open InnerProductGeometry

namespace MO162288Research

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Angular length of the path from `a`, through `l`, to `b`. -/
noncomputable def anglePath (a : E) : List E → E → ℝ
  | [], b => angle a b
  | c :: l, b => angle a c + anglePath c l b

@[simp] theorem anglePath_nil (a b : E) : anglePath a [] b = angle a b := rfl

@[simp] theorem anglePath_cons (a b c : E) (l : List E) :
    anglePath a (c :: l) b = angle a c + anglePath c l b := rfl

/-- An angular path is at least as long as its endpoint angle. -/
theorem angle_le_anglePath (a b : E) (l : List E) :
    angle a b ≤ anglePath a l b := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons c l ih =>
    calc
      angle a b ≤ angle a c + angle c b := angle_le_angle_add_angle a c b
      _ ≤ angle a c + anglePath c l b := add_le_add le_rfl (ih c)

/-- Changing the initial endpoint costs at most its angular displacement. -/
theorem anglePath_le_start (a a' b : E) (l : List E) :
    anglePath a l b ≤ angle a a' + anglePath a' l b := by
  cases l with
  | nil => exact angle_le_angle_add_angle a a' b
  | cons c l =>
    simp only [anglePath_cons]
    have h := angle_le_angle_add_angle a a' c
    linarith

/-- Changing the final endpoint costs at most its angular displacement. -/
theorem anglePath_le_end (a b b' : E) (l : List E) :
    anglePath a l b ≤ anglePath a l b' + angle b' b := by
  induction l generalizing a with
  | nil => exact angle_le_angle_add_angle a b' b
  | cons c l ih =>
    simp only [anglePath_cons]
    have h := ih c
    linarith

/-- Sum of the successive angles in a cyclic list of vectors. -/
noncomputable def totalTurning : List E → ℝ
  | [] => 0
  | a :: l => anglePath a l a

@[simp] theorem totalTurning_nil : totalTurning ([] : List E) = 0 := rfl

@[simp] theorem totalTurning_cons (a : E) (l : List E) :
    totalTurning (a :: l) = anglePath a l a := rfl

/-- Merging two consecutive nonzero directions does not increase turning. -/
theorem totalTurning_merge_le (x y : E) (l : List E) (hy : y ≠ 0) :
    totalTurning ((x + y) :: l) ≤ totalTurning (x :: y :: l) := by
  simp only [totalTurning_cons, anglePath_cons]
  have h₁ := anglePath_le_start (x + y) y (x + y) l
  have h₂ := anglePath_le_end y (x + y) x l
  have h₃ := angle_eq_angle_add_add_angle_add x hy
  rw [angle_comm y (x + y)] at h₃
  linarith

/-- A cyclic list containing consecutive opposite vectors turns at least `2π`. -/
theorem two_pi_le_totalTurning_of_opposite (x : E) (l : List E) (hx : x ≠ 0) :
    2 * Real.pi ≤ totalTurning (x :: -x :: l) := by
  simp only [totalTurning_cons, anglePath_cons]
  have h := angle_le_anglePath (-x) x l
  rw [angle_neg_self_of_nonzero hx] at h
  rw [angle_self_neg_of_nonzero hx]
  linarith

/-- **Polygonal Fenchel inequality.** A nonempty closed list of nonzero
edge vectors has total turning angle at least `2π`. -/
theorem polygonal_fenchel (l : List E) (hne : l ≠ [])
    (hnz : ∀ x ∈ l, x ≠ 0) (hclosed : l.sum = 0) :
    2 * Real.pi ≤ totalTurning l := by
  have main : ∀ (n : ℕ) (l : List E), l.length = n → l ≠ [] →
      (∀ x ∈ l, x ≠ 0) → l.sum = 0 → 2 * Real.pi ≤ totalTurning l := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro l hlen hne hnz hclosed
      cases l with
      | nil => exact False.elim (hne rfl)
      | cons x l =>
        have hx : x ≠ 0 := hnz x (by simp)
        cases l with
        | nil =>
          have hxzero : x = 0 := by simpa using hclosed
          exact False.elim (hx hxzero)
        | cons y l =>
          have hy : y ≠ 0 := hnz y (by simp)
          by_cases hxy : x + y = 0
          · have hyneg : y = -x := by
              apply eq_neg_iff_add_eq_zero.mpr
              simpa [add_comm] using hxy
            subst y
            exact two_pi_le_totalTurning_of_opposite x l hx
          · have hsmall : ((x + y) :: l).length < n := by
              simp only [List.length_cons] at hlen ⊢
              omega
            have hnewnz : ∀ z ∈ (x + y) :: l, z ≠ 0 := by
              intro z hz
              rcases List.mem_cons.mp hz with rfl | hz
              · exact hxy
              · exact hnz z (by simp only [List.mem_cons]; exact Or.inr (Or.inr hz))
            have hnewclosed : ((x + y) :: l).sum = 0 := by
              simpa only [List.sum_cons, add_assoc] using hclosed
            have hrec := ih ((x + y) :: l).length hsmall ((x + y) :: l)
              rfl (by simp) hnewnz hnewclosed
            exact hrec.trans (totalTurning_merge_le x y l hy)
  exact main l.length l rfl hne hnz hclosed

end MO162288Research

end File_Fenchel

section File_PolygonRigidityCore

/-!
# Research lemmas for the polygon rigidity route to MO162288

These are local metric/angle implications. They do not prove existence of a
convex polygon section, its total turning, or the final cone theorem.
-/

open scoped BigOperators
open InnerProductGeometry

namespace MO162288Research

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- If two edge lengths stay fixed and their sum length increases, the turning
angle weakly decreases. The two configurations may have different dimensions. -/
theorem turning_angle_le_of_chord_expansion
    {x y : E} {u v : F}
    (hx : ‖u‖ = ‖x‖) (hy : ‖v‖ = ‖y‖)
    (hchord : ‖x + y‖ ≤ ‖u + v‖) : angle u v ≤ angle x y := by
  have hs := (sq_le_sq₀ (norm_nonneg (x + y)) (norm_nonneg (u + v))).mpr hchord
  rw [norm_add_sq_real, norm_add_sq_real, hx, hy] at hs
  have hi : inner ℝ x y ≤ inner ℝ u v := by linarith
  unfold angle
  rw [hx, hy]
  exact Real.arccos_le_arccos
    (div_le_div_of_nonneg_right hi (mul_nonneg (norm_nonneg x) (norm_nonneg y)))

/-- Equality of the turning angle and the two edge lengths forces equality of
the chord length; no nondegeneracy assumptions are needed. -/
theorem chord_eq_of_turning_angle_eq
    {x y : E} {u v : F}
    (hx : ‖u‖ = ‖x‖) (hy : ‖v‖ = ‖y‖)
    (ha : angle u v = angle x y) : ‖u + v‖ = ‖x + y‖ := by
  have hi : inner ℝ u v = inner ℝ x y := by
    rw [← cos_angle_mul_norm_mul_norm, ← cos_angle_mul_norm_mul_norm, ha, hx, hy]
  apply (sq_eq_sq₀ (norm_nonneg (u + v)) (norm_nonneg (x + y))).mp
  rw [norm_add_sq_real, norm_add_sq_real, hx, hy, hi]

/-- Finite turning-angle comparison: a lower bound on the total target turning
opposite to the local angle inequalities forces every two-edge chord fixed.
Fenchel supplies that total-turning bound in the polygon application. -/
theorem two_edge_chords_eq_of_total_turning_le
    {ι : Type*} [Fintype ι]
    (x y : ι → E) (u v : ι → F)
    (hx : ∀ i, ‖u i‖ = ‖x i‖) (hy : ∀ i, ‖v i‖ = ‖y i‖)
    (hchord : ∀ i, ‖x i + y i‖ ≤ ‖u i + v i‖)
    (htotal : (∑ i, angle (x i) (y i)) ≤ ∑ i, angle (u i) (v i)) :
    ∀ i, ‖u i + v i‖ = ‖x i + y i‖ := by
  classical
  have hangle : ∀ i, angle (u i) (v i) ≤ angle (x i) (y i) :=
    fun i => turning_angle_le_of_chord_expansion (hx i) (hy i) (hchord i)
  have hz : (∑ i, (angle (x i) (y i) - angle (u i) (v i))) = 0 := by
    apply le_antisymm
    · rw [Finset.sum_sub_distrib]
      exact sub_nonpos.mpr htotal
    · exact Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hangle i)
  intro i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => sub_nonneg.mpr (hangle i))).mp hz i (Finset.mem_univ i)
  apply chord_eq_of_turning_angle_eq (hx i) (hy i)
  linarith

end MO162288Research

end File_PolygonRigidityCore

section File_CyclicMetric

/-!
# Metric comparison along a cyclic edge list

Fenchel and local chord expansion force each adjacent two-edge chord fixed
when the source has total turning at most `2π`.
-/

open InnerProductGeometry

namespace MO162288Research

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A relation holds at every consecutive pair of a path with prescribed endpoints. -/
def PathRel {α : Type*} (R : α → α → Prop) (a : α) : List α → α → Prop
  | [], b => R a b
  | c :: l, b => R a c ∧ PathRel R c l b

def ChordCompatible (a b : E × F) : Prop :=
  ‖a.2‖ = ‖a.1‖ ∧ ‖b.2‖ = ‖b.1‖ ∧ ‖a.1 + b.1‖ ≤ ‖a.2 + b.2‖

theorem anglePath_le_of_compatible (a b : E × F) (l : List (E × F))
    (h : PathRel ChordCompatible a l b) :
    anglePath a.2 (l.map Prod.snd) b.2 ≤ anglePath a.1 (l.map Prod.fst) b.1 := by
  induction l generalizing a with
  | nil => exact turning_angle_le_of_chord_expansion h.1 h.2.1 h.2.2
  | cons c l ih =>
    exact add_le_add
      (turning_angle_le_of_chord_expansion h.1.1 h.1.2.1 h.1.2.2) (ih c h.2)

theorem path_chords_eq_of_turning_le (a b : E × F) (l : List (E × F))
    (h : PathRel ChordCompatible a l b)
    (ht : anglePath a.1 (l.map Prod.fst) b.1 ≤
      anglePath a.2 (l.map Prod.snd) b.2) :
    PathRel (fun p q : E × F => ‖p.2 + q.2‖ = ‖p.1 + q.1‖) a l b := by
  induction l generalizing a with
  | nil =>
    exact chord_eq_of_turning_angle_eq h.1 h.2.1
      (le_antisymm (anglePath_le_of_compatible a b [] h) ht)
  | cons c l ih =>
    have hfirst := turning_angle_le_of_chord_expansion h.1.1 h.1.2.1 h.1.2.2
    have hrest := anglePath_le_of_compatible c b l h.2
    change angle a.1 c.1 + anglePath c.1 (l.map Prod.fst) b.1 ≤
      angle a.2 c.2 + anglePath c.2 (l.map Prod.snd) b.2 at ht
    refine ⟨chord_eq_of_turning_angle_eq h.1.1 h.1.2.1 (by linarith),
      ih c h.2 (by linarith)⟩

/-- Every adjacent two-edge chord is fixed. The input consists only of metric
conditions and the source turning bound; no convexity certificate is assumed. -/
theorem cyclic_chords_eq (a : E × F) (l : List (E × F))
    (h : PathRel ChordCompatible a l a)
    (hclosed : (a.2 :: l.map Prod.snd).sum = 0)
    (hnz : ∀ v ∈ a.2 :: l.map Prod.snd, v ≠ 0)
    (hupper : totalTurning (a.1 :: l.map Prod.fst) ≤ 2 * Real.pi) :
    PathRel (fun p q : E × F => ‖p.2 + q.2‖ = ‖p.1 + q.1‖) a l a := by
  apply path_chords_eq_of_turning_le a a l h
  exact hupper.trans (polygonal_fenchel (a.2 :: l.map Prod.snd) (by simp) hnz hclosed)

end MO162288Research

end File_CyclicMetric

section File_PolygonEdges

/-!
# Polygon edge lists and deletion inequalities

Deleting a vertex merges two adjacent directed edges. This cannot increase
total turning, in any real inner product space, without a convexity assumption.
-/

open InnerProductGeometry

namespace MO162288Research

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Directed edges from a starting point through a list of subsequent vertices. -/
def edgePath (a : E) : List E → List E
  | [] => []
  | b :: l => (b - a) :: edgePath b l

/-- Directed edges of a cyclic vertex list. -/
def polygonEdges : List E → List E
  | [] => []
  | a :: l => edgePath a (l ++ [a])

omit [InnerProductSpace ℝ E] in
theorem edgePath_sum (a b : E) (l : List E) :
    (edgePath a (l ++ [b])).sum = b - a := by
  induction l generalizing a with
  | nil => simp [edgePath]
  | cons c l ih =>
    simp only [List.cons_append, edgePath, List.sum_cons, ih]
    abel

omit [InnerProductSpace ℝ E] in
/-- The directed edges of a cyclic vertex list sum to zero. -/
theorem polygonEdges_sum (l : List E) : (polygonEdges l).sum = 0 := by
  cases l with
  | nil => simp [polygonEdges]
  | cons a l => simp [polygonEdges, edgePath_sum]

/-- Merging two adjacent directions does not increase an open angular path. -/
theorem anglePath_merge_le (a b x y : E) (l : List E) (hy : y ≠ 0) :
    anglePath a ((x + y) :: l) b ≤ anglePath a (x :: y :: l) b := by
  simp only [anglePath_cons]
  have h₁ := angle_le_angle_add_angle a x (x + y)
  have h₂ := anglePath_le_start (x + y) y b l
  have h₃ := angle_eq_angle_add_add_angle_add x hy
  rw [angle_comm y (x + y)] at h₃
  linarith

/-- The same merge inequality after any unchanged initial sequence. -/
theorem anglePath_merge_prefix_le (a b x y : E) (pre l : List E) (hy : y ≠ 0) :
    anglePath a (pre ++ ((x + y) :: l)) b ≤
      anglePath a (pre ++ (x :: y :: l)) b := by
  induction pre generalizing a with
  | nil => exact anglePath_merge_le a b x y l hy
  | cons c pre ih =>
    simp only [List.cons_append, anglePath_cons]
    exact add_le_add le_rfl (ih c)

/-- Deleting the second vertex cannot increase the total turning. -/
theorem totalTurning_delete_second_le (a b c : E) (l : List E) (hcb : c ≠ b) :
    totalTurning (polygonEdges (a :: c :: l)) ≤
      totalTurning (polygonEdges (a :: b :: c :: l)) := by
  have hy : c - b ≠ 0 := sub_ne_zero.mpr hcb
  have h := totalTurning_merge_le (b - a) (c - b) (edgePath c (l ++ [a])) hy
  have hs : (b - a) + (c - b) = c - a := by abel
  rw [hs] at h
  exact h

/-- Deleting the third vertex cannot increase the total turning. -/
theorem totalTurning_delete_third_le (a b c d : E) (l : List E) (hdc : d ≠ c) :
    totalTurning (polygonEdges (a :: b :: d :: l)) ≤
      totalTurning (polygonEdges (a :: b :: c :: d :: l)) := by
  have hy : d - c ≠ 0 := sub_ne_zero.mpr hdc
  have h := anglePath_merge_le (b - a) (b - a) (c - b) (d - c)
    (edgePath d (l ++ [a])) hy
  have hs : (c - b) + (d - c) = d - b := by abel
  rw [hs] at h
  exact h

end MO162288Research

end File_PolygonEdges

section File_PolygonMetric

/-! Metric helpers joining cyclic vertex lists to the edge-list Fenchel theorem. -/

namespace MO162288Research

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def VertexEq (f : E → F) (a b : E) : Prop := ‖f b - f a‖ = ‖b - a‖

def metricPath (f : E → F) (a : E) : List E → List (E × F)
  | [] => []
  | b :: l => (b - a, f b - f a) :: metricPath f b l

theorem metricPath_fst (f : E → F) (a : E) (l : List E) :
    (metricPath f a l).map Prod.fst = edgePath a l := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simp only [metricPath, List.map_cons, edgePath, ih]

theorem metricPath_snd (f : E → F) (a : E) (l : List E) :
    (metricPath f a l).map Prod.snd = edgePath (f a) (l.map f) := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simp only [metricPath, List.map_cons, edgePath, ih]

theorem metricPath_append_two (f : E → F) (a b c : E) (l : List E) :
    metricPath f a (l ++ [b, c]) =
      metricPath f a (l ++ [b]) ++ [(c - b, f c - f b)] := by
  induction l generalizing a with
  | nil => rfl
  | cons d l ih => simp [metricPath, ih]

theorem pathRel_iff_chain {α : Type*} (R : α → α → Prop) (a b : α) (l : List α) :
    PathRel R a l b ↔ (a :: (l ++ [b])).IsChain R := by
  induction l generalizing a with
  | nil => simp [PathRel]
  | cons c l ih => simp [PathRel, List.isChain_cons_cons, ih]

theorem metricPath_compatible (f : E → F) (a : E) (l : List E)
    (hside : (a :: l).IsChain (VertexEq f))
    (hexp : ∀ u ∈ a :: l, ∀ v ∈ a :: l, ‖v - u‖ ≤ ‖f v - f u‖) :
    (metricPath f a l).IsChain ChordCompatible := by
  induction l generalizing a with
  | nil => exact .nil
  | cons b l ih =>
    cases l with
    | nil => exact .singleton _
    | cons c l =>
      have hab := (List.isChain_cons_cons.mp hside).1
      have htail := (List.isChain_cons_cons.mp hside).2
      have hbc := (List.isChain_cons_cons.mp htail).1
      have hac := hexp a (by simp) c (by simp)
      refine .cons_cons ?_ (ih b htail ?_)
      · refine ⟨hab, hbc, ?_⟩
        change ‖(b - a) + (c - b)‖ ≤ ‖(f b - f a) + (f c - f b)‖
        have hs : (b - a) + (c - b) = c - a := by abel
        have ht : (f b - f a) + (f c - f b) = f c - f a := by abel
        simpa only [hs, ht] using hac
      · intro u hu v hv
        exact hexp u (List.mem_cons_of_mem a hu) v (List.mem_cons_of_mem a hv)

theorem edgePath_ne_zero (a : E) (l : List E)
    (h : (a :: l).IsChain (fun u v => u ≠ v)) :
    ∀ v ∈ edgePath a l, v ≠ 0 := by
  induction l generalizing a with
  | nil => simp [edgePath]
  | cons b l ih =>
    have hab := (List.isChain_cons_cons.mp h).1
    have htail := (List.isChain_cons_cons.mp h).2
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact sub_ne_zero.mpr hab.symm
    · exact ih b htail v hv

theorem closed_isChain_ne {a b : E} {l : List E} (h : (a :: b :: l).Nodup) :
    (a :: ((b :: l) ++ [a])).IsChain (fun u v => u ≠ v) := by
  apply List.isChain_cons_cons.mpr
  refine ⟨?_, ?_⟩
  · exact fun hab => (List.nodup_cons.mp h).1 (by simp [hab])
  · have ht : ((b :: l) ++ [a]).Nodup := by
      simpa only [List.concat_eq_append] using
        List.Nodup.concat (List.nodup_cons.mp h).1 (List.nodup_cons.mp h).2
    exact ht.isChain

theorem metric_cycle_chords_eq (f : E → F) (a b c : E) (l : List E)
    (hnd : (a :: b :: c :: l).Nodup)
    (hside : PathRel (VertexEq f) a (b :: c :: l) a)
    (hexp : ∀ u ∈ a :: b :: c :: l, ∀ v ∈ a :: b :: c :: l,
      ‖v - u‖ ≤ ‖f v - f u‖)
    (hupper : totalTurning (polygonEdges (a :: b :: c :: l)) ≤ 2 * Real.pi) :
    PathRel (fun p q : E × F => ‖p.2 + q.2‖ = ‖p.1 + q.1‖)
      (b - a, f b - f a) (metricPath f b ((c :: l) ++ [a]))
      (b - a, f b - f a) := by
  let first : E × F := (b - a, f b - f a)
  let rest := metricPath f b ((c :: l) ++ [a])
  have hside' : (a :: ((b :: c :: l) ++ [a, b])).IsChain (VertexEq f) := by
    simp only [List.isChain_cons_append_cons_cons, List.isChain_singleton, and_true]
    exact ⟨(pathRel_iff_chain _ _ _ _).mp hside, hside.1⟩
  have hm : ∀ u ∈ a :: ((b :: c :: l) ++ [a, b]), u ∈ a :: b :: c :: l := by
    intro u hu
    simp only [List.mem_cons, List.mem_append, List.mem_singleton] at hu ⊢
    tauto
  have hc := metricPath_compatible f a ((b :: c :: l) ++ [a, b]) hside'
    (fun u hu v hv => hexp u (hm u hu) v (hm v hv))
  have hcomp : PathRel ChordCompatible first rest first := by
    apply (pathRel_iff_chain _ _ _ _).mpr
    simpa only [List.cons_append, metricPath, metricPath_append_two, first, rest] using hc
  have hs : first.1 :: rest.map Prod.fst = polygonEdges (a :: b :: c :: l) := by
    simp only [first, rest, metricPath_fst, polygonEdges, List.cons_append, edgePath]
  have ht : first.2 :: rest.map Prod.snd =
      polygonEdges ((a :: b :: c :: l).map f) := by
    simp only [first, rest, metricPath_snd, List.map_cons, List.map_append,
      List.map_nil, polygonEdges, List.cons_append, edgePath]
  have hclosed : (first.2 :: rest.map Prod.snd).sum = 0 := by
    rw [ht]
    exact polygonEdges_sum _
  have hchain : (a :: ((b :: c :: l) ++ [a])).IsChain (fun u v => u ≠ v) :=
    closed_isChain_ne hnd
  have hm' : ∀ u ∈ a :: ((b :: c :: l) ++ [a]), u ∈ a :: b :: c :: l := by
    intro u hu
    simp only [List.mem_cons, List.mem_append, List.mem_singleton] at hu ⊢
    tauto
  have htarget : ((a :: ((b :: c :: l) ++ [a])).map f).IsChain
      (fun u v => u ≠ v) := by
    apply (List.isChain_map f).mpr
    apply hchain.imp_of_mem_imp
    intro u v hu hv huv heq
    have hx := hexp u (hm' u hu) v (hm' v hv)
    have hz : ‖v - u‖ ≤ 0 := by simpa [heq] using hx
    exact huv (sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm hz (norm_nonneg _)))).symm
  have hnz : ∀ v ∈ first.2 :: rest.map Prod.snd, v ≠ 0 := by
    rw [ht]
    simpa only [polygonEdges, List.map_cons, List.map_append, List.map_nil] using
      edgePath_ne_zero (f a) (((b :: c :: l) ++ [a]).map f) htarget
  exact cyclic_chords_eq first rest hcomp hclosed hnz (by simpa only [hs] using hupper)

theorem second_chord_eq (f : E → F) (a b c : E) (l : List E)
    (hnd : (a :: b :: c :: l).Nodup)
    (hside : PathRel (VertexEq f) a (b :: c :: l) a)
    (hexp : ∀ u ∈ a :: b :: c :: l, ∀ v ∈ a :: b :: c :: l,
      ‖v - u‖ ≤ ‖f v - f u‖)
    (hupper : totalTurning (polygonEdges (a :: b :: c :: l)) ≤ 2 * Real.pi) :
    VertexEq f a c := by
  have hfixed := metric_cycle_chords_eq f a b c l hnd hside hexp hupper
  have hf : ‖(f b - f a) + (f c - f b)‖ = ‖(b - a) + (c - b)‖ := hfixed.1
  have hs' : (b - a) + (c - b) = c - a := by abel
  have ht' : (f b - f a) + (f c - f b) = f c - f a := by abel
  simpa only [VertexEq, hs', ht'] using hf

theorem third_chord_eq (f : E → F) (a b c d : E) (l : List E)
    (hnd : (a :: b :: c :: d :: l).Nodup)
    (hside : PathRel (VertexEq f) a (b :: c :: d :: l) a)
    (hexp : ∀ u ∈ a :: b :: c :: d :: l, ∀ v ∈ a :: b :: c :: d :: l,
      ‖v - u‖ ≤ ‖f v - f u‖)
    (hupper : totalTurning (polygonEdges (a :: b :: c :: d :: l)) ≤ 2 * Real.pi) :
    VertexEq f b d := by
  have hfixed := metric_cycle_chords_eq f a b c (d :: l) hnd hside hexp hupper
  have hf : ‖(f c - f b) + (f d - f c)‖ = ‖(c - b) + (d - c)‖ := hfixed.2.1
  have hs : (c - b) + (d - c) = d - b := by abel
  have ht : (f c - f b) + (f d - f c) = f d - f b := by abel
  simpa only [VertexEq, hs, ht] using hf

end MO162288Research

end File_PolygonMetric

section File_PolygonRigidity

/-!
# Rigidity of an expansive polygon with fixed sides

A source polygon with total turning at most `2π` cannot expand any chord while
preserving every side. Fenchel fixes two-step chords. Deleting either of two
adjacent vertices reduces the size, and these two deletions cover every pair
except their already fixed common side.
-/

namespace MO162288Research

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem VertexEq.refl (f : E → F) (a : E) : VertexEq f a a := by
  simp [VertexEq]

theorem VertexEq.symm {f : E → F} {a b : E} (h : VertexEq f a b) :
    VertexEq f b a := by
  unfold VertexEq at h ⊢
  rw [norm_sub_rev (f a) (f b), norm_sub_rev a b]
  exact h

def CycleSides (f : E → F) : List E → Prop
  | [] => True
  | a :: l => PathRel (VertexEq f) a l a

/-- Full finite metric rigidity. The source and target Euclidean spaces may
have different dimensions. All hypotheses are explicit geometric properties. -/
theorem polygon_rigidity (f : E → F) (l : List E)
    (hnd : l.Nodup) (hside : CycleSides f l)
    (hexp : ∀ u ∈ l, ∀ v ∈ l, ‖v - u‖ ≤ ‖f v - f u‖)
    (hupper : totalTurning (polygonEdges l) ≤ 2 * Real.pi) :
    ∀ u ∈ l, ∀ v ∈ l, VertexEq f u v := by
  have main : ∀ (n : ℕ) (l : List E), l.length = n → l.Nodup → CycleSides f l →
      (∀ u ∈ l, ∀ v ∈ l, ‖v - u‖ ≤ ‖f v - f u‖) →
      totalTurning (polygonEdges l) ≤ 2 * Real.pi →
      ∀ u ∈ l, ∀ v ∈ l, VertexEq f u v := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro l hlen hnd hside hexp hupper
      cases l with
      | nil => simp
      | cons a l =>
        cases l with
        | nil =>
          intro u hu v hv
          have hu' : u = a := by simpa using hu
          have hv' : v = a := by simpa using hv
          subst u
          subst v
          exact VertexEq.refl f a
        | cons b l =>
          cases l with
          | nil =>
            intro u hu v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hu hv
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
            · exact VertexEq.refl f a
            · exact hside.1
            · exact VertexEq.symm hside.1
            · exact VertexEq.refl f b
          | cons c l =>
            cases l with
            | nil =>
              intro u hu v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hu hv
              rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
              · exact VertexEq.refl f a
              · exact hside.1
              · exact VertexEq.symm hside.2.2
              · exact VertexEq.symm hside.1
              · exact VertexEq.refl f b
              · exact hside.2.1
              · exact hside.2.2
              · exact VertexEq.symm hside.2.1
              · exact VertexEq.refl f c
            | cons d l =>
              have hac := second_chord_eq f a b c (d :: l) hnd hside hexp hupper
              have hbd := third_chord_eq f a b c d l hnd hside hexp hupper
              have hs₁ : List.Sublist (a :: c :: d :: l) (a :: b :: c :: d :: l) :=
                (List.sublist_cons_self b (c :: d :: l)).cons_cons a
              have hs₂ : List.Sublist (a :: b :: d :: l) (a :: b :: c :: d :: l) :=
                ((List.sublist_cons_self c (d :: l)).cons_cons b).cons_cons a
              have hcb : c ≠ b := by
                intro heq
                exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [heq])
              have hdc : d ≠ c := by
                intro heq
                exact (List.nodup_cons.mp (List.nodup_cons.mp
                  (List.nodup_cons.mp hnd).2).2).1 (by simp [heq])
              have hrec₁ := ih (a :: c :: d :: l).length
                (by simp only [List.length_cons] at hlen ⊢; omega)
                (a :: c :: d :: l) rfl (List.Nodup.sublist hs₁ hnd)
                (show CycleSides f (a :: c :: d :: l) from ⟨hac, hside.2.2⟩)
                (fun u hu v hv => hexp u (hs₁.subset hu) v (hs₁.subset hv))
                ((totalTurning_delete_second_le a b c (d :: l) hcb).trans hupper)
              have hrec₂ := ih (a :: b :: d :: l).length
                (by simp only [List.length_cons] at hlen ⊢; omega)
                (a :: b :: d :: l) rfl (List.Nodup.sublist hs₂ hnd)
                (show CycleSides f (a :: b :: d :: l) from
                  ⟨hside.1, hbd, hside.2.2.2⟩)
                (fun u hu v hv => hexp u (hs₂.subset hu) v (hs₂.subset hv))
                ((totalTurning_delete_third_le a b c d l hdc).trans hupper)
              intro u hu v hv
              by_cases hub : u = b
              · subst u
                by_cases hvc : v = c
                · subst v
                  exact hside.2.1
                · apply hrec₂ b (by simp) v
                  simp only [List.mem_cons] at hv ⊢
                  tauto
              · by_cases hvb : v = b
                · subst v
                  by_cases huc : u = c
                  · subst u
                    exact VertexEq.symm hside.2.1
                  · apply hrec₂ u ?_ b (by simp)
                    simp only [List.mem_cons] at hu ⊢
                    tauto
                · apply hrec₁ u ?_ v ?_
                  · simp only [List.mem_cons] at hu ⊢
                    tauto
                  · simp only [List.mem_cons] at hv ⊢
                    tauto
  exact main l.length l rfl hnd hside hexp hupper

end MO162288Research

end File_PolygonRigidity

section File_PolygonOfFn

/-!
# Finite-indexed polygons and vertex lists

The cyclic edge list of `List.ofFn p` is exactly `List.ofFn` of the cyclic
differences of `p`. Cyclic cuts commute with the successor permutation. The
last lemma also converts indexed side relations to the closed list chain.
-/

namespace MO162288Research

variable {E : Type*} [NormedAddCommGroup E]

theorem finRotate_castSucc {n : ℕ} (i : Fin n) :
    finRotate (n + 1) i.castSucc = i.succ :=
  finRotate_of_lt i.isLt

theorem edgePath_ofFn {n : ℕ} (p : Fin (n + 1) → E) (b : E) :
    edgePath (p 0) (List.ofFn (fun i : Fin n => p i.succ) ++ [b]) =
      List.ofFn (fun i : Fin n => p i.succ - p i.castSucc) ++ [b - p (Fin.last n)] := by
  induction n with
  | zero => simp [edgePath]
  | succ n ih =>
    simp only [List.ofFn_succ, List.cons_append, edgePath]
    congr 1
    simpa only [Fin.castSucc_succ, Fin.succ_last] using ih (fun i => p i.succ)

/-- Indexed cyclic differences equal the directed edges of the corresponding list. -/
theorem polygonEdges_ofFn {n : ℕ} (p : Fin n → E) :
    polygonEdges (List.ofFn p) =
      List.ofFn (fun i => p (finRotate n i) - p i) := by
  cases n with
  | zero => simp [polygonEdges]
  | succ n =>
    rw [List.ofFn_succ, polygonEdges, edgePath_ofFn]
    rw [List.ofFn_succ']
    simp only [finRotate_castSucc, finRotate_last, List.concat_eq_append]

/-- A cyclic cut commutes with the successor permutation. -/
theorem finRotate_pow_apply_comm (n k : ℕ) (i : Fin n) :
    ((finRotate n) ^ k) (finRotate n i) =
      finRotate n (((finRotate n) ^ k) i) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simpa only [pow_succ, Equiv.Perm.mul_apply] using ih (finRotate n i)

/-- Edge-list conversion after the cyclic cut returned by planar edge sorting. -/
theorem polygonEdges_ofFn_rotate {n : ℕ} (p : Fin n → E) (k : ℕ) :
    polygonEdges (List.ofFn (fun i => p (((finRotate n) ^ k) i))) =
      List.ofFn (fun i => p (finRotate n (((finRotate n) ^ k) i)) -
        p (((finRotate n) ^ k) i)) := by
  rw [polygonEdges_ofFn]
  simp only [finRotate_pow_apply_comm]

section Relations

variable {α : Type*} (R : α → α → Prop)

theorem isChain_ofFn_append {n : ℕ} (p : Fin (n + 1) → α) (b : α)
    (hnext : ∀ i : Fin n, R (p i.castSucc) (p i.succ))
    (hlast : R (p (Fin.last n)) b) :
    (List.ofFn p ++ [b]).IsChain R := by
  induction n with
  | zero => simpa using hlast
  | succ n ih =>
    rw [List.ofFn_succ, List.cons_append, List.ofFn_succ, List.cons_append,
      List.isChain_cons_cons]
    refine ⟨hnext 0, ?_⟩
    have htail := ih (fun i => p i.succ)
      (fun i => by simpa only [Fin.castSucc_succ] using hnext i.succ)
      (by simpa only [Fin.succ_last] using hlast)
    simpa only [List.ofFn_succ, List.cons_append] using htail

/-- A relation on every indexed polygon side holds on the closed vertex chain. -/
theorem isChain_ofFn_cyclic {n : ℕ} (p : Fin (n + 1) → α)
    (hside : ∀ i, R (p i) (p (finRotate (n + 1) i))) :
    (List.ofFn p ++ [p 0]).IsChain R := by
  apply isChain_ofFn_append R p (p 0)
  · intro i
    simpa only [finRotate_castSucc] using hside i.castSucc
  · simpa only [finRotate_last] using hside (Fin.last n)

/-- Indexed side relations still form a closed chain after any cyclic cut. -/
theorem isChain_ofFn_cyclic_rotate {n : ℕ} (p : Fin (n + 1) → α) (k : ℕ)
    (hside : ∀ i, R (p i) (p (finRotate (n + 1) i))) :
    (List.ofFn (fun i => p (((finRotate (n + 1)) ^ k) i)) ++
      [p (((finRotate (n + 1)) ^ k) 0)]).IsChain R := by
  apply isChain_ofFn_cyclic R
  intro i
  simpa only [finRotate_pow_apply_comm] using hside (((finRotate (n + 1)) ^ k) i)

end Relations

end MO162288Research

end File_PolygonOfFn

section File_PolarTurning

/-!
# A polar-sorted list of planar directions turns at most once

The angular lift takes values in `[0,2π)`. The existing determinant-based
`polarLE` relation makes this lift monotone. Consecutive unoriented angles are
bounded by the lifted differences, and the closing angle is bounded by the
remaining part of the circle. Summing these bounds telescopes to `2π`.
-/

open InnerProductGeometry MO162288Research

namespace MO162288Hull

noncomputable def polarArg (z : ℂ) : ℝ :=
  if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi

theorem polarArg_nonneg (z : ℂ) : 0 ≤ polarArg z := by
  unfold polarArg
  split_ifs with h
  · exact h
  · linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]

theorem polarArg_lt_two_pi (z : ℂ) : polarArg z < 2 * Real.pi := by
  unfold polarArg
  split_ifs with h
  · linarith [Complex.arg_le_pi z, Real.pi_pos]
  · linarith

theorem sin_polarArg (z : ℂ) : Real.sin (polarArg z) = Real.sin z.arg := by
  unfold polarArg
  split_ifs <;> simp

theorem cos_polarArg (z : ℂ) : Real.cos (polarArg z) = Real.cos z.arg := by
  unfold polarArg
  split_ifs <;> simp

theorem upperHalf_iff_polarArg_lt_pi (z : ℂ) :
    (0 < z.im ∨ (z.im = 0 ∧ 0 ≤ z.re)) ↔ polarArg z < Real.pi := by
  by_cases him : 0 < z.im
  · have harg : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr him.le
    have hlt : z.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')
    simp only [polarArg, if_pos harg]
    exact ⟨fun _ => hlt, fun _ => Or.inl him⟩
  by_cases hi0 : z.im = 0
  · by_cases hre : 0 ≤ z.re
    · have harg : z.arg = 0 := Complex.arg_eq_zero_iff.mpr ⟨hre, hi0⟩
      simp [polarArg, harg, hi0, hre, Real.pi_pos]
    · have harg : z.arg = Real.pi :=
        Complex.arg_eq_pi_iff.mpr ⟨lt_of_not_ge hre, hi0⟩
      simp [polarArg, harg, hi0, hre, Real.pi_pos.le]
  · have himneg : z.im < 0 := lt_of_le_of_ne (le_of_not_gt him) hi0
    have harg : z.arg < 0 := Complex.arg_neg_iff.mpr himneg
    have hlarge : Real.pi < polarArg z := by
      rw [polarArg, if_neg (not_le.mpr harg)]
      linarith [Complex.neg_pi_lt_arg z]
    constructor
    · rintro (hp | ⟨hz, _⟩)
      · exact False.elim (him hp)
      · exact False.elim (hi0 hz)
    · intro hsmall
      exact False.elim (lt_asymm hsmall hlarge)

noncomputable def planeToComplex : E ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

@[simp] theorem planeToComplex_re (u : E) : (planeToComplex u).re = u 0 := by
  rw [planeToComplex, Complex.orthonormalBasisOneI_repr_symm_apply]
  simp

@[simp] theorem planeToComplex_im (u : E) : (planeToComplex u).im = u 1 := by
  rw [planeToComplex, Complex.orthonormalBasisOneI_repr_symm_apply]
  simp

theorem planeToComplex_ne_zero {u : E} (hu : u ≠ 0) : planeToComplex u ≠ 0 := by
  intro h
  exact hu (planeToComplex.injective (h.trans planeToComplex.map_zero.symm))

noncomputable def polarAngle (u : E) : ℝ := polarArg (planeToComplex u)

theorem polarAngle_nonneg (u : E) : 0 ≤ polarAngle u := polarArg_nonneg _

theorem polarAngle_lt_two_pi (u : E) : polarAngle u < 2 * Real.pi :=
  polarArg_lt_two_pi _

theorem inUpperHalf_iff_polarAngle_lt_pi (u : E) :
    inUpperHalf u ↔ polarAngle u < Real.pi := by
  simpa only [inUpperHalf, polarAngle, planeToComplex_re, planeToComplex_im] using
    upperHalf_iff_polarArg_lt_pi (planeToComplex u)

theorem sin_polarAngle_sub {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    Real.sin (polarAngle v - polarAngle u) =
      PlanarArea.det2 u v / (‖u‖ * ‖v‖) := by
  simp only [polarAngle, Real.sin_sub, sin_polarArg, cos_polarArg, Complex.sin_arg,
    Complex.cos_arg (planeToComplex_ne_zero hu),
    Complex.cos_arg (planeToComplex_ne_zero hv), planeToComplex_re, planeToComplex_im,
    LinearIsometryEquiv.norm_map, PlanarArea.det2]
  field_simp [norm_ne_zero_iff.mpr hu, norm_ne_zero_iff.mpr hv]

theorem cos_angle_eq_polarAngle_sub {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    Real.cos (angle u v) = Real.cos (polarAngle v - polarAngle u) := by
  have hangle : angle (planeToComplex u) (planeToComplex v) = angle u v :=
    planeToComplex.toLinearIsometry.angle_map u v
  rw [← hangle, cos_angle, Complex.inner]
  simp only [polarAngle, Real.cos_sub, sin_polarArg, cos_polarArg, Complex.sin_arg,
    Complex.cos_arg (planeToComplex_ne_zero hu),
    Complex.cos_arg (planeToComplex_ne_zero hv), Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  field_simp [norm_ne_zero_iff.mpr (planeToComplex_ne_zero hu),
    norm_ne_zero_iff.mpr (planeToComplex_ne_zero hv)] <;> ring

/-- The determinant-based polar comparison orders the real angular lifts. -/
theorem polarAngle_le_of_polarLE {u v : E} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : polarLE u v) : polarAngle u ≤ polarAngle v := by
  rcases h with ⟨hupp, hvlow⟩ | ⟨hsame, hdet⟩
  · have h₁ := (inUpperHalf_iff_polarAngle_lt_pi u).mp hupp
    have h₂ : Real.pi ≤ polarAngle v := by
      exact le_of_not_gt (fun hvp => hvlow ((inUpperHalf_iff_polarAngle_lt_pi v).mpr hvp))
    linarith
  · have hdiff : -Real.pi < polarAngle v - polarAngle u := by
      by_cases hupp : inUpperHalf u
      · have huπ := (inUpperHalf_iff_polarAngle_lt_pi u).mp hupp
        linarith [polarAngle_nonneg v]
      · have hvlow : ¬inUpperHalf v := fun hvupp => hupp (hsame.mpr hvupp)
        have hvπ : Real.pi ≤ polarAngle v := by
          exact le_of_not_gt
            (fun hvp => hvlow ((inUpperHalf_iff_polarAngle_lt_pi v).mpr hvp))
        linarith [polarAngle_lt_two_pi u]
    have hsin : 0 ≤ Real.sin (polarAngle v - polarAngle u) := by
      rw [sin_polarAngle_sub hu hv]
      exact div_nonneg hdet (mul_nonneg (norm_nonneg u) (norm_nonneg v))
    by_contra hnot
    have hnegative : polarAngle v - polarAngle u < 0 := by linarith
    exact (not_lt_of_ge hsin) (Real.sin_neg_of_neg_of_neg_pi_lt hnegative hdiff)

theorem angle_le_of_cos_eq {u v : E} {t : ℝ} (ht : 0 ≤ t)
    (hcos : Real.cos (angle u v) = Real.cos t) : angle u v ≤ t := by
  by_cases htπ : t ≤ Real.pi
  · exact (Real.injOn_cos ⟨angle_nonneg u v, angle_le_pi u v⟩ ⟨ht, htπ⟩ hcos).le
  · exact (angle_le_pi u v).trans (le_of_not_ge htπ)

theorem angle_le_polar_difference {u v : E} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : polarLE u v) : angle u v ≤ polarAngle v - polarAngle u :=
  angle_le_of_cos_eq (sub_nonneg.mpr (polarAngle_le_of_polarLE hu hv h))
    (cos_angle_eq_polarAngle_sub hu hv)

theorem angle_le_polar_closing {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    angle v u ≤ 2 * Real.pi + polarAngle u - polarAngle v := by
  apply angle_le_of_cos_eq
  · linarith [polarAngle_nonneg u, polarAngle_lt_two_pi v]
  · rw [cos_angle_eq_polarAngle_sub hv hu,
      show 2 * Real.pi + polarAngle u - polarAngle v =
        (polarAngle u - polarAngle v) + 2 * Real.pi by ring, Real.cos_add_two_pi]

theorem anglePath_le_polar_difference (a b : E) (l : List E)
    (hnz : ∀ x ∈ a :: (l ++ [b]), x ≠ 0)
    (hsorted : (a :: (l ++ [b])).Pairwise polarLE) :
    anglePath a l b ≤ polarAngle b - polarAngle a := by
  induction l generalizing a with
  | nil =>
    exact angle_le_polar_difference (hnz a (by simp)) (hnz b (by simp))
      ((List.pairwise_cons.mp hsorted).1 b (by simp))
  | cons c l ih =>
    have hac := angle_le_polar_difference (hnz a (by simp)) (hnz c (by simp))
      ((List.pairwise_cons.mp hsorted).1 c (by simp))
    have htailnz : ∀ x ∈ c :: (l ++ [b]), x ≠ 0 := by
      intro x hx
      exact hnz x (List.mem_cons_of_mem a hx)
    have htail := ih c htailnz (List.pairwise_cons.mp hsorted).2
    simp only [anglePath_cons]
    linarith

theorem anglePath_append_last (a b z : E) (l : List E) :
    anglePath a (l ++ [z]) b = anglePath a l z + angle z b := by
  induction l generalizing a with
  | nil => simp [anglePath]
  | cons c l ih => simp [anglePath, ih, add_assoc]

/-- A finite polar-sorted list of nonzero directions has total turning at most `2π`. -/
theorem totalTurning_le_of_polar_sorted (l : List E)
    (hnz : ∀ x ∈ l, x ≠ 0) (hsorted : l.Pairwise polarLE) :
    totalTurning l ≤ 2 * Real.pi := by
  cases l with
  | nil => simp [totalTurning, Real.pi_pos.le]
  | cons a l =>
    have ha := hnz a (by simp)
    rcases l.eq_nil_or_concat' with rfl | ⟨r, z, rfl⟩
    · simp [totalTurning, anglePath, angle_self ha, Real.pi_pos.le]
    · have hp := anglePath_le_polar_difference a z r hnz hsorted
      have hc := angle_le_polar_closing ha (hnz z (by simp))
      rw [totalTurning_cons, anglePath_append_last]
      linarith

theorem totalTurning_ofFn_le_of_polar_sorted {n : ℕ} (e : Fin n → E)
    (hnz : ∀ i, e i ≠ 0) (hsorted : ∀ i j, i < j → polarLE (e i) (e j)) :
    totalTurning (List.ofFn e) ≤ 2 * Real.pi := by
  apply totalTurning_le_of_polar_sorted
  · exact List.forall_mem_ofFn_iff.mpr hnz
  · exact List.pairwise_ofFn.mpr (fun {i j} hij => hsorted i j hij)

/-- The cyclic cut returned by edge sorting gives a source turning bound. -/
theorem ClosedWalk.exists_totalTurning_le_of_cyclicSort {n : ℕ} (Q : ClosedWalk n)
    (σ : Equiv.Perm (Fin n)) (hnz : ∀ i, Q.edge i ≠ 0)
    (hsorted : Q.IsCyclicCCWEdgeSort σ) :
    ∃ k : ℕ, totalTurning (List.ofFn
      (fun i => Q.edge (σ (((finRotate n) ^ k) i)))) ≤ 2 * Real.pi := by
  obtain ⟨k, hk⟩ := hsorted
  refine ⟨k, totalTurning_ofFn_le_of_polar_sorted _ (fun i => hnz _) ?_⟩
  intro i j hij
  rcases hk (i, j) hij with hi | hj | hp
  · exact False.elim (hnz _ hi)
  · exact False.elim (hnz _ hj)
  · exact hp

end MO162288Hull

end File_PolarTurning

section File_IndexedRigidity

/-!
# Finite indexed planar rigidity with actual cyclic edge order

Prepared for AmitPinchasi with Codex (GPT-6), 7 December 2026.
-/

open MO162288Research
namespace MO162288Indexed

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem cycleSides_ofFn {n : ℕ} (p : Fin n → E) (f : E → F)
    (hside : ∀ i, VertexEq f (p i) (p (finRotate n i))) :
    CycleSides f (List.ofFn p) := by
  cases n with
  | zero => simp [CycleSides]
  | succ n =>
    have hc := isChain_ofFn_cyclic (VertexEq f) p hside
    rw [List.ofFn_succ] at hc ⊢
    apply (pathRel_iff_chain (VertexEq f) _ _ _).mpr
    simpa only [List.cons_append] using hc

/-- An injective planar polygon in cyclic edge order admits no proper
expansion of any chord while all its sides keep their length. -/
theorem indexed_planar_rigidity {n : ℕ} (Q : Polygon MO162288Hull.E n)
    (hn : 3 ≤ n) (hQi : Function.Injective Q.vertices)
    (horder : (MO162288Hull.closedWalkOfPolygon Q).IsCyclicCCWEdgeSort
      (Equiv.refl (Fin n)))
    (f : MO162288Hull.E → F)
    (hside : ∀ i, ‖f (Q (finRotate n i)) - f (Q i)‖ =
      ‖Q (finRotate n i) - Q i‖)
    (hexp : ∀ i j, ‖Q j - Q i‖ ≤ ‖f (Q j) - f (Q i)‖) :
    ∀ i j, ‖f (Q j) - f (Q i)‖ = ‖Q j - Q i‖ := by
  classical
  letI : NeZero n := ⟨by omega⟩
  have hnext : ∀ i : Fin n, finRotate n i ≠ i := by
    intro i
    intro heq
    rw [finRotate_apply] at heq
    have ho : (1 : Fin n) = 0 := add_left_cancel (by simpa using heq)
    have hv := congrArg Fin.val ho
    simp only [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < n)] at hv
    omega
  have hnz : ∀ i, (MO162288Hull.closedWalkOfPolygon Q).edge i ≠ 0 := by
    intro i
    apply sub_ne_zero.mpr
    intro heq
    exact hnext i (hQi heq)
  obtain ⟨k, hupper⟩ := MO162288Hull.ClosedWalk.exists_totalTurning_le_of_cyclicSort
    (MO162288Hull.closedWalkOfPolygon Q) (Equiv.refl _) hnz horder
  let ρ : Equiv.Perm (Fin n) := (finRotate n) ^ k
  let p : Fin n → MO162288Hull.E := fun i => Q (ρ i)
  have hp : Function.Injective p := hQi.comp ρ.injective
  have hnd : (List.ofFn p).Nodup := List.nodup_ofFn.mpr hp
  have hs : CycleSides f (List.ofFn p) := by
    apply cycleSides_ofFn p f
    intro i
    change ‖f (Q (ρ (finRotate n i))) - f (Q (ρ i))‖ =
      ‖Q (ρ (finRotate n i)) - Q (ρ i)‖
    rw [show ρ (finRotate n i) = finRotate n (ρ i) from finRotate_pow_apply_comm n k i]
    exact hside (ρ i)
  have he : ∀ a ∈ List.ofFn p, ∀ b ∈ List.ofFn p, ‖b - a‖ ≤ ‖f b - f a‖ := by
    intro a ha b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
    exact hexp (ρ i) (ρ j)
  have hu : totalTurning (polygonEdges (List.ofFn p)) ≤ 2 * Real.pi := by
    rw [show p = fun i => Q (((finRotate n) ^ k) i) from rfl, polygonEdges_ofFn_rotate]
    simpa only [Equiv.refl_apply, MO162288Hull.closedWalkOfPolygon,
      MO162288Hull.edgeVec] using hupper
  have hm := polygon_rigidity f (List.ofFn p) hnd hs he hu
  intro i j
  have hi : Q i ∈ List.ofFn p := List.mem_ofFn.mpr ⟨ρ.symm i, by simp [p]⟩
  have hj : Q j ∈ List.ofFn p := List.mem_ofFn.mpr ⟨ρ.symm j, by simp [p]⟩
  exact hm (Q i) hi (Q j) hj

end MO162288Indexed

end File_IndexedRigidity

section File_SpanReduction

/-!
# Reduction to the intrinsic linear span of the cone

Generators, irredundance, inner products, and the exact facet dimension condition
are preserved on passing to the subspace spanned by the generators.
-/

open scoped BigOperators
open Module MO162288Boundary MO162288Facet MO162288Extreme MO162288Condition

namespace MO162288Span

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def lifted (x : ι → E) (i : ι) : generatorSpan x := ⟨x i, generator_mem x i⟩

@[simp] theorem coe_lifted (x : ι → E) (i : ι) : (lifted x i : E) = x i := rfl

theorem lifted_spans (x : ι → E) :
    Submodule.span ℝ (Set.range (lifted x)) = ⊤ :=
  (Submodule.span_range_subtype_eq_top_iff (generatorSpan x) (generator_mem x)).mpr rfl

theorem generated_lifted_iff (x : ι → E) (v : generatorSpan x) :
    Generated (lifted x) v ↔ Generated x (v : E) := by
  constructor
  · rintro ⟨c, hc, hv⟩
    refine ⟨c, hc, ?_⟩
    simpa using congrArg (fun w : generatorSpan x => (w : E)) hv
  · rintro ⟨c, hc, hv⟩
    refine ⟨c, hc, Subtype.ext ?_⟩
    simpa using hv

theorem irredundant_lifted (x : ι → E) (hx : Irredundant x) :
    Irredundant (lifted x) := by
  intro i hi
  obtain ⟨c, hc, hci, heq⟩ := hi
  apply hx i
  refine ⟨c, hc, hci, ?_⟩
  simpa using congrArg (fun w : generatorSpan x => (w : E)) heq

@[simp] theorem inner_lifted (x : ι → E) (i j : ι) :
    inner ℝ (lifted x i) (lifted x j) = inner ℝ (x i) (x j) := rfl

theorem generated_finrank_lifted (x : ι → E) :
    finrank ℝ (Submodule.span ℝ {v | Generated (lifted x) v}) =
      finrank ℝ (Submodule.span ℝ {v | Generated x v}) := by
  rw [generated_span_eq, generated_span_eq]
  change finrank ℝ (Submodule.span ℝ (Set.range (lifted x))) = finrank ℝ (generatorSpan x)
  rw [lifted_spans, finrank_top]

theorem intrinsic_finrank (x : ι → E) :
    finrank ℝ (generatorSpan x) = finrank ℝ (Submodule.span ℝ {v | Generated x v}) := by
  rw [generated_span_eq]

theorem zeroSpan_map (x : ι → E)
    (f : generatorSpan x →ₗ[ℝ] ℝ) (g : E →ₗ[ℝ] ℝ)
    (hrestrict : ∀ v : generatorSpan x, g (v : E) = f v) :
    (zeroSpan (lifted x) f).map (generatorSpan x).subtype = zeroSpan x g := by
  rw [zeroSpan, Submodule.map_span, zeroSpan]
  congr 1
  ext v
  constructor
  · rintro ⟨w, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, (hrestrict (lifted x i)).trans hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨lifted x i, ⟨i, ?_, rfl⟩, rfl⟩
    exact (hrestrict (lifted x i)).symm.trans hi

theorem zeroSpan_finrank_lifted (x : ι → E)
    (f : generatorSpan x →ₗ[ℝ] ℝ) (g : E →ₗ[ℝ] ℝ)
    (hrestrict : ∀ v : generatorSpan x, g (v : E) = f v) :
    finrank ℝ (zeroSpan (lifted x) f) = finrank ℝ (zeroSpan x g) := by
  rw [← zeroSpan_map x f g hrestrict, Submodule.finrank_map_subtype_eq]

theorem extend_functional [FiniteDimensional ℝ E] (x : ι → E)
    (f : generatorSpan x →ₗ[ℝ] ℝ) :
    ∃ g : E →ₗ[ℝ] ℝ, ∀ v : generatorSpan x, g (v : E) = f v := by
  let h : generatorSpan x :=
    (InnerProductSpace.toDual ℝ (generatorSpan x)).symm f.toContinuousLinearMap
  refine ⟨innerₗ E (h : E), ?_⟩
  intro v
  change inner ℝ h v = f v
  exact InnerProductSpace.toDual_symm_apply

/-- The facet hypothesis transfers with its actual codimension-one condition. -/
theorem facetOrthogonal_lifted [FiniteDimensional ℝ E]
    (x : ι → E) (A : ι → Prop) (horth : FacetOrthogonal x A) :
    FacetOrthogonal (lifted x) A := by
  intro f hf hfp hdim i j hi hj hzi hzj
  obtain ⟨g, hg⟩ := extend_functional x f
  have hsupport : Supporting x g := by
    intro k
    rw [show g (x k) = f (lifted x k) from hg (lifted x k)]
    exact hf k
  have hproper : Proper x g := by
    obtain ⟨k, hk⟩ := hfp
    refine ⟨k, ?_⟩
    rw [show g (x k) = f (lifted x k) from hg (lifted x k)]
    exact hk
  have hdim' : finrank ℝ (Submodule.span ℝ (faceSet x g)) + 1 =
      finrank ℝ (Submodule.span ℝ {v | Generated x v}) := by
    rw [face_span_eq x g hsupport, ← zeroSpan_finrank_lifted x f g hg,
      ← face_span_eq (lifted x) f hf, ← generated_finrank_lifted x]
    exact hdim
  change inner ℝ (x i) (x j) = 0
  exact horth g hsupport hproper hdim' i j hi hj
    ((hg (lifted x i)).trans hzi) ((hg (lifted x j)).trans hzj)

end MO162288Span

end File_SpanReduction

section File_SignFlipCore

/-!
# Research certificate: finite algebra behind MO162288

Credit: AmitPinchasi, with Codex assistance.

This is NOT a proof of the open problem and is NOT an OMA.solution submission.
The positive-weight expansion inequality is an explicit hypothesis. Establishing
that hypothesis for arbitrary polytope sections requires Winter's Theorem 3.2
(IMRN 2024, DOI 10.1093/imrn/rnad298), which is NOT formalized here.

The certificate proves the finite algebraic implication and a normalization
helper, without additional axioms, admitted goals, or native_decide.
-/

open scoped BigOperators

namespace MO162288Research

variable {ι : Type*} [Fintype ι]

/-- Positive weights detect equality when all summands weakly increase. -/
theorem pairwise_eq_of_weighted_sum_le
    (w : ι → ℝ) (s t : ι → ι → ℝ)
    (hw : ∀ i, 0 < w i)
    (hst : ∀ i j, s i j ≤ t i j)
    (hweighted : (∑ i, ∑ j, w i * w j * t i j) ≤
      ∑ i, ∑ j, w i * w j * s i j) :
    ∀ i j, s i j = t i j := by
  classical
  let d : ι → ι → ℝ := fun i j => w i * w j * (t i j - s i j)
  have hd : ∀ i j, 0 ≤ d i j := by
    intro i j
    exact mul_nonneg (le_of_lt (mul_pos (hw i) (hw j))) (sub_nonneg.mpr (hst i j))
  have hsplit : (∑ i, ∑ j, d i j) =
      (∑ i, ∑ j, w i * w j * t i j) -
      ∑ i, ∑ j, w i * w j * s i j := by
    simp only [d, mul_sub, Finset.sum_sub_distrib]
  have htotal : (∑ i, ∑ j, d i j) = 0 := by
    apply le_antisymm
    · rw [hsplit]
      exact sub_nonpos.mpr hweighted
    · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hd i j
  have hrow : ∀ i, (∑ j, d i j) = 0 := by
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => Finset.sum_nonneg fun j _ => hd k j)).mp htotal i (Finset.mem_univ i)
  intro i j
  have hz : d i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hd i k)).mp
      (hrow i) j (Finset.mem_univ j)
  have hprod : 0 < w i * w j := mul_pos (hw i) (hw j)
  dsimp [d] at hz
  nlinarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Flip precisely the vectors outside the chosen class. -/
def signFlip (p : ι → E) (A : ι → Prop) [DecidablePred A] (i : ι) : E :=
  if A i then p i else -(p i)

theorem signFlip_distance_nondecreasing
    (p : ι → E) (A : ι → Prop) [DecidablePred A]
    (hgram : ∀ i j, 0 ≤ inner ℝ (p i) (p j)) :
    ∀ i j, ‖p i - p j‖ ^ 2 ≤ ‖signFlip p A i - signFlip p A j‖ ^ 2 := by
  intro i j
  rw [norm_sub_sq_real, norm_sub_sq_real]
  by_cases hi : A i <;> by_cases hj : A j <;>
    simp [signFlip, hi, hj] <;> nlinarith [hgram i j]

/-- The conditional finite implication; it does not establish the geometric
existence of expansion weights. -/
theorem cross_orthogonal_of_expansion_certificate
    (p : ι → E) (A : ι → Prop) [DecidablePred A] (w : ι → ℝ)
    (hw : ∀ i, 0 < w i)
    (hgram : ∀ i j, 0 ≤ inner ℝ (p i) (p j))
    (hexpansion :
      (∑ i, ∑ j, w i * w j * ‖signFlip p A i - signFlip p A j‖ ^ 2) ≤
      ∑ i, ∑ j, w i * w j * ‖p i - p j‖ ^ 2) :
    ∀ i j, A i → ¬ A j → inner ℝ (p i) (p j) = 0 := by
  have hdist := pairwise_eq_of_weighted_sum_le w
    (fun i j => ‖p i - p j‖ ^ 2)
    (fun i j => ‖signFlip p A i - signFlip p A j‖ ^ 2)
    hw (signFlip_distance_nondecreasing p A hgram) hexpansion
  intro i j hi hj
  have heq := hdist i j
  rw [norm_sub_sq_real, norm_sub_sq_real] at heq
  simp [signFlip, hi, hj] at heq
  nlinarith

/-- The sum of an acute finite family is a strictly positive section normal
on every nonzero member. -/
theorem sum_inner_pos
    (p : ι → E) (hgram : ∀ i j, 0 ≤ inner ℝ (p i) (p j))
    (i : ι) (hi : p i ≠ 0) : 0 < inner ℝ (∑ j, p j) (p i) := by
  classical
  rw [sum_inner]
  exact lt_of_lt_of_le (real_inner_self_pos.mpr hi)
    (Finset.single_le_sum (fun j _ => hgram j i) (Finset.mem_univ i))

end MO162288Research

end File_SignFlipCore

section File_ConeTheorem

/-!
# The acute cone facet-decomposition theorem

Prepared for AmitPinchasi with Codex (GPT-6), 7 December 2026.
This assembles the elementary polygonal proof. The geometric background
extracted in HullSupport/EdgeOrder retains the Math Lab attribution and license.
-/

open scoped BigOperators
open MO162288Boundary MO162288Section MO162288Extreme MO162288Condition
open MO162288FiniteSection MO162288SectionReflection MO162288Indexed

namespace MO162288

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

noncomputable def sectionReflect (x : ι → E) (A : ι → Prop) [DecidablePred A]
    (φ : MO162288Coordinates.Plane →ᵃⁱ[ℝ] E) (v : MO162288Coordinates.Plane) : E := by
  classical
  exact if h : Generated x (φ v) then reflect x A ⟨φ v, h⟩ else 0

theorem sectionReflect_at_point (x : ι → E) (A : ι → Prop) [DecidablePred A]
    (φ : MO162288Coordinates.Plane →ᵃⁱ[ℝ] E) (v : MO162288Coordinates.Plane)
    (p : Point x) (hp : p.val = φ v) :
    sectionReflect x A φ v = reflect x A p := by
  classical
  have hg : Generated x (φ v) := hp ▸ p.property
  unfold sectionReflect
  rw [dif_pos hg]
  congr 1
  exact Subtype.ext hp.symm

theorem cross_orthogonal_full_span (x : ι → E) (A : ι → Prop)
    (hspan : Submodule.span ℝ (Set.range x) = ⊤)
    (hdim : 3 ≤ Module.finrank ℝ E) (hx : Irredundant x)
    (hgram : ∀ i j, 0 ≤ inner ℝ (x i) (x j))
    (horth : FacetOrthogonal x A) :
    ∀ i j, A i → ¬ A j → inner ℝ (x i) (x j) = 0 := by
  classical
  have hxn : ∀ i, x i ≠ 0 := by
    intro i hi
    exact hx i ⟨fun _ => 0, fun _ => le_rfl, rfl, by simp [hi]⟩
  let u : E := ∑ i, x i
  have hp : ∀ i, 0 < inner ℝ u (x i) :=
    fun i => MO162288Research.sum_inner_pos x hgram i (hxn i)
  intro i j hi hj
  have hij : i ≠ j := by intro heq; exact hj (heq ▸ hi)
  obtain ⟨φ, n, Q, hn, hQi, hHull, hheight, hzero, hs, horder, a, b, ha, hb⟩ :=
    exists_finite_section x u hp hspan hdim hx i j hij
  obtain ⟨p, hpval, hpbound, hexp, hside⟩ :=
    section_reflection_metric x A hspan hgram horth φ Q hn hQi hHull hs
  let f := sectionReflect x A φ
  have hf : ∀ k : Fin n, f (Q k) = reflect x A (p k) :=
    fun k => sectionReflect_at_point x A φ (Q k) (p k) (hpval k)
  have hmetric := indexed_planar_rigidity Q hn hQi horder f
    (fun k => by
      rw [hf, hf, norm_sub_rev, norm_sub_rev (Q (finRotate n k)) (Q k)]
      exact hside k)
    (fun k l => by rw [hf, hf]; exact hexp l k)
  have hdist : ‖reflect x A (p b) - reflect x A (p a)‖ =
      ‖normalized x u j - normalized x u i‖ := by
    rw [← hf, ← hf, hmetric]
    have he := φ.dist_map (Q b) (Q a)
    simpa only [dist_eq_norm, ha, hb] using he.symm
  have hpa : (p a).val = (inner ℝ u (x i))⁻¹ • x i := by
    rw [hpval, ha]
    rfl
  have hpb : (p b).val = (inner ℝ u (x j))⁻¹ • x j := by
    rw [hpval, hb]
    rfl
  have hra := reflect_generator_multiple x A i (inner ℝ u (x i))⁻¹
    (inv_nonneg.mpr (hp i).le) (p a) (hpbound a) hpa
  have hrb := reflect_generator_multiple x A j (inner ℝ u (x j))⁻¹
    (inv_nonneg.mpr (hp j).le) (p b) (hpbound b) hpb
  have hflipA : reflect x A (p a) = normalized x u i := by simpa [hi, normalized] using hra
  have hflipB : reflect x A (p b) = -(normalized x u j) := by simpa [hj, normalized] using hrb
  rw [hflipA, hflipB] at hdist
  have hsq := congrArg (fun t : ℝ => t ^ 2) hdist
  rw [norm_sub_sq_real, norm_sub_sq_real] at hsq
  simp only [norm_neg, inner_neg_left] at hsq
  have hni : inner ℝ (normalized x u i) (normalized x u j) = 0 := by
    rw [real_inner_comm]
    linarith
  exact original_orthogonal_of_normalized x u hp i j hni

/-- The theorem in its intrinsic dimension: the ambient space can be larger
than the span of the cone. -/
theorem cross_orthogonal (x : ι → E) (A : ι → Prop)
    (hdim : 3 ≤ Module.finrank ℝ (Submodule.span ℝ {v | Generated x v}))
    (hx : Irredundant x) (hgram : ∀ i j, 0 ≤ inner ℝ (x i) (x j))
    (horth : FacetOrthogonal x A) :
    ∀ i j, A i → ¬ A j → inner ℝ (x i) (x j) = 0 := by
  have hd : 3 ≤ Module.finrank ℝ (MO162288Facet.generatorSpan x) := by
    rw [MO162288Span.intrinsic_finrank]
    exact hdim
  exact cross_orthogonal_full_span (MO162288Span.lifted x) A
    (MO162288Span.lifted_spans x) hd (MO162288Span.irredundant_lifted x hx)
    hgram (MO162288Span.facetOrthogonal_lifted x A horth)

end MO162288

end File_ConeTheorem

section File_ExactTarget

/-!
# Exact pending MO162288 statement, proved without assuming its conclusion

The three definitions and the theorem type below are copied exactly from
pending statement PR160628, commit80dc6f3421ffb375bae57b4c4eca2214d4d0e45a.
The pending admitted theorem itself is not imported.
-/

namespace OMA.S_mo_162288

def ConeGen {d k : ℕ} (x : Fin k → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {v | ∃ c : Fin k → ℝ, (∀ i, 0 ≤ c i) ∧ v = ∑ i, c i • x i}

def AreExtremeRays {d k : ℕ} (x : Fin k → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin k, ¬ ∃ c : Fin k → ℝ,
    (∀ j, 0 ≤ c j) ∧ c i = 0 ∧ x i = ∑ j, c j • x j

def IsFacet {d k : ℕ} (x : Fin k → EuclideanSpace ℝ (Fin d))
    (F : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ h : EuclideanSpace ℝ (Fin d),
    (∀ v ∈ ConeGen x, 0 ≤ @inner ℝ _ _ h v) ∧
    F = {v ∈ ConeGen x | @inner ℝ _ _ h v = 0} ∧
    Module.finrank ℝ (Submodule.span ℝ F) + 1 =
      Module.finrank ℝ (Submodule.span ℝ (ConeGen x))

end OMA.S_mo_162288

open OMA.S_mo_162288
open MO162288Boundary MO162288Facet MO162288Condition

theorem OMA.solution :
    ∀ (d k : ℕ) (x : Fin k → EuclideanSpace ℝ (Fin d))
      (A B : Set (Fin k)),
      3 ≤ Module.finrank ℝ (Submodule.span ℝ (ConeGen x)) →
      AreExtremeRays x →
      (∀ i j : Fin k, 0 ≤ @inner ℝ _ _ (x i) (x j)) →
      A ∪ B = Set.univ →
      Disjoint A B →
      (∀ F : Set (EuclideanSpace ℝ (Fin d)), IsFacet x F →
        ∀ i ∈ A, ∀ j ∈ B, x i ∈ F → x j ∈ F → @inner ℝ _ _ (x i) (x j) = 0) →
      ∀ i ∈ A, ∀ j ∈ B, @inner ℝ _ _ (x i) (x j) = 0 := by
  intro d k x A B hdim hx hgram hcover hdisjoint hfacet
  have horth : FacetOrthogonal x (fun i => i ∈ A) := by
    intro f hf hfp hfdim i j hi hj hfi hfj
    let h : EuclideanSpace ℝ (Fin d) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm f.toContinuousLinearMap
    have heq : ∀ v, inner ℝ h v = f v := by
      intro v
      exact InnerProductSpace.toDual_symm_apply
    let F := faceSet x f
    have hF : IsFacet x F := by
      refine ⟨h, ?_, ?_, hfdim⟩
      · intro v hv
        rw [heq]
        exact functional_nonneg_on_generated x f hf hv
      · ext v
        change (Generated x v ∧ f v = 0) ↔
          (Generated x v ∧ inner ℝ h v = 0)
        rw [heq]
    have hjB : j ∈ B := by
      have hjU : j ∈ A ∪ B := hcover.symm ▸ Set.mem_univ j
      exact hjU.resolve_left hj
    exact hfacet F hF i hi j hjB
      ⟨generated_generator x i, hfi⟩ ⟨generated_generator x j, hfj⟩
  have hresult := MO162288.cross_orthogonal x (fun i => i ∈ A) hdim hx hgram horth
  intro i hi j hj
  exact hresult i j hi (fun hjA => Set.disjoint_left.mp hdisjoint hjA hj)

end File_ExactTarget

#print axioms OMA.solution
