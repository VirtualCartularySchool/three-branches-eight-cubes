import RealCount
import Special
import CrossCheck

namespace Boxes.Box
noncomputable section
open Classical
variable {d : Nat} (X : Box d)

/-- Both independent rational-time implementations classify the same actual cells. -/
theorem comparison (c : Vec d) :
    (cube c ∈ X.familyA ↔ CubeDiagonal.A X.a c) ∧
    (cube c ∈ X.familyB ↔ CubeDiagonal.B X.a c) :=
  ⟨(X.member_A c).trans ((X.realA_iff c).trans (X.oa_A c)),
    (X.member_B c).trans ((X.realB_iff c).trans (X.oa_B c))⟩

/-- An independent route from the counts of the input module to real cardinalities. -/
theorem via_oa172 :
    X.familyA.ncard = 2 + 2^d * (X.g-1) - X.delta * X.g ∧
    X.familyB.ncard = (2^d-2)*(X.g-1) := by
  let : NeZero d := ⟨Nat.ne_of_gt X.dim⟩
  obtain ⟨l,nd,ma,len⟩ := CubeDiagonal.count_A X.a X.pos
  obtain ⟨r,nr,mb,size⟩ := CubeDiagonal.count_B X.a X.pos
  have ea (c : Vec d) : c ∈ l ↔ X.realA c :=
    (ma c).trans ((X.oa_A c).symm.trans (X.realA_iff c).symm)
  have eb (c : Vec d) : c ∈ r ↔ X.realB c :=
    (mb c).trans ((X.oa_B c).symm.trans (X.realB_iff c).symm)
  rw [X.oa_width, Nat.mul_comm (X.g-1)] at len size
  have eq : (if CubeDiagonal.equalSides X.a then X.g else 0) = X.delta * X.g := by
    by_cases e : X.equi <;> simp [X.oa_equal,delta,e]
  rw [eq] at len
  exact ⟨(count_cubes (P := X.realA) ⟨l,nd,ea,len⟩).2,
    (count_cubes (P := X.realB) ⟨r,nr,eb,size⟩).2⟩

/-- The subtraction in the natural-number formula loses no information. -/
theorem additive_correction :
    X.familyA.ncard + (cube '' {c | X.twice c}).ncard = 2 + 2^d * (X.g-1) := by
  rw [X.real_counts.1, X.double_count.2, Nat.sub_add_cancel]
  have h : 2 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0 < 2) X.dim
  have t := Nat.mul_le_mul_right (X.g-1) h
  have p := X.gp
  unfold delta
  split <;> omega

/-- No parameters for a candidate count, a coding bijection, or density.
    The families consist of closed subsets of real coordinate space. -/
theorem closed_diagonal_counts (d : Nat) (hd : 0 < d) (a : Fin d → Nat)
    (ha : ∀ i, 0 < a i) :
    let D := segment ℝ (0 : Fin d → ℝ) (fun i => (a i : ℝ))
    let A := cube '' {c : Vec d | (∀ i, 0 < c i ∧ c i ≤ a i) ∧
      ∃ x ∈ D, vertex c x}
    let B := cube '' {c : Vec d | (∀ i, 0 < c i ∧ c i ≤ a i) ∧
      ∃ x, vertex c x ∧ D ∩ cube c = {x}}
    let g := gcdAll a
    let δ : Nat := if ∀ i j, a i = a j then 1 else 0
    A.Finite ∧ B.Finite ∧ A.ncard = 2 + 2^d * (g-1) - δ*g ∧
      B.ncard = (2^d-2)*(g-1) := by
  let Y : Box d := ⟨a,hd,ha⟩
  have e : segment ℝ (0 : Fin d → ℝ) (fun i => (a i : ℝ)) = Y.diag := Y.diag_segment.symm
  rw [e]
  have he : (if ∀ i j, a i = a j then (1 : Nat) else 0) = Y.delta := by
    unfold delta
    split <;> rename_i h
    · exact (ite_eq_left (show Y.equi from h)).symm
    · exact (ite_eq_right (show ¬ Y.equi from h)).symm
  rw [he]
  exact ⟨Y.families_finite.1, Y.families_finite.2, Y.real_counts⟩

end
end Boxes.Box
