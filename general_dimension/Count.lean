import Books

namespace Boxes.Box
variable {d : Nat} (X : Box d) (c : Vec d)

theorem exactA : c ∈ X.cellsA ↔ X.A c := by
  rw [cellsA,List.mem_map,X.A_iff]
  constructor
  · rintro ⟨⟨k,w⟩,h,rfl⟩
    obtain ⟨hk,hw,hz,hg,_⟩ := X.keyA.mp h
    exact ⟨(X.valid_iff hk hw).mpr ⟨hz,hg⟩, k, X.at_code hk w⟩
  · rintro ⟨v,k,h⟩
    obtain ⟨w,hw,rfl⟩ := X.encode h
    obtain ⟨hz,hg⟩ := (X.valid_iff h.1 hw).mp v
    by_cases bad : X.equi ∧ w = 0
    · obtain ⟨same,rfl⟩ := bad
      have p := mask_p X.dim
      have hkl := h.1
      have hn : k ≠ 0 := fun e => (Nat.ne_of_gt p) (hz e).symm
      refine ⟨(k-1,mask d),X.keyA.mpr ?_,?_⟩
      · simp only
        exact ⟨by omega,Nat.le_refl _,fun _ => trivial,fun e => by omega,fun _ => Nat.ne_of_gt p⟩
      · change X.cell (k-1) (mask d) = X.cell k 0
        rw [X.collision same,show k-1+1=k by omega]
    · exact ⟨(k,w),X.keyA.mpr ⟨h.1,hw,hz,hg,fun t e => bad ⟨t,e⟩⟩,rfl⟩

theorem exactB : c ∈ X.cellsB ↔ X.B c := by
  rw [cellsB,List.mem_map,X.B_iff]
  constructor
  · rintro ⟨⟨k,w⟩,h,rfl⟩
    obtain ⟨hk,hw,hz,hg,_⟩ := X.keyA.mp (X.includeB h)
    obtain ⟨_,_,a,b⟩ := X.keyB.mp h
    exact ⟨(X.valid_iff hk hw).mpr ⟨hz,hg⟩, k, X.at_code hk w,(X.mixed_word hw).mpr ⟨a,b⟩⟩
  · rintro ⟨v,k,h,t⟩
    obtain ⟨w,hw,rfl⟩ := X.encode h
    obtain ⟨hz,hg⟩ := (X.valid_iff h.1 hw).mp v
    obtain ⟨a,b⟩ := (X.mixed_word hw).mp t
    have hkl := h.1
    refine ⟨(k,w), X.keyB.mpr ?_, rfl⟩
    simp only
    omega

theorem countB :
    X.cellsB.length = (2^d-2)*(X.g-1) := by
  rw [cellsB,List.length_map,keysB,rect_len,mask,Nat.sub_sub,Nat.mul_comm]

open Classical in
theorem split_count :
    X.cellsA.length = X.cellsB.length + X.g + (if X.equi then 0 else X.g) := by
  simp only [cellsA,keysA,cellsB,List.length_map,List.length_append,
    outKeys,inKeys,rect_len,Nat.mul_one,Nat.add_assoc]

open Classical in
theorem countA :
    X.cellsA.length = 2 + 2^d * (X.g-1) - (if X.equi then X.g else 0) := by
  have t : 2 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0 < 2) X.dim
  have p := X.gp
  have expand : 2^d * (X.g-1) = (2^d-2)*(X.g-1)+2*(X.g-1) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel t]
  rw [X.split_count,X.countB,expand]
  by_cases e : X.equi
  · rw [ite_eq_left e,ite_eq_left e]
    omega
  · rw [ite_eq_right e,ite_eq_right e]
    omega

/-- Cardinality witnessed by a duplicate-free and exhaustive list. -/
def HasCount {α : Type} (P : α → Prop) (n : Nat) : Prop :=
  ∃ l : List α, l.Nodup ∧ (∀ x, x ∈ l ↔ P x) ∧ l.length = n

open Classical in
theorem diagonal_counts :
    HasCount X.A (2 + 2^d * (X.g-1) - (if X.equi then X.g else 0)) ∧
    HasCount X.B ((2^d-2)*(X.g-1)) :=
  ⟨⟨X.cellsA,X.distinctA,X.exactA,X.countA⟩,⟨X.cellsB,X.distinctB,X.exactB,X.countB⟩⟩

end Boxes.Box
