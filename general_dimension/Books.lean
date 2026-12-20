import Words
import Rect
namespace Boxes.Box

variable {d : Nat} (X : Box d) {k w : Nat} {t : Nat × Nat}
def keysB : List (Nat × Nat) := rect 1 1 (X.g-1) (mask d-1)
def outKeys : List (Nat × Nat) := rect 0 (mask d) X.g 1
open Classical in
noncomputable def inKeys : List (Nat × Nat) :=
  rect 1 0 (if X.equi then 0 else X.g) 1
noncomputable def keysA := X.keysB ++ (X.outKeys ++ X.inKeys)

theorem keyB : t ∈ X.keysB ↔ 0 < t.1 ∧ t.1 < X.g ∧ 0 < t.2 ∧ t.2 < mask d := by
  rw [keysB,rect_mem]
  have h := mask_p X.dim
  have p := X.gp
  omega

theorem keyA : t ∈ X.keysA ↔
    t.1 ≤ X.g ∧ t.2 ≤ mask d ∧ (t.1 = 0 → t.2 = mask d) ∧
    (t.1 = X.g → t.2 = 0) ∧ (X.equi → t.2 ≠ 0) := by
  rw [keysA,List.mem_append,List.mem_append,X.keyB,outKeys,inKeys,rect_mem,rect_mem]
  have h := mask_p X.dim
  have p := X.gp
  by_cases e : X.equi
  · rw [ite_eq_left e]
    simp only [e,true_implies]
    omega
  · rw [ite_eq_right e]
    simp only [e,false_implies,and_true]
    omega

theorem includeB (h : t ∈ X.keysB) : t ∈ X.keysA :=
  List.mem_append.mpr (.inl h)

theorem noDupB : X.keysB.Nodup := rect_nodup _ _ _ _

theorem noDupA : X.keysA.Nodup := by
  have hm := mask_p X.dim
  rw [keysA,List.nodup_append,List.nodup_append]
  refine ⟨X.noDupB,⟨rect_nodup _ _ _ _,rect_nodup _ _ _ _,?_⟩,?_⟩
  · intro a ha b hb eq
    subst b
    rw [outKeys,rect_mem] at ha
    rw [inKeys,rect_mem] at hb
    omega
  · intro a ha b hb eq
    subst b
    rw [X.keyB] at ha
    rw [List.mem_append,outKeys,inKeys,rect_mem,rect_mem] at hb
    omega

theorem valid_iff (hk : k ≤ X.g) (hw : w ≤ mask d) :
    X.valid (X.cell k w) ↔ (k = 0 → w = mask d) ∧ (k = X.g → w = 0) := by
  constructor
  · intro hv
    constructor
    · rintro rfl
      apply word_ext hw (Nat.le_refl _)
      intro i
      have h := (hv i).1
      rw [cell,Nat.zero_mul] at h
      rw [bit_m]
      have z := bit_choice w i
      omega
    · rintro rfl
      apply word_ext hw (Nat.zero_le _)
      intro i
      have h := (hv i).2
      rw [cell,X.scaled] at h
      rw [bit_z]
      omega
  · rintro ⟨hz,hg⟩ i
    have h := bit_choice w i
    have p := X.bp i
    constructor
    · by_cases e : k = 0
      · rw [hz e,X.pure_one]; omega
      · have q := Nat.mul_pos (show 0 < k by omega) p
        rw [cell];omega
    · by_cases e : k = X.g
      · rw [hg e,X.pure_zero,e,X.scaled]
        exact Nat.le_refl _
      · have q := Nat.mul_lt_mul_of_pos_right (show k < X.g by omega) p
        rw [X.scaled] at q
        rw [cell]; omega

theorem at_code (hk : k ≤ X.g) (w : Nat) : X.atK (X.cell k w) k := by
  refine ⟨hk,fun i => ?_⟩
  rw [cell]
  have h := bit_choice w i
  omega

theorem inject {u v : Nat × Nat} (hu : u ∈ X.keysA) (hv : v ∈ X.keysA)
    (eq : X.decode u = X.decode v) : u = v := by
  obtain ⟨_,um,_,_,un⟩ := X.keyA.mp hu
  obtain ⟨_,vm,_,_,vn⟩ := X.keyA.mp hv
  have h : u.1 = v.1 := by
    by_cases e : u.1 < v.1
    · obtain ⟨same,_,_,z⟩ := X.overlap e um vm eq
      exact (vn same z).elim
    by_cases f : v.1 < u.1
    · obtain ⟨same,_,_,z⟩ := X.overlap f vm um eq.symm
      exact (un same z).elim
    omega
  refine Prod.ext h (word_ext um vm ?_)
  intro i
  have z := congrFun eq i
  simp only [decode,cell,h] at z
  exact Nat.add_left_cancel z

noncomputable def cellsA := X.keysA.map X.decode
def cellsB := X.keysB.map X.decode

theorem distinctA : X.cellsA.Nodup :=
  inj_nodup _ X.noDupA (fun _ h _ k => X.inject h k)

theorem distinctB : X.cellsB.Nodup :=
  inj_nodup _ X.noDupB (fun _ h _ k => X.inject (X.includeB h) (X.includeB k))

end Boxes.Box
