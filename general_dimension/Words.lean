import Singleton

namespace Boxes
def bit (w i : Nat) := if w.testBit i then 1 else 0
def mask (d : Nat) := 2^d - 1
variable {d u w : Nat}

theorem mask_p (h : 0 < d) : 0 < mask d := by
  have h2 : 2^1 ≤ 2^d := Nat.pow_le_pow_right (by decide) h
  unfold mask
  omega

theorem bit_choice (w i : Nat) : bit w i = 0 ∨ bit w i = 1 := by
  unfold bit
  split <;> simp

theorem bit_z (i : Nat) : bit 0 i = 0 := by simp [bit,Nat.zero_testBit]
theorem bit_m (i : Fin d) : bit (mask d) i = 1 := by
  simp [bit,mask,Nat.testBit_two_pow_sub_one,i.isLt]

theorem above_mask {i : Nat} (h : w ≤ mask d) (hi : d ≤ i) : w.testBit i = false := by
  have p := Nat.two_pow_pos d
  unfold mask at h
  have e := Nat.pow_le_pow_right (by decide : 2 > 0) hi
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (show w < 2^i by omega)]
  decide

theorem word_ext (hu : u ≤ mask d) (hw : w ≤ mask d)
    (h : ∀ i : Fin d, bit u i = bit w i) : u = w := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases e : i < d
  · have v : bit u i = bit w i := h ⟨i,e⟩
    cases h1 : u.testBit i <;> cases h2 : w.testBit i <;> simp_all [bit]
  · rw [above_mask hu (Nat.le_of_not_lt e),above_mask hw (Nat.le_of_not_lt e)]

theorem pack (d : Nat) (f : Nat → Nat) (h : ∀ i, f i = 0 ∨ f i = 1) :
    ∃ w, w ≤ mask d ∧ ∀ i : Fin d, bit w i = f i := by
  induction d generalizing f with
  | zero => exact ⟨0,Nat.zero_le _,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨w,hw,e⟩ := ih (fun i => f (i+1)) (fun i => h _)
    have z := h 0
    refine ⟨2*w+f 0,?_,?_⟩
    · unfold mask at *
      rw [Nat.pow_succ]
      have p := Nat.two_pow_pos n
      omega
    · rintro ⟨i,hi⟩
      change bit _ i = f i
      cases i with
      | zero =>
        rcases z with zz|zz <;> simp [bit,Nat.testBit_zero,zz]
      | succ i =>
        have eq : (2*w+f 0)/2 = w := by omega
        unfold bit
        rw [Nat.testBit_succ,eq]
        exact e ⟨i,by omega⟩

namespace Box
variable (X : Box d) {k l : Nat} {c : Vec d}

def cell (k w : Nat) : Vec d := fun i => k * X.b i + bit w i
def decode (t : Nat × Nat) := X.cell t.1 t.2

theorem pure_zero (k : Nat) (i : Fin d) : X.cell k 0 i = k * X.b i := by
  simp [cell,bit_z]
theorem pure_one (k : Nat) (i : Fin d) : X.cell k (mask d) i = k * X.b i + 1 := by
  simp [cell,bit_m]

theorem encode (h : X.atK c k) : ∃ w, w ≤ mask d ∧ X.cell k w = c := by
  let f := fun n => if hi : n < d then
      if c ⟨n,hi⟩ = k * X.b ⟨n,hi⟩ then 0 else 1
    else 0
  have hf : ∀ i, f i = 0 ∨ f i = 1 := by
    intro i
    unfold f
    split
    · split <;> simp
    · simp
  obtain ⟨w,hw,he⟩ := pack d f hf
  refine ⟨w,hw,?_⟩
  funext i
  rw [cell,he]
  simp only [f,dite_eq_left i.isLt]
  change k * X.b i + (if c i = k * X.b i then 0 else 1) = c i
  have y := h.2 i
  split <;> omega

theorem mixed_word (hw : w ≤ mask d) :
    X.mixed (X.cell k w) k ↔ 0 < w ∧ w < mask d := by
  constructor
  · rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    have hn : w ≠ 0 := by
      rintro rfl
      rw [X.pure_zero] at hj
      omega
    have hm : w ≠ mask d := by
      rintro rfl
      rw [X.pure_one] at hi
      omega
    omega
  · rintro ⟨p,r⟩
    constructor
    · apply Classical.byContradiction
      intro no
      apply Nat.ne_of_lt r
      apply word_ext hw (Nat.le_refl _)
      intro i
      rw [bit_m]
      exact (bit_choice _ _).resolve_left (fun e => no ⟨i,by rw [cell,e,Nat.add_zero]⟩)
    · apply Classical.byContradiction
      intro no
      apply Nat.ne_of_gt p
      apply word_ext hw (Nat.zero_le _)
      intro i
      rw [bit_z]
      exact (bit_choice _ _).resolve_right (fun e => no ⟨i,by rw [cell,e]⟩)

theorem overlap (lt : k < l) (hu : u ≤ mask d) (hw : w ≤ mask d)
    (eq : X.cell k u = X.cell l w) :
    X.equi ∧ l = k+1 ∧ u = mask d ∧ w = 0 := by
  have f (i : Fin d) : l = k+1 ∧ X.b i = 1 ∧ bit u i = 1 ∧ bit w i = 0 := by
    have e := congrFun eq i
    simp only [cell] at e
    have a := bit_choice u i
    have b' := bit_choice w i
    have s := Nat.mul_le_mul_right (X.b i) lt
    rw [Nat.succ_mul] at s
    have p := X.bp i
    have t : X.b i = 1 := by omega
    rw [t,Nat.mul_one,Nat.mul_one] at e
    omega
  refine ⟨X.equi_iff.mpr (fun i => (f i).2.1),(f X.base).1,?_,?_⟩
  · apply word_ext hu (Nat.le_refl _)
    exact fun i => (f i).2.2.1.trans (bit_m i).symm
  · apply word_ext hw (Nat.zero_le _)
    exact fun i => (f i).2.2.2.trans (bit_z _).symm

theorem collision (e : X.equi) (k : Nat) : X.cell k (mask d) = X.cell (k+1) 0 := by
  funext i
  rw [X.pure_one,X.pure_zero,X.equi_iff.mp e i,Nat.mul_one,Nat.mul_one]

end Box
end Boxes
