import Count
import OAInput

/-!
Per-cell comparison with the independently written input module.
OAInput.lean is that module, unchanged.
The two enumerations need not put cells in the same order.
-/

namespace Boxes.Box

variable {d : Nat} (X : Box d) (c : Vec d)

theorem oa_width : CubeDiagonal.width X.a = X.g := by
  have dvd (q : Nat) : q ∣ X.g ↔ ∀ i, q ∣ X.a i := by
    simpa using time_iff X.a 1 q
  exact Nat.dvd_antisymm ((dvd _).mpr (CubeDiagonal.width_iff.mp (Nat.dvd_refl _)))
    (CubeDiagonal.width_iff.mpr ((dvd _).mp (Nat.dvd_refl _)))

theorem oa_step : CubeDiagonal.step X.a = X.b := by
  funext i
  unfold CubeDiagonal.step
  rw [X.oa_width]
  rfl

theorem oa_equal : CubeDiagonal.equalSides X.a ↔ X.equi := Iff.rfl

theorem oa_hit (u v : Nat) :
    X.hit c u v ↔ CubeDiagonal.hits X.a c u v := by
  unfold hit CubeDiagonal.hits
  simp only [Nat.mul_comm v]

theorem oa_corner (n q : Nat) (hq : 0 < q) (hn : n ≤ q) :
    X.corner c n q ↔
      ∃ x, (∀ i, n * X.a i = x i * q) ∧ CubeDiagonal.corner c x := by
  constructor
  · intro h
    obtain ⟨k,he,_,hc⟩ := X.corner_index h
    refine ⟨fun i => k * X.b i, ?_, ?_⟩
    · intro i
      rw [← X.scaled i, ← Nat.mul_assoc, he, Nat.mul_assoc, Nat.mul_comm q]
    · intro i
      exact (hc i).imp Eq.symm Eq.symm
  · rintro ⟨x,hx,hc⟩
    refine ⟨hq,hn,fun i => ?_⟩
    rcases hc i with he | he
    · exact Or.inl (by rw [hx i,he,Nat.mul_comm q])
    · exact Or.inr (by rw [hx i,← Nat.succ_mul,Nat.succ_eq_add_one,he,Nat.mul_comm q])

theorem oa_only_at {x : Vec d} {n q : Nat} (hq : 0 < q)
    (hx : ∀ i, n * X.a i = x i * q) :
    (∀ u v, X.hit c u v → u*q = n*v) ↔ CubeDiagonal.onlyAt X.a c x := by
  have cancel (u v : Nat) (i : Fin d) :
      u*q = n*v ↔ u*X.a i = x i*v := by
    have switch : n*v*X.a i = x i*v*q := by
      rw [Nat.mul_right_comm n, hx i, Nat.mul_right_comm (x i)]
    constructor
    · intro h
      apply Nat.mul_right_cancel hq
      rw [Nat.mul_right_comm u, h, switch]
    · intro h
      apply Nat.mul_right_cancel (X.pos i)
      rw [Nat.mul_right_comm u,h,switch]
  constructor
  · exact fun h u v hv i => (cancel u v i).mp (h u v ((X.oa_hit c u v).mpr hv))
  · exact fun h u v hv =>
      (cancel u v X.base).mpr (h u v ((X.oa_hit c u v).mp hv) X.base)

theorem oa_A : X.A c ↔ CubeDiagonal.A X.a c := by
  constructor
  · rintro ⟨hc,n,q,h⟩
    obtain ⟨x,hx,hv⟩ := (X.oa_corner c n q h.1 h.2.1).mp h
    exact ⟨hc,x,⟨n,q,h.1,h.2.1,hx⟩,hv⟩
  · rintro ⟨hc,x,⟨n,q,hq,hn,hx⟩,hv⟩
    exact ⟨hc,n,q,(X.oa_corner c n q hq hn).mpr ⟨x,hx,hv⟩⟩

theorem oa_B : X.B c ↔ CubeDiagonal.B X.a c := by
  constructor
  · rintro ⟨hc,n,q,h,ho⟩
    obtain ⟨x,hx,hv⟩ := (X.oa_corner c n q h.1 h.2.1).mp h
    exact ⟨hc,x,⟨n,q,h.1,h.2.1,hx⟩,hv,(X.oa_only_at c h.1 hx).mp ho⟩
  · rintro ⟨hc,x,⟨n,q,hq,hn,hx⟩,hv,ho⟩
    exact ⟨hc,n,q,(X.oa_corner c n q hq hn).mpr ⟨x,hx,hv⟩,
      (X.oa_only_at c hq hx).mpr ho⟩

theorem oa_lists :
    (c ∈ X.cellsA ↔ c ∈ CubeDiagonal.listA (CubeDiagonal.step X.a) (CubeDiagonal.width X.a)) ∧
    (c ∈ X.cellsB ↔ c ∈ CubeDiagonal.listB (CubeDiagonal.step X.a) (CubeDiagonal.width X.a)) := by
  letI : NeZero d := ⟨Nat.ne_of_gt X.dim⟩
  exact ⟨(X.exactA c).trans ((X.oa_A c).trans (CubeDiagonal.character_A X.pos).symm),
    (X.exactB c).trans ((X.oa_B c).trans (CubeDiagonal.character_B X.pos).symm)⟩

end Boxes.Box
