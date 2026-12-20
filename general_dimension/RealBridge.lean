import RealCore

/-! Rational extrema of the real time interval, even for a contact at a nonvertex. -/
namespace Boxes.Box
noncomputable section
variable {d : Nat} (X : Box d) {c : Vec d}

def times (c : Vec d) : Set ℝ := {t | t ∈ Set.Icc (0 : ℝ) 1 ∧ X.point t ∈ cube c}

theorem ratio_times {n q : Nat} (p : 0 < q) (l : n ≤ q) :
    ratio n q ∈ X.times c ↔ X.hit c n q :=
  (and_iff_right (ratio_mem p l)).trans (X.hit_real p l).symm

theorem time_interval (v : X.valid c) :
    ∃ i j : Fin d, X.times c =
      Set.Icc (ratio (c i - 1) (X.a i)) (ratio (c j) (X.a j)) := by
  let L (i : Fin d) := ratio (c i - 1) (X.a i)
  let U (i : Fin d) := ratio (c i) (X.a i)
  have ne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨X.base, Finset.mem_univ _⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image _ L ne
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image _ U ne
  have bounds (t : ℝ) (r : Fin d) :
      (L r ≤ t ∧ t ≤ U r) ↔
      X.point t r ∈ Set.Icc ((c r : ℝ) - 1) (c r : ℝ) := by
    simp only [L, U, ratio, div_le_iff₀ (X.scale_pos r), le_div_iff₀ (X.scale_pos r),
      Nat.cast_sub (v r).1, Nat.cast_one, Set.mem_Icc, point]
  refine ⟨i,j,?_⟩
  ext t
  change (t ∈ Set.Icc (0 : ℝ) 1 ∧ X.point t ∈ cube c) ↔ L i ≤ t ∧ t ≤ U j
  constructor
  · exact fun h => ⟨((bounds t i).mpr (h.2 i)).1, ((bounds t j).mpr (h.2 j)).2⟩
  · rintro ⟨a,b⟩
    have hL := ratio_mem (X.pos i) (Nat.le_trans (Nat.sub_le (c i) 1) (v i).2)
    have hU := ratio_mem (X.pos j) (v j).2
    refine ⟨⟨hL.1.trans a, b.trans hU.2⟩,fun r => (bounds t r).mp ?_⟩
    exact ⟨(hi r (Finset.mem_univ _)).trans a, b.trans (hj r (Finset.mem_univ _))⟩

/-- Every real contact lies between two rational contacts with positive denominators. -/
theorem sandwich (v : X.valid c) {t : ℝ} (ht : t ∈ X.times c) :
    ∃ n q u w, X.hit c n q ∧ X.hit c u w ∧ ratio n q ≤ t ∧ t ≤ ratio u w := by
  obtain ⟨i,j,e⟩ := X.time_interval v
  rw [e, Set.mem_Icc] at ht
  refine ⟨c i - 1, X.a i, c j, X.a j, ?_, ?_, ht⟩
  · rw [← X.ratio_times (X.pos i) (Nat.le_trans (Nat.sub_le (c i) 1) (v i).2), e]
    exact ⟨le_rfl, ht.1.trans ht.2⟩
  · rw [← X.ratio_times (X.pos j) (v j).2, e]
    exact ⟨ht.1.trans ht.2, le_rfl⟩

theorem nonempty_iff_hit (v : X.valid c) :
    (X.diag ∩ cube c).Nonempty ↔ ∃ n q, X.hit c n q := by
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,h⟩
    obtain ⟨n,q,_,_,hn,_⟩ := X.sandwich v (t := t) ⟨ht,h⟩
    exact ⟨n,q,hn⟩
  · rintro ⟨n,q,h⟩
    obtain ⟨a,b⟩ := (X.ratio_times h.1 h.2.1).mpr h
    exact ⟨_,⟨_,a,rfl⟩,b⟩

/-- Quantification over rational hits is enough even if the comparison time is arbitrary. -/
theorem only_time_iff (v : X.valid c) (s : ℝ) :
    (∀ t ∈ X.times c, t = s) ↔ (∀ n q, X.hit c n q → ratio n q = s) := by
  constructor
  · exact fun h _ _ w => h _ ((X.ratio_times w.1 w.2.1).mpr w)
  · intro h t ht
    obtain ⟨n,q,u,w,h₁,h₂,lo,hi⟩ := X.sandwich v ht
    rw [h n q h₁] at lo
    rw [h u w h₂] at hi
    exact le_antisymm hi lo

theorem single_at_iff (v : X.valid c) {n q : Nat} (hc : X.corner c n q) :
    X.diag ∩ cube c = {X.point (ratio n q)} ↔
      ∀ u w, X.hit c u w → u * q = n * w := by
  have hv := (X.corner_real hc.1 hc.2.1).mp hc
  constructor
  · intro e u w hu
    obtain ⟨ht,h⟩ := (X.ratio_times hu.1 hu.2.1).mpr hu
    have hm : X.point (ratio u w) ∈ X.diag ∩ cube c := ⟨⟨_,ht,rfl⟩,h⟩
    rw [e, Set.mem_singleton_iff] at hm
    exact (ratio_eq hu.1 hc.1).mp (X.point_injective hm)
  · intro h
    have unique := (X.only_time_iff v (ratio n q)).mpr
      (fun u w hu => (ratio_eq hu.1 hc.1).mpr (h u w hu))
    ext x
    constructor
    · rintro ⟨⟨t,ht,rfl⟩,hx⟩
      exact Set.mem_singleton_iff.mpr (congrArg X.point (unique t ⟨ht,hx⟩))
    · rintro (rfl : x = _)
      exact ⟨⟨_,ratio_mem hc.1 hc.2.1,rfl⟩,vertex_mem hv⟩

theorem realA_iff (c : Vec d) : X.realA c ↔ X.A c := by
  constructor
  · rintro ⟨v,_,⟨t,_,rfl⟩,h⟩
    obtain ⟨n,q,hc,_⟩ := X.rational_vertex v h
    exact ⟨v,n,q,hc⟩
  · rintro ⟨v,n,q,h⟩
    exact ⟨v,_,⟨_,ratio_mem h.1 h.2.1,rfl⟩,(X.corner_real h.1 h.2.1).mp h⟩

theorem realB_iff (c : Vec d) : X.realB c ↔ X.B c := by
  constructor
  · rintro ⟨v,x,hv,e⟩
    have hx : x ∈ X.diag ∩ cube c := e.symm ▸ Set.mem_singleton x
    obtain ⟨t,_,rfl⟩ := hx.1
    obtain ⟨n,q,hc,rfl⟩ := X.rational_vertex v hv
    exact ⟨v,n,q,hc,(X.single_at_iff v hc).mp e⟩
  · rintro ⟨v,n,q,h,h'⟩
    exact ⟨v,_,(X.corner_real h.1 h.2.1).mp h,(X.single_at_iff v h).mpr h'⟩

end
end Boxes.Box
