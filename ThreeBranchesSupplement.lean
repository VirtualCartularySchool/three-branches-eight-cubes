import Std
set_option warningAsError true

/-!
# Cubes passed through by the space diagonal, and the number of branches

Lean file for section 8 of *Three Branches and Eight Cubes*.  A box of `ℓ × m × n` unit cubes
is cut by its space diagonal from `(0,0,0)` to `(ℓ,m,n)`.

Time is measured with the common denominator `ℓ*m*n`: at the integer time `t`
the diagonal is at the point with coordinates
`t / (m*n)`, `t / (ℓ*n)`, `t / (ℓ*m)`.
So the plane `x = i` is met at time `i * (m*n)`, the plane `y = j` at time
`j * (ℓ*n)` and the plane `z = k` at time `k * (ℓ*m)`.

Parts of this file.
* part 0  finite sums and counting of unit cubes;
* part 1  one direction at a time, and greatest common divisors;
* part 2  the model: entry time, exit time, `Through`, `Touch`;
* part 3  the model agrees with points of the diagonal at rational times;
* part 4  the cubes that meet at one point of the diagonal (2, 4 or 8 cubes);
* part 5  the three circles and the count of cubes passed through;
* part 6  the count of cubes touched at a single point;
* part 7  places of the Venn diagram and the number of crossing directions;
* part 8  examples.

Only `Std` is imported.  The link to the declarations of the paper's own Lean file
is in the separate file `ThreeBranchesSupplementBridge.lean`.
-/

namespace ThreeBranches.Supplement

/-! ## 0. Finite sums -/

/-- `sumTo n f = f 0 + f 1 + ⋯ + f (n-1)`. -/
def sumTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

theorem sumTo_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumTo n f = sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumTo]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumTo_zero (n : Nat) : sumTo n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo, ih]

theorem sumTo_add (n : Nat) (f g : Nat → Nat) :
    sumTo n (fun i => f i + g i) = sumTo n f + sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo, ih]; omega

theorem sumTo_mul_left (c n : Nat) (f : Nat → Nat) :
    sumTo n (fun i => c * f i) = c * sumTo n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo, ih, Nat.mul_add]

theorem sumTo_mul_right (c n : Nat) (f : Nat → Nat) :
    sumTo n (fun i => f i * c) = sumTo n f * c := by
  induction n with
  | zero => simp only [sumTo, Nat.zero_mul]
  | succ n ih => simp only [sumTo, ih, Nat.add_mul]

theorem sumTo_one (n : Nat) : sumTo n (fun _ => 1) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo, ih]

theorem sumTo_comm (n m : Nat) (f : Nat → Nat → Nat) :
    sumTo n (fun i => sumTo m (fun j => f i j)) =
      sumTo m (fun j => sumTo n (fun i => f i j)) := by
  induction n with
  | zero => simp only [sumTo, sumTo_zero]
  | succ n ih =>
    simp only [sumTo]
    rw [ih, sumTo_add]

/-- A double sum of products is the product of the sums. -/
theorem sumTo_prod (m n : Nat) (f g : Nat → Nat) :
    sumTo m (fun j => sumTo n (fun k => f j * g k)) = sumTo m f * sumTo n g := by
  have h : ∀ j, sumTo n (fun k => f j * g k) = f j * sumTo n g :=
    fun j => sumTo_mul_left _ _ _
  simp only [h, sumTo_mul_right]

/-! ### Indicators -/

theorem ite_congr_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    (if p then 1 else 0 : Nat) = if q then 1 else 0 := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (h.mp hp)]
  · rw [ite_eq_right hp, ite_eq_right (fun hq => hp (h.mpr hq))]

theorem ite_and_mul (p q : Prop) [Decidable p] [Decidable q] :
    (if p ∧ q then 1 else 0 : Nat) = (if p then 1 else 0) * (if q then 1 else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-- A double sum of indicators of `p j ∧ q k` factors. -/
theorem sumTo_sumTo_and (m n : Nat) (p q : Nat → Prop) [DecidablePred p] [DecidablePred q] :
    sumTo m (fun j => sumTo n (fun k => if p j ∧ q k then 1 else 0)) =
      sumTo m (fun j => if p j then 1 else 0) * sumTo n (fun k => if q k then 1 else 0) := by
  rw [← sumTo_prod]
  exact sumTo_congr fun j _ => sumTo_congr fun k _ => ite_and_mul _ _

/-! ### Sums over the unit cubes of a box -/

/-- Sum of `f i j k` over `i < ℓ`, `j < m`, `k < n`. -/
def sum3 (ℓ m n : Nat) (f : Nat → Nat → Nat → Nat) : Nat :=
  sumTo ℓ fun i => sumTo m fun j => sumTo n fun k => f i j k

/-- Number of unit cubes `(i,j,k)` of the box, `i < ℓ`, `j < m`, `k < n`, with property `P`. -/
def count3 (ℓ m n : Nat) (P : Nat → Nat → Nat → Prop) [∀ i j k, Decidable (P i j k)] : Nat :=
  sum3 ℓ m n fun i j k => if P i j k then 1 else 0

theorem sum3_congr {ℓ m n : Nat} {f g : Nat → Nat → Nat → Nat}
    (h : ∀ i j k, i < ℓ → j < m → k < n → f i j k = g i j k) :
    sum3 ℓ m n f = sum3 ℓ m n g :=
  sumTo_congr fun i hi => sumTo_congr fun j hj => sumTo_congr fun k hk => h i j k hi hj hk

theorem sum3_add (ℓ m n : Nat) (f g : Nat → Nat → Nat → Nat) :
    sum3 ℓ m n (fun i j k => f i j k + g i j k) = sum3 ℓ m n f + sum3 ℓ m n g := by
  simp only [sum3, sumTo_add]

theorem count3_congr {ℓ m n : Nat} {P Q : Nat → Nat → Nat → Prop}
    [∀ i j k, Decidable (P i j k)] [∀ i j k, Decidable (Q i j k)]
    (h : ∀ i j k, i < ℓ → j < m → k < n → (P i j k ↔ Q i j k)) :
    count3 ℓ m n P = count3 ℓ m n Q :=
  sum3_congr fun i j k hi hj hk => ite_congr_iff (h i j k hi hj hk)

theorem sum3_swap12 (ℓ m n : Nat) (f : Nat → Nat → Nat → Nat) :
    sum3 ℓ m n f = sum3 m ℓ n (fun j i k => f i j k) :=
  sumTo_comm ℓ m _

theorem sum3_swap23 (ℓ m n : Nat) (f : Nat → Nat → Nat → Nat) :
    sum3 ℓ m n f = sum3 ℓ n m (fun i k j => f i j k) :=
  sumTo_congr fun _ _ => sumTo_comm m n _

theorem count3_swap12 (ℓ m n : Nat) (P : Nat → Nat → Nat → Prop)
    [∀ i j k, Decidable (P i j k)] :
    count3 ℓ m n P = count3 m ℓ n (fun j i k => P i j k) :=
  sum3_swap12 ℓ m n _

theorem count3_swap23 (ℓ m n : Nat) (P : Nat → Nat → Nat → Prop)
    [∀ i j k, Decidable (P i j k)] :
    count3 ℓ m n P = count3 ℓ n m (fun i k j => P i j k) :=
  sum3_swap23 ℓ m n _

/-- Cyclic change of the order of summation: `(i,j,k) ↦ (j,k,i)`. -/
theorem count3_rot (ℓ m n : Nat) (P : Nat → Nat → Nat → Prop)
    [∀ i j k, Decidable (P i j k)] :
    count3 ℓ m n P = count3 m n ℓ (fun j k i => P i j k) := by
  rw [count3_swap12, count3_swap23]

/-- Cyclic change of the order of summation: `(i,j,k) ↦ (k,i,j)`. -/
theorem count3_rot' (ℓ m n : Nat) (P : Nat → Nat → Nat → Prop)
    [∀ i j k, Decidable (P i j k)] :
    count3 ℓ m n P = count3 n ℓ m (fun k i j => P i j k) := by
  rw [count3_swap23, count3_swap12]

/-- Reversal of the order of summation: `(i,j,k) ↦ (k,j,i)`. -/
theorem count3_rev (ℓ m n : Nat) (P : Nat → Nat → Nat → Prop)
    [∀ i j k, Decidable (P i j k)] :
    count3 ℓ m n P = count3 n m ℓ (fun k j i => P i j k) := by
  rw [count3_swap12, count3_swap23, count3_swap12]

/-- A triple sum of indicators of `p i ∧ q j ∧ r k` factors. -/
theorem count3_prod (ℓ m n : Nat) (p q r : Nat → Prop)
    [DecidablePred p] [DecidablePred q] [DecidablePred r] :
    count3 ℓ m n (fun i j k => p i ∧ q j ∧ r k) =
      sumTo ℓ (fun i => if p i then 1 else 0) * (sumTo m (fun j => if q j then 1 else 0) *
        sumTo n (fun k => if r k then 1 else 0)) := by
  have h : ∀ i, sumTo m (fun j => sumTo n (fun k => if p i ∧ q j ∧ r k then 1 else 0)) =
      (if p i then 1 else 0) * (sumTo m (fun j => if q j then 1 else 0) *
        sumTo n (fun k => if r k then 1 else 0)) := by
    intro i
    rw [← sumTo_sumTo_and, ← sumTo_mul_left]
    refine sumTo_congr fun j _ => ?_
    rw [← sumTo_mul_left]
    exact sumTo_congr fun k _ => ite_and_mul _ _
  simp only [count3, sum3, h, sumTo_mul_right]

/-! ## 1. One direction at a time -/

/-- No multiple of `w` lies strictly between `m*w` and `m*w + w`. -/
theorem no_multiple_between {w m τ : Nat} (hd : w ∣ τ) (h1 : m * w < τ)
    (h2 : τ < m * w + w) : False := by
  obtain ⟨s, rfl⟩ := hd
  rw [Nat.mul_comm w s] at h1 h2
  have h1' : m < s := Nat.lt_of_mul_lt_mul_right h1
  have h2' : s < m + 1 := by
    apply Nat.lt_of_mul_lt_mul_right (a := w)
    rw [Nat.add_one_mul]
    exact h2
  omega

/-- The cube just before time `τ`: exactly one `j < m` has `j*w < τ ≤ j*w + w`,
if `0 < τ ≤ m*w`. -/
theorem sum_lower (w m τ : Nat) :
    sumTo m (fun j => if j * w < τ ∧ τ ≤ j * w + w then 1 else 0) =
      if 0 < τ ∧ τ ≤ m * w then 1 else 0 := by
  induction m with
  | zero =>
    simp only [sumTo, Nat.zero_mul]
    repeat' split
    all_goals omega
  | succ m ih =>
    simp only [sumTo, ih, Nat.add_one_mul]
    repeat' split
    all_goals omega

/-- The cube just after time `τ`: exactly one `j < m` has `j*w ≤ τ < j*w + w`,
if `τ < m*w`. -/
theorem sum_upper (w m τ : Nat) :
    sumTo m (fun j => if j * w ≤ τ ∧ τ < j * w + w then 1 else 0) =
      if τ < m * w then 1 else 0 := by
  induction m with
  | zero =>
    simp only [sumTo, Nat.zero_mul]
    repeat' split
    all_goals omega
  | succ m ih =>
    simp only [sumTo, ih, Nat.add_one_mul]
    repeat' split
    all_goals omega

/-- A grid plane `j*w = τ` with `j < m` exists exactly when `w ∣ τ` and `τ < m*w`. -/
theorem sum_eq0 {w : Nat} (hw : 0 < w) (m τ : Nat) :
    sumTo m (fun j => if j * w = τ then 1 else 0) =
      if w ∣ τ ∧ τ < m * w then 1 else 0 := by
  induction m with
  | zero =>
    have h : ¬ (w ∣ τ ∧ τ < 0 * w) := fun h => by omega
    rw [ite_eq_right h]
    rfl
  | succ m ih =>
    simp only [sumTo, ih, Nat.add_one_mul]
    by_cases hm : m * w = τ
    · have hd : w ∣ τ := hm ▸ Nat.dvd_mul_left w m
      have h1 : ¬ (w ∣ τ ∧ τ < m * w) := fun h => by omega
      have h2 : w ∣ τ ∧ τ < m * w + w := ⟨hd, by omega⟩
      rw [ite_eq_right h1, ite_eq_left hm, ite_eq_left h2]
    · rw [ite_eq_right hm, Nat.add_zero]
      apply ite_congr_iff
      constructor
      · rintro ⟨hd, h⟩
        exact ⟨hd, by omega⟩
      · rintro ⟨hd, h⟩
        refine ⟨hd, ?_⟩
        rcases Nat.lt_or_ge τ (m * w) with h' | h'
        · exact h'
        · exact (no_multiple_between hd (by omega) h).elim

/-- A grid plane `j*w + w = τ` with `j < m` exists exactly when `w ∣ τ` and `0 < τ ≤ m*w`. -/
theorem sum_eq1 {w : Nat} (hw : 0 < w) (m τ : Nat) :
    sumTo m (fun j => if j * w + w = τ then 1 else 0) =
      if w ∣ τ ∧ 0 < τ ∧ τ ≤ m * w then 1 else 0 := by
  induction m with
  | zero =>
    have h : ¬ (w ∣ τ ∧ 0 < τ ∧ τ ≤ 0 * w) := fun h => by omega
    rw [ite_eq_right h]
    rfl
  | succ m ih =>
    simp only [sumTo, ih, Nat.add_one_mul]
    by_cases hm : m * w + w = τ
    · have hd : w ∣ τ := by
        rw [← hm, ← Nat.add_one_mul]
        exact Nat.dvd_mul_left w (m + 1)
      have h1 : ¬ (w ∣ τ ∧ 0 < τ ∧ τ ≤ m * w) := fun h => by omega
      have h2 : w ∣ τ ∧ 0 < τ ∧ τ ≤ m * w + w := ⟨hd, by omega, by omega⟩
      rw [ite_eq_right h1, ite_eq_left hm, ite_eq_left h2]
    · rw [ite_eq_right hm, Nat.add_zero]
      apply ite_congr_iff
      constructor
      · rintro ⟨hd, h0, h⟩
        exact ⟨hd, h0, by omega⟩
      · rintro ⟨hd, h0, h⟩
        refine ⟨hd, h0, ?_⟩
        rcases Nat.lt_or_ge (m * w) τ with h' | h'
        · exact (no_multiple_between hd h' (by omega)).elim
        · exact h'

/-- Among `1, 2, …, N` exactly `N / p` numbers are multiples of `p`. -/
theorem sum_dvd (p N : Nat) : sumTo N (fun i => if p ∣ i + 1 then 1 else 0) = N / p := by
  induction N with
  | zero => simp only [sumTo, Nat.zero_div]
  | succ N ih => simp only [sumTo, ih, Nat.succ_div]

/-! ### Greatest common divisors -/

/-- `d ∣ x * e` exactly when `d / gcd d e ∣ x`. -/
theorem dvd_mul_iff_div_gcd {d : Nat} (hd : 0 < d) (e x : Nat) :
    d ∣ x * e ↔ d / Nat.gcd d e ∣ x := by
  have hg : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left e hd
  have hcop := Nat.coprime_div_gcd_div_gcd hg
  obtain ⟨p, hp⟩ := Nat.gcd_dvd_left d e
  obtain ⟨q, hq⟩ := Nat.gcd_dvd_right d e
  rw [Nat.div_eq_of_eq_mul_right hg hp, Nat.div_eq_of_eq_mul_right hg hq] at hcop
  rw [Nat.div_eq_of_eq_mul_right hg hp]
  generalize Nat.gcd d e = g at hg hp hq
  subst hp hq
  constructor
  · intro h
    have h' : g * p ∣ g * (x * q) := by
      rw [show g * (x * q) = x * (g * q) by ac_rfl]
      exact h
    exact hcop.dvd_of_dvd_mul_right ((Nat.mul_dvd_mul_iff_left hg).mp h')
  · intro h
    rw [show x * (g * q) = g * (x * q) by ac_rfl]
    exact (Nat.mul_dvd_mul_iff_left hg).mpr (Nat.dvd_trans h (Nat.dvd_mul_right x q))

/-- If `d1*w1 = d2*w2`, then `w2 ∣ x*w1` exactly when `d1 ∣ x*d2`. -/
theorem dvd_weight_iff {d1 d2 w1 w2 : Nat} (hw1 : 0 < w1) (hd2 : 0 < d2)
    (hL : d1 * w1 = d2 * w2) (x : Nat) : w2 ∣ x * w1 ↔ d1 ∣ x * d2 := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s, Nat.eq_of_mul_eq_mul_right hw1 ?_⟩
    calc x * d2 * w1 = x * w1 * d2 := by ac_rfl
      _ = w2 * s * d2 := by rw [hs]
      _ = d2 * w2 * s := by ac_rfl
      _ = d1 * w1 * s := by rw [hL]
      _ = d1 * s * w1 := by ac_rfl
  · rintro ⟨s, hs⟩
    refine ⟨s, Nat.eq_of_mul_eq_mul_right hd2 ?_⟩
    calc x * w1 * d2 = x * d2 * w1 := by ac_rfl
      _ = d1 * s * w1 := by rw [hs]
      _ = d1 * w1 * s := by ac_rfl
      _ = d2 * w2 * s := by rw [hL]
      _ = w2 * s * d2 := by ac_rfl

/-- Among `i + 1 = 1, …, d`, exactly `gcd d e` values satisfy `d ∣ (i+1) * e`. -/
theorem sum_anchor_dvd {d : Nat} (hd : 0 < d) (e : Nat) :
    sumTo d (fun i => if d ∣ (i + 1) * e then 1 else 0) = Nat.gcd d e := by
  have h : ∀ i, (if d ∣ (i + 1) * e then 1 else 0 : Nat) =
      if d / Nat.gcd d e ∣ i + 1 then 1 else 0 :=
    fun i => ite_congr_iff (dvd_mul_iff_div_gcd hd e (i + 1))
  simp only [h, sum_dvd]
  exact Nat.div_div_self (Nat.gcd_dvd_left d e) (Nat.ne_of_gt hd)

/-- The same count without the last value `i + 1 = d`. -/
theorem sum_anchor_dvd_open {d : Nat} (hd : 0 < d) (e : Nat) :
    sumTo d (fun i => if d ∣ (i + 1) * e ∧ i + 1 < d then 1 else 0) + 1 = Nat.gcd d e := by
  rw [← sum_anchor_dvd hd e]
  obtain ⟨N, rfl⟩ : ∃ N, d = N + 1 := ⟨d - 1, by omega⟩
  have hlast : (if N + 1 ∣ (N + 1) * e ∧ N + 1 < N + 1 then 1 else 0 : Nat) = 0 :=
    ite_eq_right (fun h => by omega)
  have hlast' : (if N + 1 ∣ (N + 1) * e then 1 else 0 : Nat) = 1 :=
    ite_eq_left (Nat.dvd_mul_right _ _)
  have hrest : sumTo N (fun i => if N + 1 ∣ (i + 1) * e ∧ i + 1 < N + 1 then 1 else 0) =
      sumTo N (fun i => if N + 1 ∣ (i + 1) * e then 1 else 0) :=
    sumTo_congr fun i hi => ite_congr_iff ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩
  simp only [sumTo, hlast, hlast', hrest, Nat.add_zero]

/-! ### Counting cubes from an anchor direction

Three directions have `d1, d2, d3` layers and time steps `w1, w2, w3`, with one
total time `d1*w1 = d2*w2 = d3*w3`.  The anchor is the first direction:
`i*w1 + w1` is the time at which the diagonal reaches the far face of layer `i`. -/

section Anchor

variable {d1 d2 d3 w1 w2 w3 : Nat}

theorem anchor_le {i : Nat} (hi : i < d1) : i * w1 + w1 ≤ d1 * w1 := by
  rw [← Nat.add_one_mul]
  exact Nat.mul_le_mul_right w1 hi

theorem anchor_lt_iff (hw1 : 0 < w1) (i : Nat) : i * w1 + w1 < d1 * w1 ↔ i + 1 < d1 := by
  rw [← Nat.add_one_mul]
  exact Nat.mul_lt_mul_right hw1

theorem pos_of_total (hd1 : 0 < d1) (hw1 : 0 < w1) (h12 : d1 * w1 = d2 * w2) : 0 < d2 := by
  rcases Nat.eq_zero_or_pos d2 with h | h
  · subst h
    have := Nat.mul_pos hd1 hw1
    omega
  · exact h

theorem anchor_dvd_iff (hd1 : 0 < d1) (hw1 : 0 < w1) (h12 : d1 * w1 = d2 * w2) (i : Nat) :
    w2 ∣ i * w1 + w1 ↔ d1 ∣ (i + 1) * d2 := by
  rw [← Nat.add_one_mul]
  exact dvd_weight_iff hw1 (pos_of_total hd1 hw1 h12) h12 (i + 1)

theorem fac_lower (hw1 : 0 < w1) {d w : Nat} (h : d1 * w1 = d * w) {i : Nat} (hi : i < d1) :
    sumTo d (fun k => if k * w < i * w1 + w1 ∧ i * w1 + w1 ≤ k * w + w then 1 else 0) = 1 := by
  have hle := anchor_le (w1 := w1) hi
  have hτ : 0 < i * w1 + w1 ∧ i * w1 + w1 ≤ d * w := ⟨by omega, by omega⟩
  rw [sum_lower, ite_eq_left hτ]

theorem fac_upper (hw1 : 0 < w1) {d w : Nat} (h : d1 * w1 = d * w) (i : Nat) :
    sumTo d (fun k => if k * w ≤ i * w1 + w1 ∧ i * w1 + w1 < k * w + w then 1 else 0) =
      if i + 1 < d1 then 1 else 0 := by
  rw [sum_upper, ← h]
  exact ite_congr_iff (anchor_lt_iff hw1 i)

theorem fac_eq1 (hd1 : 0 < d1) (hw1 : 0 < w1) {d w : Nat} (hw : 0 < w)
    (h : d1 * w1 = d * w) {i : Nat} (hi : i < d1) :
    sumTo d (fun j => if j * w + w = i * w1 + w1 then 1 else 0) =
      if d1 ∣ (i + 1) * d then 1 else 0 := by
  have hle := anchor_le (w1 := w1) hi
  rw [sum_eq1 hw]
  apply ite_congr_iff
  rw [← anchor_dvd_iff hd1 hw1 h i]
  exact ⟨fun h' => h'.1, fun h' => ⟨h', by omega, by omega⟩⟩

theorem fac_eq0 (hd1 : 0 < d1) (hw1 : 0 < w1) {d w : Nat} (hw : 0 < w)
    (h : d1 * w1 = d * w) (i : Nat) :
    sumTo d (fun j => if j * w = i * w1 + w1 then 1 else 0) =
      if d1 ∣ (i + 1) * d ∧ i + 1 < d1 then 1 else 0 := by
  rw [sum_eq0 hw]
  apply ite_congr_iff
  rw [← anchor_dvd_iff hd1 hw1 h i, ← h, anchor_lt_iff hw1 i]

/-- Cubes left through a far face of the first direction: one for each layer. -/
theorem count_one (hw1 : 0 < w1) (h12 : d1 * w1 = d2 * w2) (h13 : d1 * w1 = d3 * w3) :
    count3 d1 d2 d3 (fun i j k =>
      (j * w2 < i * w1 + w1 ∧ i * w1 + w1 ≤ j * w2 + w2) ∧
      (k * w3 < i * w1 + w1 ∧ i * w1 + w1 ≤ k * w3 + w3)) = d1 := by
  have h : ∀ i, i < d1 → sumTo d2 (fun j => sumTo d3 (fun k =>
      if (j * w2 < i * w1 + w1 ∧ i * w1 + w1 ≤ j * w2 + w2) ∧
        (k * w3 < i * w1 + w1 ∧ i * w1 + w1 ≤ k * w3 + w3) then 1 else 0)) = 1 := by
    intro i hi
    rw [sumTo_sumTo_and, fac_lower hw1 h12 hi, fac_lower hw1 h13 hi]
  exact (sumTo_congr h).trans (sumTo_one d1)

/-- Cubes left through far faces of the first two directions at once. -/
theorem count_two (hd1 : 0 < d1) (hw1 : 0 < w1) (hw2 : 0 < w2)
    (h12 : d1 * w1 = d2 * w2) (h13 : d1 * w1 = d3 * w3) :
    count3 d1 d2 d3 (fun i j k => j * w2 + w2 = i * w1 + w1 ∧
      (k * w3 < i * w1 + w1 ∧ i * w1 + w1 ≤ k * w3 + w3)) = Nat.gcd d1 d2 := by
  have h : ∀ i, i < d1 → sumTo d2 (fun j => sumTo d3 (fun k =>
      if j * w2 + w2 = i * w1 + w1 ∧
        (k * w3 < i * w1 + w1 ∧ i * w1 + w1 ≤ k * w3 + w3) then 1 else 0)) =
      if d1 ∣ (i + 1) * d2 then 1 else 0 := by
    intro i hi
    rw [sumTo_sumTo_and, fac_eq1 hd1 hw1 hw2 h12 hi, fac_lower hw1 h13 hi, Nat.mul_one]
  exact (sumTo_congr h).trans (sum_anchor_dvd hd1 d2)

/-- Cubes left through far faces of all three directions at once. -/
theorem count_three (hd1 : 0 < d1) (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3)
    (h12 : d1 * w1 = d2 * w2) (h13 : d1 * w1 = d3 * w3) :
    count3 d1 d2 d3 (fun i j k =>
      j * w2 + w2 = i * w1 + w1 ∧ k * w3 + w3 = i * w1 + w1) =
      Nat.gcd d1 (Nat.gcd d2 d3) := by
  have h : ∀ i, i < d1 → sumTo d2 (fun j => sumTo d3 (fun k =>
      if j * w2 + w2 = i * w1 + w1 ∧ k * w3 + w3 = i * w1 + w1 then 1 else 0)) =
      if d1 ∣ (i + 1) * Nat.gcd d2 d3 then 1 else 0 := by
    intro i hi
    rw [sumTo_sumTo_and, fac_eq1 hd1 hw1 hw2 h12 hi, fac_eq1 hd1 hw1 hw3 h13 hi,
      ← ite_and_mul]
    apply ite_congr_iff
    rw [← Nat.gcd_mul_left, Nat.dvd_gcd_iff]
  exact (sumTo_congr h).trans (sum_anchor_dvd hd1 _)

/-- Far face of the first direction, near face of the second, at one time;
the third coordinate is the cube just before that time. -/
theorem count_two_open_lower (hd1 : 0 < d1) (hw1 : 0 < w1) (hw2 : 0 < w2)
    (h12 : d1 * w1 = d2 * w2) (h13 : d1 * w1 = d3 * w3) :
    count3 d1 d2 d3 (fun i j k => j * w2 = i * w1 + w1 ∧
      (k * w3 < i * w1 + w1 ∧ i * w1 + w1 ≤ k * w3 + w3)) + 1 = Nat.gcd d1 d2 := by
  have h : ∀ i, i < d1 → sumTo d2 (fun j => sumTo d3 (fun k =>
      if j * w2 = i * w1 + w1 ∧
        (k * w3 < i * w1 + w1 ∧ i * w1 + w1 ≤ k * w3 + w3) then 1 else 0)) =
      if d1 ∣ (i + 1) * d2 ∧ i + 1 < d1 then 1 else 0 := by
    intro i hi
    rw [sumTo_sumTo_and, fac_eq0 hd1 hw1 hw2 h12 i, fac_lower hw1 h13 hi, Nat.mul_one]
  exact (congrArg (· + 1) (sumTo_congr h)).trans (sum_anchor_dvd_open hd1 d2)

/-- The same, with the third coordinate the cube just after that time. -/
theorem count_two_open_upper (hd1 : 0 < d1) (hw1 : 0 < w1) (hw2 : 0 < w2)
    (h12 : d1 * w1 = d2 * w2) (h13 : d1 * w1 = d3 * w3) :
    count3 d1 d2 d3 (fun i j k => j * w2 = i * w1 + w1 ∧
      (k * w3 ≤ i * w1 + w1 ∧ i * w1 + w1 < k * w3 + w3)) + 1 = Nat.gcd d1 d2 := by
  have h : ∀ i, i < d1 → sumTo d2 (fun j => sumTo d3 (fun k =>
      if j * w2 = i * w1 + w1 ∧
        (k * w3 ≤ i * w1 + w1 ∧ i * w1 + w1 < k * w3 + w3) then 1 else 0)) =
      if d1 ∣ (i + 1) * d2 ∧ i + 1 < d1 then 1 else 0 := by
    intro i _
    rw [sumTo_sumTo_and, fac_eq0 hd1 hw1 hw2 h12 i, fac_upper hw1 h13 i, ← ite_and_mul]
    exact ite_congr_iff ⟨fun h' => h'.1, fun h' => ⟨h', h'.2⟩⟩
  exact (congrArg (· + 1) (sumTo_congr h)).trans (sum_anchor_dvd_open hd1 d2)

/-- Far face of the first and third directions, near face of the second, at one time. -/
theorem count_three_open_far (hd1 : 0 < d1) (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3)
    (h12 : d1 * w1 = d2 * w2) (h13 : d1 * w1 = d3 * w3) :
    count3 d1 d2 d3 (fun i j k =>
      j * w2 = i * w1 + w1 ∧ k * w3 + w3 = i * w1 + w1) + 1 =
      Nat.gcd d1 (Nat.gcd d2 d3) := by
  have h : ∀ i, i < d1 → sumTo d2 (fun j => sumTo d3 (fun k =>
      if j * w2 = i * w1 + w1 ∧ k * w3 + w3 = i * w1 + w1 then 1 else 0)) =
      if d1 ∣ (i + 1) * Nat.gcd d2 d3 ∧ i + 1 < d1 then 1 else 0 := by
    intro i hi
    rw [sumTo_sumTo_and, fac_eq0 hd1 hw1 hw2 h12 i, fac_eq1 hd1 hw1 hw3 h13 hi,
      ← ite_and_mul]
    apply ite_congr_iff
    rw [← Nat.gcd_mul_left, Nat.dvd_gcd_iff]
    exact ⟨fun h' => ⟨⟨h'.1.1, h'.2⟩, h'.1.2⟩, fun h' => ⟨⟨h'.1.1, h'.2⟩, h'.1.2⟩⟩
  exact (congrArg (· + 1) (sumTo_congr h)).trans (sum_anchor_dvd_open hd1 _)

/-- Far face of the first direction, near faces of the other two, at one time. -/
theorem count_three_open_near (hd1 : 0 < d1) (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3)
    (h12 : d1 * w1 = d2 * w2) (h13 : d1 * w1 = d3 * w3) :
    count3 d1 d2 d3 (fun i j k =>
      j * w2 = i * w1 + w1 ∧ k * w3 = i * w1 + w1) + 1 =
      Nat.gcd d1 (Nat.gcd d2 d3) := by
  have h : ∀ i, i < d1 → sumTo d2 (fun j => sumTo d3 (fun k =>
      if j * w2 = i * w1 + w1 ∧ k * w3 = i * w1 + w1 then 1 else 0)) =
      if d1 ∣ (i + 1) * Nat.gcd d2 d3 ∧ i + 1 < d1 then 1 else 0 := by
    intro i _
    rw [sumTo_sumTo_and, fac_eq0 hd1 hw1 hw2 h12 i, fac_eq0 hd1 hw1 hw3 h13 i,
      ← ite_and_mul]
    apply ite_congr_iff
    rw [← Nat.gcd_mul_left, Nat.dvd_gcd_iff]
    exact ⟨fun h' => ⟨⟨h'.1.1, h'.2.1⟩, h'.1.2⟩, fun h' => ⟨⟨h'.1.1, h'.2⟩, h'.1.2, h'.2⟩⟩
  exact (congrArg (· + 1) (sumTo_congr h)).trans (sum_anchor_dvd_open hd1 _)

end Anchor

/-! ## 2. The model -/

/-- Time at which the diagonal enters the closed unit cube with lower corner `(i,j,k)`. -/
def enter (ℓ m n i j k : Nat) : Nat :=
  max (i * (m * n)) (max (j * (ℓ * n)) (k * (ℓ * m)))

/-- Time at which the diagonal leaves that cube. -/
def leave (ℓ m n i j k : Nat) : Nat :=
  min (i * (m * n) + m * n) (min (j * (ℓ * n) + ℓ * n) (k * (ℓ * m) + ℓ * m))

/-- The diagonal passes through the inside of the cube.  The definition is `enter < leave`.
By `through_iff_exists_inside` in part 3, this holds exactly when a point of the diagonal lies
strictly inside the cube. -/
def Through (ℓ m n i j k : Nat) : Prop := enter ℓ m n i j k < leave ℓ m n i j k

/-- The diagonal meets the cube in a single point.  The definition is `enter = leave`.
By `meets_iff_exists_on` and `touch_single_point` in part 3, the diagonal then has a point in
the closed cube, and all its points in the closed cube belong to one time. -/
def Touch (ℓ m n i j k : Nat) : Prop := enter ℓ m n i j k = leave ℓ m n i j k

instance (ℓ m n i j k : Nat) : Decidable (Through ℓ m n i j k) :=
  inferInstanceAs (Decidable (_ < _))

instance (ℓ m n i j k : Nat) : Decidable (Touch ℓ m n i j k) :=
  inferInstanceAs (Decidable (_ = _))

theorem total_xy (ℓ m n : Nat) : ℓ * (m * n) = m * (ℓ * n) := by ac_rfl
theorem total_xz (ℓ m n : Nat) : ℓ * (m * n) = n * (ℓ * m) := by ac_rfl
theorem total_yz (ℓ m n : Nat) : m * (ℓ * n) = n * (ℓ * m) := by ac_rfl

/-! ## 3. Agreement with points of the diagonal at rational times

At the rational time `τ/N` the diagonal is at `(τ*ℓ/N, τ*m/N, τ*n/N)`. -/

/-- The point of the diagonal at time `τ/N` lies strictly inside the cube. -/
def Inside (ℓ m n i j k N τ : Nat) : Prop :=
  (i * N < τ * ℓ ∧ τ * ℓ < (i + 1) * N) ∧ (j * N < τ * m ∧ τ * m < (j + 1) * N) ∧
    (k * N < τ * n ∧ τ * n < (k + 1) * N)

/-- The point of the diagonal at time `τ/N` lies in the closed cube. -/
def On (ℓ m n i j k N τ : Nat) : Prop :=
  (i * N ≤ τ * ℓ ∧ τ * ℓ ≤ (i + 1) * N) ∧ (j * N ≤ τ * m ∧ τ * m ≤ (j + 1) * N) ∧
    (k * N ≤ τ * n ∧ τ * n ≤ (k + 1) * N)

/-- From `x/p < τ/N < (y+1)/q` to the time scale of the model. -/
theorem pair_lt {N τ p q r x y wx wy : Nat} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hx : q * r = wx) (hy : p * r = wy) (h1 : x * N < τ * p) (h2 : τ * q < (y + 1) * N) :
    x * wx < y * wy + wy := by
  subst hx hy
  have h : x * q < (y + 1) * p := by
    apply Nat.lt_of_mul_lt_mul_right (a := N)
    calc x * q * N = x * N * q := by ac_rfl
      _ < τ * p * q := Nat.mul_lt_mul_of_pos_right h1 hq
      _ = τ * q * p := by ac_rfl
      _ < (y + 1) * N * p := Nat.mul_lt_mul_of_pos_right h2 hp
      _ = (y + 1) * p * N := by ac_rfl
  have h' := Nat.mul_lt_mul_of_pos_right h hr
  rw [Nat.mul_assoc, Nat.mul_assoc, Nat.add_one_mul] at h'
  exact h'

/-- From `x/p ≤ τ/N ≤ (y+1)/q` to the time scale of the model. -/
theorem pair_le {N τ p q r x y wx wy : Nat} (hN : 0 < N)
    (hx : q * r = wx) (hy : p * r = wy) (h1 : x * N ≤ τ * p) (h2 : τ * q ≤ (y + 1) * N) :
    x * wx ≤ y * wy + wy := by
  subst hx hy
  have h : x * q ≤ (y + 1) * p := by
    refine Nat.le_of_mul_le_mul_right (c := N) ?_ hN
    calc x * q * N = x * N * q := by ac_rfl
      _ ≤ τ * p * q := Nat.mul_le_mul_right q h1
      _ = τ * q * p := by ac_rfl
      _ ≤ (y + 1) * N * p := Nat.mul_le_mul_right p h2
      _ = (y + 1) * p * N := by ac_rfl
  have h' := Nat.mul_le_mul_right r h
  rw [Nat.mul_assoc, Nat.mul_assoc, Nat.add_one_mul] at h'
  exact h'

/-- A point strictly inside the cube forces `enter < leave`. -/
theorem through_of_inside {ℓ m n i j k N τ : Nat} (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n)
    (h : Inside ℓ m n i j k N τ) : Through ℓ m n i j k := by
  obtain ⟨⟨x1, x2⟩, ⟨y1, y2⟩, ⟨z1, z2⟩⟩ := h
  have ha : 0 < m * n := Nat.mul_pos hm hn
  have hb : 0 < ℓ * n := Nat.mul_pos hℓ hn
  have hc : 0 < ℓ * m := Nat.mul_pos hℓ hm
  have xy := pair_lt hℓ hm hn rfl rfl x1 y2
  have xz := pair_lt hℓ hn hm (Nat.mul_comm n m) rfl x1 z2
  have yx := pair_lt hm hℓ hn rfl rfl y1 x2
  have yz := pair_lt hm hn hℓ (Nat.mul_comm n ℓ) (Nat.mul_comm m ℓ) y1 z2
  have zx := pair_lt hn hℓ hm rfl (Nat.mul_comm n m) z1 x2
  have zy := pair_lt hn hm hℓ (Nat.mul_comm m ℓ) (Nat.mul_comm n ℓ) z1 y2
  unfold Through enter leave
  omega

/-- A point of the closed cube forces `enter ≤ leave`. -/
theorem meets_of_on {ℓ m n i j k N τ : Nat} (hN : 0 < N)
    (h : On ℓ m n i j k N τ) : enter ℓ m n i j k ≤ leave ℓ m n i j k := by
  obtain ⟨⟨x1, x2⟩, ⟨y1, y2⟩, ⟨z1, z2⟩⟩ := h
  have xy := pair_le (r := n) hN rfl rfl x1 y2
  have xz := pair_le (r := m) hN (Nat.mul_comm n m) rfl x1 z2
  have yx := pair_le (r := n) hN rfl rfl y1 x2
  have yz := pair_le (r := ℓ) hN (Nat.mul_comm n ℓ) (Nat.mul_comm m ℓ) y1 z2
  have zx := pair_le (r := m) hN rfl (Nat.mul_comm n m) z1 x2
  have zy := pair_le (r := ℓ) hN (Nat.mul_comm m ℓ) (Nat.mul_comm n ℓ) z1 y2
  unfold enter leave
  omega

/-- Scaling of one direction to the denominator `2 * (a * p)`. -/
theorem scale_two (i a p : Nat) :
    i * (2 * (a * p)) = 2 * (i * a) * p ∧ (i + 1) * (2 * (a * p)) = 2 * (i * a + a) * p := by
  constructor
  · ac_rfl
  · rw [Nat.add_one_mul, Nat.mul_add 2, Nat.add_mul]
    congr 1 <;> ac_rfl

/-- Scaling of one direction to the denominator `a * p`. -/
theorem scale_one (i a p : Nat) :
    i * (a * p) = i * a * p ∧ (i + 1) * (a * p) = (i * a + a) * p := by
  constructor
  · ac_rfl
  · rw [Nat.add_one_mul, Nat.add_mul]
    congr 1
    ac_rfl

/-- If `enter < leave`, the midpoint of the two times is strictly inside the cube. -/
theorem inside_of_through {ℓ m n i j k : Nat} (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n)
    (h : Through ℓ m n i j k) :
    Inside ℓ m n i j k (2 * (ℓ * m * n)) (enter ℓ m n i j k + leave ℓ m n i j k) := by
  unfold Through at h
  have hx := scale_two i (m * n) ℓ
  have hy := scale_two j (ℓ * n) m
  have hz := scale_two k (ℓ * m) n
  have ex : 2 * (ℓ * m * n) = 2 * (m * n * ℓ) := by ac_rfl
  have ey : 2 * (ℓ * m * n) = 2 * (ℓ * n * m) := by ac_rfl
  have eA : 2 * (i * (m * n)) < enter ℓ m n i j k + leave ℓ m n i j k := by
    unfold enter leave at h ⊢
    omega
  have eA' : enter ℓ m n i j k + leave ℓ m n i j k < 2 * (i * (m * n) + m * n) := by
    unfold enter leave at h ⊢
    omega
  have eB : 2 * (j * (ℓ * n)) < enter ℓ m n i j k + leave ℓ m n i j k := by
    unfold enter leave at h ⊢
    omega
  have eB' : enter ℓ m n i j k + leave ℓ m n i j k < 2 * (j * (ℓ * n) + ℓ * n) := by
    unfold enter leave at h ⊢
    omega
  have eC : 2 * (k * (ℓ * m)) < enter ℓ m n i j k + leave ℓ m n i j k := by
    unfold enter leave at h ⊢
    omega
  have eC' : enter ℓ m n i j k + leave ℓ m n i j k < 2 * (k * (ℓ * m) + ℓ * m) := by
    unfold enter leave at h ⊢
    omega
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [ex, hx.1]
    exact Nat.mul_lt_mul_of_pos_right eA hℓ
  · rw [ex, hx.2]
    exact Nat.mul_lt_mul_of_pos_right eA' hℓ
  · rw [ey, hy.1]
    exact Nat.mul_lt_mul_of_pos_right eB hm
  · rw [ey, hy.2]
    exact Nat.mul_lt_mul_of_pos_right eB' hm
  · rw [hz.1]
    exact Nat.mul_lt_mul_of_pos_right eC hn
  · rw [hz.2]
    exact Nat.mul_lt_mul_of_pos_right eC' hn

/-- **Lemma 5 (inside).**  `Through` holds exactly when some point of the diagonal,
at a rational time, lies strictly inside the cube. -/
theorem through_iff_exists_inside {ℓ m n : Nat} (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n)
    (i j k : Nat) :
    Through ℓ m n i j k ↔ ∃ N τ, 0 < N ∧ Inside ℓ m n i j k N τ := by
  constructor
  · intro h
    exact ⟨2 * (ℓ * m * n), _, Nat.mul_pos (by omega) (Nat.mul_pos (Nat.mul_pos hℓ hm) hn),
      inside_of_through hℓ hm hn h⟩
  · rintro ⟨N, τ, _, h⟩
    exact through_of_inside hℓ hm hn h

/-- If `enter ≤ leave`, the point at the entry time lies in the closed cube. -/
theorem on_of_meets {ℓ m n i j k : Nat}
    (h : enter ℓ m n i j k ≤ leave ℓ m n i j k) :
    On ℓ m n i j k (ℓ * m * n) (enter ℓ m n i j k) := by
  have hx := scale_one i (m * n) ℓ
  have hy := scale_one j (ℓ * n) m
  have hz := scale_one k (ℓ * m) n
  have ex : ℓ * m * n = m * n * ℓ := by ac_rfl
  have ey : ℓ * m * n = ℓ * n * m := by ac_rfl
  have eA : i * (m * n) ≤ enter ℓ m n i j k := by
    unfold enter
    omega
  have eA' : enter ℓ m n i j k ≤ i * (m * n) + m * n := by
    unfold enter leave at h
    unfold enter
    omega
  have eB : j * (ℓ * n) ≤ enter ℓ m n i j k := by
    unfold enter
    omega
  have eB' : enter ℓ m n i j k ≤ j * (ℓ * n) + ℓ * n := by
    unfold enter leave at h
    unfold enter
    omega
  have eC : k * (ℓ * m) ≤ enter ℓ m n i j k := by
    unfold enter
    omega
  have eC' : enter ℓ m n i j k ≤ k * (ℓ * m) + ℓ * m := by
    unfold enter leave at h
    unfold enter
    omega
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [ex, hx.1]
    exact Nat.mul_le_mul_right ℓ eA
  · rw [ex, hx.2]
    exact Nat.mul_le_mul_right ℓ eA'
  · rw [ey, hy.1]
    exact Nat.mul_le_mul_right m eB
  · rw [ey, hy.2]
    exact Nat.mul_le_mul_right m eB'
  · rw [hz.1]
    exact Nat.mul_le_mul_right n eC
  · rw [hz.2]
    exact Nat.mul_le_mul_right n eC'

/-- **Lemma 5 (closed cube).**  `enter ≤ leave` holds exactly when some point of the
diagonal, at a rational time, lies in the closed cube. -/
theorem meets_iff_exists_on {ℓ m n : Nat} (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n)
    (i j k : Nat) :
    enter ℓ m n i j k ≤ leave ℓ m n i j k ↔ ∃ N τ, 0 < N ∧ On ℓ m n i j k N τ := by
  constructor
  · intro h
    exact ⟨ℓ * m * n, _, Nat.mul_pos (Nat.mul_pos hℓ hm) hn, on_of_meets h⟩
  · rintro ⟨N, τ, hN, h⟩
    exact meets_of_on hN h

/-- **Lemma 5 (single point).**  If `enter = leave`, every point of the diagonal in the
closed cube is the point at the time `enter / (ℓ*m*n)`. -/
theorem touch_single_point {ℓ m n i j k N τ : Nat}
    (ht : Touch ℓ m n i j k) (h : On ℓ m n i j k N τ) :
    τ * (ℓ * m * n) = enter ℓ m n i j k * N := by
  obtain ⟨⟨x1, x2⟩, ⟨y1, y2⟩, ⟨z1, z2⟩⟩ := h
  have hx := scale_one i (m * n) ℓ
  have hy := scale_one j (ℓ * n) m
  have hz := scale_one k (ℓ * m) n
  have a1 : i * (m * n) * N ≤ τ * (ℓ * m * n) := by
    calc i * (m * n) * N = i * N * (m * n) := by ac_rfl
      _ ≤ τ * ℓ * (m * n) := Nat.mul_le_mul_right _ x1
      _ = τ * (ℓ * m * n) := by ac_rfl
  have a2 : τ * (ℓ * m * n) ≤ (i * (m * n) + m * n) * N := by
    calc τ * (ℓ * m * n) = τ * ℓ * (m * n) := by ac_rfl
      _ ≤ (i + 1) * N * (m * n) := Nat.mul_le_mul_right _ x2
      _ = (i * (m * n) + m * n) * N := by
        rw [Nat.add_one_mul, Nat.add_mul, Nat.add_mul]
        congr 1 <;> ac_rfl
  have b1 : j * (ℓ * n) * N ≤ τ * (ℓ * m * n) := by
    calc j * (ℓ * n) * N = j * N * (ℓ * n) := by ac_rfl
      _ ≤ τ * m * (ℓ * n) := Nat.mul_le_mul_right _ y1
      _ = τ * (ℓ * m * n) := by ac_rfl
  have b2 : τ * (ℓ * m * n) ≤ (j * (ℓ * n) + ℓ * n) * N := by
    calc τ * (ℓ * m * n) = τ * m * (ℓ * n) := by ac_rfl
      _ ≤ (j + 1) * N * (ℓ * n) := Nat.mul_le_mul_right _ y2
      _ = (j * (ℓ * n) + ℓ * n) * N := by
        rw [Nat.add_one_mul, Nat.add_mul, Nat.add_mul]
        congr 1 <;> ac_rfl
  have c1 : k * (ℓ * m) * N ≤ τ * (ℓ * m * n) := by
    calc k * (ℓ * m) * N = k * N * (ℓ * m) := by ac_rfl
      _ ≤ τ * n * (ℓ * m) := Nat.mul_le_mul_right _ z1
      _ = τ * (ℓ * m * n) := by ac_rfl
  have c2 : τ * (ℓ * m * n) ≤ (k * (ℓ * m) + ℓ * m) * N := by
    calc τ * (ℓ * m * n) = τ * n * (ℓ * m) := by ac_rfl
      _ ≤ (k + 1) * N * (ℓ * m) := Nat.mul_le_mul_right _ z2
      _ = (k * (ℓ * m) + ℓ * m) * N := by
        rw [Nat.add_one_mul, Nat.add_mul, Nat.add_mul]
        congr 1 <;> ac_rfl
  have hE : enter ℓ m n i j k = i * (m * n) ∨ enter ℓ m n i j k = j * (ℓ * n) ∨
      enter ℓ m n i j k = k * (ℓ * m) := by
    unfold enter
    omega
  have hX : leave ℓ m n i j k = i * (m * n) + m * n ∨
      leave ℓ m n i j k = j * (ℓ * n) + ℓ * n ∨ leave ℓ m n i j k = k * (ℓ * m) + ℓ * m := by
    unfold leave
    omega
  have lower : enter ℓ m n i j k * N ≤ τ * (ℓ * m * n) := by
    rcases hE with e | e | e <;> rw [e] <;> assumption
  have upper : τ * (ℓ * m * n) ≤ enter ℓ m n i j k * N := by
    rw [show enter ℓ m n i j k = leave ℓ m n i j k from ht]
    rcases hX with e | e | e <;> rw [e] <;> assumption
  exact Nat.le_antisymm upper lower

/-! ## 4. The cubes that meet at one point of the diagonal

The point is the point of the diagonal at an integer time `t`.  Every point at
which the diagonal crosses a grid plane has such a time. -/

/-- The closed cube contains the point of the diagonal at the time `t`: see
`contains_iff_on`. -/
def Contains (ℓ m n i j k t : Nat) : Prop :=
  (i * (m * n) ≤ t ∧ t ≤ i * (m * n) + m * n) ∧
    (j * (ℓ * n) ≤ t ∧ t ≤ j * (ℓ * n) + ℓ * n) ∧
    (k * (ℓ * m) ≤ t ∧ t ≤ k * (ℓ * m) + ℓ * m)

instance (ℓ m n i j k t : Nat) : Decidable (Contains ℓ m n i j k t) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A far face of the cube lies at the point: in that direction the cube is on the
lower side (bit 1). -/
def FarAt (ℓ m n i j k t : Nat) : Prop :=
  i * (m * n) + m * n = t ∨ j * (ℓ * n) + ℓ * n = t ∨ k * (ℓ * m) + ℓ * m = t

/-- A near face of the cube lies at the point: in that direction the cube is on the
upper side (bit 0). -/
def NearAt (ℓ m n i j k t : Nat) : Prop :=
  i * (m * n) = t ∨ j * (ℓ * n) = t ∨ k * (ℓ * m) = t

theorem contains_iff {ℓ m n i j k t : Nat} :
    Contains ℓ m n i j k t ↔ enter ℓ m n i j k ≤ t ∧ t ≤ leave ℓ m n i j k := by
  unfold Contains enter leave
  omega

/-- `Contains` says that the point of the diagonal at the time `t / (ℓ*m*n)` lies in the
closed cube. -/
theorem contains_iff_on {ℓ m n : Nat} (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n)
    (i j k t : Nat) : Contains ℓ m n i j k t ↔ On ℓ m n i j k (ℓ * m * n) t := by
  have hx := scale_one i (m * n) ℓ
  have hy := scale_one j (ℓ * n) m
  have hz := scale_one k (ℓ * m) n
  have ex : ℓ * m * n = m * n * ℓ := by ac_rfl
  have ey : ℓ * m * n = ℓ * n * m := by ac_rfl
  have x1 : i * (ℓ * m * n) ≤ t * ℓ ↔ i * (m * n) ≤ t := by
    rw [ex, hx.1]
    exact Nat.mul_le_mul_right_iff hℓ
  have x2 : t * ℓ ≤ (i + 1) * (ℓ * m * n) ↔ t ≤ i * (m * n) + m * n := by
    rw [ex, hx.2]
    exact Nat.mul_le_mul_right_iff hℓ
  have y1 : j * (ℓ * m * n) ≤ t * m ↔ j * (ℓ * n) ≤ t := by
    rw [ey, hy.1]
    exact Nat.mul_le_mul_right_iff hm
  have y2 : t * m ≤ (j + 1) * (ℓ * m * n) ↔ t ≤ j * (ℓ * n) + ℓ * n := by
    rw [ey, hy.2]
    exact Nat.mul_le_mul_right_iff hm
  have z1 : k * (ℓ * m * n) ≤ t * n ↔ k * (ℓ * m) ≤ t := by
    rw [hz.1]
    exact Nat.mul_le_mul_right_iff hn
  have z2 : t * n ≤ (k + 1) * (ℓ * m * n) ↔ t ≤ k * (ℓ * m) + ℓ * m := by
    rw [hz.2]
    exact Nat.mul_le_mul_right_iff hn
  unfold Contains On
  rw [x1, x2, y1, y2, z1, z2]

/-- **Theorem 7.**  Among the cubes that contain a point of the diagonal, the diagonal
passes through exactly those that do not have both a far face and a near face at the
point: all bits equal. -/
theorem through_iff_not_mixed {ℓ m n i j k t : Nat} (h : Contains ℓ m n i j k t) :
    Through ℓ m n i j k ↔ ¬ (FarAt ℓ m n i j k t ∧ NearAt ℓ m n i j k t) := by
  unfold Contains at h
  unfold Through enter leave FarAt NearAt
  omega

/-- **Theorem 7, second half.**  A cube with a far face and a near face at the point
meets the diagonal at that point only. -/
theorem touch_of_mixed {ℓ m n i j k t : Nat} (h : Contains ℓ m n i j k t)
    (h1 : FarAt ℓ m n i j k t) (h2 : NearAt ℓ m n i j k t) :
    Touch ℓ m n i j k ∧ enter ℓ m n i j k = t := by
  unfold Contains at h
  unfold FarAt at h1
  unfold NearAt at h2
  unfold Touch enter leave
  omega

/-- A cube that contains a point of the diagonal is passed through or touched. -/
theorem through_or_touch_of_contains {ℓ m n i j k t : Nat} (h : Contains ℓ m n i j k t) :
    Through ℓ m n i j k ∨ Touch ℓ m n i j k := by
  unfold Contains at h
  unfold Through Touch enter leave
  omega

/-- Passing through and touching exclude each other. -/
theorem not_through_and_touch {ℓ m n i j k : Nat} :
    ¬ (Through ℓ m n i j k ∧ Touch ℓ m n i j k) := by
  unfold Through Touch
  omega

/-! ### Bits and normal forms -/

/-- Normal form of three natural numbers: the common part is removed.
This is the normalization `N(p) = p - min(p)·(1,1,1)` of the paper, on nonnegative entries. -/
def nf (x y z : Nat) : Nat × Nat × Nat :=
  (x - min x (min y z), y - min x (min y z), z - min x (min y z))

/-- Normal form of two natural numbers: the common part is removed. -/
def nf2 (x y : Nat) : Nat × Nat := (x - min x y, y - min x y)

/-- The normal form is zero exactly when the three entries are equal. -/
theorem nf_eq_zero_iff (x y z : Nat) : nf x y z = (0, 0, 0) ↔ x = y ∧ y = z := by
  simp only [nf, Prod.mk.injEq]
  omega

/-- The normal form is zero exactly when the two entries are equal. -/
theorem nf2_eq_zero_iff (x y : Nat) : nf2 x y = (0, 0) ↔ x = y := by
  simp only [nf2, Prod.mk.injEq]
  omega

/-- **Three branches.**  Let the diagonal be at the lattice point
`(i + e1, j + e2, k + e3)` at the time `t`, with bits `e1 e2 e3`.  The diagonal passes
through the cube `(i,j,k)` exactly when the normal form of the bits is zero: bits
000 and 111. -/
theorem vertex_through_iff {ℓ m n i j k e1 e2 e3 t : Nat}
    (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n) (b1 : e1 ≤ 1) (b2 : e2 ≤ 1) (b3 : e3 ≤ 1)
    (h1 : (i + e1) * (m * n) = t) (h2 : (j + e2) * (ℓ * n) = t)
    (h3 : (k + e3) * (ℓ * m) = t) :
    Through ℓ m n i j k ↔ nf e1 e2 e3 = (0, 0, 0) := by
  have ha : 0 < m * n := Nat.mul_pos hm hn
  have hb : 0 < ℓ * n := Nat.mul_pos hℓ hn
  have hc : 0 < ℓ * m := Nat.mul_pos hℓ hm
  rw [nf_eq_zero_iff]
  rw [Nat.add_mul] at h1 h2 h3
  have c1 : e1 = 0 ∨ e1 = 1 := by omega
  have c2 : e2 = 0 ∨ e2 = 1 := by omega
  have c3 : e3 = 0 ∨ e3 = 1 := by omega
  unfold Through enter leave
  rcases c1 with rfl | rfl <;> rcases c2 with rfl | rfl <;> rcases c3 with rfl | rfl <;> omega

/-- **Three branches, second half.**  The other six cubes at the lattice point meet the
diagonal at that point only. -/
theorem vertex_touch_iff {ℓ m n i j k e1 e2 e3 t : Nat}
    (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n) (b1 : e1 ≤ 1) (b2 : e2 ≤ 1) (b3 : e3 ≤ 1)
    (h1 : (i + e1) * (m * n) = t) (h2 : (j + e2) * (ℓ * n) = t)
    (h3 : (k + e3) * (ℓ * m) = t) :
    (Touch ℓ m n i j k ∧ enter ℓ m n i j k = t) ↔ nf e1 e2 e3 ≠ (0, 0, 0) := by
  have ha : 0 < m * n := Nat.mul_pos hm hn
  have hb : 0 < ℓ * n := Nat.mul_pos hℓ hn
  have hc : 0 < ℓ * m := Nat.mul_pos hℓ hm
  rw [Ne, nf_eq_zero_iff]
  rw [Nat.add_mul] at h1 h2 h3
  have c1 : e1 = 0 ∨ e1 = 1 := by omega
  have c2 : e2 = 0 ∨ e2 = 1 := by omega
  have c3 : e3 = 0 ∨ e3 = 1 := by omega
  unfold Touch enter leave
  rcases c1 with rfl | rfl <;> rcases c2 with rfl | rfl <;> rcases c3 with rfl | rfl <;> omega

/-- **Two branches (planes `x` and `y`).**  At a point on a grid line parallel to the
`z`-axis the diagonal passes through the cube exactly when the two bits are equal:
the ordinary signs plus and minus. -/
theorem edge_xy_through_iff {ℓ m n i j k e1 e2 t : Nat}
    (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n) (b1 : e1 ≤ 1) (b2 : e2 ≤ 1)
    (h1 : (i + e1) * (m * n) = t) (h2 : (j + e2) * (ℓ * n) = t)
    (h3 : k * (ℓ * m) < t) (h3' : t < k * (ℓ * m) + ℓ * m) :
    Through ℓ m n i j k ↔ nf2 e1 e2 = (0, 0) := by
  have ha : 0 < m * n := Nat.mul_pos hm hn
  have hb : 0 < ℓ * n := Nat.mul_pos hℓ hn
  rw [nf2_eq_zero_iff]
  rw [Nat.add_mul] at h1 h2
  have c1 : e1 = 0 ∨ e1 = 1 := by omega
  have c2 : e2 = 0 ∨ e2 = 1 := by omega
  unfold Through enter leave
  rcases c1 with rfl | rfl <;> rcases c2 with rfl | rfl <;> omega

/-- **Two branches (planes `y` and `z`).** -/
theorem edge_yz_through_iff {ℓ m n i j k e2 e3 t : Nat}
    (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n) (b2 : e2 ≤ 1) (b3 : e3 ≤ 1)
    (h2 : (j + e2) * (ℓ * n) = t) (h3 : (k + e3) * (ℓ * m) = t)
    (h1 : i * (m * n) < t) (h1' : t < i * (m * n) + m * n) :
    Through ℓ m n i j k ↔ nf2 e2 e3 = (0, 0) := by
  have hb : 0 < ℓ * n := Nat.mul_pos hℓ hn
  have hc : 0 < ℓ * m := Nat.mul_pos hℓ hm
  rw [nf2_eq_zero_iff]
  rw [Nat.add_mul] at h2 h3
  have c2 : e2 = 0 ∨ e2 = 1 := by omega
  have c3 : e3 = 0 ∨ e3 = 1 := by omega
  unfold Through enter leave
  rcases c2 with rfl | rfl <;> rcases c3 with rfl | rfl <;> omega

/-- **Two branches (planes `z` and `x`).** -/
theorem edge_zx_through_iff {ℓ m n i j k e3 e1 t : Nat}
    (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n) (b3 : e3 ≤ 1) (b1 : e1 ≤ 1)
    (h3 : (k + e3) * (ℓ * m) = t) (h1 : (i + e1) * (m * n) = t)
    (h2 : j * (ℓ * n) < t) (h2' : t < j * (ℓ * n) + ℓ * n) :
    Through ℓ m n i j k ↔ nf2 e3 e1 = (0, 0) := by
  have ha : 0 < m * n := Nat.mul_pos hm hn
  have hc : 0 < ℓ * m := Nat.mul_pos hℓ hm
  rw [nf2_eq_zero_iff]
  rw [Nat.add_mul] at h3 h1
  have c3 : e3 = 0 ∨ e3 = 1 := by omega
  have c1 : e1 = 0 ∨ e1 = 1 := by omega
  unfold Through enter leave
  rcases c3 with rfl | rfl <;> rcases c1 with rfl | rfl <;> omega

/-- **One branch.**  At a point inside a face, both cubes of the face are passed
through.  (Plane `x`; the other two directions are the same.) -/
theorem face_x_through {ℓ m n i j k e1 t : Nat} (hm : 0 < m) (hn : 0 < n) (b1 : e1 ≤ 1)
    (h1 : (i + e1) * (m * n) = t)
    (h2 : j * (ℓ * n) < t) (h2' : t < j * (ℓ * n) + ℓ * n)
    (h3 : k * (ℓ * m) < t) (h3' : t < k * (ℓ * m) + ℓ * m) :
    Through ℓ m n i j k := by
  have ha : 0 < m * n := Nat.mul_pos hm hn
  rw [Nat.add_mul] at h1
  have c1 : e1 = 0 ∨ e1 = 1 := by omega
  unfold Through enter leave
  rcases c1 with rfl | rfl <;> omega

theorem face_y_through {ℓ m n i j k e2 t : Nat} (hℓ : 0 < ℓ) (hn : 0 < n) (b2 : e2 ≤ 1)
    (h2 : (j + e2) * (ℓ * n) = t)
    (h1 : i * (m * n) < t) (h1' : t < i * (m * n) + m * n)
    (h3 : k * (ℓ * m) < t) (h3' : t < k * (ℓ * m) + ℓ * m) :
    Through ℓ m n i j k := by
  have hb : 0 < ℓ * n := Nat.mul_pos hℓ hn
  rw [Nat.add_mul] at h2
  have c2 : e2 = 0 ∨ e2 = 1 := by omega
  unfold Through enter leave
  rcases c2 with rfl | rfl <;> omega

theorem face_z_through {ℓ m n i j k e3 t : Nat} (hℓ : 0 < ℓ) (hm : 0 < m) (b3 : e3 ≤ 1)
    (h3 : (k + e3) * (ℓ * m) = t)
    (h1 : i * (m * n) < t) (h1' : t < i * (m * n) + m * n)
    (h2 : j * (ℓ * n) < t) (h2' : t < j * (ℓ * n) + ℓ * n) :
    Through ℓ m n i j k := by
  have hc : 0 < ℓ * m := Nat.mul_pos hℓ hm
  rw [Nat.add_mul] at h3
  have c3 : e3 = 0 ∨ e3 = 1 := by omega
  unfold Through enter leave
  rcases c3 with rfl | rfl <;> omega

/-! ### How many cubes meet at the point -/

theorem count3_split {ℓ m n : Nat} {P Q R : Nat → Nat → Nat → Prop}
    [∀ i j k, Decidable (P i j k)] [∀ i j k, Decidable (Q i j k)]
    [∀ i j k, Decidable (R i j k)]
    (h : ∀ i j k, i < ℓ → j < m → k < n → (if P i j k then 1 else 0 : Nat) =
      (if Q i j k then 1 else 0) + (if R i j k then 1 else 0)) :
    count3 ℓ m n P = count3 ℓ m n Q + count3 ℓ m n R := by
  unfold count3
  rw [← sum3_add]
  exact sum3_congr h

/-- Two sets of cubes: union and intersection. -/
theorem count3_or_and (ℓ m n : Nat) (P Q : Nat → Nat → Nat → Prop)
    [∀ i j k, Decidable (P i j k)] [∀ i j k, Decidable (Q i j k)] :
    count3 ℓ m n (fun i j k => P i j k ∨ Q i j k) +
      count3 ℓ m n (fun i j k => P i j k ∧ Q i j k) = count3 ℓ m n P + count3 ℓ m n Q := by
  unfold count3
  rw [← sum3_add, ← sum3_add]
  apply sum3_congr
  intro i j k _ _ _
  by_cases hP : P i j k <;> by_cases hQ : Q i j k <;> simp [hP, hQ]

/-- One direction: the layers whose closed slab contains the time `t`. -/
theorem sum_closed {w : Nat} (hw : 0 < w) {m t : Nat} (h0 : 0 < t) (h1 : t < m * w) :
    sumTo m (fun j => if j * w ≤ t ∧ t ≤ j * w + w then 1 else 0) =
      1 + if w ∣ t then 1 else 0 := by
  have h : ∀ j, (if j * w ≤ t ∧ t ≤ j * w + w then 1 else 0 : Nat) =
      (if j * w ≤ t ∧ t < j * w + w then 1 else 0) + (if j * w + w = t then 1 else 0) := by
    intro j
    repeat' split
    all_goals omega
  simp only [h, sumTo_add, sum_upper, sum_eq1 hw]
  rw [ite_eq_left h1]
  congr 1
  exact ite_congr_iff ⟨fun h' => h'.1, fun h' => ⟨h', h0, by omega⟩⟩

/-- One direction: the layer whose open slab contains the time `t`, if there is one. -/
theorem sum_strict {w : Nat} (hw : 0 < w) {m t : Nat} (h1 : t < m * w) :
    sumTo m (fun j => if j * w < t ∧ t < j * w + w then 1 else 0) +
      (if w ∣ t then 1 else 0) = 1 := by
  have h : ∀ j, (if j * w ≤ t ∧ t < j * w + w then 1 else 0 : Nat) =
      (if j * w < t ∧ t < j * w + w then 1 else 0) + (if j * w = t then 1 else 0) := by
    intro j
    repeat' split
    all_goals omega
  have e := sum_upper w m t
  simp only [h, sumTo_add, sum_eq0 hw] at e
  rw [ite_eq_left h1] at e
  have e2 : (if w ∣ t then 1 else 0 : Nat) = if w ∣ t ∧ t < m * w then 1 else 0 :=
    ite_congr_iff ⟨fun h' => ⟨h', h1⟩, fun h' => h'.1⟩
  rw [e2]
  exact e

/-- **Lemma 6.**  The number of cubes that contain the point of the diagonal at the
time `t`, `0 < t < ℓ*m*n`: a factor 2 for each direction whose grid plane passes
through the point.  So 1, 2, 4 or 8 cubes. -/
theorem count_contains {ℓ m n t : Nat} (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n)
    (h0 : 0 < t) (h1 : t < ℓ * (m * n)) :
    count3 ℓ m n (fun i j k => Contains ℓ m n i j k t) =
      (1 + if m * n ∣ t then 1 else 0) * ((1 + if ℓ * n ∣ t then 1 else 0) *
        (1 + if ℓ * m ∣ t then 1 else 0)) := by
  have ha : 0 < m * n := Nat.mul_pos hm hn
  have hb : 0 < ℓ * n := Nat.mul_pos hℓ hn
  have hc : 0 < ℓ * m := Nat.mul_pos hℓ hm
  have h1y : t < m * (ℓ * n) := by
    rw [← total_xy ℓ m n]
    exact h1
  have h1z : t < n * (ℓ * m) := by
    rw [← total_xz ℓ m n]
    exact h1
  have e := count3_prod ℓ m n (fun i => i * (m * n) ≤ t ∧ t ≤ i * (m * n) + m * n)
    (fun j => j * (ℓ * n) ≤ t ∧ t ≤ j * (ℓ * n) + ℓ * n)
    (fun k => k * (ℓ * m) ≤ t ∧ t ≤ k * (ℓ * m) + ℓ * m)
  rw [sum_closed ha h0 h1, sum_closed hb h0 h1y, sum_closed hc h0 h1z] at e
  exact (count3_congr fun _ _ _ _ _ _ => Iff.rfl).trans e

/-- The cube in which the diagonal is just before the time `t` (all bits 1). -/
def Before (ℓ m n i j k t : Nat) : Prop :=
  (i * (m * n) < t ∧ t ≤ i * (m * n) + m * n) ∧
    (j * (ℓ * n) < t ∧ t ≤ j * (ℓ * n) + ℓ * n) ∧
    (k * (ℓ * m) < t ∧ t ≤ k * (ℓ * m) + ℓ * m)

/-- The cube in which the diagonal is just after the time `t` (all bits 0). -/
def After (ℓ m n i j k t : Nat) : Prop :=
  (i * (m * n) ≤ t ∧ t < i * (m * n) + m * n) ∧
    (j * (ℓ * n) ≤ t ∧ t < j * (ℓ * n) + ℓ * n) ∧
    (k * (ℓ * m) ≤ t ∧ t < k * (ℓ * m) + ℓ * m)

instance (ℓ m n i j k t : Nat) : Decidable (Before ℓ m n i j k t) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (ℓ m n i j k t : Nat) : Decidable (After ℓ m n i j k t) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Of the cubes at a point, the diagonal passes through the one before and the one after. -/
theorem contains_through_iff {ℓ m n i j k t : Nat} :
    (Contains ℓ m n i j k t ∧ Through ℓ m n i j k) ↔
      (Before ℓ m n i j k t ∨ After ℓ m n i j k t) := by
  unfold Contains Through enter leave Before After
  omega

theorem count_before {ℓ m n t : Nat} (h0 : 0 < t) (h1 : t ≤ ℓ * (m * n)) :
    count3 ℓ m n (fun i j k => Before ℓ m n i j k t) = 1 := by
  have hx : 0 < t ∧ t ≤ ℓ * (m * n) := ⟨h0, h1⟩
  have hy : 0 < t ∧ t ≤ m * (ℓ * n) := ⟨h0, by rw [← total_xy ℓ m n]; exact h1⟩
  have hz : 0 < t ∧ t ≤ n * (ℓ * m) := ⟨h0, by rw [← total_xz ℓ m n]; exact h1⟩
  have e := count3_prod ℓ m n (fun i => i * (m * n) < t ∧ t ≤ i * (m * n) + m * n)
    (fun j => j * (ℓ * n) < t ∧ t ≤ j * (ℓ * n) + ℓ * n)
    (fun k => k * (ℓ * m) < t ∧ t ≤ k * (ℓ * m) + ℓ * m)
  rw [sum_lower, sum_lower, sum_lower, ite_eq_left hx, ite_eq_left hy, ite_eq_left hz] at e
  exact (count3_congr fun _ _ _ _ _ _ => Iff.rfl).trans e

theorem count_after {ℓ m n t : Nat} (h1 : t < ℓ * (m * n)) :
    count3 ℓ m n (fun i j k => After ℓ m n i j k t) = 1 := by
  have hy : t < m * (ℓ * n) := by
    rw [← total_xy ℓ m n]
    exact h1
  have hz : t < n * (ℓ * m) := by
    rw [← total_xz ℓ m n]
    exact h1
  have e := count3_prod ℓ m n (fun i => i * (m * n) ≤ t ∧ t < i * (m * n) + m * n)
    (fun j => j * (ℓ * n) ≤ t ∧ t < j * (ℓ * n) + ℓ * n)
    (fun k => k * (ℓ * m) ≤ t ∧ t < k * (ℓ * m) + ℓ * m)
  rw [sum_upper, sum_upper, sum_upper, ite_eq_left h1, ite_eq_left hy, ite_eq_left hz] at e
  exact (count3_congr fun _ _ _ _ _ _ => Iff.rfl).trans e

/-- The cube before and the cube after are the same cube exactly when no grid plane
passes through the point. -/
theorem count_before_and_after {ℓ m n t : Nat} (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n)
    (h1 : t < ℓ * (m * n)) :
    count3 ℓ m n (fun i j k => Before ℓ m n i j k t ∧ After ℓ m n i j k t) =
      if m * n ∣ t ∨ ℓ * n ∣ t ∨ ℓ * m ∣ t then 0 else 1 := by
  have ha : 0 < m * n := Nat.mul_pos hm hn
  have hb : 0 < ℓ * n := Nat.mul_pos hℓ hn
  have hc : 0 < ℓ * m := Nat.mul_pos hℓ hm
  have h1y : t < m * (ℓ * n) := by
    rw [← total_xy ℓ m n]
    exact h1
  have h1z : t < n * (ℓ * m) := by
    rw [← total_xz ℓ m n]
    exact h1
  have sx := sum_strict ha h1
  have sy := sum_strict hb h1y
  have sz := sum_strict hc h1z
  have e := count3_prod ℓ m n (fun i => i * (m * n) < t ∧ t < i * (m * n) + m * n)
    (fun j => j * (ℓ * n) < t ∧ t < j * (ℓ * n) + ℓ * n)
    (fun k => k * (ℓ * m) < t ∧ t < k * (ℓ * m) + ℓ * m)
  have e' : count3 ℓ m n (fun i j k => Before ℓ m n i j k t ∧ After ℓ m n i j k t) =
      count3 ℓ m n (fun i j k => (i * (m * n) < t ∧ t < i * (m * n) + m * n) ∧
        (j * (ℓ * n) < t ∧ t < j * (ℓ * n) + ℓ * n) ∧
        (k * (ℓ * m) < t ∧ t < k * (ℓ * m) + ℓ * m)) := by
    apply count3_congr
    intro i j k _ _ _
    unfold Before After
    omega
  rw [e', e]
  generalize sumTo ℓ (fun i => if i * (m * n) < t ∧ t < i * (m * n) + m * n then 1 else 0) = Sx
    at sx ⊢
  generalize sumTo m (fun j => if j * (ℓ * n) < t ∧ t < j * (ℓ * n) + ℓ * n then 1 else 0) = Sy
    at sy ⊢
  generalize sumTo n (fun k => if k * (ℓ * m) < t ∧ t < k * (ℓ * m) + ℓ * m then 1 else 0) = Sz
    at sz ⊢
  by_cases dx : m * n ∣ t
  · rw [ite_eq_left dx] at sx
    have hx0 : Sx = 0 := by omega
    rw [hx0, Nat.zero_mul, ite_eq_left (Or.inl dx)]
  · rw [ite_eq_right dx] at sx
    by_cases dy : ℓ * n ∣ t
    · rw [ite_eq_left dy] at sy
      have hy0 : Sy = 0 := by omega
      rw [hy0, Nat.zero_mul, Nat.mul_zero, ite_eq_left (Or.inr (Or.inl dy))]
    · rw [ite_eq_right dy] at sy
      by_cases dz : ℓ * m ∣ t
      · rw [ite_eq_left dz] at sz
        have hz0 : Sz = 0 := by omega
        rw [hz0, Nat.mul_zero, Nat.mul_zero, ite_eq_left (Or.inr (Or.inr dz))]
      · rw [ite_eq_right dz] at sz
        have hnone : ¬ (m * n ∣ t ∨ ℓ * n ∣ t ∨ ℓ * m ∣ t) :=
          fun h => h.elim dx (fun h => h.elim dy dz)
        rw [ite_eq_right hnone]
        have hx1 : Sx = 1 := by omega
        have hy1 : Sy = 1 := by omega
        have hz1 : Sz = 1 := by omega
        rw [hx1, hy1, hz1]

/-- **Theorem 7, count.**  Of the cubes at a point of the diagonal, `0 < t < ℓ*m*n`,
the diagonal passes through two if a grid plane passes through the point, and
through one otherwise. -/
theorem count_through_at {ℓ m n t : Nat} (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n)
    (h0 : 0 < t) (h1 : t < ℓ * (m * n)) :
    count3 ℓ m n (fun i j k => Contains ℓ m n i j k t ∧ Through ℓ m n i j k) =
      if m * n ∣ t ∨ ℓ * n ∣ t ∨ ℓ * m ∣ t then 2 else 1 := by
  have e1 : count3 ℓ m n (fun i j k => Contains ℓ m n i j k t ∧ Through ℓ m n i j k) =
      count3 ℓ m n (fun i j k => Before ℓ m n i j k t ∨ After ℓ m n i j k t) :=
    count3_congr fun _ _ _ _ _ _ => contains_through_iff
  have e2 := count3_or_and ℓ m n (fun i j k => Before ℓ m n i j k t)
    (fun i j k => After ℓ m n i j k t)
  rw [count_before h0 (Nat.le_of_lt h1), count_after h1,
    count_before_and_after hℓ hm hn h1] at e2
  rw [e1]
  by_cases hany : m * n ∣ t ∨ ℓ * n ∣ t ∨ ℓ * m ∣ t
  · rw [ite_eq_left hany] at e2 ⊢
    omega
  · rw [ite_eq_right hany] at e2 ⊢
    omega

/-- **Theorem 7, count of the cubes touched.**  The cubes at the point split into those
passed through and those touched at the point only: `2^k - 2` cubes are touched when
`k ≥ 1` grid planes pass through the point. -/
theorem count_touch_at {ℓ m n t : Nat} (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n)
    (h0 : 0 < t) (h1 : t < ℓ * (m * n)) :
    count3 ℓ m n (fun i j k => Contains ℓ m n i j k t ∧ Touch ℓ m n i j k) +
      (if m * n ∣ t ∨ ℓ * n ∣ t ∨ ℓ * m ∣ t then 2 else 1) =
      (1 + if m * n ∣ t then 1 else 0) * ((1 + if ℓ * n ∣ t then 1 else 0) *
        (1 + if ℓ * m ∣ t then 1 else 0)) := by
  rw [← count_contains hℓ hm hn h0 h1, ← count_through_at hℓ hm hn h0 h1, Nat.add_comm]
  symm
  apply count3_split
  intro i j k _ _ _
  by_cases hC : Contains ℓ m n i j k t
  · rcases through_or_touch_of_contains hC with hT | hT
    · have hN : ¬ Touch ℓ m n i j k := fun h => not_through_and_touch ⟨hT, h⟩
      simp [hC, hT, hN]
    · have hN : ¬ Through ℓ m n i j k := fun h => not_through_and_touch ⟨h, hT⟩
      simp [hC, hT, hN]
  · simp [hC]

/-! ## 5. The three circles and the cubes passed through

A cube passed through is left at a point of its far `x`-face, far `y`-face or far
`z`-face; at an edge or a corner it is left through several of them at once.  The
circle `X` is the set of cubes passed through and left at the far `x`-face, and
likewise `Y` and `Z`.  These are the three circles of the Venn diagram of the whole
diagonal: they have `ℓ`, `m` and `n` cubes, two of them share `gcd` many cubes, and
all three share `gcd(ℓ,m,n)` cubes. -/

/-- Circle `X`: passed through, and left at the far `x`-face. -/
def CircleX (ℓ m n i j k : Nat) : Prop :=
  Through ℓ m n i j k ∧ leave ℓ m n i j k = i * (m * n) + m * n

/-- Circle `Y`: passed through, and left at the far `y`-face. -/
def CircleY (ℓ m n i j k : Nat) : Prop :=
  Through ℓ m n i j k ∧ leave ℓ m n i j k = j * (ℓ * n) + ℓ * n

/-- Circle `Z`: passed through, and left at the far `z`-face. -/
def CircleZ (ℓ m n i j k : Nat) : Prop :=
  Through ℓ m n i j k ∧ leave ℓ m n i j k = k * (ℓ * m) + ℓ * m

instance (ℓ m n i j k : Nat) : Decidable (CircleX ℓ m n i j k) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (ℓ m n i j k : Nat) : Decidable (CircleY ℓ m n i j k) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (ℓ m n i j k : Nat) : Decidable (CircleZ ℓ m n i j k) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The cubes passed through are the union of the three circles. -/
theorem through_iff_circles {ℓ m n i j k : Nat} :
    Through ℓ m n i j k ↔
      CircleX ℓ m n i j k ∨ CircleY ℓ m n i j k ∨ CircleZ ℓ m n i j k := by
  unfold CircleX CircleY CircleZ Through enter leave
  omega

/-- A cube passed through lies in circle `X` exactly when a plane `x = const` passes
through its exit point: the time step of `x` divides the exit time. -/
theorem circleX_iff_dvd {ℓ m n i j k : Nat} (h : Through ℓ m n i j k) :
    CircleX ℓ m n i j k ↔ m * n ∣ leave ℓ m n i j k := by
  have h1 : i * (m * n) < leave ℓ m n i j k := by
    unfold Through enter at h
    omega
  have h2 : leave ℓ m n i j k ≤ i * (m * n) + m * n := by
    unfold leave
    omega
  constructor
  · rintro ⟨_, e⟩
    rw [e, ← Nat.add_one_mul]
    exact Nat.dvd_mul_left _ _
  · intro hd
    refine ⟨h, ?_⟩
    rcases Nat.lt_or_ge (leave ℓ m n i j k) (i * (m * n) + m * n) with h3 | h3
    · exact (no_multiple_between hd h1 h3).elim
    · exact Nat.le_antisymm h2 h3

theorem circleY_iff_dvd {ℓ m n i j k : Nat} (h : Through ℓ m n i j k) :
    CircleY ℓ m n i j k ↔ ℓ * n ∣ leave ℓ m n i j k := by
  have h1 : j * (ℓ * n) < leave ℓ m n i j k := by
    unfold Through enter at h
    omega
  have h2 : leave ℓ m n i j k ≤ j * (ℓ * n) + ℓ * n := by
    unfold leave
    omega
  constructor
  · rintro ⟨_, e⟩
    rw [e, ← Nat.add_one_mul]
    exact Nat.dvd_mul_left _ _
  · intro hd
    refine ⟨h, ?_⟩
    rcases Nat.lt_or_ge (leave ℓ m n i j k) (j * (ℓ * n) + ℓ * n) with h3 | h3
    · exact (no_multiple_between hd h1 h3).elim
    · exact Nat.le_antisymm h2 h3

theorem circleZ_iff_dvd {ℓ m n i j k : Nat} (h : Through ℓ m n i j k) :
    CircleZ ℓ m n i j k ↔ ℓ * m ∣ leave ℓ m n i j k := by
  have h1 : k * (ℓ * m) < leave ℓ m n i j k := by
    unfold Through enter at h
    omega
  have h2 : leave ℓ m n i j k ≤ k * (ℓ * m) + ℓ * m := by
    unfold leave
    omega
  constructor
  · rintro ⟨_, e⟩
    rw [e, ← Nat.add_one_mul]
    exact Nat.dvd_mul_left _ _
  · intro hd
    refine ⟨h, ?_⟩
    rcases Nat.lt_or_ge (leave ℓ m n i j k) (k * (ℓ * m) + ℓ * m) with h3 | h3
    · exact (no_multiple_between hd h1 h3).elim
    · exact Nat.le_antisymm h2 h3

/-! ### The circles in the form used for counting -/

theorem circleX_iff {ℓ m n i j k : Nat} (ha : 0 < m * n) :
    CircleX ℓ m n i j k ↔
      (j * (ℓ * n) < i * (m * n) + m * n ∧ i * (m * n) + m * n ≤ j * (ℓ * n) + ℓ * n) ∧
      (k * (ℓ * m) < i * (m * n) + m * n ∧ i * (m * n) + m * n ≤ k * (ℓ * m) + ℓ * m) := by
  unfold CircleX Through enter leave
  omega

theorem circleY_iff {ℓ m n i j k : Nat} (hb : 0 < ℓ * n) :
    CircleY ℓ m n i j k ↔
      (k * (ℓ * m) < j * (ℓ * n) + ℓ * n ∧ j * (ℓ * n) + ℓ * n ≤ k * (ℓ * m) + ℓ * m) ∧
      (i * (m * n) < j * (ℓ * n) + ℓ * n ∧ j * (ℓ * n) + ℓ * n ≤ i * (m * n) + m * n) := by
  unfold CircleY Through enter leave
  omega

theorem circleZ_iff {ℓ m n i j k : Nat} (hc : 0 < ℓ * m) :
    CircleZ ℓ m n i j k ↔
      (i * (m * n) < k * (ℓ * m) + ℓ * m ∧ k * (ℓ * m) + ℓ * m ≤ i * (m * n) + m * n) ∧
      (j * (ℓ * n) < k * (ℓ * m) + ℓ * m ∧ k * (ℓ * m) + ℓ * m ≤ j * (ℓ * n) + ℓ * n) := by
  unfold CircleZ Through enter leave
  omega

theorem circleXY_iff {ℓ m n i j k : Nat} (ha : 0 < m * n) (hb : 0 < ℓ * n) :
    (CircleX ℓ m n i j k ∧ CircleY ℓ m n i j k) ↔
      j * (ℓ * n) + ℓ * n = i * (m * n) + m * n ∧
      (k * (ℓ * m) < i * (m * n) + m * n ∧ i * (m * n) + m * n ≤ k * (ℓ * m) + ℓ * m) := by
  unfold CircleX CircleY Through enter leave
  omega

theorem circleYZ_iff {ℓ m n i j k : Nat} (hb : 0 < ℓ * n) (hc : 0 < ℓ * m) :
    (CircleY ℓ m n i j k ∧ CircleZ ℓ m n i j k) ↔
      k * (ℓ * m) + ℓ * m = j * (ℓ * n) + ℓ * n ∧
      (i * (m * n) < j * (ℓ * n) + ℓ * n ∧ j * (ℓ * n) + ℓ * n ≤ i * (m * n) + m * n) := by
  unfold CircleY CircleZ Through enter leave
  omega

theorem circleZX_iff {ℓ m n i j k : Nat} (ha : 0 < m * n) (hc : 0 < ℓ * m) :
    (CircleZ ℓ m n i j k ∧ CircleX ℓ m n i j k) ↔
      i * (m * n) + m * n = k * (ℓ * m) + ℓ * m ∧
      (j * (ℓ * n) < k * (ℓ * m) + ℓ * m ∧ k * (ℓ * m) + ℓ * m ≤ j * (ℓ * n) + ℓ * n) := by
  unfold CircleZ CircleX Through enter leave
  omega

theorem circleXYZ_iff {ℓ m n i j k : Nat}
    (ha : 0 < m * n) (hb : 0 < ℓ * n) (hc : 0 < ℓ * m) :
    (CircleX ℓ m n i j k ∧ CircleY ℓ m n i j k ∧ CircleZ ℓ m n i j k) ↔
      j * (ℓ * n) + ℓ * n = i * (m * n) + m * n ∧
      k * (ℓ * m) + ℓ * m = i * (m * n) + m * n := by
  unfold CircleX CircleY CircleZ Through enter leave
  omega

/-! ### Sizes of the circles and of their overlaps -/

section Counts

variable {ℓ m n : Nat}

/-- `|X| = ℓ`. -/
theorem count_circleX (hm : 0 < m) (hn : 0 < n) :
    count3 ℓ m n (CircleX ℓ m n) = ℓ :=
  have ha : 0 < m * n := Nat.mul_pos hm hn
  (count3_congr fun _ _ _ _ _ _ => circleX_iff ha).trans
    (count_one ha (total_xy ℓ m n) (total_xz ℓ m n))

/-- `|Y| = m`. -/
theorem count_circleY (hℓ : 0 < ℓ) (hn : 0 < n) :
    count3 ℓ m n (CircleY ℓ m n) = m := by
  have hb : 0 < ℓ * n := Nat.mul_pos hℓ hn
  rw [count3_rot]
  exact (count3_congr fun _ _ _ _ _ _ => circleY_iff hb).trans
    (count_one hb (total_yz ℓ m n) (total_xy ℓ m n).symm)

/-- `|Z| = n`. -/
theorem count_circleZ (hℓ : 0 < ℓ) (hm : 0 < m) :
    count3 ℓ m n (CircleZ ℓ m n) = n := by
  have hc : 0 < ℓ * m := Nat.mul_pos hℓ hm
  rw [count3_rot']
  exact (count3_congr fun _ _ _ _ _ _ => circleZ_iff hc).trans
    (count_one hc (total_xz ℓ m n).symm (total_yz ℓ m n).symm)

/-- `|X ∩ Y| = gcd(ℓ, m)`. -/
theorem count_circleXY (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n) :
    count3 ℓ m n (fun i j k => CircleX ℓ m n i j k ∧ CircleY ℓ m n i j k) =
      Nat.gcd ℓ m :=
  have ha : 0 < m * n := Nat.mul_pos hm hn
  have hb : 0 < ℓ * n := Nat.mul_pos hℓ hn
  (count3_congr fun _ _ _ _ _ _ => circleXY_iff ha hb).trans
    (count_two hℓ ha hb (total_xy ℓ m n) (total_xz ℓ m n))

/-- `|Y ∩ Z| = gcd(m, n)`. -/
theorem count_circleYZ (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n) :
    count3 ℓ m n (fun i j k => CircleY ℓ m n i j k ∧ CircleZ ℓ m n i j k) =
      Nat.gcd m n := by
  have hb : 0 < ℓ * n := Nat.mul_pos hℓ hn
  have hc : 0 < ℓ * m := Nat.mul_pos hℓ hm
  rw [count3_rot]
  exact (count3_congr fun _ _ _ _ _ _ => circleYZ_iff hb hc).trans
    (count_two hm hb hc (total_yz ℓ m n) (total_xy ℓ m n).symm)

/-- `|Z ∩ X| = gcd(n, ℓ)`. -/
theorem count_circleZX (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n) :
    count3 ℓ m n (fun i j k => CircleZ ℓ m n i j k ∧ CircleX ℓ m n i j k) =
      Nat.gcd n ℓ := by
  have ha : 0 < m * n := Nat.mul_pos hm hn
  have hc : 0 < ℓ * m := Nat.mul_pos hℓ hm
  rw [count3_rot']
  exact (count3_congr fun _ _ _ _ _ _ => circleZX_iff ha hc).trans
    (count_two hn hc ha (total_xz ℓ m n).symm (total_yz ℓ m n).symm)

/-- `|X ∩ Y ∩ Z| = gcd(ℓ, m, n)`. -/
theorem count_circleXYZ (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n) :
    count3 ℓ m n (fun i j k =>
      CircleX ℓ m n i j k ∧ CircleY ℓ m n i j k ∧ CircleZ ℓ m n i j k) =
      Nat.gcd (Nat.gcd ℓ m) n := by
  have ha : 0 < m * n := Nat.mul_pos hm hn
  have hb : 0 < ℓ * n := Nat.mul_pos hℓ hn
  have hc : 0 < ℓ * m := Nat.mul_pos hℓ hm
  rw [Nat.gcd_assoc]
  exact (count3_congr fun _ _ _ _ _ _ => circleXYZ_iff ha hb hc).trans
    (count_three hℓ ha hb hc (total_xy ℓ m n) (total_xz ℓ m n))

end Counts

/-- Three sets of cubes: inclusion and exclusion. -/
theorem count3_incl_excl (ℓ m n : Nat) (X Y Z : Nat → Nat → Nat → Prop)
    [∀ i j k, Decidable (X i j k)] [∀ i j k, Decidable (Y i j k)]
    [∀ i j k, Decidable (Z i j k)] :
    count3 ℓ m n (fun i j k => X i j k ∨ Y i j k ∨ Z i j k) +
      (count3 ℓ m n (fun i j k => X i j k ∧ Y i j k) +
        count3 ℓ m n (fun i j k => Y i j k ∧ Z i j k) +
        count3 ℓ m n (fun i j k => Z i j k ∧ X i j k)) =
      count3 ℓ m n X + count3 ℓ m n Y + count3 ℓ m n Z +
        count3 ℓ m n (fun i j k => X i j k ∧ Y i j k ∧ Z i j k) := by
  unfold count3
  simp only [← sum3_add]
  apply sum3_congr
  intro i j k _ _ _
  by_cases hX : X i j k <;> by_cases hY : Y i j k <;> by_cases hZ : Z i j k <;>
    simp [hX, hY, hZ]

/-- **Theorem 8 (inclusion and exclusion over the three circles).**  The number of unit
cubes whose inside the space diagonal of an `ℓ × m × n` box passes through is
`ℓ + m + n - (gcd(ℓ,m) + gcd(m,n) + gcd(n,ℓ)) + gcd(ℓ,m,n)`. -/
theorem through_count {ℓ m n : Nat} (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n) :
    count3 ℓ m n (Through ℓ m n) + (Nat.gcd ℓ m + Nat.gcd m n + Nat.gcd n ℓ) =
      ℓ + m + n + Nat.gcd (Nat.gcd ℓ m) n := by
  have e : count3 ℓ m n (Through ℓ m n) = count3 ℓ m n (fun i j k =>
      CircleX ℓ m n i j k ∨ CircleY ℓ m n i j k ∨ CircleZ ℓ m n i j k) :=
    count3_congr fun _ _ _ _ _ _ => through_iff_circles
  have ie := count3_incl_excl ℓ m n (CircleX ℓ m n) (CircleY ℓ m n) (CircleZ ℓ m n)
  rw [count_circleXY hℓ hm hn, count_circleYZ hℓ hm hn, count_circleZX hℓ hm hn,
    count_circleX hm hn, count_circleY hℓ hn, count_circleZ hℓ hm,
    count_circleXYZ hℓ hm hn] at ie
  rw [e]
  exact ie

/-- Theorem 8 with the subtraction written out. -/
theorem through_count_formula {ℓ m n : Nat} (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n) :
    count3 ℓ m n (Through ℓ m n) =
      ℓ + m + n + Nat.gcd (Nat.gcd ℓ m) n - (Nat.gcd ℓ m + Nat.gcd m n + Nat.gcd n ℓ) := by
  have h := through_count hℓ hm hn
  omega

/-! ## 6. The cubes touched at a single point

A cube touched at a single point has a far face and a near face at that point.
The six families below name one far face and one near face; the third direction
is fixed so that every touched cube lies in exactly one family. -/

/-- Far `x`-face and near `y`-face at one time; in `z` the cube just before that time. -/
def FarXNearY (ℓ m n i j k : Nat) : Prop :=
  j * (ℓ * n) = i * (m * n) + m * n ∧
    (k * (ℓ * m) < i * (m * n) + m * n ∧ i * (m * n) + m * n ≤ k * (ℓ * m) + ℓ * m)

/-- Far `y`-face and near `x`-face at one time; in `z` the cube just after that time. -/
def FarYNearX (ℓ m n i j k : Nat) : Prop :=
  i * (m * n) = j * (ℓ * n) + ℓ * n ∧
    (k * (ℓ * m) ≤ j * (ℓ * n) + ℓ * n ∧ j * (ℓ * n) + ℓ * n < k * (ℓ * m) + ℓ * m)

/-- Far `y`-face and near `z`-face at one time; in `x` the cube just before that time. -/
def FarYNearZ (ℓ m n i j k : Nat) : Prop :=
  k * (ℓ * m) = j * (ℓ * n) + ℓ * n ∧
    (i * (m * n) < j * (ℓ * n) + ℓ * n ∧ j * (ℓ * n) + ℓ * n ≤ i * (m * n) + m * n)

/-- Far `z`-face and near `y`-face at one time; in `x` the cube just after that time. -/
def FarZNearY (ℓ m n i j k : Nat) : Prop :=
  j * (ℓ * n) = k * (ℓ * m) + ℓ * m ∧
    (i * (m * n) ≤ k * (ℓ * m) + ℓ * m ∧ k * (ℓ * m) + ℓ * m < i * (m * n) + m * n)

/-- Far `z`-face and near `x`-face at one time; in `y` the cube just before that time. -/
def FarZNearX (ℓ m n i j k : Nat) : Prop :=
  i * (m * n) = k * (ℓ * m) + ℓ * m ∧
    (j * (ℓ * n) < k * (ℓ * m) + ℓ * m ∧ k * (ℓ * m) + ℓ * m ≤ j * (ℓ * n) + ℓ * n)

/-- Far `x`-face and near `z`-face at one time; in `y` the cube just after that time. -/
def FarXNearZ (ℓ m n i j k : Nat) : Prop :=
  k * (ℓ * m) = i * (m * n) + m * n ∧
    (j * (ℓ * n) ≤ i * (m * n) + m * n ∧ i * (m * n) + m * n < j * (ℓ * n) + ℓ * n)

instance (ℓ m n i j k : Nat) : Decidable (FarXNearY ℓ m n i j k) :=
  inferInstanceAs (Decidable (_ ∧ _))
instance (ℓ m n i j k : Nat) : Decidable (FarYNearX ℓ m n i j k) :=
  inferInstanceAs (Decidable (_ ∧ _))
instance (ℓ m n i j k : Nat) : Decidable (FarYNearZ ℓ m n i j k) :=
  inferInstanceAs (Decidable (_ ∧ _))
instance (ℓ m n i j k : Nat) : Decidable (FarZNearY ℓ m n i j k) :=
  inferInstanceAs (Decidable (_ ∧ _))
instance (ℓ m n i j k : Nat) : Decidable (FarZNearX ℓ m n i j k) :=
  inferInstanceAs (Decidable (_ ∧ _))
instance (ℓ m n i j k : Nat) : Decidable (FarXNearZ ℓ m n i j k) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The identity behind the six families: for times `A, B, C` of the near faces
and positive steps `a, b, c`, entry time = exit time holds for exactly one of six
patterns, or for none. -/
theorem touch_split_arith (A B C a b c : Nat) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (if max A (max B C) = min (A + a) (min (B + b) (C + c)) then 1 else 0 : Nat) =
      (if B = A + a ∧ (C < A + a ∧ A + a ≤ C + c) then 1 else 0) +
      (if A = B + b ∧ (C ≤ B + b ∧ B + b < C + c) then 1 else 0) +
      (if C = B + b ∧ (A < B + b ∧ B + b ≤ A + a) then 1 else 0) +
      (if B = C + c ∧ (A ≤ C + c ∧ C + c < A + a) then 1 else 0) +
      (if A = C + c ∧ (B < C + c ∧ C + c ≤ B + b) then 1 else 0) +
      (if C = A + a ∧ (B ≤ A + a ∧ A + a < B + b) then 1 else 0) := by
  repeat' split
  all_goals omega

/-- Every cube touched at a single point lies in exactly one of the six families, and
every cube of a family is touched at a single point. -/
theorem touch_split {ℓ m n : Nat} (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n) (i j k : Nat) :
    (if Touch ℓ m n i j k then 1 else 0 : Nat) =
      (if FarXNearY ℓ m n i j k then 1 else 0) + (if FarYNearX ℓ m n i j k then 1 else 0) +
      (if FarYNearZ ℓ m n i j k then 1 else 0) + (if FarZNearY ℓ m n i j k then 1 else 0) +
      (if FarZNearX ℓ m n i j k then 1 else 0) + (if FarXNearZ ℓ m n i j k then 1 else 0) :=
  touch_split_arith (i * (m * n)) (j * (ℓ * n)) (k * (ℓ * m)) (m * n) (ℓ * n) (ℓ * m)
    (Nat.mul_pos hm hn) (Nat.mul_pos hℓ hn) (Nat.mul_pos hℓ hm)

section TouchCounts

variable {ℓ m n : Nat}

theorem count_farXNearY (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n) :
    count3 ℓ m n (FarXNearY ℓ m n) + 1 = Nat.gcd ℓ m :=
  count_two_open_lower hℓ (Nat.mul_pos hm hn) (Nat.mul_pos hℓ hn)
    (total_xy ℓ m n) (total_xz ℓ m n)

theorem count_farYNearX (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n) :
    count3 ℓ m n (FarYNearX ℓ m n) + 1 = Nat.gcd ℓ m := by
  rw [count3_swap12, Nat.gcd_comm]
  exact count_two_open_upper hm (Nat.mul_pos hℓ hn) (Nat.mul_pos hm hn)
    (total_xy ℓ m n).symm (total_yz ℓ m n)

theorem count_farYNearZ (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n) :
    count3 ℓ m n (FarYNearZ ℓ m n) + 1 = Nat.gcd m n := by
  rw [count3_rot]
  exact count_two_open_lower hm (Nat.mul_pos hℓ hn) (Nat.mul_pos hℓ hm)
    (total_yz ℓ m n) (total_xy ℓ m n).symm

theorem count_farZNearY (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n) :
    count3 ℓ m n (FarZNearY ℓ m n) + 1 = Nat.gcd m n := by
  rw [count3_rev, Nat.gcd_comm]
  exact count_two_open_upper hn (Nat.mul_pos hℓ hm) (Nat.mul_pos hℓ hn)
    (total_yz ℓ m n).symm (total_xz ℓ m n).symm

theorem count_farZNearX (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n) :
    count3 ℓ m n (FarZNearX ℓ m n) + 1 = Nat.gcd n ℓ := by
  rw [count3_rot']
  exact count_two_open_lower hn (Nat.mul_pos hℓ hm) (Nat.mul_pos hm hn)
    (total_xz ℓ m n).symm (total_yz ℓ m n).symm

theorem count_farXNearZ (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n) :
    count3 ℓ m n (FarXNearZ ℓ m n) + 1 = Nat.gcd n ℓ := by
  rw [count3_swap23, Nat.gcd_comm]
  exact count_two_open_upper hℓ (Nat.mul_pos hm hn) (Nat.mul_pos hℓ hm)
    (total_xz ℓ m n) (total_xy ℓ m n)

/-- **Theorem 9.**  The number of unit cubes that the space diagonal meets in a single
point is `2 * (gcd(ℓ,m) + gcd(m,n) + gcd(n,ℓ)) - 6`. -/
theorem touch_count (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n) :
    count3 ℓ m n (Touch ℓ m n) + 6 =
      2 * (Nat.gcd ℓ m + Nat.gcd m n + Nat.gcd n ℓ) := by
  have hs : count3 ℓ m n (Touch ℓ m n) =
      count3 ℓ m n (FarXNearY ℓ m n) + count3 ℓ m n (FarYNearX ℓ m n) +
      count3 ℓ m n (FarYNearZ ℓ m n) + count3 ℓ m n (FarZNearY ℓ m n) +
      count3 ℓ m n (FarZNearX ℓ m n) + count3 ℓ m n (FarXNearZ ℓ m n) := by
    have h := sum3_congr (ℓ := ℓ) (m := m) (n := n)
      (fun i j k _ _ _ => touch_split hℓ hm hn i j k)
    simp only [sum3_add] at h
    exact h
  have f1 := count_farXNearY hℓ hm hn
  have f2 := count_farYNearX hℓ hm hn
  have f3 := count_farYNearZ hℓ hm hn
  have f4 := count_farZNearY hℓ hm hn
  have f5 := count_farZNearX hℓ hm hn
  have f6 := count_farXNearZ hℓ hm hn
  omega

end TouchCounts

/-! ### Touched at a vertex, touched inside an edge -/

/-- The point of the diagonal at the entry time is a vertex of the cube. -/
def EntryAtVertex (ℓ m n i j k : Nat) : Prop :=
  (i * (m * n) = enter ℓ m n i j k ∨ i * (m * n) + m * n = enter ℓ m n i j k) ∧
    (j * (ℓ * n) = enter ℓ m n i j k ∨ j * (ℓ * n) + ℓ * n = enter ℓ m n i j k) ∧
    (k * (ℓ * m) = enter ℓ m n i j k ∨ k * (ℓ * m) + ℓ * m = enter ℓ m n i j k)

/-- The diagonal meets the cube in a single point, and that point is a vertex of the
cube.  The number of these cubes is the count `T` of the paper. -/
def TouchVertex (ℓ m n i j k : Nat) : Prop :=
  Touch ℓ m n i j k ∧ EntryAtVertex ℓ m n i j k

/-- The diagonal meets the cube in a single point, and that point is not a vertex of the
cube: it lies inside an edge. -/
def TouchEdge (ℓ m n i j k : Nat) : Prop :=
  Touch ℓ m n i j k ∧ ¬ EntryAtVertex ℓ m n i j k

instance (ℓ m n i j k : Nat) : Decidable (EntryAtVertex ℓ m n i j k) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (ℓ m n i j k : Nat) : Decidable (TouchVertex ℓ m n i j k) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (ℓ m n i j k : Nat) : Decidable (TouchEdge ℓ m n i j k) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A cube touched at a single point has faces at that point in at least two directions.
So the point lies on a grid line or is a lattice point: no cube is touched at a point
inside one of its faces. -/
theorem touch_on_two_planes {ℓ m n i j k : Nat} (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n)
    (h : Touch ℓ m n i j k) :
    ((i * (m * n) = enter ℓ m n i j k ∨ i * (m * n) + m * n = enter ℓ m n i j k) ∧
      (j * (ℓ * n) = enter ℓ m n i j k ∨ j * (ℓ * n) + ℓ * n = enter ℓ m n i j k)) ∨
    ((j * (ℓ * n) = enter ℓ m n i j k ∨ j * (ℓ * n) + ℓ * n = enter ℓ m n i j k) ∧
      (k * (ℓ * m) = enter ℓ m n i j k ∨ k * (ℓ * m) + ℓ * m = enter ℓ m n i j k)) ∨
    ((k * (ℓ * m) = enter ℓ m n i j k ∨ k * (ℓ * m) + ℓ * m = enter ℓ m n i j k) ∧
      (i * (m * n) = enter ℓ m n i j k ∨ i * (m * n) + m * n = enter ℓ m n i j k)) := by
  have ha : 0 < m * n := Nat.mul_pos hm hn
  have hb : 0 < ℓ * n := Nat.mul_pos hℓ hn
  have hc : 0 < ℓ * m := Nat.mul_pos hℓ hm
  unfold Touch enter leave at h
  unfold enter
  omega

/-- A cube of the box that is touched at a single point is touched strictly between the
two ends of the diagonal. -/
theorem touch_time_bounds {ℓ m n i j k : Nat} (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n)
    (hi : i < ℓ) (hj : j < m) (hk : k < n) (h : Touch ℓ m n i j k) :
    0 < enter ℓ m n i j k ∧ enter ℓ m n i j k < ℓ * (m * n) := by
  have ha : 0 < m * n := Nat.mul_pos hm hn
  have hb : 0 < ℓ * n := Nat.mul_pos hℓ hn
  have hc : 0 < ℓ * m := Nat.mul_pos hℓ hm
  have bX := anchor_le (w1 := m * n) hi
  have bY := anchor_le (w1 := ℓ * n) hj
  have bZ := anchor_le (w1 := ℓ * m) hk
  rw [← total_xy ℓ m n] at bY
  rw [← total_xz ℓ m n] at bZ
  unfold Touch enter leave at h
  unfold enter
  omega

theorem touchVertex_split {ℓ m n : Nat} (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n)
    (i j k : Nat) :
    (if TouchVertex ℓ m n i j k then 1 else 0 : Nat) =
      (if FarXNearY ℓ m n i j k ∧ EntryAtVertex ℓ m n i j k then 1 else 0) +
      (if FarYNearX ℓ m n i j k ∧ EntryAtVertex ℓ m n i j k then 1 else 0) +
      (if FarYNearZ ℓ m n i j k ∧ EntryAtVertex ℓ m n i j k then 1 else 0) +
      (if FarZNearY ℓ m n i j k ∧ EntryAtVertex ℓ m n i j k then 1 else 0) +
      (if FarZNearX ℓ m n i j k ∧ EntryAtVertex ℓ m n i j k then 1 else 0) +
      (if FarXNearZ ℓ m n i j k ∧ EntryAtVertex ℓ m n i j k then 1 else 0) := by
  have h := touch_split hℓ hm hn i j k
  have e0 : (if TouchVertex ℓ m n i j k then 1 else 0 : Nat) =
      if Touch ℓ m n i j k ∧ EntryAtVertex ℓ m n i j k then 1 else 0 := ite_congr_iff Iff.rfl
  rw [e0]
  by_cases hV : EntryAtVertex ℓ m n i j k
  · have e : ∀ (P : Prop) [Decidable P],
        (if P ∧ EntryAtVertex ℓ m n i j k then 1 else 0 : Nat) = if P then 1 else 0 :=
      fun P _ => ite_congr_iff ⟨fun h' => h'.1, fun h' => ⟨h', hV⟩⟩
    rw [e, e, e, e, e, e, e]
    exact h
  · have e : ∀ (P : Prop) [Decidable P],
        (if P ∧ EntryAtVertex ℓ m n i j k then 1 else 0 : Nat) = 0 :=
      fun P _ => ite_eq_right (fun h' => hV h'.2)
    rw [e, e, e, e, e, e, e]

section VertexCounts

variable {ℓ m n : Nat}

/-- Bits 101 at a lattice point. -/
theorem count_vertex1 (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n) :
    count3 ℓ m n (fun i j k => FarXNearY ℓ m n i j k ∧ EntryAtVertex ℓ m n i j k) + 1 =
      Nat.gcd (Nat.gcd ℓ m) n := by
  have ha : 0 < m * n := Nat.mul_pos hm hn
  have hb : 0 < ℓ * n := Nat.mul_pos hℓ hn
  have hc : 0 < ℓ * m := Nat.mul_pos hℓ hm
  have e : count3 ℓ m n (fun i j k => FarXNearY ℓ m n i j k ∧ EntryAtVertex ℓ m n i j k) =
      count3 ℓ m n (fun i j k => j * (ℓ * n) = i * (m * n) + m * n ∧
        k * (ℓ * m) + ℓ * m = i * (m * n) + m * n) := by
    apply count3_congr
    intro i j k _ _ _
    unfold FarXNearY EntryAtVertex enter
    omega
  rw [e, Nat.gcd_assoc]
  exact count_three_open_far hℓ ha hb hc (total_xy ℓ m n) (total_xz ℓ m n)

/-- Bits 010 at a lattice point. -/
theorem count_vertex2 (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n) :
    count3 ℓ m n (fun i j k => FarYNearX ℓ m n i j k ∧ EntryAtVertex ℓ m n i j k) + 1 =
      Nat.gcd (Nat.gcd ℓ m) n := by
  have ha : 0 < m * n := Nat.mul_pos hm hn
  have hb : 0 < ℓ * n := Nat.mul_pos hℓ hn
  have hc : 0 < ℓ * m := Nat.mul_pos hℓ hm
  have e : count3 ℓ m n (fun i j k => FarYNearX ℓ m n i j k ∧ EntryAtVertex ℓ m n i j k) =
      count3 ℓ m n (fun i j k => i * (m * n) = j * (ℓ * n) + ℓ * n ∧
        k * (ℓ * m) = j * (ℓ * n) + ℓ * n) := by
    apply count3_congr
    intro i j k _ _ _
    unfold FarYNearX EntryAtVertex enter
    omega
  rw [e, count3_swap12, Nat.gcd_comm ℓ m, Nat.gcd_assoc]
  exact count_three_open_near hm hb ha hc (total_xy ℓ m n).symm (total_yz ℓ m n)

/-- Bits 110 at a lattice point. -/
theorem count_vertex3 (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n) :
    count3 ℓ m n (fun i j k => FarYNearZ ℓ m n i j k ∧ EntryAtVertex ℓ m n i j k) + 1 =
      Nat.gcd (Nat.gcd ℓ m) n := by
  have ha : 0 < m * n := Nat.mul_pos hm hn
  have hb : 0 < ℓ * n := Nat.mul_pos hℓ hn
  have hc : 0 < ℓ * m := Nat.mul_pos hℓ hm
  have e : count3 ℓ m n (fun i j k => FarYNearZ ℓ m n i j k ∧ EntryAtVertex ℓ m n i j k) =
      count3 ℓ m n (fun i j k => k * (ℓ * m) = j * (ℓ * n) + ℓ * n ∧
        i * (m * n) + m * n = j * (ℓ * n) + ℓ * n) := by
    apply count3_congr
    intro i j k _ _ _
    unfold FarYNearZ EntryAtVertex enter
    omega
  rw [e, count3_rot, Nat.gcd_comm ℓ m, Nat.gcd_assoc, Nat.gcd_comm ℓ n]
  exact count_three_open_far hm hb hc ha (total_yz ℓ m n) (total_xy ℓ m n).symm

/-- Bits 001 at a lattice point. -/
theorem count_vertex4 (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n) :
    count3 ℓ m n (fun i j k => FarZNearY ℓ m n i j k ∧ EntryAtVertex ℓ m n i j k) + 1 =
      Nat.gcd (Nat.gcd ℓ m) n := by
  have ha : 0 < m * n := Nat.mul_pos hm hn
  have hb : 0 < ℓ * n := Nat.mul_pos hℓ hn
  have hc : 0 < ℓ * m := Nat.mul_pos hℓ hm
  have e : count3 ℓ m n (fun i j k => FarZNearY ℓ m n i j k ∧ EntryAtVertex ℓ m n i j k) =
      count3 ℓ m n (fun i j k => j * (ℓ * n) = k * (ℓ * m) + ℓ * m ∧
        i * (m * n) = k * (ℓ * m) + ℓ * m) := by
    apply count3_congr
    intro i j k _ _ _
    unfold FarZNearY EntryAtVertex enter
    omega
  rw [e, count3_rev, Nat.gcd_comm (Nat.gcd ℓ m) n, Nat.gcd_comm ℓ m]
  exact count_three_open_near hn hc hb ha (total_yz ℓ m n).symm (total_xz ℓ m n).symm

/-- Bits 011 at a lattice point. -/
theorem count_vertex5 (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n) :
    count3 ℓ m n (fun i j k => FarZNearX ℓ m n i j k ∧ EntryAtVertex ℓ m n i j k) + 1 =
      Nat.gcd (Nat.gcd ℓ m) n := by
  have ha : 0 < m * n := Nat.mul_pos hm hn
  have hb : 0 < ℓ * n := Nat.mul_pos hℓ hn
  have hc : 0 < ℓ * m := Nat.mul_pos hℓ hm
  have e : count3 ℓ m n (fun i j k => FarZNearX ℓ m n i j k ∧ EntryAtVertex ℓ m n i j k) =
      count3 ℓ m n (fun i j k => i * (m * n) = k * (ℓ * m) + ℓ * m ∧
        j * (ℓ * n) + ℓ * n = k * (ℓ * m) + ℓ * m) := by
    apply count3_congr
    intro i j k _ _ _
    unfold FarZNearX EntryAtVertex enter
    omega
  rw [e, count3_rot', Nat.gcd_comm (Nat.gcd ℓ m) n]
  exact count_three_open_far hn hc ha hb (total_xz ℓ m n).symm (total_yz ℓ m n).symm

/-- Bits 100 at a lattice point. -/
theorem count_vertex6 (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n) :
    count3 ℓ m n (fun i j k => FarXNearZ ℓ m n i j k ∧ EntryAtVertex ℓ m n i j k) + 1 =
      Nat.gcd (Nat.gcd ℓ m) n := by
  have ha : 0 < m * n := Nat.mul_pos hm hn
  have hb : 0 < ℓ * n := Nat.mul_pos hℓ hn
  have hc : 0 < ℓ * m := Nat.mul_pos hℓ hm
  have e : count3 ℓ m n (fun i j k => FarXNearZ ℓ m n i j k ∧ EntryAtVertex ℓ m n i j k) =
      count3 ℓ m n (fun i j k => k * (ℓ * m) = i * (m * n) + m * n ∧
        j * (ℓ * n) = i * (m * n) + m * n) := by
    apply count3_congr
    intro i j k _ _ _
    unfold FarXNearZ EntryAtVertex enter
    omega
  rw [e, count3_swap23, Nat.gcd_assoc, Nat.gcd_comm m n]
  exact count_three_open_near hℓ ha hc hb (total_xz ℓ m n) (total_xy ℓ m n)

/-- **Theorem 9, vertices.**  The number of unit cubes that the diagonal meets only in
one of their vertices is `6 * (gcd(ℓ,m,n) - 1)`: the count `T` of the paper. -/
theorem touchVertex_count (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n) :
    count3 ℓ m n (TouchVertex ℓ m n) + 6 = 6 * Nat.gcd (Nat.gcd ℓ m) n := by
  have hs : count3 ℓ m n (TouchVertex ℓ m n) =
      count3 ℓ m n (fun i j k => FarXNearY ℓ m n i j k ∧ EntryAtVertex ℓ m n i j k) +
      count3 ℓ m n (fun i j k => FarYNearX ℓ m n i j k ∧ EntryAtVertex ℓ m n i j k) +
      count3 ℓ m n (fun i j k => FarYNearZ ℓ m n i j k ∧ EntryAtVertex ℓ m n i j k) +
      count3 ℓ m n (fun i j k => FarZNearY ℓ m n i j k ∧ EntryAtVertex ℓ m n i j k) +
      count3 ℓ m n (fun i j k => FarZNearX ℓ m n i j k ∧ EntryAtVertex ℓ m n i j k) +
      count3 ℓ m n (fun i j k => FarXNearZ ℓ m n i j k ∧ EntryAtVertex ℓ m n i j k) := by
    have h := sum3_congr (ℓ := ℓ) (m := m) (n := n)
      (fun i j k _ _ _ => touchVertex_split hℓ hm hn i j k)
    simp only [sum3_add] at h
    exact h
  have v1 := count_vertex1 hℓ hm hn
  have v2 := count_vertex2 hℓ hm hn
  have v3 := count_vertex3 hℓ hm hn
  have v4 := count_vertex4 hℓ hm hn
  have v5 := count_vertex5 hℓ hm hn
  have v6 := count_vertex6 hℓ hm hn
  omega

/-- **Theorem 9, edges.**  The number of unit cubes that the diagonal meets only in a
point inside one of their edges is
`2 * (gcd(ℓ,m) + gcd(m,n) + gcd(n,ℓ) - 3 * gcd(ℓ,m,n))`. -/
theorem touchEdge_count (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n) :
    count3 ℓ m n (TouchEdge ℓ m n) + 6 * Nat.gcd (Nat.gcd ℓ m) n =
      2 * (Nat.gcd ℓ m + Nat.gcd m n + Nat.gcd n ℓ) := by
  have hT := touch_count hℓ hm hn
  have hV := touchVertex_count hℓ hm hn
  have hs : count3 ℓ m n (Touch ℓ m n) =
      count3 ℓ m n (TouchVertex ℓ m n) + count3 ℓ m n (TouchEdge ℓ m n) := by
    apply count3_split
    intro i j k _ _ _
    unfold TouchVertex TouchEdge
    by_cases h1 : Touch ℓ m n i j k <;> by_cases h2 : EntryAtVertex ℓ m n i j k <;>
      simp [h1, h2]
  omega

end VertexCounts

/-! ## 7. Places of the Venn diagram and the number of crossing directions -/

/-- The number of circles that contain the cube: 0 for a cube that is not passed
through, and 1, 2 or 3 for a cube passed through. -/
def circles (ℓ m n i j k : Nat) : Nat :=
  (if CircleX ℓ m n i j k then 1 else 0) + (if CircleY ℓ m n i j k then 1 else 0) +
    (if CircleZ ℓ m n i j k then 1 else 0)

/-- For a cube passed through, the number of circles is the number of directions whose
grid plane passes through the exit point: the number of branches at that point. -/
theorem circles_eq_crossings {ℓ m n i j k : Nat} (h : Through ℓ m n i j k) :
    circles ℓ m n i j k =
      (if m * n ∣ leave ℓ m n i j k then 1 else 0) +
      (if ℓ * n ∣ leave ℓ m n i j k then 1 else 0) +
      (if ℓ * m ∣ leave ℓ m n i j k then 1 else 0) := by
  unfold circles
  rw [ite_congr_iff (circleX_iff_dvd h), ite_congr_iff (circleY_iff_dvd h),
    ite_congr_iff (circleZ_iff_dvd h)]

/-- A cube passed through lies in at least one circle. -/
theorem circles_pos_iff {ℓ m n i j k : Nat} :
    0 < circles ℓ m n i j k ↔ Through ℓ m n i j k := by
  rw [through_iff_circles]
  unfold circles
  by_cases hX : CircleX ℓ m n i j k <;> by_cases hY : CircleY ℓ m n i j k <;>
    by_cases hZ : CircleZ ℓ m n i j k <;> simp [hX, hY, hZ]

section Regions

variable {ℓ m n : Nat}

theorem circles_three_iff (i j k : Nat) :
    (CircleX ℓ m n i j k ∧ CircleY ℓ m n i j k ∧ CircleZ ℓ m n i j k) ↔
      circles ℓ m n i j k = 3 := by
  unfold circles
  by_cases hX : CircleX ℓ m n i j k <;> by_cases hY : CircleY ℓ m n i j k <;>
    by_cases hZ : CircleZ ℓ m n i j k <;> simp [hX, hY, hZ]

theorem circles_pairs (i j k : Nat) :
    (if CircleX ℓ m n i j k ∧ CircleY ℓ m n i j k then 1 else 0 : Nat) +
      (if CircleY ℓ m n i j k ∧ CircleZ ℓ m n i j k then 1 else 0) +
      (if CircleZ ℓ m n i j k ∧ CircleX ℓ m n i j k then 1 else 0) =
      (if circles ℓ m n i j k = 2 then 1 else 0) + (if circles ℓ m n i j k = 3 then 1 else 0) +
      (if circles ℓ m n i j k = 3 then 1 else 0) + (if circles ℓ m n i j k = 3 then 1 else 0) := by
  unfold circles
  by_cases hX : CircleX ℓ m n i j k <;> by_cases hY : CircleY ℓ m n i j k <;>
    by_cases hZ : CircleZ ℓ m n i j k <;> simp [hX, hY, hZ]

theorem circles_singles (i j k : Nat) :
    (if CircleX ℓ m n i j k then 1 else 0 : Nat) + (if CircleY ℓ m n i j k then 1 else 0) +
      (if CircleZ ℓ m n i j k then 1 else 0) =
      (if circles ℓ m n i j k = 1 then 1 else 0) + (if circles ℓ m n i j k = 2 then 1 else 0) +
      (if circles ℓ m n i j k = 2 then 1 else 0) + (if circles ℓ m n i j k = 3 then 1 else 0) +
      (if circles ℓ m n i j k = 3 then 1 else 0) + (if circles ℓ m n i j k = 3 then 1 else 0) := by
  unfold circles
  by_cases hX : CircleX ℓ m n i j k <;> by_cases hY : CircleY ℓ m n i j k <;>
    by_cases hZ : CircleZ ℓ m n i j k <;> simp [hX, hY, hZ]

/-- **Corollary 10, centre of the Venn diagram.**  The cubes in all three circles:
`gcd(ℓ,m,n)` cubes.  The last cube of the box is one of them, so `gcd(ℓ,m,n) - 1`
are left at an inner lattice point. -/
theorem count_circles_three (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n) :
    count3 ℓ m n (fun i j k => circles ℓ m n i j k = 3) = Nat.gcd (Nat.gcd ℓ m) n :=
  (count3_congr fun i j k _ _ _ => (circles_three_iff i j k).symm).trans
    (count_circleXYZ hℓ hm hn)

/-- **Corollary 10, overlaps of exactly two circles.** -/
theorem count_circles_two (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n) :
    count3 ℓ m n (fun i j k => circles ℓ m n i j k = 2) + 3 * Nat.gcd (Nat.gcd ℓ m) n =
      Nat.gcd ℓ m + Nat.gcd m n + Nat.gcd n ℓ := by
  have h := sum3_congr (ℓ := ℓ) (m := m) (n := n)
    (fun i j k _ _ _ => circles_pairs (ℓ := ℓ) (m := m) (n := n) i j k)
  simp only [sum3_add] at h
  have h' : count3 ℓ m n (fun i j k => CircleX ℓ m n i j k ∧ CircleY ℓ m n i j k) +
      count3 ℓ m n (fun i j k => CircleY ℓ m n i j k ∧ CircleZ ℓ m n i j k) +
      count3 ℓ m n (fun i j k => CircleZ ℓ m n i j k ∧ CircleX ℓ m n i j k) =
      count3 ℓ m n (fun i j k => circles ℓ m n i j k = 2) +
      count3 ℓ m n (fun i j k => circles ℓ m n i j k = 3) +
      count3 ℓ m n (fun i j k => circles ℓ m n i j k = 3) +
      count3 ℓ m n (fun i j k => circles ℓ m n i j k = 3) := h
  rw [count_circleXY hℓ hm hn, count_circleYZ hℓ hm hn, count_circleZX hℓ hm hn,
    count_circles_three hℓ hm hn] at h'
  omega

/-- **Corollary 10, cubes in exactly one circle.** -/
theorem count_circles_one (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n) :
    count3 ℓ m n (fun i j k => circles ℓ m n i j k = 1) +
      2 * (Nat.gcd ℓ m + Nat.gcd m n + Nat.gcd n ℓ) =
      ℓ + m + n + 3 * Nat.gcd (Nat.gcd ℓ m) n := by
  have h := sum3_congr (ℓ := ℓ) (m := m) (n := n)
    (fun i j k _ _ _ => circles_singles (ℓ := ℓ) (m := m) (n := n) i j k)
  simp only [sum3_add] at h
  have h' : count3 ℓ m n (CircleX ℓ m n) + count3 ℓ m n (CircleY ℓ m n) +
      count3 ℓ m n (CircleZ ℓ m n) =
      count3 ℓ m n (fun i j k => circles ℓ m n i j k = 1) +
      count3 ℓ m n (fun i j k => circles ℓ m n i j k = 2) +
      count3 ℓ m n (fun i j k => circles ℓ m n i j k = 2) +
      count3 ℓ m n (fun i j k => circles ℓ m n i j k = 3) +
      count3 ℓ m n (fun i j k => circles ℓ m n i j k = 3) +
      count3 ℓ m n (fun i j k => circles ℓ m n i j k = 3) := h
  have h2 := count_circles_two hℓ hm hn
  rw [count_circleX hm hn, count_circleY hℓ hn, count_circleZ hℓ hm,
    count_circles_three hℓ hm hn] at h'
  omega

/-- A cube passed through is left at a point of some grid plane. -/
theorem exit_on_grid {i j k : Nat} (h : Through ℓ m n i j k) :
    m * n ∣ leave ℓ m n i j k ∨ ℓ * n ∣ leave ℓ m n i j k ∨ ℓ * m ∣ leave ℓ m n i j k := by
  rcases through_iff_circles.mp h with hX | hY | hZ
  · exact Or.inl ((circleX_iff_dvd h).mp hX)
  · exact Or.inr (Or.inl ((circleY_iff_dvd h).mp hY))
  · exact Or.inr (Or.inr ((circleZ_iff_dvd h).mp hZ))

/-- The last cube of the box lies in all three circles: it is left at the far corner. -/
theorem last_cube_circles (ℓ m n : Nat) : circles (ℓ + 1) (m + 1) (n + 1) ℓ m n = 3 := by
  have ha : 0 < (m + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos n)
  have hb : 0 < (ℓ + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos ℓ) (Nat.succ_pos n)
  have hc : 0 < (ℓ + 1) * (m + 1) := Nat.mul_pos (Nat.succ_pos ℓ) (Nat.succ_pos m)
  have ex : ℓ * ((m + 1) * (n + 1)) + (m + 1) * (n + 1) = (ℓ + 1) * ((m + 1) * (n + 1)) :=
    (Nat.add_one_mul _ _).symm
  have ey : m * ((ℓ + 1) * (n + 1)) + (ℓ + 1) * (n + 1) = (ℓ + 1) * ((m + 1) * (n + 1)) := by
    rw [← Nat.add_one_mul]
    ac_rfl
  have ez : n * ((ℓ + 1) * (m + 1)) + (ℓ + 1) * (m + 1) = (ℓ + 1) * ((m + 1) * (n + 1)) := by
    rw [← Nat.add_one_mul]
    ac_rfl
  refine (circles_three_iff ℓ m n).mp ⟨?_, ?_, ?_⟩
  · unfold CircleX Through enter leave
    omega
  · unfold CircleY Through enter leave
    omega
  · unfold CircleZ Through enter leave
    omega

/-- At a time at which the diagonal meets a grid plane, `0 < t ≤ ℓ*m*n`, exactly one cube
is passed through and left at that time: the cube just before it.  With `exit_on_grid`,
this matches the crossing points and the end point with the cubes passed through, one
to one. -/
theorem count_left_at {t : Nat} (h0 : 0 < t) (h1 : t ≤ ℓ * (m * n))
    (hev : m * n ∣ t ∨ ℓ * n ∣ t ∨ ℓ * m ∣ t) :
    count3 ℓ m n (fun i j k => Through ℓ m n i j k ∧ leave ℓ m n i j k = t) = 1 := by
  rw [← count_before h0 h1]
  apply count3_congr
  intro i j k _ _ _
  constructor
  · rintro ⟨hT, hL⟩
    unfold Through enter at hT
    unfold leave at hT hL
    unfold Before
    omega
  · intro hB
    unfold Before at hB
    obtain ⟨⟨x1, x2⟩, ⟨y1, y2⟩, ⟨z1, z2⟩⟩ := hB
    have hx : m * n ∣ t → i * (m * n) + m * n = t := fun hd => by
      rcases Nat.lt_or_ge t (i * (m * n) + m * n) with h | h
      · exact (no_multiple_between hd x1 h).elim
      · exact Nat.le_antisymm h x2
    have hy : ℓ * n ∣ t → j * (ℓ * n) + ℓ * n = t := fun hd => by
      rcases Nat.lt_or_ge t (j * (ℓ * n) + ℓ * n) with h | h
      · exact (no_multiple_between hd y1 h).elim
      · exact Nat.le_antisymm h y2
    have hz : ℓ * m ∣ t → k * (ℓ * m) + ℓ * m = t := fun hd => by
      rcases Nat.lt_or_ge t (k * (ℓ * m) + ℓ * m) with h | h
      · exact (no_multiple_between hd z1 h).elim
      · exact Nat.le_antisymm h z2
    have hsome : i * (m * n) + m * n = t ∨ j * (ℓ * n) + ℓ * n = t ∨
        k * (ℓ * m) + ℓ * m = t := by
      rcases hev with h | h | h
      · exact Or.inl (hx h)
      · exact Or.inr (Or.inl (hy h))
      · exact Or.inr (Or.inr (hz h))
    unfold Through enter leave
    omega

/-- **Corollary 10, the place in the Venn diagram is the number of branches.**  A cube
passed through that lies in exactly `c` circles, and is not the last cube, is left at a
point where exactly `2^c` cubes meet. -/
theorem count_at_exit (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n) {i j k : Nat}
    (h : Through ℓ m n i j k) (hlast : leave ℓ m n i j k < ℓ * (m * n)) :
    count3 ℓ m n (fun i' j' k' => Contains ℓ m n i' j' k' (leave ℓ m n i j k)) =
      2 ^ circles ℓ m n i j k := by
  have h0 : 0 < leave ℓ m n i j k := by
    unfold Through at h
    omega
  rw [count_contains hℓ hm hn h0 hlast, circles_eq_crossings h]
  by_cases dx : m * n ∣ leave ℓ m n i j k <;> by_cases dy : ℓ * n ∣ leave ℓ m n i j k <;>
    by_cases dz : ℓ * m ∣ leave ℓ m n i j k <;> simp [dx, dy, dz]

/-- Of these `2^c` cubes the diagonal passes through two: the cube itself and the next
cube. -/
theorem count_through_at_exit (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n) {i j k : Nat}
    (h : Through ℓ m n i j k) (hlast : leave ℓ m n i j k < ℓ * (m * n)) :
    count3 ℓ m n (fun i' j' k' =>
      Contains ℓ m n i' j' k' (leave ℓ m n i j k) ∧ Through ℓ m n i' j' k') = 2 := by
  have h0 : 0 < leave ℓ m n i j k := by
    unfold Through at h
    omega
  rw [count_through_at hℓ hm hn h0 hlast, ite_eq_left (exit_on_grid h)]

/-- The other `2^c - 2` cubes meet the diagonal at that point only. -/
theorem count_touch_at_exit (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n) {i j k : Nat}
    (h : Through ℓ m n i j k) (hlast : leave ℓ m n i j k < ℓ * (m * n)) :
    count3 ℓ m n (fun i' j' k' =>
      Contains ℓ m n i' j' k' (leave ℓ m n i j k) ∧ Touch ℓ m n i' j' k') + 2 =
      2 ^ circles ℓ m n i j k := by
  have h0 : 0 < leave ℓ m n i j k := by
    unfold Through at h
    omega
  have e := count_touch_at hℓ hm hn h0 hlast
  rw [ite_eq_left (exit_on_grid h), ← count_contains hℓ hm hn h0 hlast,
    count_at_exit hℓ hm hn h hlast] at e
  exact e

end Regions

/-! ## 8. Examples

Three boxes of the table in section 8.3: 2 × 3 × 5, 2 × 4 × 5 and 8 × 12 × 15.  Then three
small boxes of sections 1 and 7.1, counted cube by cube: these do not use the theorems above. -/

/-- 2 × 3 × 5: eight cubes are passed through (counted cube by cube). -/
theorem example_2_3_5 : count3 2 3 5 (Through 2 3 5) = 8 := by decide

/-- 2 × 4 × 5: eight cubes are passed through (counted cube by cube). -/
theorem example_2_4_5 : count3 2 4 5 (Through 2 4 5) = 8 := by decide

/-- 8 × 12 × 15: twenty-eight cubes are passed through (from Theorem 8). -/
theorem example_8_12_15 : count3 8 12 15 (Through 8 12 15) = 28 := by
  have h := through_count (ℓ := 8) (m := 12) (n := 15) (by decide) (by decide) (by decide)
  have g1 : Nat.gcd 8 12 = 4 := by decide
  have g2 : Nat.gcd 12 15 = 3 := by decide
  have g3 : Nat.gcd 15 8 = 1 := by decide
  have g4 : Nat.gcd (Nat.gcd 8 12) 15 = 1 := by decide
  omega

/-- 8 × 12 × 15: ten cubes are touched at a single point, none of them at a vertex. -/
theorem example_8_12_15_touch :
    count3 8 12 15 (Touch 8 12 15) = 10 ∧ count3 8 12 15 (TouchVertex 8 12 15) = 0 := by
  have h := touch_count (ℓ := 8) (m := 12) (n := 15) (by decide) (by decide) (by decide)
  have v := touchVertex_count (ℓ := 8) (m := 12) (n := 15) (by decide) (by decide) (by decide)
  have g1 : Nat.gcd 8 12 = 4 := by decide
  have g2 : Nat.gcd 12 15 = 3 := by decide
  have g3 : Nat.gcd 15 8 = 1 := by decide
  have g4 : Nat.gcd (Nat.gcd 8 12) 15 = 1 := by decide
  omega

/-- 2 × 2 × 2: two cubes are passed through, and the other six are touched at the
centre only, each at a vertex. -/
theorem example_2_2_2 :
    count3 2 2 2 (Through 2 2 2) = 2 ∧ count3 2 2 2 (TouchVertex 2 2 2) = 6 ∧
      count3 2 2 2 (TouchEdge 2 2 2) = 0 := by decide

/-- 1 × 2 × 2: two cubes are touched at a single point inside an edge, none at a vertex. -/
theorem example_1_2_2 :
    count3 1 2 2 (Touch 1 2 2) = 2 ∧ count3 1 2 2 (TouchVertex 1 2 2) = 0 ∧
      count3 1 2 2 (TouchEdge 1 2 2) = 2 := by decide

/-- 2 × 2 × 4: four cubes are passed through, six are touched at a vertex only, and
none inside an edge only. -/
theorem example_2_2_4 :
    count3 2 2 4 (Through 2 2 4) = 4 ∧ count3 2 2 4 (TouchVertex 2 2 4) = 6 ∧
      count3 2 2 4 (TouchEdge 2 2 4) = 0 := by decide

#print axioms through_iff_exists_inside
#print axioms meets_iff_exists_on
#print axioms touch_single_point
#print axioms contains_iff_on
#print axioms count_contains
#print axioms through_iff_not_mixed
#print axioms touch_of_mixed
#print axioms count_through_at
#print axioms count_touch_at
#print axioms vertex_through_iff
#print axioms vertex_touch_iff
#print axioms edge_xy_through_iff
#print axioms face_x_through
#print axioms through_count
#print axioms through_count_formula
#print axioms touch_count
#print axioms touch_on_two_planes
#print axioms touch_time_bounds
#print axioms touchVertex_count
#print axioms touchEdge_count
#print axioms count_circles_one
#print axioms count_circles_two
#print axioms count_circles_three
#print axioms circles_eq_crossings
#print axioms last_cube_circles
#print axioms count_left_at
#print axioms count_at_exit
#print axioms count_through_at_exit
#print axioms count_touch_at_exit
#print axioms example_2_3_5
#print axioms example_2_2_4
#print axioms example_8_12_15

end ThreeBranches.Supplement
