import ThreeBranches
import ThreeBranchesSupplement
set_option warningAsError true

/-!
# Link between `ThreeBranchesSupplement.lean` and `ThreeBranches.lean`

`ThreeBranches.lean` (section 6 of the paper) proves, at one lattice point `p`, that the eight
regions of the three-circle Venn diagram correspond to the eight unit cubes
`cubeLowerCorner p s`, `s` a signature of three bits.  It also defines the
normalization `normal` of integer triples and the map `diff` to the lattice of
the hexagon.

This file states, with those declarations, which of the eight cubes the space
diagonal passes through: the two whose signature has normal form zero, that is,
the regions `outside` (000) and `xyz` (111), the two regions that `diff` sends to
the origin.  The other six cubes meet the diagonal at `p` only.
-/

namespace ThreeBranches.Supplement

open ThreeBranches

/-- A bit as a number: `true` (the lower side, inside the circle) is 1. -/
def bit (b : Bool) : Nat := if b then 1 else 0

/-- A signature as an integer triple of the paper. -/
def sigTriple (s : Signature) : Triple :=
  ⟨(bit s.1 : Nat), (bit s.2.1 : Nat), (bit s.2.2 : Nat)⟩

theorem bit_le_one (b : Bool) : bit b ≤ 1 := by
  cases b <;> decide

/-- The lower corner of the paper's cube, in natural numbers. -/
theorem corner_coordinate {p q : Nat} {b : Bool}
    (h : lowerCoordinate (p : Int) b = (q : Int)) : q + bit b = p := by
  cases b
  · have h' : (p : Int) = q := h
    show q + 0 = p
    omega
  · have h' : (p : Int) - 1 = q := h
    show q + 1 = p
    omega

/-- For bits, the normal form `nf` of section 8 and the normalization `normal` of
`ThreeBranches.lean` vanish together. -/
theorem nf_zero_iff_normal_zero (s : Signature) :
    nf (bit s.1) (bit s.2.1) (bit s.2.2) = (0, 0, 0) ↔ normal (sigTriple s) = ⟨0, 0, 0⟩ := by
  rcases s with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

/-- The normalization of a signature is zero exactly for the regions `outside` and `xyz`. -/
theorem normal_zero_iff_region (s : Signature) :
    normal (sigTriple s) = ⟨0, 0, 0⟩ ↔ vennRegionOf s = .outside ∨ vennRegionOf s = .xyz := by
  rcases s with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

/-- The normalization of a signature is zero exactly when `diff` sends it to the origin
of the lattice of the hexagon. -/
theorem normal_zero_iff_diff_zero (s : Signature) :
    normal (sigTriple s) = ⟨0, 0, 0⟩ ↔ diff (sigTriple s) = (0, 0) := by
  rcases s with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

/-- **The hexagon in the coordinates of `diff`.**  Put `u = (1,0)`, `v = (0,1)` and
`w = (-1,-1)`, so that `u + v + w = 0`.  The signatures 000 and 111 are sent to the
origin, and the other six to `u, -u, v, -v, w, -w`: six different points. -/
theorem diff_signature_table :
    diff (sigTriple (false, false, false)) = (0, 0) ∧
    diff (sigTriple (true, true, true)) = (0, 0) ∧
    diff (sigTriple (true, false, false)) = (1, 0) ∧
    diff (sigTriple (false, true, true)) = (-1, 0) ∧
    diff (sigTriple (false, true, false)) = (0, 1) ∧
    diff (sigTriple (true, false, true)) = (0, -1) ∧
    diff (sigTriple (false, false, true)) = (-1, -1) ∧
    diff (sigTriple (true, true, false)) = (1, 1) := by decide

section Bridge

variable {ℓ m n p1 p2 p3 i j k t : Nat}

/-- **The eight cubes of the paper, and the diagonal.**  Let `(p1,p2,p3)` be a lattice
point of the diagonal, reached at the time `t`, and let `(i,j,k)` be the lower corner
`cubeLowerCorner p s` of the paper.  The diagonal passes through that cube exactly
when the normalization of the signature is zero. -/
theorem through_iff_normal_zero (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n)
    (h1 : p1 * (m * n) = t) (h2 : p2 * (ℓ * n) = t) (h3 : p3 * (ℓ * m) = t)
    (s : Signature)
    (hq : cubeLowerCorner ⟨(p1 : Nat), (p2 : Nat), (p3 : Nat)⟩ s =
      ⟨(i : Nat), (j : Nat), (k : Nat)⟩) :
    Through ℓ m n i j k ↔ normal (sigTriple s) = ⟨0, 0, 0⟩ := by
  have cx := corner_coordinate (congrArg Triple.x hq)
  have cy := corner_coordinate (congrArg Triple.y hq)
  have cz := corner_coordinate (congrArg Triple.z hq)
  rw [← nf_zero_iff_normal_zero]
  refine vertex_through_iff (t := t) hℓ hm hn (bit_le_one _) (bit_le_one _) (bit_le_one _)
    ?_ ?_ ?_
  · rw [cx]
    exact h1
  · rw [cy]
    exact h2
  · rw [cz]
    exact h3

/-- The same statement with the regions of the Venn diagram of the paper: the diagonal
passes through the cubes of the regions `outside` (000) and `xyz` (111). -/
theorem through_iff_region (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n)
    (h1 : p1 * (m * n) = t) (h2 : p2 * (ℓ * n) = t) (h3 : p3 * (ℓ * m) = t)
    (s : Signature)
    (hq : cubeLowerCorner ⟨(p1 : Nat), (p2 : Nat), (p3 : Nat)⟩ s =
      ⟨(i : Nat), (j : Nat), (k : Nat)⟩) :
    Through ℓ m n i j k ↔ vennRegionOf s = .outside ∨ vennRegionOf s = .xyz := by
  rw [through_iff_normal_zero hℓ hm hn h1 h2 h3 s hq, normal_zero_iff_region]

/-- The same statement with the lattice of the hexagon: the diagonal passes through the
two cubes whose signature `diff` sends to the origin. -/
theorem through_iff_diff_zero (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n)
    (h1 : p1 * (m * n) = t) (h2 : p2 * (ℓ * n) = t) (h3 : p3 * (ℓ * m) = t)
    (s : Signature)
    (hq : cubeLowerCorner ⟨(p1 : Nat), (p2 : Nat), (p3 : Nat)⟩ s =
      ⟨(i : Nat), (j : Nat), (k : Nat)⟩) :
    Through ℓ m n i j k ↔ diff (sigTriple s) = (0, 0) := by
  rw [through_iff_normal_zero hℓ hm hn h1 h2 h3 s hq, normal_zero_iff_diff_zero]

/-- The other six cubes, the six vertices of the hexagon, meet the diagonal at the
lattice point only. -/
theorem touch_iff_diff_ne_zero (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n)
    (h1 : p1 * (m * n) = t) (h2 : p2 * (ℓ * n) = t) (h3 : p3 * (ℓ * m) = t)
    (s : Signature)
    (hq : cubeLowerCorner ⟨(p1 : Nat), (p2 : Nat), (p3 : Nat)⟩ s =
      ⟨(i : Nat), (j : Nat), (k : Nat)⟩) :
    (Touch ℓ m n i j k ∧ enter ℓ m n i j k = t) ↔ diff (sigTriple s) ≠ (0, 0) := by
  have cx := corner_coordinate (congrArg Triple.x hq)
  have cy := corner_coordinate (congrArg Triple.y hq)
  have cz := corner_coordinate (congrArg Triple.z hq)
  rw [Ne, ← normal_zero_iff_diff_zero, ← nf_zero_iff_normal_zero]
  refine vertex_touch_iff (t := t) hℓ hm hn (bit_le_one _) (bit_le_one _) (bit_le_one _)
    ?_ ?_ ?_
  · rw [cx]
    exact h1
  · rw [cy]
    exact h2
  · rw [cz]
    exact h3

end Bridge

#print axioms diff_signature_table
#print axioms through_iff_normal_zero
#print axioms through_iff_region
#print axioms through_iff_diff_zero
#print axioms touch_iff_diff_ne_zero

end ThreeBranches.Supplement
