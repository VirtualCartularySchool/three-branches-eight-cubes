import ThreeBranchesSupplement

/-!
# A table of counts from the Lean definitions

This file proves nothing.  It evaluates the definitions of
`ThreeBranchesSupplement.lean` on a list of boxes and prints one line per box:

    ℓ m n  through  touch  touchVertex  touchEdge  circles=1  circles=2  circles=3

The finite check `verify_supplement.py` compares these lines with its own
enumeration, which sweeps along the diagonal and does not use the entry and exit
times of the Lean file.
-/

open ThreeBranches.Supplement

def row (ℓ m n : Nat) : String :=
  let through := count3 ℓ m n (Through ℓ m n)
  let touch := count3 ℓ m n (Touch ℓ m n)
  let vertex := count3 ℓ m n (TouchVertex ℓ m n)
  let edge := count3 ℓ m n (TouchEdge ℓ m n)
  let one := count3 ℓ m n (fun i j k => circles ℓ m n i j k = 1)
  let two := count3 ℓ m n (fun i j k => circles ℓ m n i j k = 2)
  let three := count3 ℓ m n (fun i j k => circles ℓ m n i j k = 3)
  s!"{ℓ} {m} {n} {through} {touch} {vertex} {edge} {one} {two} {three}"

def extraBoxes : List (Nat × Nat × Nat) :=
  [(8, 12, 15), (6, 10, 15), (10, 15, 21), (12, 18, 24), (16, 16, 16), (20, 30, 12),
   (30, 42, 70)]

#eval do
  for ℓ in [1:9] do
    for m in [1:9] do
      for n in [1:9] do
        IO.println (row ℓ m n)
  for (ℓ, m, n) in extraBoxes do
    IO.println (row ℓ m n)
