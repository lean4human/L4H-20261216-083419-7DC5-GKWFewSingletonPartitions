import Mathlib

open Filter Topology
open scoped Classical

abbrev GKWPoint (q d : ℕ) := Fin d → Fin q

def gkwCube {q d : ℕ} (B : Set (GKWPoint q d)) (r : ℕ) : Prop :=
  ∃ (S : Finset (Fin d)) (a : GKWPoint q d),
    S.card = r ∧ B = {x | ∀ i, i ∉ S → x i = a i}

def gkwPartitions (q d : ℕ) (D : Set ℕ) (A : Set (GKWPoint q d)) :=
  {P : Set (Set (GKWPoint q d)) |
    (∀ B ∈ P, ∃ r ∈ D, gkwCube B r) ∧
    P.Pairwise Disjoint ∧ ⋃₀ P = A}

noncomputable def gkwF (q d : ℕ) (D : Set ℕ) : ℝ :=
  (gkwPartitions q d D Set.univ).ncard

noncomputable def gkwN (d : ℕ) : ℝ := (2 : ℝ)^(d-1)
noncomputable def gkwP : ℝ := Real.sqrt 3 - 1
noncomputable def gkwAlpha : ℝ := (1 - gkwP) / 2
noncomputable def gkwGamma : ℝ := -Real.log gkwP - gkwAlpha
noncomputable def gkwCount {q d : ℕ} (P : Set (Set (GKWPoint q d))) (r : ℕ) :=
  {B ∈ P | gkwCube B r}.ncard

noncomputable def gkwCovered {q d : ℕ} (P : Set (Set (GKWPoint q d))) (I : Set ℕ) :=
  {v | ∃ B ∈ P, v ∈ B ∧ ∃ r ∈ I, gkwCube B r}.ncard

noncomputable def gkwProb {q d : ℕ} (D : Set ℕ)
    (E : Set (Set (GKWPoint q d)) → Prop) : ℝ :=
  ({P ∈ gkwPartitions q d D Set.univ | E P}.ncard : ℝ) / gkwF q d D

def gkwSide {d : ℕ} (v : GKWPoint 2 d) : ℕ :=
  (∑ i, (v i).val) % 2

def gkwBalanced {d : ℕ} (A : Set (GKWPoint 2 d)) (b : ℕ) : Prop :=
  ∀ j : ℕ, j < 2 → {v ∈ A | gkwSide v = j}.ncard = b

noncomputable def gkwPsi (q x : ℝ) : ℝ :=
  Real.log (1 + q/2)/2 - x - (1-2*x)/2 * Real.log (1-2*x) - x * Real.log q
noncomputable def gkwC : ℝ := (1-gkwP) / gkwP^4
noncomputable def gkwRho (d : ℕ) : ℝ := (Real.log d / d)^(1/3:ℝ)

def gkwPack {d : ℕ} (U : Set (GKWPoint 2 d)) (B : Set (Set (GKWPoint 2 d))) :=
  B.Pairwise Disjoint ∧ ∀ F ∈ B, gkwCube F 2 ∧ Disjoint F U

noncomputable def gkwI {d : ℕ} (U : Set (GKWPoint 2 d)) (t : ℝ) :=
  ∑ B : Set (Set (GKWPoint 2 d)), if gkwPack U B then
    (t / Nat.choose d 2) ^ B.ncard else (0:ℝ)

noncomputable def gkwVac {d : ℕ} (t : ℝ) (U : Set (GKWPoint 2 d)) (v : GKWPoint 2 d) :=
  gkwI (insert v U) t / gkwI U t

noncomputable def gkwDeg {d : ℕ} (A : Set (GKWPoint 2 d)) (v : GKWPoint 2 d) :=
  {w ∈ A | {i | w i ≠ v i}.ncard = 1}.ncard

def wishpool_target_prop : Prop :=
  ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ᶠ d : ℕ in atTop,
    ∃ A ⊆ gkwPartitions 2 d {0,1,2} Set.univ, A.Nonempty ∧
      (∀ P ∈ A, ∀ j : ℕ, j < 2 →
        ({v : GKWPoint 2 d | {v} ∈ P ∧ gkwSide v = j}.ncard : ℝ) ≤ C * gkwN d * gkwRho d) ∧
      gkwN d * (Real.log d - 1 + gkwGamma) - K * gkwN d * gkwRho d * Real.log d ≤
        Real.log A.ncard
