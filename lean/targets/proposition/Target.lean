import Mathlib

open MeasureTheory Matrix
open scoped BigOperators Matrix

/-- The real off-diagonal entry of the fully symmetric state. All subtractions
in the source formula are in ℝ, including those involving the mode count. -/
noncomputable def CamargoNishidaGaussian.eMinus (a : ℝ) (N : ℕ) : ℝ :=
  ((a ^ 2 - 1) * ((N : ℝ) - 2) -
      Real.sqrt (a ^ 2 - 1) *
        Real.sqrt ((a ^ 2 - 1) * (N : ℝ) ^ 2 + 4 * ((N : ℝ) - 1))) /
    (2 * a * ((N : ℝ) - 1))

/-- The fully symmetric matrix on a finite coordinate index. The physical
mode count is N; in applications it is the cardinality of the index. -/
noncomputable def CamargoNishidaGaussian.symmetricMatrix {ι : Type*} [DecidableEq ι] (a : ℝ) (N : ℕ) :
    Matrix ι ι ℝ :=
  fun i j => if i = j then a else CamargoNishidaGaussian.eMinus a N

/-- The density kernel of a pure real Gaussian state with precision M. -/
noncomputable def CamargoNishidaGaussian.gaussianKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (q q' : ι → ℝ) : ℝ :=
  Real.sqrt (Matrix.det (Real.pi⁻¹ • M)) *
    Real.exp (-(q ⬝ᵥ (M *ᵥ q) + q' ⬝ᵥ (M *ᵥ q')) / 2)

/-- A coordinate is a party label together with a local mode label. -/
abbrev CamargoNishidaGaussian.Mode (parties : List ℕ) :=
  Σ k : Fin parties.length, Fin (parties.get k)

/-- The fully symmetric state in party coordinates. -/
noncomputable def CamargoNishidaGaussian.partyMatrix (a : ℝ) (parties : List ℕ) :
    Matrix (CamargoNishidaGaussian.Mode parties) (CamargoNishidaGaussian.Mode parties) ℝ :=
  CamargoNishidaGaussian.symmetricMatrix a parties.sum

/-- The primed coordinate of party k in replica i is the unprimed
coordinate of replica g_k(i), with the same local mode label. -/
noncomputable def CamargoNishidaGaussian.primed {R : Type*} (parties : List ℕ)
    (g : Fin parties.length → Equiv.Perm R)
    (x : R → CamargoNishidaGaussian.Mode parties → ℝ) (i : R) : CamargoNishidaGaussian.Mode parties → ℝ :=
  fun p => x (g p.1 i) p

/-- The twisted replica contraction as a real Lebesgue integral. -/
noncomputable def CamargoNishidaGaussian.Z {R : Type*} [Fintype R] (parties : List ℕ)
    (M : Matrix (CamargoNishidaGaussian.Mode parties) (CamargoNishidaGaussian.Mode parties) ℝ)
    (g : Fin parties.length → Equiv.Perm R) : ℝ :=
  ∫ x : R → CamargoNishidaGaussian.Mode parties → ℝ,
    ∏ i : R, CamargoNishidaGaussian.gaussianKernel M (x i) (CamargoNishidaGaussian.primed parties g x i)

/-- The replica torus for three parties. -/
abbrev CamargoNishidaGaussian.Replica3 (n : ℕ) := Fin n × Fin n

/-- Increment the first coordinate: consecutive cycles in the source. -/
noncomputable def CamargoNishidaGaussian.g_A (n : ℕ) : Equiv.Perm (CamargoNishidaGaussian.Replica3 n) :=
  Equiv.prodCongr (finRotate n) (Equiv.refl (Fin n))

/-- Increment the second coordinate: cycles with source stride n. -/
noncomputable def CamargoNishidaGaussian.g_B (n : ℕ) : Equiv.Perm (CamargoNishidaGaussian.Replica3 n) :=
  Equiv.prodCongr (Equiv.refl (Fin n)) (finRotate n)

/-- The third party has no twist. -/
noncomputable def CamargoNishidaGaussian.g_C (n : ℕ) : Equiv.Perm (CamargoNishidaGaussian.Replica3 n) := Equiv.refl _

noncomputable def CamargoNishidaGaussian.twists3 (n : ℕ) : Fin 3 → Equiv.Perm (CamargoNishidaGaussian.Replica3 n) :=
  fun k => if k = 0 then CamargoNishidaGaussian.g_A n else if k = 1 then CamargoNishidaGaussian.g_B n else CamargoNishidaGaussian.g_C n

/-- The tripartite replica integral has n² copies. -/
noncomputable def CamargoNishidaGaussian.Z3 (n NA NB NC : ℕ) (a : ℝ) : ℝ :=
  CamargoNishidaGaussian.Z [NA, NB, NC] (CamargoNishidaGaussian.partyMatrix a [NA, NB, NC]) (CamargoNishidaGaussian.twists3 n)

/-- For two parties the first is cycled and the second is untwisted. -/
noncomputable def CamargoNishidaGaussian.twists2 (n : ℕ) : Fin 2 → Equiv.Perm (Fin n) :=
  fun k => if k = 0 then finRotate n else Equiv.refl _

noncomputable def CamargoNishidaGaussian.Z2 (n NL NR : ℕ) (a : ℝ) : ℝ :=
  CamargoNishidaGaussian.Z [NL, NR] (CamargoNishidaGaussian.partyMatrix a [NL, NR]) (CamargoNishidaGaussian.twists2 n)

/-- Sₙ⁽³⁾ includes the factor 1/n and the n²-th power of Z₁. -/
noncomputable def CamargoNishidaGaussian.S3 (n NA NB NC : ℕ) (a : ℝ) : ℝ :=
  (1 / (1 - (n : ℝ))) * (1 / (n : ℝ)) *
    Real.log (CamargoNishidaGaussian.Z3 n NA NB NC a / (CamargoNishidaGaussian.Z3 1 NA NB NC a) ^ (n ^ 2))

/-- Sₙ⁽²⁾ includes the n-th power of Z₁. -/
noncomputable def CamargoNishidaGaussian.S2 (n NL NR : ℕ) (a : ℝ) : ℝ :=
  (1 / (1 - (n : ℝ))) * Real.log (CamargoNishidaGaussian.Z2 n NL NR a / (CamargoNishidaGaussian.Z2 1 NL NR a) ^ n)

/-- Genuine tripartite multi-entropy subtracts half the three bipartite entropies. -/
noncomputable def CamargoNishidaGaussian.GM3 (n NA NB NC : ℕ) (a : ℝ) : ℝ :=
  CamargoNishidaGaussian.S3 n NA NB NC a -
    (1 / 2) * (CamargoNishidaGaussian.S2 n (NA + NB) NC a + CamargoNishidaGaussian.S2 n (NB + NC) NA a +
      CamargoNishidaGaussian.S2 n (NC + NA) NB a)

/-- Fixed-squeezing bounds at the Page and multi-entropy configurations. -/
def wishpool_target_prop : Prop :=
  ∀ (a : ℝ), 1 < a →
    ∃ (K : ℝ), 0 < K ∧
      ∀ (k : ℕ), 0 < k →
        (|CamargoNishidaGaussian.GM3 3 (2 * k) k k a +
              (1 / 12 : ℝ) * Real.log ((4 * (k : ℝ)) * (a ^ 2 - 1)) -
              (1 / 12 : ℝ) * Real.log (400 / 27 : ℝ)| ≤
            K / (4 * (k : ℝ))) ∧
        (|CamargoNishidaGaussian.GM3 3 k k k a +
              (1 / 12 : ℝ) * Real.log ((3 * (k : ℝ)) * (a ^ 2 - 1)) -
              (1 / 12 : ℝ) * Real.log (27 / 2 : ℝ)| ≤
            K / (3 * (k : ℝ)))
