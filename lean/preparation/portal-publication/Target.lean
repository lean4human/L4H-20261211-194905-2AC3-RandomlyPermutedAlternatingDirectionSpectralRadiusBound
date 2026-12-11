import Mathlib

open scoped Matrix

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℕ),
    0 < n → (∀ i, 0 < d i) →
    let Index := Σ i : Fin n, Fin (d i)
    ∀ (A : Matrix Index Index ℝ),
      A.det ≠ 0 →
      let gram := A.transpose * A
      (∀ (i : Fin n) (j k : Fin (d i)),
        gram ⟨i, j⟩ ⟨i, k⟩ = (if j = k then 1 else 0)) →
      let identity : Matrix Index Index ℝ := 1
      let lowerGram (σ : Equiv.Perm (Fin n)) : Matrix Index Index ℝ :=
        fun i j => if σ.symm j.1 ≤ σ.symm i.1 then gram i j else 0
      let update (σ : Equiv.Perm (Fin n)) :
          Matrix (Sum Index Index) (Sum Index Index) ℝ :=
        let L := lowerGram σ
        (Matrix.fromBlocks L 0 A identity)⁻¹ *
          Matrix.fromBlocks (L - gram) A.transpose 0 identity
      let meanUpdate :=
        ((n.factorial : ℝ)⁻¹) • Finset.univ.sum update
      let complexUpdate : Matrix (Sum Index Index) (Sum Index Index) ℂ :=
        fun i j => (meanUpdate i j : ℂ)
      ∃ leastEigenvalue : ℝ,
        (leastEigenvalue • identity - gram).det = 0 ∧
        (∀ t : ℝ, (t • identity - gram).det = 0 → leastEigenvalue ≤ t) ∧
        ∀ z : ℂ,
          (z • (1 : Matrix (Sum Index Index) (Sum Index Index) ℂ) -
            complexUpdate).det = 0 →
          ‖z‖ ≤ 1 - leastEigenvalue / 2
