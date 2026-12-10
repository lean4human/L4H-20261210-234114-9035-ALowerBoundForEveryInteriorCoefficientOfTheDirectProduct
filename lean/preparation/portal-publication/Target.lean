import Mathlib

-- note.tex, proof of Theorem 1, gives q-Pascal, its boundary values and the zero extension.
noncomputable def gaussian : ℕ → ℕ → Polynomial ℤ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 =>
      gaussian n (k + 1) + Polynomial.X ^ (n - k) * gaussian n k

-- note.tex, (fitting). By monotonicity the cross inequality is equivalent to a_μ ≤ b_1.
def fitting {μ : ℕ} (a b : Fin μ → ℕ) : Prop :=
  StrictMono a ∧ StrictMono b ∧ ∀ i j, a i ≤ b j

-- note.tex, under “Constant base shifts and neighboring statements”, defines b_{n,ρ} by a product of sums of powers.
noncomputable def baseFactor (n ρ : ℕ) : Polynomial ℤ :=
  (Finset.range n).prod (fun j =>
    (Finset.range ρ).sum (fun l => Polynomial.X ^ ((j + 1) * l)))

-- note.tex, under “Constant base shifts and neighboring statements”, defines A_ρ. Reversing a gives B_ρ.
noncomputable def baseProduct {μ : ℕ} (ρ : ℕ) (a b : Fin μ → ℕ) : Polynomial ℤ :=
  Finset.univ.prod (fun i : Fin μ =>
    (gaussian (b i) (a i)).comp (Polynomial.X ^ ρ) * baseFactor (b i - a i) ρ)

-- note.tex, proof of (flatbase), gives the direct degree d_ρ as the sum of D_ρ.
def directDegree {μ : ℕ} (ρ : ℕ) (a b : Fin μ → ℕ) : ℕ :=
  Finset.univ.sum (fun i : Fin μ =>
    let r := b i - a i
    ρ * a i * r + (ρ - 1) * r * (r + 1) / 2)

def wishpool_target_prop : Prop :=
  ∀ (μ : ℕ) (a b : Fin μ → ℕ), fitting a b → 3 ≤ μ →
    ∀ ρ : ℕ, 1 ≤ ρ →
      let d := directDegree ρ a b
      let A := baseProduct ρ a b
      A.natDegree = d ∧ A.coeff 0 = 1 ∧ A.coeff d = 1 ∧
        ∀ j : ℕ, 1 ≤ j → j < d → 2 ≤ A.coeff j
