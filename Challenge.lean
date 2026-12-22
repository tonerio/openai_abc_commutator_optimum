module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Perm

@[expose] public section
noncomputable section
-- Isolated statement placeholders; the proof modules never import this file.
set_option warn.sorry false

namespace SignCommutator.ABC
variable {n : ℕ}
theorem joint_square (I : Finset (Fin n)) (d : Fin n → ℕ) (y : Fin n → ℝ) {p M : ℝ} (hp : 0 < p) (hd : ∀ i ∈ I, (d i : ℝ) ≤ p)
    (moment : ∑ i, y i = n*M) : (11*p*n - 35*p*Iᶜ.card - 120*(∑ i ∈ I, (d i : ℝ)))*M^2 + 4*p*(3*n*M^2 - ∑ i, (y i)^2) ≤
    20*M*(∑ i ∈ I, (p-2*d i)*y i) := by sorry
theorem budget (I : Finset (Fin n)) (d : Fin n → ℕ) (y : Fin n → ℝ) {q : ℕ} (hq : 2 ≤ q) {M c : ℝ} (hc : 0 ≤ c)
    (omitBound : (Iᶜ.card : ℝ) ≤ c*n) (degree : (∑ i ∈ I, (d i : ℝ)) ≤ c*n*q) (hd : ∀ i ∈ I, d i < q) (moment : ∑ i, y i = n*M) :
    (11-275*c)*(q-1:ℝ)*n*M^2 + 4*(q-1:ℝ)*(3*n*M^2 - ∑ i, (y i)^2) ≤ 20*M*(∑ i ∈ I, ((q-1:ℝ)-2*d i)*y i) := by sorry
def form {f : ℕ} (A : Fin n → Fin f → ℝ) (I : Finset (Fin n)) (q : ℕ) (d : Fin n → ℕ) (v : Fin f → ℝ) : ℝ :=
  ∑ i ∈ I, ((q-1:ℝ)-2*d i)*(∑ j, A i j * v j)^2
theorem positive {f q : ℕ} (hn : 0 < n) (hq : 2 ≤ q) (A : Fin n → Fin f → ℝ) (I : Finset (Fin n)) (d : Fin n → ℕ)
    {c : ℝ} (hc : 0 ≤ c) (omitBound : (Iᶜ.card : ℝ) ≤ c*n) (degree : (∑ i ∈ I, (d i : ℝ)) ≤ c*n*q) (hd : ∀ i ∈ I, d i < q)
    (v : Fin f → ℝ) (hv : v ≠ 0) (m2 : ∑ i, (∑ j, A i j * v j)^2 = n * ∑ j, (v j)^2)
    (m4 : ∑ i, (∑ j, A i j * v j)^4 ≤ 3*n*(∑ j, (v j)^2)^2) (h : c < 1/25 ∨ (c = 1/25 ∧
      ∑ i, (∑ j, A i j * v j)^4 < 3*n*(∑ j, (v j)^2)^2)) : 0 < form A I q d v := by sorry
theorem rational_endpoint {f q : ℕ} (hn : 0 < n) (hq : 2 ≤ q) (A : Fin n → Fin f → ℝ) (rat : ∀ i j, ∃ r : ℚ, A i j = r)
    (I : Finset (Fin n)) (d : Fin n → ℕ) (om : (Iᶜ.card : ℝ) ≤ n/25) (dg : (∑ i ∈ I, (d i : ℝ)) ≤ (n:ℝ)*q/25)
    (hd : ∀ i ∈ I, d i < q) (m2 : ∀ v : Fin f → ℝ, ∑ i, (∑ j, A i j * v j)^2 = n * ∑ j, (v j)^2)
    (m4 : ∀ v : Fin f → ℝ, ∑ i, (∑ j, A i j * v j)^4 ≤ 3*n*(∑ j, (v j)^2)^2)
    (v : Fin f → ℝ) (hv : v ≠ 0) : 0 < form A I q d v := by sorry
theorem sign_commutator {f q : ℕ} (hn : 0 < n) (hq : 2 ≤ q) (A : Fin n → Fin f → ℝ) (sign : ∀ i j, A i j = 1 ∨ A i j = -1)
    (I : Finset (Fin n)) (d : Fin n → ℕ) (om : 25 * Iᶜ.card ≤ n) (dg : 25 * (∑ i ∈ I, d i) ≤ n*q) (hd : ∀ i ∈ I, d i < q)
    (m2 : ∀ v : Fin f → ℝ, ∑ i, (∑ j, A i j * v j)^2 = n * ∑ j, (v j)^2)
    (m4 : ∀ v : Fin f → ℝ, ∑ i, (∑ j, A i j * v j)^4 ≤ 3*n*(∑ j, (v j)^2)^2)
    (v : Fin f → ℝ) (hv : v ≠ 0) : 0 < form A I q d v := by sorry
theorem scalar_endpoint : ∃ (I : Finset (Fin 25)) (d : Fin 25 → ℕ) (y : Fin 25 → ℚ),
      25 * Iᶜ.card = 25 ∧ 25 * (∑ i ∈ I, d i) = 25*2 ∧ (∀ i ∈ I, d i < 2) ∧ (∀ i, 0 < y i) ∧ ∑ i, y i = 25 ∧ ∑ i, (y i)^2 = 3*25 ∧
      (∑ i ∈ I, (1-2*(d i:ℚ))*y i) = 0 := by sorry
end SignCommutator.ABC

namespace SignCommutator.ABC.Sharp
section Moments
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
omit [DecidableEq ι] in
theorem moments (A : α → ι → ℝ) (sign : ∀ r i, A r i = 1 ∨ A r i = -1)
    (symm : ∀ σ : Equiv.Perm ι, ∃ e : Equiv.Perm α, ∀ r i, A r (σ i) = A (e r) i)
    (m₂ : ∑ r, (∑ i, A r i)^2 = (Fintype.card α : ℝ) * Fintype.card ι) (m₄ : ∑ r, (∑ i, A r i)^4 =
      (Fintype.card α:ℝ) * (3*(Fintype.card ι:ℝ)^2 - 2*Fintype.card ι)) (v : ι → ℝ) :
    (∑ r, (∑ i, A r i * v i)^2 = (Fintype.card α : ℝ) * ∑ i, (v i)^2) ∧ (∑ r, (∑ i, A r i * v i)^4 = (Fintype.card α:ℝ) *
      (3*(∑ i, (v i)^2)^2 - 2*∑ i, (v i)^4)) := by sorry
end Moments
def Obstruction (c : ℝ) : Prop := ∃ n f : ℕ, 0 < n ∧ 0 < f ∧ ∃ (A : Fin n → Fin f → ℝ) (I : Finset (Fin n)) (d : Fin n → ℕ),
    (∀ i j, A i j = 1 ∨ A i j = -1) ∧ (Iᶜ.card:ℝ) ≤ c*n ∧ (∑ i ∈ I, (d i : ℝ)) ≤ c*n*2 ∧ (∀ i ∈ I, d i < 2) ∧
    (∀ v : Fin f → ℝ, ∑ i, (∑ j, A i j * v j)^2 = n * ∑ j, (v j)^2) ∧
    (∀ v : Fin f → ℝ, ∑ i, (∑ j, A i j * v j)^4 ≤ 3*n*(∑ j, (v j)^2)^2) ∧ ∃ v, v ≠ 0 ∧ form A I 2 d v = 0
theorem three_orbits {c : ℝ} {f a b z l m h : ℕ} (hf : 0 < f) (hn : 0 < l+m+h) (ha : a ≤ f) (hb : b ≤ f) (hz : z ≤ f)
    (pa : a%2 = f%2) (pb : b%2 = f%2) (pz : z%2 = f%2) (h₂ : (l:ℝ)*a^2 + m*b^2 + h*z^2 = ((l:ℝ)+m+h)*f)
    (h₄ : (l:ℝ)*a^4 + m*b^4 + h*z^4 = ((l:ℝ)+m+h)*(3*(f:ℝ)^2 - 2*f)) (del : (m:ℝ) ≤ c*(l+m+h:ℝ)) (deg : (h:ℝ) ≤ c*(l+m+h:ℝ)*2)
    (kill : (l:ℝ)*a^2 = (h:ℝ)*z^2) : Obstruction c := by sorry
theorem concrete : Obstruction (49/1200) := by sorry
theorem above {c : ℝ} (hc : 1/25 < c) : Obstruction c := by sorry
theorem threshold (c : ℝ) : Obstruction c ↔ 1/25 < c := by sorry
def PositiveBudget (c : ℝ) : Prop := ∀ n f q : ℕ, 0 < n → 0 < f → 2 ≤ q →
    ∀ (A : Fin n → Fin f → ℝ) (I : Finset (Fin n)) (d : Fin n → ℕ), (∀ i j, A i j = 1 ∨ A i j = -1) → (Iᶜ.card:ℝ) ≤ c*n →
    (∑ i ∈ I, (d i : ℝ)) ≤ c*n*q → (∀ i ∈ I, d i < q) → (∀ v : Fin f → ℝ, ∑ i, (∑ j, A i j * v j)^2 = n * ∑ j, (v j)^2) →
    (∀ v : Fin f → ℝ, ∑ i, (∑ j, A i j * v j)^4 ≤ 3*n*(∑ j, (v j)^2)^2) → ∀ v, v ≠ 0 → 0 < form A I q d v
theorem optimal : IsGreatest {c : ℝ | PositiveBudget c} (1/25) := by sorry
end SignCommutator.ABC.Sharp
