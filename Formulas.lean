module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.LinearAlgebra.PiTensorProduct.Finite
public import Mathlib.LinearAlgebra.Vandermonde

/-! Public formulas used by the five proof modules. No theorem statements are imported. -/
@[expose] public section
noncomputable section
open Module LinearMap TensorProduct

namespace SignCommutator.ABC
variable {n : ℕ}

/-- Quadratic form of the simultaneous commutator matrix. This is the
positivity input to the Koszul step, not exactness of the complex. -/
def form {f : ℕ} (A : Fin n → Fin f → ℝ) (I : Finset (Fin n)) (q : ℕ)
    (d : Fin n → ℕ) (v : Fin f → ℝ) : ℝ :=
  ∑ i ∈ I, ((q-1:ℝ)-2*d i)*(∑ j, A i j * v j)^2

namespace Sharp

/-- An actual list of sign rows with the paper's two moment conditions and
a nonzero vector of zero energy, for q = 2 and the indicated budget. -/
def Obstruction (c : ℝ) : Prop :=
  ∃ n f : ℕ, 0 < n ∧ 0 < f ∧ ∃ (A : Fin n → Fin f → ℝ) (I : Finset (Fin n)) (d : Fin n → ℕ),
    (∀ i j, A i j = 1 ∨ A i j = -1) ∧ (Iᶜ.card:ℝ) ≤ c*n ∧
    (∑ i ∈ I, (d i : ℝ)) ≤ c*n*2 ∧ (∀ i ∈ I, d i < 2) ∧
    (∀ v : Fin f → ℝ, ∑ i, (∑ j, A i j * v j)^2 = n * ∑ j, (v j)^2) ∧
    (∀ v : Fin f → ℝ, ∑ i, (∑ j, A i j * v j)^4 ≤ 3*n*(∑ j, (v j)^2)^2) ∧
    ∃ v, v ≠ 0 ∧ form A I 2 d v = 0

/-- Uniform positive definiteness of precisely the commutator in the paper. -/
def PositiveBudget (c : ℝ) : Prop :=
  ∀ n f q : ℕ, 0 < n → 0 < f → 2 ≤ q →
    ∀ (A : Fin n → Fin f → ℝ) (I : Finset (Fin n)) (d : Fin n → ℕ),
    (∀ i j, A i j = 1 ∨ A i j = -1) → (Iᶜ.card:ℝ) ≤ c*n →
    (∑ i ∈ I, (d i : ℝ)) ≤ c*n*q → (∀ i ∈ I, d i < q) →
    (∀ v : Fin f → ℝ, ∑ i, (∑ j, A i j * v j)^2 = n * ∑ j, (v j)^2) →
    (∀ v : Fin f → ℝ, ∑ i, (∑ j, A i j * v j)^4 ≤ 3*n*(∑ j, (v j)^2)^2) →
    ∀ v, v ≠ 0 → 0 < form A I q d v

end Sharp
end SignCommutator.ABC

namespace SignCommutator.Moment

def p (a : ℕ → ℝ) (k n : ℕ) := ∑ i ∈ Finset.range n, (a i)^k

-- Coefficients of degree 2, 3 and 4 of ∏ (1 - aᵢ z)⁻¹ by adjoining one factor.
def h₂ (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => h₂ a n + a n * p a 1 (n+1)

def h₃ (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => h₃ a n + a n * h₂ a (n+1)

def h₄ (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => h₄ a n + a n * h₃ a (n+1)

def inv (i : ℕ) := 1 / ((i:ℝ)+1)

def coeff (m i : ℕ) := if i < m then inv i else 0

def harmonic (m : ℕ) := ∑ i ∈ Finset.range m, inv i

def center (m i : ℕ) := coeff m i - harmonic m / (2*m+1:ℝ)

end SignCommutator.Moment

namespace SignCommutator.ERH
open Real

/-- At the origin this formula is interpreted by its right limit below. -/
def radial (x : ℝ) := x^3 * cosh x / sinh x^3

end SignCommutator.ERH

namespace SignCommutator.Vandermonde

def floorBound (M p : ℕ) := ∑ j ∈ Finset.range (M+1), j/p

def best (M p : ℕ) := ∑ j ∈ Finset.range (M+1), (j.factorial).factorization p

def order {M : ℕ} (v : Fin (M+1) → ℤ) (p : ℕ) :=
  (Matrix.vandermonde v).det.natAbs.factorization p

end SignCommutator.Vandermonde

namespace SignCommutator.Tate
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The exact replacement for both linear corank estimates in the argument. -/
def loss (n : ℕ) (x : ℝ) := 1 - (1-x)^n

/-- Relative rank distance, without any restriction on the characteristic. -/
def ρ (F : Module.End K V) : ℝ := (finrank K (range F) : ℝ) / finrank K V

/-- Unnormalized rank cost of the *joint* perturbation. -/
def joint (R S : Module.End K V) :=
  finrank K V - finrank K (ker R ⊓ ker S : Submodule K V)

end SignCommutator.Tate

namespace SignCommutator.Sym
open Complex
open scoped ComplexConjugate

def root (m : ℕ) (z : ℂ) (i : ℕ) := z^(m-i) * conj z^i

def powerSum (m j : ℕ) (z : ℂ) := ∑ i ∈ Finset.range (m+1), root m (z^j) i

end SignCommutator.Sym

namespace SignCommutator.Staircase
open scoped ENNReal
variable {Ω : Type*}

/-- Divide by the one-based index. -/
def dose (u : Ω → ℝ) (k : ℕ) : Ω → ℝ := fun w => u w / ((k:ℝ)+1)

/-- Insert one more entry into a decreasing list by compare/exchange. -/
def insertRow (x : Ω → ℝ) (f : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => f 0 ⊔ x
  | k+1 => f (k+1) ⊔ (f k ⊓ x)

def rows (u v : Ω → ℝ) : ℕ → ℕ → Ω → ℝ
  | 0 => dose u
  | n+1 => insertRow (dose v n) (rows u v n)

def W (u v : Ω → ℝ) (k : ℕ) := rows u v (k+1) k

/-- A local lower-semicontinuity assumption in the order intervals below f.
It only tests errors at most f/(k+2), so for integrable f this follows from
lower semicontinuity for L¹ convergence. -/
def ClosedBelow (A : (Ω → ℝ) → ℝ≥0∞) (f : Ω → ℝ) :=
  ∀ g : ℕ → Ω → ℝ,
    (∀ (k : ℕ) w, (1 - 1/((k:ℝ)+2))*f w ≤ g k w ∧ g k w ≤ f w) →
    ∀ b : ℝ, ENNReal.ofReal b < A f → ∃ m : ℕ, ∀ i ≥ m, ENNReal.ofReal b ≤ A (g i)

namespace Polygon

def start (a : ℕ → ℝ) (n i : ℕ) := (∑ j ∈ Finset.range n, a j) - ∑ j ∈ Finset.range i, a j

def line (a η : ℕ → ℝ) (n i : ℕ) (t : ℝ) :=
  (∑ j ∈ Finset.range (i+1), η j * a j) + η i * (start a n (i+1) - t)

/-- Integral of the affine line over [x,x+aᵢ] by the trapezoid identity. -/
def trapezoid (a η : ℕ → ℝ) (n i : ℕ) (x : ℝ) :=
  a i * (line a η n i x + line a η n i (x+a i)) / 2

end Polygon
end SignCommutator.Staircase
