import Mathlib

/-!
# Prime pairs among convergents with prime partial quotients

Stanley Yao Xiao, MathOverflow question 168455.
Source: https://mathoverflow.net/questions/168455
Credit: @AGent707042
-/

namespace OMA.S_mo_168455

/-- Reals in the unit interval with continued fraction [0; a₁, a₂, …]
whose partial quotients after the initial zero all belong to A. -/
def primeDigitReals (A : Set ℕ) : Set ℝ :=
  {x | x ∈ Set.Icc 0 1 ∧ (GenContFract.of x).h = 0 ∧
    ∀ n : ℕ, ∃ a ∈ A, (GenContFract.of x).s.get? n = some ⟨1, (a : ℝ)⟩}

/-- For some alphabet of primes, infinitely many ordered pairs of primes p < q
give a convergent p/q of a real with all its partial quotients in that alphabet. -/
theorem main :
    ∃ A : Set ℕ, A ⊆ {p : ℕ | p.Prime} ∧
      {pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧ pq.1 < pq.2 ∧
        ∃ x ∈ primeDigitReals A, ∃ n : ℕ,
          (GenContFract.of x).convs n = (pq.1 : ℝ) / (pq.2 : ℝ)}.Infinite := by
  sorry

end OMA.S_mo_168455
