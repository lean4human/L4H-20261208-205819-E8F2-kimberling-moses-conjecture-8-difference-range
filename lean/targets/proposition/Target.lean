import Mathlib.Data.Int.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Order.Monotone.Basic

/-- The zero-indexed complementary equations of §4 at offset one. -/
structure KimberlingMosesEightOffsetOne (a b : ℕ → ℕ) : Prop where
  a_mono : StrictMono a
  b_mono : StrictMono b
  a_pos : ∀ n, 0 < a n
  b_pos : ∀ n, 0 < b n
  disjoint : ∀ i j, a i ≠ b j
  covers : ∀ x, 0 < x → (∃ i, a i = x) ∨ (∃ j, b j = x)
  b_zero : b 0 = 1
  equation : ∀ n, a n = b (2 * n) + b (4 * n) + 1

/-- Conjecture 8, second assertion, with the printed sequence a. -/
def wishpool_target_prop : Prop :=
  ∀ a b : ℕ → ℕ, KimberlingMosesEightOffsetOne a b →
    Set.range (fun n : ℕ => (a (n + 1) : ℤ) - a n) = ({1, 2, 3, 4, 5} : Set ℤ)
