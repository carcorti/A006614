import Std

/- A006614 weight-113 reduction arithmetic, Carlo Corti.
   Lean 4.36.0, Std only. Kernel decide and omega; no native_decide.
   The matrix double counts, balancing argument and permutation/existence
   bridge are written in outputs/reduce.md; they are not axioms or theorems
   of this finite arithmetic module. No result a(16) is proved here. -/
namespace A006614Reduce113

def pairs (n : Nat) : Nat := n * (n - 1) / 2

def balanced8 (s : Nat) : Nat :=
  (8 - s % 8) * pairs (s / 8) + (s % 8) * pairs (s / 8 + 1)

theorem marked_sum_range : ∀ s : Fin 114,
    8 ≤ s.val → s.val ≤ 53 →
    balanced8 s.val + balanced8 (113 - s.val) ≤ 360 →
    46 ≤ s.val := by decide

theorem pair_affine_bounds : ∀ d : Fin 17,
    5*(d.val : Int) - 15 ≤ (pairs d.val : Int) ∧
    8*(d.val : Int) - 36 ≤ (pairs d.val : Int) := by decide

theorem strengthened_support_sum (s p : Int)
    (hlower : 496 - 3*s ≤ p) (hupper : p ≤ s + 307) : 48 ≤ s := by
  omega

theorem ten_triples (n0 n1 n2 n3 : Nat)
    (hcount : n0 + n1 + n2 + n3 = 15)
    (hinc : 40 ≤ n1 + 2*n2 + 3*n3) : 10 ≤ n3 := by
  omega

def penalty (d : Nat) : Int :=
  ((d : Int) - 7) * ((d : Int) - 8) / 2

theorem penalty_identity : ∀ d : Fin 17,
    penalty d.val = (pairs d.val : Int) - 7*(d.val : Int) + 28 := by decide

theorem penalty_nonnegative : ∀ d : Fin 17, 0 ≤ penalty d.val := by decide

theorem degree_range : ∀ d : Fin 17,
    penalty d.val ≤ 17 → 2 ≤ d.val ∧ d.val ≤ 13 := by decide

theorem three_low_columns_impossible (totalPenalty : Int)
    (hlower : 3 * penalty 2 ≤ totalPenalty)
    (hupper : totalPenalty ≤ 17) : False := by
  have : penalty 2 = 15 := by decide
  omega

def marks : List (Nat × Nat × Nat × Nat) :=
  [(1,0,2,4), (1,1,1,4), (1,1,2,3), (1,2,0,4), (1,2,1,3),
   (1,2,2,2), (2,0,1,4), (2,1,0,4), (2,1,1,3), (3,0,0,4)]

theorem third_row_marks : ∀ i : Fin 4, ∀ a : Fin 6, ∀ b : Fin 5,
    ∀ q : Fin 5,
    1 ≤ i.val → i.val + a.val + b.val + q.val = 7 →
    i.val + a.val ≤ 3 → i.val + b.val ≤ 3 →
    (i.val, a.val, b.val, q.val) ∈ marks := by decide

def leading8 (n : Nat) : Nat := (2^n - 1) * 2^(8-n)

theorem second_row_leading_bound : ∀ a : Fin 4, ∀ b : Fin 9,
    a.val + b.val = 7 →
    leading8 a.val * 256 + leading8 b.val ≤ 57584 := by decide

theorem second_row_value : leading8 3 * 256 + leading8 4 = 57584 := by decide

#print axioms marked_sum_range
#print axioms pair_affine_bounds
#print axioms strengthened_support_sum
#print axioms ten_triples
#print axioms penalty_identity
#print axioms penalty_nonnegative
#print axioms degree_range
#print axioms three_low_columns_impossible
#print axioms third_row_marks
#print axioms second_row_leading_bound
#print axioms second_row_value
end A006614Reduce113
