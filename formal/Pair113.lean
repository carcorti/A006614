import Std

/- New existence-cover dependencies. Carlo Corti, 9 December 2026.
   No matrix search, custom axioms, native_decide or modification of Reduce113.
   See outputs/pair13.md for the explicit matrix/permutation bridge. -/
namespace A006614Pair113

theorem flatten_length_three (blocks : List (List Nat))
    (h : ∀ b ∈ blocks, b.length = 3) :
    blocks.flatten.length = 3 * blocks.length := by
  induction blocks with
  | nil => simp
  | cons b bs ih =>
      have hb : b.length = 3 := h b (by simp)
      have hs : ∀ c ∈ bs, c.length = 3 := by
        intro c hc
        exact h c (by simp [hc])
      simp only [List.flatten_cons, List.length_append, List.length_cons]
      rw [hb, ih hs]
      omega

theorem ten_triples_share_pair (blocks : List (List Nat)) (pool : List Nat)
    (hcount : blocks.length = 10) (huniv : pool.length = 28)
    (hthree : ∀ b ∈ blocks, b.length = 3)
    (hlocal : ∀ b ∈ blocks, b.Nodup)
    (hsub : blocks.flatten ⊆ pool) :
    ¬ blocks.Pairwise (fun a b => ∀ x ∈ a, ∀ y ∈ b, x ≠ y) := by
  intro hdisjoint
  have hnodup : blocks.flatten.Nodup :=
    List.pairwise_flatten.mpr ⟨hlocal, hdisjoint⟩
  have hbound := hnodup.length_le_of_subset hsub
  have hlength := flatten_length_three blocks hthree
  omega

def leading (n k : Nat) : Nat := (2^k - 1) * 2^(n-k)

def word (i a b q : Nat) : Nat :=
  leading 3 i * 8192 + leading 5 a * 256 + leading 4 b * 16 + leading 4 q

theorem cutoff_value : word 2 1 0 4 = 53263 := by decide

theorem witness_marks : ∀ i : Fin 4, ∀ a : Fin 6, ∀ b : Fin 5, ∀ q : Fin 5,
    2 ≤ i.val → i.val + a.val = 3 →
    i.val + a.val + b.val + q.val = 7 → i.val + b.val ≤ 3 →
    (i.val, a.val, b.val, q.val) ∈
      [(2,1,0,4), (2,1,1,3), (3,0,0,4)] := by decide

theorem rank_cutoff : ∀ i : Fin 4, ∀ a : Fin 6, ∀ b : Fin 5, ∀ q : Fin 5,
    i.val + a.val + b.val + q.val = 7 →
    i.val + a.val ≤ 3 → i.val + b.val ≤ 3 →
    53263 ≤ word i.val a.val b.val q.val →
    (i.val, a.val, b.val, q.val) ∈
      [(2,1,0,4), (2,1,1,3), (3,0,0,4)] := by decide

#print axioms flatten_length_three
#print axioms ten_triples_share_pair
#print axioms cutoff_value
#print axioms witness_marks
#print axioms rank_cutoff
end A006614Pair113
