module

public import Mathlib.Tactic

@[expose] public section


/- Q153 Section 5: odd-path words use true = 1 (A-ended), false = 2 (B-ended).
   The buffer is the initial surplus allowance. Recursion checks every prefix,
   including the empty prefix. -/
namespace Q153

def step (letter : Bool) : Int := if letter then 1 else -1

def surplus : List Bool → Int
  | [] => 0
  | x :: xs => step x + surplus xs

def buffered (b : Int) : List Bool → Prop
  | [] => 0 ≤ b
  | x :: xs => 0 ≤ b ∧ buffered (b + step x) xs

theorem surplus_append (xs ys : List Bool) :
    surplus (xs ++ ys) = surplus xs + surplus ys := by
  induction xs with
  | nil => simp [surplus]
  | cons x xs ih => simp [surplus, ih]; omega

theorem buffered_prefix_iff (xs : List Bool) (b : Int) :
    buffered b xs ↔ ∀ j : Nat, 0 ≤ b + surplus (xs.take j) := by
  induction xs generalizing b with
  | nil => simp [buffered, surplus]
  | cons x xs ih =>
      rw [buffered, ih]
      constructor
      · intro h j
        cases j with
        | zero => simpa [surplus] using h.1
        | succ j =>
            simp only [List.take_succ_cons, surplus]
            have hh := h.2 j
            omega
      · intro h
        refine ⟨?_, ?_⟩
        · simpa [surplus] using h 0
        · intro j
          have hh := h (j + 1)
          simp only [List.take_succ_cons, surplus] at hh
          omega

theorem buffered_append (xs ys : List Bool) (b : Int) :
    buffered b (xs ++ ys) ↔ buffered b xs ∧ buffered (b + surplus xs) ys := by
  induction xs generalizing b with
  | nil =>
      simp [buffered, surplus]
      intro h
      cases ys <;> simp_all [buffered]
  | cons x xs ih =>
      simp only [List.cons_append, buffered, ih, surplus]
      rw [show b + (step x + surplus xs) = b + step x + surplus xs by omega]
      constructor <;> intro h
      · exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
      · exact ⟨h.1.1, h.1.2, h.2⟩

-- A prefix consisting only of 1's is automatically legal iff its initial buffer is nonnegative.
theorem buffered_ones (n : Nat) (b : Int) :
    buffered b (List.replicate n true) ↔ 0 ≤ b := by
  induction n generalizing b with
  | zero => simp [buffered]
  | succ n ih => simp [List.replicate_succ, buffered, step, ih]; omega

theorem surplus_ones (n : Nat) : surplus (List.replicate n true) = n := by
  induction n with
  | zero => simp [surplus]
  | succ n ih => simp [List.replicate_succ, surplus, step, ih]; omega

/- Priority I case: the extra 2 is the first 2, hence precisely an insertion
   after a prefix of 1's. This proves the word-level equivalence for every
   suffix, every prefix length and every nonnegative integer t. -/
theorem buffered_first_two (n : Nat) (ys : List Bool) (t : Int) (ht : 0 ≤ t) :
    buffered t (List.replicate n true ++ ys) ↔
    buffered (t + 1) (List.replicate n true ++ false :: ys) := by
  rw [buffered_append, buffered_append, buffered_ones, buffered_ones,
    surplus_ones, buffered]
  simp only [step, Bool.false_eq_true, ↓reduceIte]
  rw [show t + 1 + (n : Int) + -1 = t + (n : Int) by omega]
  constructor <;> intro h
  · exact ⟨by omega, by omega, h.2⟩
  · exact ⟨ht, h.2.2⟩

-- A first-2 insertion at an arbitrary all-1 prefix, without a prescribed length.
theorem buffered_insert_first_two (xs ys : List Bool) (t : Int) (ht : 0 ≤ t)
    (hxs : ∀ x ∈ xs, x = true) :
    buffered t (xs ++ ys) ↔ buffered (t + 1) (xs ++ false :: ys) := by
  have heq := List.eq_replicate_of_mem hxs
  conv_lhs => rw [heq]
  conv_rhs => rw [heq]
  exact buffered_first_two xs.length ys t ht

/- Exact active-pair table: labels v<u; v is the smaller endpoint. Membership
   of the endpoint *itself* is immaterial to its own priority because H_v
   always contains that candidate. I=1, II=2, III=3. -/
def smallPriority (otherInB : Bool) : Nat := if otherInB then 1 else 2

def largePriority (otherInB : Bool) : Nat := if otherInB then 3 else 2

def outranks (p q i j : Nat) : Prop := p < q ∨ (p = q ∧ i < j)

theorem active_pair_smaller_wins {v u : Nat} (h : v < u) (vInB uInB : Bool) :
    outranks (smallPriority uInB) (largePriority vInB) v u := by
  cases vInB <;> cases uInB <;> simp_all [outranks, smallPriority, largePriority]

-- Lexicographic priority+label order is transitive.
theorem outranks_trans {p q r i j k : Nat}
    (h1 : outranks p q i j) (h2 : outranks q r j k) : outranks p r i k := by
  unfold outranks at *; omega

/- Endpoint-winner stability, conditional on the exact graph reduction in the
   manuscript: only the larger partner changes priority on toggling the
   smaller endpoint. Every other candidate keeps its priority. The theorem
   establishes the arbitrary-size selector consequence without enumeration. -/
def wins (U : Set Nat) (p : Nat → Nat) (v : Nat) : Prop :=
  v ∈ U ∧ ∀ u ∈ U, u ≠ v → outranks (p v) (p u) v u

theorem stable_endpoint_winner (U : Set Nat) (p p' : Nat → Nat) (v u : Nat)
    (hv : v < u) (hs : wins U p v)
    (hfixed : ∀ x, x ≠ u → p' x = p x)
    (otherInB newVInB : Bool)
    (hp : p v = smallPriority otherInB)
    (hp' : p' u = largePriority newVInB) :
    wins U p' v ∧ p' v = p v := by
  have hneq : v ≠ u := by omega
  have hsame := hfixed v hneq
  refine ⟨⟨hs.1, ?_⟩, hsame⟩
  intro x hx hxv
  by_cases hxu : x = u
  · subst x
    rw [hsame, hp, hp']
    exact active_pair_smaller_wins hv newVInB otherInB
  · rw [hsame, hfixed x hxu]
    exact hs.2 x hx hxv

-- Isolate/constant-priority case: unchanged priorities imply unchanged winner.
theorem stable_unchanged_winner (U : Set Nat) (p p' : Nat → Nat) (v : Nat)
    (h : ∀ x ∈ U, p' x = p x) (hs : wins U p v) :
    wins U p' v ∧ p' v = p v := by
  refine ⟨⟨hs.1, ?_⟩, h v hs.1⟩
  intro x hx hxv
  rw [h v hs.1, h x hx]
  exact hs.2 x hx hxv

-- Section 6: restricting the candidate set preserves a winner still present.
theorem restrict_winner {U U0 : Set Nat} {p : Nat → Nat} {v : Nat}
    (hsub : U0 ⊆ U) (hv : v ∈ U0) (hw : wins U p v) : wins U0 p v :=
  ⟨hv, fun x hx hne => hw.2 x (hsub hx) hne⟩

-- Section 6.2 final natural-label contradiction: in the incomparability
-- graph, an edge wz cannot coexist with a comparable intervening v.
-- This is conditional on the rank and priority reasoning yielding w<v<z.
theorem natural_intervening_contradiction {R : Nat → Nat → Prop}
    (htrans : ∀ {x y z}, R x y → R y z → R x z)
    (hnat : ∀ {x y}, R x y → x < y)
    {w v z : Nat} (hwv : w < v) (hvz : v < z)
    (hcompWV : R w v ∨ R v w) (hcompVZ : R v z ∨ R z v)
    (hedge : ¬ R w z ∧ ¬ R z w) : False := by
  have a : R w v := by
    rcases hcompWV with h | h
    · exact h
    · have hc := hnat h; omega
  have b : R v z := by
    rcases hcompVZ with h | h
    · exact h
    · have hc := hnat h; omega
  exact hedge.1 (htrans a b)

/- Section 5's final cancellation in the finite family of admissible B's.
   This is an exact generic Finset identity once graph-level selector stability
   and admissibility have been supplied; no graph claims are assumed as axioms. -/
open scoped BigOperators

def toggle (B : Finset Nat) (v : Nat) : Finset Nat :=
  if v ∈ B then B.erase v else insert v B

theorem toggle_twice (B : Finset Nat) (v : Nat) : toggle (toggle B v) v = B := by
  by_cases h : v ∈ B
  · simp [toggle, h, Finset.insert_erase h]
  · simp [toggle, h]

theorem toggle_card (B : Finset Nat) (v : Nat) :
    (toggle B v).card + 1 = B.card ∨ (toggle B v).card = B.card + 1 := by
  by_cases h : v ∈ B
  · left; simpa [toggle, h] using Finset.card_erase_add_one h
  · right; simp [toggle, h, Finset.card_insert_of_notMem h]

theorem signed_toggle {B : Finset Nat} {v b : Nat}
    (h₀ : b ≤ B.card) (h₁ : b ≤ (toggle B v).card) :
    (-1 : Int) ^ (B.card - b) + (-1 : Int) ^ ((toggle B v).card - b) = 0 := by
  rcases toggle_card B v with h | h
  · rw [show B.card - b = (toggle B v).card - b + 1 by omega, pow_succ]
    ring
  · rw [show (toggle B v).card - b = B.card - b + 1 by omega, pow_succ]
    ring

def survivor (b : Nat) (s : Finset Nat → Nat) (B : Finset Nat) : Prop :=
  B.card = b ∧ s B ∈ B
instance (b : Nat) (s : Finset Nat → Nat) : DecidablePred (survivor b s) :=
  fun B => inferInstanceAs (Decidable (B.card = b ∧ s B ∈ B))

theorem non_survivor_toggle (b : Nat) (s : Finset Nat → Nat) (B : Finset Nat)
    (hb : b ≤ B.card) (hs : s (toggle B (s B)) = s B) :
    ¬survivor b s (toggle B (s B)) := by
  intro h
  unfold survivor at h
  rw [hs] at h
  by_cases hv : s B ∈ B
  · simp [toggle, hv] at h
  · have hc : (toggle B (s B)).card = B.card + 1 := by
      simp [toggle, hv, Finset.card_insert_of_notMem hv]
    omega

theorem signed_survivor_identity (F : Finset (Finset Nat)) (b : Nat)
    (s : Finset Nat → Nat)
    (hsize : ∀ B ∈ F, b ≤ B.card)
    (hvalid : ∀ B ∈ F, ¬survivor b s B → toggle B (s B) ∈ F)
    (hstable : ∀ B ∈ F, ¬survivor b s B → s (toggle B (s B)) = s B) :
    (∑ B ∈ F, (-1 : Int) ^ (B.card - b)) = ((F.filter (survivor b s)).card : Int) := by
  let f := fun B : Finset Nat => (-1 : Int) ^ (B.card - b)
  have hz : (∑ B ∈ F.filter (fun B => ¬survivor b s B), f B) = 0 := by
    apply Finset.sum_involution (fun B _ => toggle B (s B))
    · intro B hB
      have h := Finset.mem_filter.mp hB
      exact signed_toggle (hsize B h.1) (hsize _ (hvalid B h.1 h.2))
    · intro B hB _ heq
      rcases toggle_card B (s B) with h | h <;> rw [heq] at h <;> omega
    · intro B hB
      have h := Finset.mem_filter.mp hB
      exact Finset.mem_filter.mpr ⟨hvalid B h.1 h.2, non_survivor_toggle b s B (hsize B h.1) (hstable B h.1 h.2)⟩
    · intro B hB
      have h := Finset.mem_filter.mp hB
      rw [hstable B h.1 h.2, toggle_twice]
  have ho : (∑ B ∈ F.filter (survivor b s), f B) = ((F.filter (survivor b s)).card : Int) := by
    calc
      _ = ∑ B ∈ F.filter (survivor b s), (1 : Int) := by
        apply Finset.sum_congr rfl
        intro B hB
        have h := (Finset.mem_filter.mp hB).2.1
        simp [f, h]
      _ = _ := by simp
  have h := Finset.sum_filter_add_sum_filter_not F (survivor b s) f
  rw [ho, hz, add_zero] at h
  exact h.symm

#print axioms surplus_append
#print axioms buffered_prefix_iff
#print axioms buffered_append
#print axioms buffered_ones
#print axioms surplus_ones
#print axioms buffered_first_two
#print axioms buffered_insert_first_two
#print axioms active_pair_smaller_wins
#print axioms outranks_trans
#print axioms stable_endpoint_winner
#print axioms stable_unchanged_winner
#print axioms restrict_winner
#print axioms natural_intervening_contradiction
#print axioms toggle_twice
#print axioms toggle_card
#print axioms signed_toggle
#print axioms non_survivor_toggle
#print axioms signed_survivor_identity
end Q153
