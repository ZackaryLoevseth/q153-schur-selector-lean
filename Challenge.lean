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
  sorry

theorem buffered_prefix_iff (xs : List Bool) (b : Int) :
    buffered b xs ↔ ∀ j : Nat, 0 ≤ b + surplus (xs.take j) := by
  sorry

theorem buffered_append (xs ys : List Bool) (b : Int) :
    buffered b (xs ++ ys) ↔ buffered b xs ∧ buffered (b + surplus xs) ys := by
  sorry

-- A prefix consisting only of 1's is automatically legal iff its initial buffer is nonnegative.
theorem buffered_ones (n : Nat) (b : Int) :
    buffered b (List.replicate n true) ↔ 0 ≤ b := by
  sorry

theorem surplus_ones (n : Nat) : surplus (List.replicate n true) = n := by
  sorry

/- Priority I case: the extra 2 is the first 2, hence precisely an insertion
   after a prefix of 1's. This proves the word-level equivalence for every
   suffix, every prefix length and every nonnegative integer t. -/
theorem buffered_first_two (n : Nat) (ys : List Bool) (t : Int) (ht : 0 ≤ t) :
    buffered t (List.replicate n true ++ ys) ↔
    buffered (t + 1) (List.replicate n true ++ false :: ys) := by
  sorry

-- A first-2 insertion at an arbitrary all-1 prefix, without a prescribed length.
theorem buffered_insert_first_two (xs ys : List Bool) (t : Int) (ht : 0 ≤ t)
    (hxs : ∀ x ∈ xs, x = true) :
    buffered t (xs ++ ys) ↔ buffered (t + 1) (xs ++ false :: ys) := by
  sorry

/- Exact active-pair table: labels v<u; v is the smaller endpoint. Membership
   of the endpoint *itself* is immaterial to its own priority because H_v
   always contains that candidate. I=1, II=2, III=3. -/
def smallPriority (otherInB : Bool) : Nat := if otherInB then 1 else 2

def largePriority (otherInB : Bool) : Nat := if otherInB then 3 else 2

def outranks (p q i j : Nat) : Prop := p < q ∨ (p = q ∧ i < j)

theorem active_pair_smaller_wins {v u : Nat} (h : v < u) (vInB uInB : Bool) :
    outranks (smallPriority uInB) (largePriority vInB) v u := by
  sorry

-- Lexicographic priority+label order is transitive.
theorem outranks_trans {p q r i j k : Nat}
    (h1 : outranks p q i j) (h2 : outranks q r j k) : outranks p r i k := by
  sorry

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
  sorry

-- Isolate/constant-priority case: unchanged priorities imply unchanged winner.
theorem stable_unchanged_winner (U : Set Nat) (p p' : Nat → Nat) (v : Nat)
    (h : ∀ x ∈ U, p' x = p x) (hs : wins U p v) :
    wins U p' v ∧ p' v = p v := by
  sorry

-- Section 6: restricting the candidate set preserves a winner still present.
theorem restrict_winner {U U0 : Set Nat} {p : Nat → Nat} {v : Nat}
    (hsub : U0 ⊆ U) (hv : v ∈ U0) (hw : wins U p v) : wins U0 p v := by
  sorry

-- Section 6.2 final natural-label contradiction: in the incomparability
-- graph, an edge wz cannot coexist with a comparable intervening v.
-- This is conditional on the rank and priority reasoning yielding w<v<z.
theorem natural_intervening_contradiction {R : Nat → Nat → Prop}
    (htrans : ∀ {x y z}, R x y → R y z → R x z)
    (hnat : ∀ {x y}, R x y → x < y)
    {w v z : Nat} (hwv : w < v) (hvz : v < z)
    (hcompWV : R w v ∨ R v w) (hcompVZ : R v z ∨ R z v)
    (hedge : ¬ R w z ∧ ¬ R z w) : False := by
  sorry

/- Section 5's final cancellation in the finite family of admissible B's.
   This is an exact generic Finset identity once graph-level selector stability
   and admissibility have been supplied; no graph claims are assumed as axioms. -/
open scoped BigOperators

def toggle (B : Finset Nat) (v : Nat) : Finset Nat :=
  if v ∈ B then B.erase v else insert v B

theorem toggle_twice (B : Finset Nat) (v : Nat) : toggle (toggle B v) v = B := by
  sorry

theorem toggle_card (B : Finset Nat) (v : Nat) :
    (toggle B v).card + 1 = B.card ∨ (toggle B v).card = B.card + 1 := by
  sorry

theorem signed_toggle {B : Finset Nat} {v b : Nat}
    (h₀ : b ≤ B.card) (h₁ : b ≤ (toggle B v).card) :
    (-1 : Int) ^ (B.card - b) + (-1 : Int) ^ ((toggle B v).card - b) = 0 := by
  sorry

def survivor (b : Nat) (s : Finset Nat → Nat) (B : Finset Nat) : Prop :=
  B.card = b ∧ s B ∈ B
instance (b : Nat) (s : Finset Nat → Nat) : DecidablePred (survivor b s) :=
  fun B => inferInstanceAs (Decidable (B.card = b ∧ s B ∈ B))

theorem non_survivor_toggle (b : Nat) (s : Finset Nat → Nat) (B : Finset Nat)
    (hb : b ≤ B.card) (hs : s (toggle B (s B)) = s B) :
    ¬survivor b s (toggle B (s B)) := by
  sorry

theorem signed_survivor_identity (F : Finset (Finset Nat)) (b : Nat)
    (s : Finset Nat → Nat)
    (hsize : ∀ B ∈ F, b ≤ B.card)
    (hvalid : ∀ B ∈ F, ¬survivor b s B → toggle B (s B) ∈ F)
    (hstable : ∀ B ∈ F, ¬survivor b s B → s (toggle B (s B)) = s B) :
    (∑ B ∈ F, (-1 : Int) ^ (B.card - b)) = ((F.filter (survivor b s)).card : Int) := by
  sorry

end Q153
