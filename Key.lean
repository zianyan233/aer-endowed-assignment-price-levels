import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/- Five-row transport for the assignment dual. No matching library required. -/
namespace Transport
open Finset
noncomputable section
abbrev I := Fin 5

def route (s : Finset I) : Finset I :=
  univ.filter fun i =>
    (i = 0 ∧ ((0 ∈ s ∧ 1 ∈ s ∧ 2 ∈ s) ∨ (1 ∈ s ∧ 2 ∈ s ∧ 3 ∈ s ∧ 4 ∈ s))) ∨
    (i = 1 ∧ 0 ∈ s ∧ 3 ∈ s ∧ 4 ∈ s) ∨
    (i = 2 ∧ ((1 ∈ s ∧ 3 ∈ s) ∨ (2 ∈ s ∧ 4 ∈ s) ∨
      (0 ∈ s ∧ 1 ∈ s ∧ 4 ∈ s) ∨ (0 ∈ s ∧ 2 ∈ s ∧ 3 ∈ s))) ∨
    (i = 3 ∧ (0 ∈ s ∨ 1 ∈ s ∨ 3 ∈ s)) ∨
    (i = 4 ∧ (2 ∈ s ∨ 4 ∈ s ∨ (0 ∈ s ∧ 1 ∈ s) ∨ (0 ∈ s ∧ 3 ∈ s)))

theorem mono {s t : Finset I} (h : s ⊆ t) : route s ⊆ route t := by
  intro i hi
  simp only [route, mem_filter, mem_univ, true_and] at hi ⊢
  have a := @h 0
  have b := @h 1
  have c := @h 2
  have d := @h 3
  have e := @h 4
  grind only

set_option maxHeartbeats 800000 in
theorem mass : ∀ s : Finset I, (route s).card = s.card := by decide +kernel

theorem full : route univ = univ := by decide
theorem zero : route ∅ = ∅ := by decide

def high (s : Finset I) (x : I → ℝ) (t : ℝ) := s.filter (fun i => t ≤ x i)

def good (s : Finset I) (x : I → ℝ) (i : I) :=
  s.filter fun j => i ∈ route (high s x (x j))

def lift (s : Finset I) (x : I → ℝ) (i : I) :=
  if h : (good s x i).Nonempty then ((good s x i).image x).max' (h.image x) else 0

theorem witness {s : Finset I} {x : I → ℝ} {i : I} {t : ℝ}
    (h : i ∈ route (high s x t)) :
    ∃ j ∈ good s x i, t ≤ x j := by
  have hn : (high s x t).Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty.mp hh, zero] at h
    exact notMem_empty _ h
  obtain ⟨j, hj, hm⟩ := exists_min_image (high s x t) x hn
  refine ⟨j, mem_filter.mpr ⟨(mem_filter.mp hj).1, mono ?_ h⟩, (mem_filter.mp hj).2⟩
  exact fun k hk => mem_filter.mpr ⟨(mem_filter.mp hk).1, hm k hk⟩

theorem attained (s : Finset I) (x : I → ℝ) {i : I} (hi : i ∈ route s) :
    ∃ j ∈ good s x i, x j = lift s x i := by
  have hn : s.Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty.mp hh, zero] at hi
    exact notMem_empty _ hi
  obtain ⟨j, _, hm⟩ := exists_min_image s x hn
  obtain ⟨k, hk, _⟩ := witness (x := x) (t := x j) (s := s)
    (mono (fun l hl => mem_filter.mpr ⟨hl, hm l hl⟩) hi)
  have hg : (good s x i).Nonempty := ⟨k, hk⟩
  rw [lift, dite_eq_left hg]
  exact mem_image.mp (max'_mem _ _)

theorem levels (s : Finset I) (x : I → ℝ) (t : ℝ) :
    high (route s) (lift s x) t = route (high s x t) := by
  ext i
  constructor
  · intro hi
    obtain ⟨hs, ht⟩ := mem_filter.mp hi
    obtain ⟨j, hj, he⟩ := attained s x hs
    rw [← he] at ht
    apply mono _ (mem_filter.mp hj).2
    exact fun k hk => mem_filter.mpr ⟨(mem_filter.mp hk).1, ht.trans (mem_filter.mp hk).2⟩
  · intro h
    obtain ⟨j, hj, ht⟩ := witness h
    refine mem_filter.mpr ⟨mono (filter_subset _ _) h, ?_⟩
    rw [lift, dite_eq_left (show (good s x i).Nonempty from ⟨j, hj⟩)]
    exact ht.trans (le_max' _ _ (mem_image_of_mem _ hj))

theorem strictLevels (s : Finset I) (x : I → ℝ) (t : ℝ) :
    (route s).filter (fun i => t < lift s x i) = route (s.filter fun i => t < x i) := by
  ext i
  constructor
  · intro hi
    obtain ⟨hs, ht⟩ := mem_filter.mp hi
    obtain ⟨j, hj, he⟩ := attained s x hs
    rw [← he] at ht
    apply mono _ (mem_filter.mp hj).2
    exact fun k hk => mem_filter.mpr ⟨(mem_filter.mp hk).1, ht.trans_le (mem_filter.mp hk).2⟩
  · intro hi
    let u := s.filter fun j => t < x j
    have hu : u.Nonempty := by
      by_contra hh
      change i ∈ route u at hi
      rw [not_nonempty_iff_eq_empty.mp hh, zero] at hi
      exact notMem_empty _ hi
    obtain ⟨j, hj, hm⟩ := exists_min_image u x hu
    have hm' : i ∈ high (route s) (lift s x) (x j) := by
      rw [levels]
      exact mono (show u ⊆ high s x (x j) from fun k hk =>
        mem_filter.mpr ⟨(mem_filter.mp hk).1, hm k hk⟩) hi
    exact mem_filter.mpr ⟨(mem_filter.mp hm').1,
      (mem_filter.mp hj).2.trans_le (mem_filter.mp hm').2⟩

theorem splitCount (s : Finset I) (x : I → ℝ) (t : ℝ) :
    (s.filter (fun i => x i = t)).card + (s.filter (fun i => t < x i)).card =
      (high s x t).card := by
  have h := card_filter_add_card_filter_not (s := high s x t) (fun i => x i = t)
  simp only [high, filter_filter] at h
  convert h using 2 <;> congr 1 <;> ext i <;> simp only [mem_filter] <;>
    grind

theorem cost (s : Finset I) (x : I → ℝ) :
    ∑ i ∈ route s, lift s x i = ∑ i ∈ s, x i := by
  have ha : ∀ i ∈ route s, lift s x i ∈ s.image x := by
    intro i hi
    obtain ⟨j, hj, he⟩ := attained s x hi
    exact mem_image.mpr ⟨j, (mem_filter.mp hj).1, he⟩
  have hb : ∀ i ∈ s, x i ∈ s.image x := fun i hi => mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to ha, ← sum_fiberwise_of_maps_to hb]
  refine sum_congr rfl fun t _ => ?_
  have h := splitCount (route s) (lift s x) t
  rw [levels, strictLevels, mass, mass] at h
  have he := Nat.add_right_cancel (h.trans (splitCount s x t).symm)
  calc
    _ = ∑ _i ∈ (route s).filter (fun i => lift s x i = t), t :=
      sum_congr rfl fun _ hi => (mem_filter.mp hi).2
    _ = ∑ _i ∈ s.filter (fun i => x i = t), t := by rw [sum_const, sum_const, he]
    _ = _ := sum_congr rfl fun _ hi => (mem_filter.mp hi).2.symm

variable {W J : Type} [Fintype W] [Fintype J]

-- W includes the endowed workers; their column is full.
def feasible (w : W → J → ℝ) (s : W → Finset I) (x : W → I → ℝ) (y : J → I → ℝ) :=
  (∀ d i, i ∈ s d → x d i ≤ 0) ∧ (∀ j i, 0 ≤ y j i) ∧
  (∀ d j i, i ∈ s d → x d i + w d j ≤ y j i)

def bill (s : W → Finset I) (x : W → I → ℝ) (y : J → I → ℝ) :=
  (∑ j, ∑ i, y j i) - ∑ d, ∑ i ∈ s d, x d i

theorem transport (w : W → J → ℝ) (s : W → Finset I)
    (x : W → I → ℝ) (y : J → I → ℝ) (h : feasible w s x y) :
    ∃ x' y', feasible w (route ∘ s) x' y' ∧ bill (route ∘ s) x' y' = bill s x y := by
  refine ⟨fun d => lift (s d) (x d), fun j => lift univ (y j), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro d i hi
    obtain ⟨k, hk, he⟩ := attained (s d) (x d) hi
    dsimp only
    rw [← he]
    exact h.1 d k (mem_filter.mp hk).1
  · intro j i
    obtain ⟨k, _, he⟩ := attained univ (y j) (i := i) (by rw [full]; simp)
    dsimp only
    rw [← he]
    exact h.2.1 j k
  · intro d j i hi
    obtain ⟨k, hk, he⟩ := attained (s d) (x d) hi
    dsimp only
    rw [← he]
    have incl : high (s d) (x d) (x d k) ⊆ high univ (y j) (x d k + w d j) := by
      intro l hl
      obtain ⟨hl', hl''⟩ := mem_filter.mp hl
      exact mem_filter.mpr ⟨mem_univ _, (add_le_add_left hl'' _).trans (h.2.2 d j l hl')⟩
    have ha := mono incl (mem_filter.mp hk).2
    rw [← levels] at ha
    exact (mem_filter.mp ha).2
  · unfold bill
    congr 1
    · apply sum_congr rfl
      intro j _
      have hj := cost univ (y j)
      rw [full] at hj
      exact hj
    · exact sum_congr rfl fun d _ => cost (s d) (x d)

-- The two properties of exact dual optima used below.
def prices (w : W → J → ℝ) (s : W → Finset I) (c : ℝ) (v : I → ℝ) :=
  (∃ x y, feasible w s x y ∧ bill s x y = ∑ i, (v i + c)) ∧
  (∀ x y, feasible w s x y → (∑ i, (v i + c)) ≤ bill s x y)

theorem inequality {w : W → J → ℝ} {s t : W → Finset I} {c : ℝ} {v u : I → ℝ}
    (hs : prices w s c v) (ht : prices w t c u) (he : ∀ d, route (s d) = t d) :
    ∑ i, u i ≤ ∑ i, v i := by
  obtain ⟨x, y, hf, hx⟩ := hs.1
  obtain ⟨a, b, hg, ha⟩ := transport w s x y hf
  have eq : route ∘ s = t := funext he
  rw [eq] at hg ha
  have hi := ht.2 a b hg
  rw [ha, hx, sum_add_distrib, sum_add_distrib] at hi
  exact le_of_add_le_add_right hi

inductive Block where | A | B | C | D | endowed | absent
open Block

def src : Block → Finset I
  | A => {0,1,2}
  | B => {0,3,4}
  | C => {1,3}
  | D => {2,4}
  | endowed => univ
  | absent => ∅

def dst : Block → Finset I
  | A => {0,3,4}
  | B => {1,3,4}
  | C => {2,3}
  | D => {2,4}
  | endowed => univ
  | absent => ∅

theorem pattern (b : Block) : route (src b) = dst b := by cases b <;> decide

theorem gap {w : W → J → ℝ} (b : W → Block) {v u : I → ℝ} {c e : ℝ}
    (hs : prices w (src ∘ b) c v) (ht : prices w (dst ∘ b) c u)
    (hv : ∀ i, v i ≤ 3 + e)
    (hu : ∀ i, (if i.val < 2 then (2 : ℝ) else 4) - e ≤ u i) :
    1 ≤ 10 * e := by
  have hi := inequality hs ht (fun d => pattern (b d))
  have hp := sum_le_sum (s := univ) (fun i _ => hv i)
  have hq := sum_le_sum (s := univ) (fun i _ => hu i)
  have hh := hq.trans (hi.trans hp)
  simp [I, Fin.sum_univ_succ] at hh
  linarith

#print axioms mass
#print axioms transport
#print axioms inequality
#print axioms gap
end
end Transport

namespace Demand
open Finset
noncomputable section
variable {E : Type} [DecidableEq E]

def payoff (v : Finset E → ℝ) (p : E → ℝ) (X : Finset E) := v X - ∑ i ∈ X, p i

def exchange (v : Finset E → ℝ) :=
  ∀ X Y : Finset E, ∀ i ∈ X, i ∉ Y →
    v X + v Y ≤ v (X.erase i) + v (insert i Y) ∨
    ∃ j ∈ Y, j ∉ X ∧ v X + v Y ≤ v (insert j (X.erase i)) + v (insert i (Y.erase j))

theorem improve {v : Finset E → ℝ} (hv : exchange v) {p q : E → ℝ}
    (hp : ∀ i, p i ≤ q i) {X : Finset E} (hx : ∀ Z, payoff v p Z ≤ payoff v p X)
    (Y : Finset E) {i : E} (hi : i ∈ X) (ho : i ∉ Y) (he : p i = q i) :
    ∃ Z, payoff v q Y ≤ payoff v q Z ∧ i ∈ Z ∧ X ∩ Y ⊆ Z := by
  have h1 := sum_erase_add X p hi
  have h2 : ∑ j ∈ insert i Y, q j = q i + ∑ j ∈ Y, q j := sum_insert ho
  rcases hv X Y i hi ho with h | ⟨j, hj, hn, h⟩
  · refine ⟨insert i Y, ?_, mem_insert_self .., fun k hk =>
      mem_insert_of_mem (mem_inter.mp hk).2⟩
    have ha := hx (X.erase i)
    unfold payoff at *
    linarith
  · refine ⟨insert i (Y.erase j), ?_, mem_insert_self .., ?_⟩
    · have ha := hx (insert j (X.erase i))
      have h3 := sum_erase_add Y q hj
      unfold payoff at *
      rw [sum_insert (fun h => hn (mem_erase.mp h).2)] at ha
      rw [sum_insert (fun h => ho (mem_erase.mp h).2)]
      linarith [hp j]
    · intro k hk
      obtain ⟨hkx, hky⟩ := mem_inter.mp hk
      exact mem_insert_of_mem (mem_erase.mpr ⟨fun h => hn (h ▸ hkx), hky⟩)

theorem substitutes [Fintype E] {v : Finset E → ℝ} (hv : exchange v) {p q : E → ℝ}
    (hp : ∀ i, p i ≤ q i) {X : Finset E} (hx : ∀ Z, payoff v p Z ≤ payoff v p X) :
    ∃ Y, (∀ Z, payoff v q Z ≤ payoff v q Y) ∧ ∀ i ∈ X, p i = q i → i ∈ Y := by
  classical
  let T := univ.filter (fun Y => ∀ Z, payoff v q Z ≤ payoff v q Y)
  obtain ⟨R, _, hr⟩ := exists_max_image univ (payoff v q) ⟨∅, mem_univ _⟩
  have ht : R ∈ T := mem_filter.mpr ⟨mem_univ _, fun Z => hr Z (mem_univ _)⟩
  obtain ⟨Y, hy, hm⟩ := exists_max_image T (fun Y => (X ∩ Y).card) ⟨R, ht⟩
  have hy' := (mem_filter.mp hy).2
  refine ⟨Y, hy', ?_⟩
  intro i hi he
  by_contra ho
  obtain ⟨Z, hz, hiz, hsub⟩ := improve hv hp hx Y hi ho he
  have hz' : Z ∈ T := mem_filter.mpr ⟨mem_univ _, fun U => (hy' U).trans hz⟩
  have hs : X ∩ Y ⊂ X ∩ Z := by
    refine ⟨fun k hk => mem_inter.mpr ⟨(mem_inter.mp hk).1, hsub hk⟩, fun hc => ?_⟩
    exact ho (mem_inter.mp (hc (mem_inter.mpr ⟨hi, hiz⟩))).2
  exact not_lt_of_ge (hm Z hz') (card_lt_card hs)

#print axioms substitutes
end
end Demand

namespace Rank
open Finset
variable {E : Type} [DecidableEq E] (r : Finset E → ℕ)

def Step := ∀ X i, r X ≤ r (insert i X) ∧ r (insert i X) ≤ r X + 1
def Closed := ∀ X Y, X ⊆ Y → ∀ i, r (insert i X) = r X → r (insert i Y) = r Y

theorem increasing (h : Step r) {X Y} (hs : X ⊆ Y) : r X ≤ r Y := by
  have aux (Z : Finset E) : r X ≤ r (X ∪ Z) := by
    induction Z using Finset.induction_on with
    | empty => simp
    | @insert a Z _ ih =>
      rw [union_insert]
      exact ih.trans (h _ _).1
  simpa [union_eq_right.mpr hs] using aux Y

theorem flatUnion (hd : Closed r) (X C : Finset E)
    (h : ∀ i ∈ C, r (insert i X) = r X) : r (X ∪ C) = r X := by
  induction C using Finset.induction_on with
  | empty => simp
  | @insert i C _ ih =>
    rw [union_insert, hd X (X ∪ C) subset_union_left i (h i (mem_insert_self ..))]
    exact ih (fun j hj => h j (mem_insert_of_mem hj))

theorem swap (h : Step r) (hd : Closed r) (U Y : Finset E) (i : E)
    (ho : i ∉ Y) (hu : r U < r (insert i U)) (hy : r (insert i Y) = r Y) :
    ∃ j ∈ Y, j ∉ insert i U ∧ r (insert i U) ≤ r (insert j U) ∧
      r Y ≤ r (insert i (Y.erase j)) := by
  let family := Y.powerset.filter (fun C => r (insert i C) = r C)
  have hY : Y ∈ family := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hy⟩
  obtain ⟨C, hc, hm⟩ := exists_min_image family card ⟨Y, hY⟩
  obtain ⟨hs, he⟩ := mem_filter.mp hc
  have hcy := mem_powerset.mp hs
  have hex : ∃ j ∈ C, r (insert j U) ≠ r U := by
    by_contra! hn
    have hh := flatUnion r hd U C hn
    have hl := increasing r h (show insert i U ⊆ insert i (U ∪ C) from
      insert_subset (mem_insert_self ..) (Subset.trans subset_union_left (subset_insert ..)))
    rw [hd C _ subset_union_right i he, hh] at hl
    exact hu.not_ge hl
  obtain ⟨j, hj, hjr⟩ := hex
  have hji : j ≠ i := fun eq => ho (eq ▸ hcy hj)
  have hjc : r (insert i (C.erase j)) ≠ r (C.erase j) := by
    intro eq
    have hk : C.erase j ∈ family := mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset ..).trans hcy), eq⟩
    exact (card_erase_lt_of_mem hj).not_ge (hm _ hk)
  have hju : j ∉ U := fun hj' => hjr (by rw [insert_eq_of_mem hj'])
  refine ⟨j, hcy hj, fun ha => (mem_insert.mp ha).elim hji hju, ?_, ?_⟩
  · have hi := (h U i).2
    have hl := (h U j).1
    omega
  · have he' : r (insert j (insert i (C.erase j))) = r (insert i (C.erase j)) := by
      rw [insert_comm, insert_erase hj, he]
      have hl := increasing r h (insert_subset (mem_insert_self i C)
        ((erase_subset j C).trans (subset_insert i C)))
      have hm' := (h (C.erase j) j).2
      have hlow := (h (C.erase j) i).1
      rw [insert_erase hj] at hm'
      omega
    have sub : insert i (C.erase j) ⊆ insert i (Y.erase j) :=
      insert_subset (mem_insert_self ..) ((erase_subset_erase j hcy).trans (subset_insert ..))
    have eq := hd _ _ sub j he'
    rw [insert_comm, insert_erase (hcy hj), hy] at eq
    exact eq.le

theorem exchange (h : Step r) (hd : Closed r) :
    Demand.exchange (fun X => (r X : ℝ)) := by
  intro X Y i hi ho
  have ha := h (X.erase i) i
  rw [insert_erase hi] at ha
  have hb := h Y i
  by_cases hs : r X + r Y ≤ r (X.erase i) + r (insert i Y)
  · left
    simpa only [Nat.cast_add] using (Nat.cast_le (α := ℝ)).mpr hs
  right
  have hu : r (X.erase i) < r (insert i (X.erase i)) := by rw [insert_erase hi]; omega
  obtain ⟨j, hj, hn, h1, h2⟩ := swap r h hd (X.erase i) Y i ho hu (by omega)
  rw [insert_erase hi] at hn h1
  exact ⟨j, hj, hn, add_le_add (Nat.cast_le.mpr h1) (Nat.cast_le.mpr h2)⟩
end Rank

namespace Eight
open Finset
abbrev E := Fin 8
def A : Finset E := {0, 1}
def B : Finset E := {2, 3}
def C : Finset E := {4, 5}
def D : Finset E := {6, 7}
def holes : Finset (Finset E) := {A ∪ B, A ∪ C, A ∪ D, B ∪ C, B ∪ D}
def r (X : Finset E) : ℕ := if X ∈ holes then 3 else min 4 X.card
noncomputable def v (X : Finset E) : ℝ := r X

theorem size : ∀ X ∈ holes, X.card = 4 := by decide +kernel
theorem sparse : ∀ X ∈ holes, ∀ Y ∈ holes, X ≠ Y → (X ∩ Y).card ≤ 2 := by decide +kernel

theorem step : Rank.Step r := by
  intro X i
  by_cases hi : i ∈ X
  · rw [insert_eq_of_mem hi]; omega
  have h := card_insert_of_notMem hi
  have h1 := size X
  have h2 := size (insert i X)
  unfold r
  split_ifs <;> grind

theorem closed : Rank.Closed r := by
  intro X Y hs i he
  by_cases hi : i ∈ Y
  · rw [insert_eq_of_mem hi]
  by_cases eq : X = Y
  · exact eq ▸ he
  have hxi : i ∉ X := fun h => hi (hs h)
  have hlt : X.card < Y.card := lt_of_le_of_ne (card_le_card hs)
    (fun hc => eq (eq_of_subset_of_card_le hs hc.ge))
  have hx := card_insert_of_notMem hxi
  have hy := card_insert_of_notMem hi
  have hi' : insert i X ≠ Y := fun h => hi (h ▸ mem_insert_self ..)
  have bound : insert i X ∈ holes → Y ∈ holes → X.card ≤ 2 := by
    intro h1 h2
    have sub : X ⊆ insert i X ∩ Y := fun k hk =>
      mem_inter.mpr ⟨mem_insert_of_mem hk, hs hk⟩
    exact (card_le_card sub).trans (sparse _ h1 _ h2 hi')
  have h1 := size X
  have h2 := size (insert i X)
  have h3 := size Y
  have h4 := size (insert i Y)
  unfold r at he ⊢
  split_ifs at * <;> grind

theorem gs {p q : E → ℝ} (hp : ∀ i, p i ≤ q i) {X : Finset E}
    (hx : ∀ Z, Demand.payoff v p Z ≤ Demand.payoff v p X) :
    ∃ Y, (∀ Z, Demand.payoff v q Z ≤ Demand.payoff v q Y) ∧
      ∀ i ∈ X, p i = q i → i ∈ Y :=
  Demand.substitutes (Rank.exchange r step closed) hp hx

open Transport
def left (i : I) : Finset E :=
  match i.val with
  | 0 => A ∪ B
  | 1 => A ∪ C
  | 2 => A ∪ D
  | 3 => B ∪ C
  | _ => B ∪ D

def right (i : I) : Finset E :=
  match i.val with
  | 0 => A
  | 1 => B
  | 2 => C ∪ D
  | 3 => A ∪ B ∪ C
  | _ => A ∪ B ∪ D

def column (S : I → Finset E) (d : Option E) : Finset I :=
  match d with
  | none => univ
  | some k => univ.filter (fun i => k ∈ S i)

def label (d : Option E) : Block :=
  match d with
  | none => .endowed
  | some k => if k ∈ A then .A else if k ∈ B then .B else if k ∈ C then .C else .D

theorem colLeft : ∀ d : Option E, column left d = src (label d) := by decide +kernel
theorem colRight : ∀ d : Option E, column right d = dst (label d) := by decide +kernel
theorem lval : ∀ i : I, r (left i) = 3 := by decide +kernel
theorem rval : ∀ i : I, r (right i) = if i.val < 2 then 2 else 4 := by decide +kernel

theorem excluded {W J : Type} [Fintype W] [Fintype J]
    (w : W → J → ℝ) (d : W → Option E) (c : ℝ)
    (hs : prices w (column left ∘ d) c (v ∘ left))
    (ht : prices w (column right ∘ d) c (v ∘ right)) : False := by
  rw [show column left ∘ d = src ∘ (label ∘ d) from funext (fun k => colLeft (d k))] at hs
  rw [show column right ∘ d = dst ∘ (label ∘ d) from funext (fun k => colRight (d k))] at ht
  have bad := gap (e := 0) (label ∘ d) hs ht
    (fun i => by simp [v, lval])
    (fun i => by simp [v, rval])
  linarith

#print axioms gs
#print axioms excluded
end Eight
namespace Residual
open Finset Sum
noncomputable section
variable {V A : Type} [DecidableEq A]
variable (l r : A → V) (ok : A → Prop) (w : A → ℝ)

/-- An arc-simple walk with arbitrary origin, recorded by support and endpoint. -/
inductive Trail : Finset A → V → Prop
| start (v) : Trail ∅ v
| step {S a} : Trail S (l a) → ok a → a ∉ S → Trail (insert a S) (r a)

def seg (S : Finset A) (u v : V) :=
  (∀ a ∈ S, ok a) ∧ ∀ h : V → ℝ, ∑ a ∈ S, (h (r a) - h (l a)) = h v - h u

theorem cut {S v} (hs : Trail l r ok S v) (a : A) (ha : a ∈ S) :
    ∃ T U, Trail l r ok T (r a) ∧ seg l r ok U (r a) v ∧ U ⊆ S ∧ a ∉ U ∧
      ∑ i ∈ S, w i = ∑ i ∈ T, w i + ∑ i ∈ U, w i := by
  induction hs with
  | start => simp at ha
  | @step S b ht hb hn ih =>
    rcases mem_insert.mp ha with eq|h
    · subst b
      exact ⟨_, ∅, .step ht hb hn, ⟨by simp, by simp⟩, empty_subset _, by simp, by simp⟩
    obtain ⟨T,U,hp,⟨ho,hf⟩,hu,hn',he⟩ := ih h
    have hb' : b ∉ U := fun h => hn (hu h)
    refine ⟨T, insert b U, hp, ⟨?_, ?_⟩, insert_subset_insert b hu, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with eq|hi
      · exact eq.symm ▸ hb
      exact ho i hi
    · intro p
      rw [sum_insert hb', hf]
      linarith
    · exact fun hm => (mem_insert.mp hm).elim (fun e => hn (e ▸ h)) hn'
    · rw [sum_insert hn, sum_insert hb', he]
      linarith

theorem potential [Fintype A]
    (hc : ∀ S v, seg l r ok S v v → ∑ a ∈ S, w a ≤ 0) :
    ∃ p : V → ℝ, ∀ a, ok a → p (l a) + w a ≤ p (r a) := by
  classical
  let F := fun v => univ.filter (fun S => Trail l r ok S v)
  have hn (v) : (F v).Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, .start v⟩⟩
  choose S hs hm using fun v => exists_max_image (F v) (fun S => ∑ a ∈ S, w a) (hn v)
  refine ⟨fun v => ∑ a ∈ S v, w a, fun a ha => ?_⟩
  have ht := (mem_filter.mp (hs (l a))).2
  by_cases h : a ∈ S (l a)
  · obtain ⟨T,U,hp,⟨ho,hf⟩,_,hn',he⟩ := cut l r ok w ht a h
    have hh := hm (r a) T (mem_filter.mpr ⟨mem_univ _, hp⟩)
    have hz := hc (insert a U) (r a) (by
      constructor
      · intro i hi
        rcases mem_insert.mp hi with e|hi
        · exact e.symm ▸ ha
        exact ho i hi
      intro p
      rw [sum_insert hn', hf]
      linarith)
    rw [sum_insert hn'] at hz
    linarith
  have hh := hm (r a) (insert a (S (l a))) (mem_filter.mpr ⟨mem_univ _, .step ht ha h⟩)
  rw [sum_insert h, add_comm] at hh
  exact hh

def dot [Fintype A] (f : A → ℤ) (g : A → ℝ) := ∑ a, (f a : ℝ) * g a
def adj (f : A → ℤ) (S : Finset (A ⊕ A)) (a : A) :=
  f a + (if inl a ∈ S then 1 else 0) - (if inr a ∈ S then 1 else 0)

variable [Fintype A]
theorem adjust (f : A → ℤ) (S : Finset (A ⊕ A)) (g : A → ℝ) :
    dot (adj f S) g = dot f g + ∑ a ∈ S, Sum.elim g (fun i => -g i) a := by
  rw [← univ_inter S, ← sum_ite_mem, Fintype.sum_sum_type]
  unfold dot
  simp only [univ_inter, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  simp only [adj, Int.cast_sub, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero,
    Sum.elim_inl, Sum.elim_inr, sub_mul, add_mul]
  split_ifs <;> simp; linarith

def valid (bound : A → ℤ → Prop) (f : A → ℤ) :=
  (∀ a, bound a (f a)) ∧ ∀ h : V → ℝ, dot f (fun a => h (r a) - h (l a)) = 0

def best (bound : A → ℤ → Prop) (z : ℝ) :=
  ∃ f, valid l r bound f ∧ dot f w = z ∧ ∀ g, valid l r bound g → dot g w ≤ z

theorem support (b : A → ℤ → Prop) {f : A → ℤ}
    (hf : valid l r b f) (hm : ∀ g, valid l r b g → dot g w ≤ dot f w) :
    ∃ p : V → ℝ, ∀ a,
      (b a (f a + 1) → p (l a) + w a ≤ p (r a)) ∧
      (b a (f a - 1) → p (r a) ≤ p (l a) + w a) := by
  let o := Sum.elim (fun a => b a (f a + 1)) (fun a => b a (f a - 1))
  let c := Sum.elim w (fun a => -w a)
  have hc : ∀ S v, seg (Sum.elim l r) (Sum.elim r l) o S v v → ∑ a ∈ S, c a ≤ 0 := by
    intro S v hs
    have hv : valid l r b (adj f S) := by
      constructor
      · intro a
        unfold adj
        split_ifs with ha hb hb
        · simpa using hf.1 a
        · simpa using (show b a (f a + 1) from hs.1 _ ha)
        · simpa using (show b a (f a - 1) from hs.1 _ hb)
        · simpa using hf.1 a
      intro h
      rw [adjust, hf.2 h, zero_add]
      have eq := hs.2 h
      rw [sub_self] at eq
      refine Eq.trans (sum_congr rfl ?_) eq
      intro a _
      cases a <;> simp
    have hi := hm _ hv
    rw [adjust] at hi
    exact le_of_add_le_add_left (hi.trans (add_zero _).ge)
  obtain ⟨p,hp⟩ := potential _ _ _ _ hc
  refine ⟨p, fun a => ⟨fun h => hp (inl a) h, fun h => ?_⟩⟩
  have he : p (r a) + -w a ≤ p (l a) := hp (inr a) h
  linarith
end
end Residual

namespace Jobs
open Finset Sum Residual
noncomputable section
abbrev Arc (W J : Type) := W ⊕ J ⊕ W × J
abbrev Node (W J : Type) := Option (W ⊕ J)
variable {W J : Type}

def tail : Arc W J → Node W J
| inl _ => none
| inr (inl j) => some (inr j)
| inr (inr e) => some (inl e.1)
def head : Arc W J → Node W J
| inl d => some (inl d)
| inr (inl _) => none
| inr (inr e) => some (inr e.2)
def val (w : W → J → ℝ) : Arc W J → ℝ
| inl _ => 0
| inr (inl _) => 0
| inr (inr e) => w e.1 e.2

-- Boundary arcs have capacity one. Interior capacities follow from balance.
def cap (s : W → Prop) : Arc W J → ℤ → Prop
| inl d, n => 0 ≤ n ∧ n ≤ 1 ∧ (¬s d → n = 0)
| inr (inl _), n => 0 ≤ n ∧ n ≤ 1
| inr (inr e), n => 0 ≤ n ∧ (¬s e.1 → n = 0)

def pot (x : W → ℝ) (y : J → ℝ) : Node W J → ℝ
| none => 0
| some (inl d) => x d
| some (inr j) => y j

variable [Fintype W] [Fintype J] (w : W → J → ℝ) (s : W → Prop)

def optimum (z : ℝ) := best tail head (val w) (cap s) z

def legal (x : W → ℝ) (y : J → ℝ) :=
  (∀ d, s d → x d ≤ 0) ∧ (∀ j, 0 ≤ y j) ∧ ∀ d j, s d → x d + w d j ≤ y j

theorem reduce {f : Arc W J → ℤ} (hf : valid tail head (cap s) f) (p : Node W J → ℝ) :
    dot f (val w) =
    (∑ d : W, (f (inl d) : ℝ) * (p none - p (some (inl d)))) +
    ((∑ j : J, (f (inr (inl j)) : ℝ) * (p (some (inr j)) - p none)) +
    ∑ e : W × J, (f (inr (inr e)) : ℝ) *
      (w e.1 e.2 - (p (some (inr e.2)) - p (some (inl e.1))))) := by
  have h := hf.2 p
  rw [← sub_zero (dot f (val w)), ← h]
  unfold dot
  simp only [← sum_sub_distrib, ← mul_sub]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [val, tail, head]

theorem weak [DecidablePred s] {z : ℝ} (hz : optimum w s z)
    {x : W → ℝ} {y : J → ℝ} (h : legal w s x y) :
    z ≤ ∑ j, y j - ∑ d with s d, x d := by
  obtain ⟨f,hf,rfl,_⟩ := hz
  rw [reduce w s hf (pot x y), sum_filter, sub_eq_add_neg, ← sum_neg_distrib,
    add_comm (∑ j, y j), ← add_zero (∑ j, y j)]
  simp only [pot, zero_sub, sub_zero]
  refine add_le_add (sum_le_sum ?_) (add_le_add (sum_le_sum ?_) (sum_nonpos ?_))
  · intro d _
    have hd : 0 ≤ f (inl d) ∧ f (inl d) ≤ 1 ∧ (¬s d → f (inl d) = 0) := hf.1 (inl d)
    split_ifs with hs
    · have hb : (f (inl d) : ℝ) ≤ 1 := by exact_mod_cast hd.2.1
      simpa using mul_le_mul_of_nonneg_right hb (neg_nonneg.mpr (h.1 d hs))
    simp [hd.2.2 hs]
  · intro j _
    have hj : 0 ≤ f (inr (inl j)) ∧ f (inr (inl j)) ≤ 1 := hf.1 (inr (inl j))
    have hb : (f (inr (inl j)) : ℝ) ≤ 1 := by exact_mod_cast hj.2
    simpa using mul_le_mul_of_nonneg_right hb (h.2.1 j)
  intro e _
  have he : 0 ≤ f (inr (inr e)) ∧ (¬s e.1 → f (inr (inr e)) = 0) := hf.1 (inr (inr e))
  by_cases hs : s e.1
  · apply mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast he.1)
    linarith [h.2.2 e.1 e.2 hs]
  simp [he.2 hs]

theorem tight [DecidablePred s] {z : ℝ} (hz : optimum w s z) :
    ∃ x y, legal w s x y ∧ ∑ j, y j - ∑ d with s d, x d = z := by
  classical
  obtain ⟨f,hf,rfl,hm⟩ := hz
  obtain ⟨p,hp⟩ := support tail head (val w) (cap s) hf hm
  let x := fun d => min 0 (p (some (inl d)) - p none)
  let y := fun j => max 0 (p (some (inr j)) - p none)
  have hed (e : W × J) (hs : s e.1) :
      p (some (inl e.1)) + w e.1 e.2 ≤ p (some (inr e.2)) := by
    have he : 0 ≤ f (inr (inr e)) ∧ (¬s e.1 → f (inr (inr e)) = 0) := hf.1 (inr (inr e))
    exact (hp (inr (inr e))).1 ⟨by omega, fun hn => (hn hs).elim⟩
  refine ⟨x, y, ⟨fun _ _ => min_le_left .., fun _ => le_max_left .., ?_⟩, ?_⟩
  · intro d j hs
    have he : p (some (inl d)) + w d j ≤ p (some (inr j)) := hed (d,j) hs
    unfold x y
    exact le_max_of_le_right (by linarith [min_le_right (0 : ℝ) (p (some (inl d)) - p none)])
  rw [reduce w s hf p, sum_filter, sub_eq_add_neg, ← sum_neg_distrib,
      add_comm (∑ j, y j), ← add_zero (∑ j, y j)]
  refine congrArg₂ (· + ·) (sum_congr rfl ?_) (congrArg₂ (· + ·) (sum_congr rfl ?_)
    (Eq.symm (sum_eq_zero ?_)))
  · intro d _
    have hd : 0 ≤ f (inl d) ∧ f (inl d) ≤ 1 ∧ (¬s d → f (inl d) = 0) := hf.1 (inl d)
    have h := hp (inl d)
    simp only [cap, tail, head, val, add_zero] at h
    split_ifs with hs
    · by_cases he : f (inl d) = 0
      · have ht := h.1 ⟨by omega, by omega, fun hn => (hn hs).elim⟩
        simp [he, x, min_eq_left (sub_nonneg.mpr ht)]
      have he' : f (inl d) = 1 := by omega
      have ht := h.2 ⟨by omega, by omega, by omega⟩
      simp [he', x, min_eq_right (sub_nonpos.mpr ht)]
    simp [hd.2.2 hs]
  · intro j _
    have hj : 0 ≤ f (inr (inl j)) ∧ f (inr (inl j)) ≤ 1 := hf.1 (inr (inl j))
    have h := hp (inr (inl j))
    simp only [cap, tail, head, val, add_zero] at h
    by_cases he : f (inr (inl j)) = 0
    · have ht := h.1 ⟨by omega, by omega⟩
      simp [he, y, max_eq_left (sub_nonpos.mpr ht)]
    have he' : f (inr (inl j)) = 1 := by omega
    have ht := h.2 ⟨by omega, by omega⟩
    simp [he', y, max_eq_right (sub_nonneg.mpr ht)]
  intro e _
  have he : 0 ≤ f (inr (inr e)) ∧ (¬s e.1 → f (inr (inr e)) = 0) := hf.1 (inr (inr e))
  by_cases hn : f (inr (inr e)) = 0
  · simp [hn]
  have hs : s e.1 := by_contra fun h => hn (he.2 h)
  have ht : p (some (inr e.2)) ≤ p (some (inl e.1)) + w e.1 e.2 :=
    (hp (inr (inr e))).2 ⟨by omega, fun h => (h hs).elim⟩
  rw [show w e.1 e.2 - (p (some (inr e.2)) - p (some (inl e.1))) = 0 by
    linarith [hed e hs], mul_zero]

end
end Jobs

namespace Jobs
open Finset Transport
variable {W J : Type} [Fintype W] [Fintype J] (w : W → J → ℝ)

theorem rows (s : W → Finset I) (x : W → I → ℝ) (y : J → I → ℝ) :
    bill s x y = ∑ i, ((∑ j, y j i) - ∑ d with i ∈ s d, x d i) := by
  simp only [bill, sum_sub_distrib, sum_filter]
  rw [sum_comm (f := fun j i => y j i), sum_comm (f := fun i d => if i ∈ s d then x d i else 0)]
  simp [sum_ite_mem]

theorem certify (s : W → Finset I) (c : ℝ) (v : I → ℝ)
    (h : ∀ i, optimum w (fun d => i ∈ s d) (v i + c)) : prices w s c v := by
  constructor
  · choose x y hl he using fun i => tight _ _ (h i)
    refine ⟨fun d i => x i d, fun j i => y i j,
      ⟨fun d i => (hl i).1 d, fun j i => (hl i).2.1 j, fun d j i => (hl i).2.2 d j⟩, ?_⟩
    rw [rows]
    exact sum_congr rfl (fun i _ => he i)
  intro x y hf
  rw [rows]
  exact sum_le_sum fun i _ => weak _ _ (h i) (x := fun d => x d i) (y := fun j => y j i)
    ⟨fun d => hf.1 d i, fun j => hf.2.1 j i, fun d j => hf.2.2 d j i⟩

open Eight
/-- Even repeated copies of each candidate and an arbitrary additive offset do not help. -/
theorem noAssignment (d : W → Option E) (c : ℝ)
    (h : ∀ X : Finset E, optimum w
      (fun a => match d a with | none => True | some k => k ∈ X) (v X + c)) : False := by
  have all (S : I → Finset E) : prices w (column S ∘ d) c (v ∘ S) := by
    apply certify
    intro i
    have he : (fun a => i ∈ (column S ∘ d) a) =
        (fun a => match d a with | none => True | some k => k ∈ S i) := by
      funext a
      cases hd : d a <;> simp [hd, column]
    rw [he]
    exact h (S i)
  exact excluded w d c (all left) (all right)

#print axioms Residual.support
#print axioms tight
#print axioms certify
#print axioms noAssignment
end Jobs

namespace MatrixForm
open Residual Jobs Finset Sum
variable {W J : Type} [Fintype W] [Fintype J]

def allowed (s : W → Prop) (m : W → J → ℤ) :=
  (∀ d j, m d j = 0 ∨ m d j = 1) ∧
  (∀ d, (∑ j, m d j) ≤ 1 ∧ (¬s d → ∑ j, m d j = 0)) ∧
  ∀ j, (∑ d, m d j) ≤ 1

noncomputable def revenue (w : W → J → ℝ) (m : W → J → ℤ) :=
  ∑ d, ∑ j, (m d j : ℝ) * w d j

def maximum (w : W → J → ℝ) (s : W → Prop) (z : ℝ) :=
  ∃ m, allowed s m ∧ revenue w m = z ∧ ∀ n, allowed s n → revenue w n ≤ z

def inside (f : Arc W J → ℤ) (d : W) (j : J) := f (inr (inr (d,j)))

theorem value (w : W → J → ℝ) (f : Arc W J → ℤ) :
    dot f (val w) = revenue w (inside f) := by
  unfold dot
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [Jobs.val, revenue, inside]

theorem balance (f : Arc W J → ℤ) :
    (∀ h : Node W J → ℝ, dot f (fun a => h (head a) - h (tail a)) = 0) ↔
    (∀ d, ∑ j, inside f d j = f (inl d)) ∧
    (∀ j, ∑ d, inside f d j = f (inr (inl j))) := by
  classical
  have eq (h : Node W J → ℝ) :
      dot f (fun a => h (head a) - h (tail a)) =
      (∑ d, ((f (inl d) : ℝ) - ∑ j, (inside f d j : ℝ)) *
        (h (some (inl d)) - h none)) +
      ∑ j, ((∑ d, (inside f d j : ℝ)) - (f (inr (inl j)) : ℝ)) *
        (h (some (inr j)) - h none) := by
    unfold dot
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [tail, head, sub_mul, sum_mul, sum_sub_distrib, inside]
    rw [sum_comm (f := fun j d => (f (inr (inr (d,j))) : ℝ) * (h (some (inr j)) - h none))]
    simp only [mul_sub, sum_sub_distrib]
    linarith
  constructor
  · intro hb
    constructor
    · intro d
      have h := (eq (pot (fun i => if i = d then 1 else 0) (fun _ => 0))).symm.trans (hb _)
      simp [pot, mul_ite, sub_eq_zero] at h
      exact_mod_cast h.symm
    intro j
    have h := (eq (pot (fun _ => 0) (fun i => if i = j then 1 else 0))).symm.trans (hb _)
    simp [pot, mul_ite, sub_eq_zero] at h
    exact_mod_cast h
  rintro ⟨h1,h2⟩ h
  rw [eq]
  simp only [← Int.cast_sum, h1, h2, sub_self, zero_mul, sum_const_zero, add_zero]

theorem toFlow {m : W → J → ℤ} {s : W → Prop} (hm : allowed s m) :
    ∃ f, valid tail head (cap s) f ∧ inside f = m := by
  let f : Arc W J → ℤ := Sum.elim (fun d => ∑ j, m d j)
    (Sum.elim (fun j => ∑ d, m d j) (fun e => m e.1 e.2))
  have hn (d j) : 0 ≤ m d j := by rcases hm.1 d j with h|h <;> omega
  refine ⟨f, ⟨?_, (balance f).mpr ⟨fun _ => rfl, fun _ => rfl⟩⟩, rfl⟩
  rintro (d|j|⟨d,j⟩)
  · exact ⟨sum_nonneg (fun j _ => hn d j), hm.2.1 d⟩
  · exact ⟨sum_nonneg (fun d _ => hn d j), hm.2.2 j⟩
  refine ⟨hn d j, fun hs => ?_⟩
  have h := single_le_sum (f := m d) (fun k _ => hn d k) (mem_univ j)
  exact le_antisymm (h.trans (hm.2.1 d |>.2 hs).le) (hn d j)

theorem fromFlow {f : Arc W J → ℤ} {s : W → Prop} (hf : valid tail head (cap s) f) :
    allowed s (inside f) := by
  obtain ⟨hr,hc⟩ := (balance f).mp hf.2
  have h1 (d) : (∑ j, inside f d j) ≤ 1 ∧ (¬s d → ∑ j, inside f d j = 0) := by
    rw [hr]
    exact (hf.1 (inl d)).2
  refine ⟨?_, h1, fun j => ?_⟩
  · intro d j
    have hn (k) : 0 ≤ inside f d k := (hf.1 (inr (inr (d,k)))).1
    have h := single_le_sum (f := inside f d) (fun k _ => hn k) (mem_univ j)
    have h' := h.trans (h1 d).1
    have h0 := hn j
    omega
  rw [hc]
  exact (hf.1 (inr (inl j))).2

theorem bridge {w : W → J → ℝ} {s : W → Prop} {z : ℝ} (h : maximum w s z) :
    optimum w s z := by
  obtain ⟨m, hm, he, ht⟩ := h
  obtain ⟨f, hf, rfl⟩ := toFlow hm
  exact ⟨f, hf, (value w f).trans he, fun g hg => (value w g).le.trans (ht _ (fromFlow hg))⟩

open Eight
theorem separation (w : W → J → ℝ) (d : W → Option E) (c : ℝ) :
    ¬ ∀ X : Finset E, maximum w
      (fun a => match d a with | none => True | some k => k ∈ X) (v X + c) :=
  fun h => noAssignment w d c (fun X => bridge (h X))

theorem normalized : v ∅ = 0 := by
  have h : r ∅ = 0 := by decide +kernel
  simp [v, h]

theorem monotone {X Y : Finset E} (h : X ⊆ Y) : v X ≤ v Y :=
  Nat.cast_le.mpr (Rank.increasing r step h)

#print axioms normalized
#print axioms monotone
#print axioms balance
#print axioms separation
end MatrixForm

namespace MatrixForm
open Eight Transport Jobs Finset
/-- The ten measurements need not be two-sided approximations. -/
theorem oneSided {W J : Type} [Fintype W] [Fintype J]
    (w : W → J → ℝ) (d : W → Option E) (c e : ℝ)
    (a b : I → ℝ)
    (ha : ∀ i, maximum w (fun k => i ∈ column left (d k)) (a i + c))
    (hb : ∀ i, maximum w (fun k => i ∈ column right (d k)) (b i + c))
    (hl : ∀ i, a i ≤ v (left i) + e)
    (hr : ∀ i, v (right i) - e ≤ b i) : 1 ≤ 10 * e := by
  have hs := certify w (column left ∘ d) c a (fun i => bridge (ha i))
  have ht := certify w (column right ∘ d) c b (fun i => bridge (hb i))
  rw [show column left ∘ d = src ∘ (label ∘ d) from funext (fun k => colLeft (d k))] at hs
  rw [show column right ∘ d = dst ∘ (label ∘ d) from funext (fun k => colRight (d k))] at ht
  exact gap (label ∘ d) hs ht (fun i => by simpa [v, lval] using hl i)
    (fun i => by simpa [v, rval] using hr i)

#print axioms oneSided
end MatrixForm

/- Attainment of the ten-observation bound. Prices and weights here are in
   fortieths. No copies, endowed workers, additive shift or sign restriction
   on the demand prices in the separation theorem are needed. -/
namespace Sharp
open Finset Eight MatrixForm Transport

def sector (d : E) : ℕ :=
  if d.val < 4 then d.val % 2 else (d.val - 4) / 2

def weight (d j : E) : ℤ :=
  if sector d ≠ j.val / 4 then 0
  else if d.val < 4 then
    if j.val % 4 = 0 then 38 else if j.val % 4 = 1 then 24 else 8
  else if j.val % 4 = d.val % 2 then 39 else 0

def busy (X : Finset E) (s : ℕ) : Prop := if s = 0 then (4 : E) ∈ X else (6 : E) ∈ X
instance (X : Finset E) (s : ℕ) : Decidable (busy X s) := by unfold busy; split <;> infer_instance

def slot (X : Finset E) (d : E) : ℕ :=
  if d.val ≥ 4 then d.val % 2
  else if busy X (sector d) then 2 + d.val / 2
  else if d.val ≥ 2 ∧ (0 : E) ∈ X then 1 else 0

def plan (X : Finset E) (d j : E) : ℤ :=
  if d ∈ X ∧ j.val = 4 * sector d + slot X d then 1 else 0

def rent (X : Finset E) (d : E) : ℤ :=
  if d ∉ X then 0 else if d.val ≥ 4 then 0 else if busy X (sector d) then 8
  else if (0 : E) ∈ X ∧ (2 : E) ∈ X then 24 else 38

def price (X : Finset E) (j : E) : ℤ :=
  if busy X (j.val / 4) then (if j.val % 4 < 2 then 39 else 0)
  else if (0 : E) ∈ X ∧ (2 : E) ∈ X ∧ j.val % 4 = 0 then 14 else 0

def score (m : E → E → ℤ) : ℤ := ∑ d, ∑ j, m d j * weight d j

abbrev check (X : Finset E) (z : ℤ) : Prop :=
  (∀ d j, plan X d j = 0 ∨ plan X d j = 1) ∧
  (∀ d, (∑ j, plan X d j) ≤ 1 ∧ (d ∉ X → ∑ j, plan X d j = 0)) ∧
  (∀ j, (∑ d, plan X d j) ≤ 1) ∧
  (∀ d, 0 ≤ rent X d) ∧ (∀ j, 0 ≤ price X j) ∧
  (∀ d ∈ X, ∀ j, weight d j ≤ rent X d + price X j) ∧
  score (plan X) = z ∧ (∑ d, rent X d) + (∑ j, price X j) = z

set_option maxHeartbeats 3000000 in
theorem checks : (∀ i, check (left i) (40 * (r (left i) : ℤ) + 4)) ∧
    (∀ i, check (right i) (40 * (r (right i) : ℤ) - 4)) := by decide +kernel

theorem bound {X z} (h : check X z) (m : E → E → ℤ)
    (hm : allowed (· ∈ X) m) : score m ≤ z := by
  obtain ⟨_, _, _, hr, hp, he, _, hz⟩ := h
  have hn (d j) : 0 ≤ m d j := by rcases hm.1 d j with h|h <;> omega
  calc
    score m ≤ ∑ d, ∑ j, (m d j * rent X d + m d j * price X j) := by
      refine sum_le_sum fun d _ => sum_le_sum fun j _ => ?_
      rw [← mul_add]
      by_cases hd : d ∈ X
      · exact mul_le_mul_of_nonneg_left (he d hd j) (hn d j)
      have le := single_le_sum (f := m d) (fun k _ => hn d k) (mem_univ j)
      rw [(hm.2.1 d).2 hd] at le
      rw [le_antisymm le (hn d j), zero_mul, zero_mul]
    _ = (∑ d, (∑ j, m d j) * rent X d) + ∑ j, (∑ d, m d j) * price X j := by
      simp only [sum_add_distrib, sum_mul]
      rw [sum_comm (f := fun d j => m d j * price X j)]
    _ ≤ (∑ d, rent X d) + ∑ j, price X j := by
      apply add_le_add
      · exact sum_le_sum fun d _ => by
          simpa using mul_le_mul_of_nonneg_right (hm.2.1 d).1 (hr d)
      · exact sum_le_sum fun j _ => by
          simpa using mul_le_mul_of_nonneg_right (hm.2.2 j) (hp j)
    _ = z := hz

noncomputable def w (d j : E) : ℝ := (weight d j : ℝ) / 40

theorem scale (m : E → E → ℤ) : revenue w m = (score m : ℝ) / 40 := by
  simp only [revenue, w, score, Int.cast_sum, Int.cast_mul, div_eq_mul_inv, sum_mul, mul_assoc]

theorem realize {X z} (h : check X z) : maximum w (· ∈ X) ((z : ℝ) / 40) := by
  refine ⟨plan X, ⟨h.1, h.2.1, h.2.2.1⟩, ?_, ?_⟩
  · rw [scale, h.2.2.2.2.2.2.1]
  intro m hm
  rw [scale]
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr (bound h m hm)) (by norm_num)

/-- An ordinary eight-by-eight matrix attains the two signed errors. -/
theorem attained :
    maximum w (· ∈ (∅ : Finset E)) 0 ∧
    (∀ i, maximum w (· ∈ left i) (v (left i) + 1 / 10)) ∧
    (∀ i, maximum w (· ∈ right i) (v (right i) - 1 / 10)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hz : check ∅ 0 := by decide +kernel
    simpa using realize hz
  · intro i
    convert realize (checks.1 i) using 1
    simp only [v, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
    linarith
  · intro i
    convert realize (checks.2 i) using 1
    simp only [v, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
    linarith

#print axioms checks
#print axioms bound
#print axioms attained
end Sharp

namespace MatrixForm
open Finset Transport Jobs
/-- Allow arbitrary schedules of worker availability. A right-hand row
    may drop additional workers after the column rearrangement. -/
theorem compareSchedules {W J : Type} [Fintype W] [Fintype J]
    (w : W → J → ℝ) (s t : W → Finset I) (a b : I → ℝ) (c : ℝ)
    (ha : ∀ i, maximum w (fun k => i ∈ s k) (a i + c))
    (hb : ∀ i, maximum w (fun k => i ∈ t k) (b i + c))
    (ht : ∀ k, t k ⊆ route (s k)) :
    ∑ i, b i ≤ ∑ i, a i := by
  obtain ⟨x,y,hf,he⟩ := (certify w s c a (fun i => bridge (ha i))).1
  obtain ⟨u,v,hg,hbills⟩ := transport w s x y hf
  have small : feasible w t u v :=
    ⟨fun d i hi => hg.1 d i (ht d hi), hg.2.1,
     fun d j i hi => hg.2.2 d j i (ht d hi)⟩
  have le : bill t u v ≤ bill (route ∘ s) u v := by
    apply sub_le_sub_left
    apply sum_le_sum
    intro k _
    have h := sum_le_sum_of_subset_of_nonneg (f := fun i => -u k i) (ht k)
      (fun i hi _ => neg_nonneg.mpr (hg.1 k i hi))
    simpa only [Function.comp_apply, sum_neg_distrib, neg_le_neg_iff] using h
  have hh := ((certify w t c b (fun i => bridge (hb i))).2 u v small).trans le
  rw [hbills, he, sum_add_distrib, sum_add_distrib] at hh
  exact le_of_add_le_add_right hh

#print axioms compareSchedules
end MatrixForm
