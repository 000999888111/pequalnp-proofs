import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1969
open scoped BigOperators
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack gateAt)

-- Count the maps that avoid each prescription, then cover by averaging.
abbrev Pres (n : Nat) := Fin n → Option (Fin 3)
abbrev Map3 (n : Nat) := Fin n → Fin 3

def avoids {n : Nat} (p : Pres n) (d : Map3 n) : Prop :=
  ∀ v, p v ≠ some (d v)

def active {n : Nat} (p : Pres n) : Finset (Fin n) :=
  open Classical in Finset.univ.filter (fun v => (p v).isSome)

lemma avoid_count {n : Nat} (p : Pres n) :
    (open Classical in (Finset.univ.filter (avoids p)).card) =
      2^(active p).card * 3^(n-(active p).card) := by
  classical
  let cs (v : Fin n) : Finset (Fin 3) := Finset.univ.filter fun c => p v ≠ some c
  have he : (Finset.univ.filter (avoids p)) = Fintype.piFinset cs := by
    ext f
    simp [avoids, cs, Fintype.mem_piFinset]
  rw [he, Fintype.card_piFinset]
  have hc (v : Fin n) : (cs v).card = if v ∈ active p then 2 else 3 := by
    cases hp : p v with
    | none => simp [cs, active, hp]
    | some a =>
      have he' : cs v = Finset.univ.erase a := by
        ext c
        simp [cs, hp, ne_comm]
      simp [he', active, hp, Finset.card_erase_of_mem]
  simp_rw [hc]
  rw [Finset.prod_ite]
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun v => v ∈ active p)
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h
  rw [Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter, Finset.univ_inter]
  congr 2
  omega

def quota (r : Nat) : Nat := (3^r + 2^r - 1) / 2^r

lemma quota_mul (r : Nat) : 3^r ≤ quota r * 2^r := by
  have hp : 0 < (2:Nat)^r := by positivity
  have h := Nat.mod_lt (3^r + 2^r - 1) hp
  have h' := Nat.mod_add_div (3^r + 2^r - 1) (2^r)
  unfold quota
  rw [Nat.mul_comm]
  omega

lemma quota_pos (r : Nat) : 0 < quota r := by
  have h := quota_mul r
  have hp : 0 < (3:Nat)^r := by positivity
  by_contra! hh
  simp [Nat.eq_zero_of_le_zero hh] at h

lemma enough_maps {n r : Nat} (p : Pres n) (hp : (active p).card ≤ r) :
    3^n ≤ quota r * (open Classical in (Finset.univ.filter (avoids p)).card) := by
  rw [avoid_count]
  let k := (active p).card
  change 3^n ≤ quota r * (2^k * 3^(n-k))
  have hk : k ≤ n := by
    simpa [k] using (Finset.card_le_univ (active p))
  have hr : k ≤ r := hp
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hr
  have h := quota_mul r
  have h3 : 3^r = 3^k * 3^t := by rw [ht, pow_add]
  have h2 : 2^r = 2^k * 2^t := by rw [ht, pow_add]
  rw [h3, h2] at h
  have hpow : (2:Nat)^t ≤ 3^t := Nat.pow_le_pow_left (by decide) _
  have hsmall : 3^k ≤ quota r * 2^k := by
    apply Nat.le_of_mul_le_mul_right (c := 3^t) _ (by positivity)
    calc
      3^k * 3^t ≤ quota r * (2^k * 2^t) := h
      _ ≤ (quota r * 2^k) * 3^t := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_left _ hpow
  have e : 3^n = 3^k * 3^(n-k) := by rw [← pow_add, Nat.add_sub_of_le hk]
  rw [e, ← mul_assoc]
  exact Nat.mul_le_mul_right _ hsmall

lemma average {n r : Nat} (U : Finset (Pres n))
    (hU : ∀ p ∈ U, (active p).card ≤ r) :
    ∃ d : Map3 n, U.card ≤ quota r * (open Classical in (U.filter fun p => avoids p d).card) := by
  classical
  let T : Finset (Map3 n) := Finset.univ
  let hits (d : Map3 n) := (U.filter fun p => avoids p d).card
  obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image T hits
    ⟨fun _ => 0, Finset.mem_univ _⟩
  have ht : T.card = 3^n := by simp [T, Fintype.card_pi_const]
  have hswap : (∑ d' ∈ T, hits d') =
      ∑ p ∈ U, (T.filter (avoids p)).card := by
    simp only [hits, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  refine ⟨d, ?_⟩
  apply Nat.le_of_mul_le_mul_left (c := 3^n) _ (by positivity)
  calc
    3^n * U.card = ∑ _p ∈ U, 3^n := by simp [mul_comm]
    _ ≤ ∑ p ∈ U, quota r * (T.filter (avoids p)).card :=
      Finset.sum_le_sum (fun p hp => enough_maps p (hU p hp))
    _ = ∑ d' ∈ T, quota r * hits d' := by simp only [← Finset.mul_sum, hswap]
    _ ≤ ∑ _d' ∈ T, quota r * hits d := Finset.sum_le_sum fun d' hd' =>
      Nat.mul_le_mul_left _ (hmax d' hd')
    _ = 3^n * (quota r * hits d) := by simp [ht]

noncomputable def remaining {n : Nat} (ds : List (Map3 n)) (U : Finset (Pres n)) :
    Finset (Pres n) := open Classical in U.filter (fun p => ∀ d ∈ ds, ¬ avoids p d)

lemma remaining_subset {n : Nat} (ds : List (Map3 n)) (U : Finset (Pres n)) :
    remaining ds U ⊆ U := by
  classical
  exact Finset.filter_subset _ _

lemma remaining_append {n : Nat} (ds es : List (Map3 n)) (U : Finset (Pres n)) :
    remaining (ds ++ es) U = remaining es (remaining ds U) := by
  classical
  ext p
  simp [remaining, and_assoc, or_imp, forall_and]

lemma budget_block {n r : Nat} (q t : Nat) (U : Finset (Pres n))
    (hU : ∀ p ∈ U, (active p).card ≤ r)
    (hb : quota r * U.card < quota r * q + t*q) :
    ∃ ds : List (Map3 n), ds.length ≤ t ∧ (remaining ds U).card < q := by
  classical
  induction t generalizing U with
  | zero =>
    simp only [zero_mul, Nat.add_zero] at hb
    refine ⟨[], by simp, ?_⟩
    simpa [remaining] using Nat.lt_of_mul_lt_mul_left hb
  | succ t ih =>
    by_cases hq : U.card < q
    · exact ⟨[], by simp, by simpa [remaining]⟩
    obtain ⟨d, hd⟩ := average U hU
    let V := remaining [d] U
    have hv : V.card + (U.filter fun p => avoids p d).card = U.card := by
      have e : V = U.filter (fun p => ¬ avoids p d) := by
        ext p
        simp [V, remaining]
      rw [e, Nat.add_comm]
      exact Finset.card_filter_add_card_filter_not _
    have hb' : quota r * V.card < quota r * q + t*q := by
      have he := congrArg (quota r * ·) hv
      rw [Nat.mul_add] at he
      rw [Nat.succ_mul] at hb
      omega
    obtain ⟨es, he, hes⟩ := ih V (fun p hp => hU p (remaining_subset [d] U hp)) hb'
    refine ⟨[d] ++ es, by simp; omega, ?_⟩
    rw [remaining_append]
    exact hes

lemma cover_iter {n r : Nat} (k : Nat) (U : Finset (Pres n))
    (hU : ∀ p ∈ U, (active p).card ≤ r) (hcard : U.card < 2^k) :
    ∃ ds : List (Map3 n), ds.length ≤ k * quota r ∧
      remaining ds U = ∅ := by
  classical
  induction k generalizing U with
  | zero =>
    refine ⟨[], by simp, ?_⟩
    have h0 : U.card = 0 := by simpa using hcard
    simp [remaining, Finset.card_eq_zero.mp h0]
  | succ k ih =>
    rw [pow_succ] at hcard
    have hb : quota r * U.card < quota r * 2^k + quota r * 2^k := by
      rw [← Nat.mul_add]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (quota_pos r)
    obtain ⟨ds, hds, hsmall⟩ := budget_block (2^k) (quota r) U hU hb
    obtain ⟨es, hes, hc⟩ := ih (remaining ds U)
      (fun p hp => hU p (remaining_subset ds U hp)) hsmall
    refine ⟨ds ++ es, ?_, by rwa [remaining_append]⟩
    rw [List.length_append, Nat.succ_mul]
    omega

lemma cover (n r : Nat) :
    ∃ ds : List (Map3 n), ds.length ≤ (2*n+1)*quota r ∧
      ∀ p : Pres n, (active p).card ≤ r → ∃ d ∈ ds, avoids p d := by
  classical
  let U : Finset (Pres n) := Finset.univ.filter (fun p => (active p).card ≤ r)
  have hu : U.card ≤ 4^n := by
    simpa [Pres, Fintype.card_pi_const] using Finset.card_le_univ U
  have he : 2^(2*n+1) = 4^n * 2 := by rw [pow_succ, pow_mul]; rfl
  obtain ⟨ds, hds, hc⟩ := cover_iter (2*n+1) U
    (fun p hp => (Finset.mem_filter.mp hp).2) (by
      rw [he]
      have hh : 0 < (4:Nat)^n := by positivity
      omega)
  refine ⟨ds, hds, fun p hp => ?_⟩
  by_contra! hn
  have hh : p ∈ remaining ds U := Finset.mem_filter.mpr ⟨by simp [U, hp], hn⟩
  simpa [hc] using hh

-- Each closure layer allows one more vertex as an intermediate.
def reachOn {α : Type} (E : α → α → Prop) : List α → α → α → Prop
  | [], x, y => x = y ∨ E x y
  | k :: ks, x, y =>
    reachOn E ks x y ∨ (reachOn E ks x k ∧ reachOn E ks k y)

lemma reachOn_refl {α : Type} (E : α → α → Prop) (ks : List α) (x : α) :
    reachOn E ks x x := by
  induction ks with
  | nil => exact Or.inl rfl
  | cons k ks ih => exact Or.inl ih

lemma reachOn_edge {α : Type} {E : α → α → Prop} (ks : List α) {x y : α}
    (h : E x y) : reachOn E ks x y := by
  induction ks with
  | nil => exact Or.inr h
  | cons k ks ih => exact Or.inl ih

lemma reachOn_sound {α : Type} {E : α → α → Prop} (ks : List α) {x y : α}
    (h : reachOn E ks x y) : Relation.ReflTransGen E x y := by
  induction ks generalizing x y with
  | nil =>
    rcases h with rfl | h
    · exact .refl
    · exact .single h
  | cons k ks ih =>
    rcases h with h | ⟨h, h'⟩
    · exact ih h
    · exact (ih h).trans (ih h')

lemma reachOn_trans {α : Type} {E : α → α → Prop} (ks : List α) {x z y : α}
    (hz : z ∈ ks) (hx : reachOn E ks x z) (hy : reachOn E ks z y) :
    reachOn E ks x y := by
  induction ks generalizing x y z with
  | nil => simp at hz
  | cons k ks ih =>
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Or.inr ⟨hx.elim id And.left, hy.elim id And.right⟩
    · rcases hx with hx | ⟨hx, hx'⟩ <;> rcases hy with hy | ⟨hy, hy'⟩
      · exact Or.inl (ih hz hx hy)
      · exact Or.inr ⟨ih hz hx hy, hy'⟩
      · exact Or.inr ⟨hx, ih hz hx' hy⟩
      · exact Or.inr ⟨hx, hy'⟩

lemma reachOn_complete {α : Type} {E : α → α → Prop} {ks : List α}
    (hk : ∀ x, x ∈ ks) {x y : α} (h : Relation.ReflTransGen E x y) :
    reachOn E ks x y := by
  induction h with
  | refl => exact reachOn_refl E ks x
  | tail _ h ih => exact reachOn_trans ks (hk _) ih (reachOn_edge ks h)

abbrev Lit (α : Type) := α × Bool

def neg {α : Type} (a : Lit α) : Lit α := (a.1, !a.2)

@[simp] lemma neg_neg {α : Type} (a : Lit α) : neg (neg a) = a := by
  simp [neg]

abbrev Reach {α : Type} (E : Lit α → Lit α → Prop) := Relation.ReflTransGen E

lemma reach_flip {α : Type} {E : Lit α → Lit α → Prop}
    (hE : ∀ a b, E a b → E (neg b) (neg a)) {a b : Lit α} (h : Reach E a b) :
    Reach E (neg b) (neg a) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact (Relation.ReflTransGen.single (hE _ _ h)).trans ih

-- A closed, consistent set of literals extends to a complete assignment.
def Good {α : Type} (E : Lit α → Lit α → Prop) (S : Set (Lit α)) : Prop :=
  (∀ a b, a ∈ S → E a b → b ∈ S) ∧ ∀ a, a ∈ S → neg a ∉ S

lemma good_reach {α : Type} {E : Lit α → Lit α → Prop} {S : Set (Lit α)}
    (hS : Good E S) {a b : Lit α} (ha : a ∈ S) (h : Reach E a b) : b ∈ S := by
  induction h with
  | refl => exact ha
  | tail _ h ih => exact hS.1 _ _ ih h

lemma good_union {α : Type} {E : Lit α → Lit α → Prop} {S : Set (Lit α)}
    (hE : ∀ a b, E a b → E (neg b) (neg a)) (hS : Good E S) (a : Lit α)
    (ha : ¬ Reach E a (neg a)) (hS' : neg a ∉ S) :
    Good E (S ∪ {b | Reach E a b}) := by
  refine ⟨?_, ?_⟩
  · rintro u v (hu | hu) he
    · exact Or.inl (hS.1 u v hu he)
    · exact Or.inr (Relation.ReflTransGen.tail hu he)
  · rintro u (hu | hu) (hv | hv)
    · exact hS.2 u hu hv
    · have h := reach_flip hE hv
      rw [neg_neg] at h
      exact hS' (good_reach hS hu h)
    · exact hS' (good_reach hS hv (reach_flip hE hu))
    · have h := reach_flip hE hv
      rw [neg_neg] at h
      exact ha (Relation.ReflTransGen.trans hu h)

lemma good_pins {α : Type} {E : Lit α → Lit α → Prop} (P : Set (Lit α))
    (hE : ∀ a b, E a b → E (neg b) (neg a))
    (hp : ∀ a ∈ P, ∀ b ∈ P, ¬ Reach E a (neg b)) :
    ∃ S, P ⊆ S ∧ Good E S := by
  let S : Set (Lit α) := {u | ∃ a ∈ P, Reach E a u}
  refine ⟨S, fun a ha => ⟨a, ha, .refl⟩, ?_, ?_⟩
  · rintro u v ⟨a, ha, h⟩ he
    exact ⟨a, ha, h.tail he⟩
  · rintro u ⟨a, ha, h⟩ ⟨b, hb, h'⟩
    have h'' := reach_flip hE h'
    rw [neg_neg] at h''
    exact hp a ha b hb (h.trans h'')

lemma good_complete {α : Type} {E : Lit α → Lit α → Prop}
    (hE : ∀ a b, E a b → E (neg b) (neg a))
    (hb : ∀ a, ¬ (Reach E a (neg a) ∧ Reach E (neg a) a))
    (ls : List (Lit α)) (S : Set (Lit α)) (hS : Good E S) :
    ∃ T, S ⊆ T ∧ Good E T ∧ ∀ a ∈ ls, a ∈ T ∨ neg a ∈ T := by
  classical
  induction ls generalizing S with
  | nil => exact ⟨S, fun _ h => h, hS, by simp⟩
  | cons a ls ih =>
    obtain ⟨T, hsub, hT, ht⟩ := ih S hS
    have hh : ∃ U, T ⊆ U ∧ Good E U ∧ (a ∈ U ∨ neg a ∈ U) := by
      by_cases ha : a ∈ T ∨ neg a ∈ T
      · exact ⟨T, fun _ h => h, hT, ha⟩
      by_cases hr : Reach E a (neg a)
      · have hr' : ¬ Reach E (neg a) (neg (neg a)) := by
          rw [neg_neg]
          exact fun h => hb a ⟨hr, h⟩
        exact ⟨_, Set.subset_union_left, good_union hE hT (neg a) hr'
          (by simpa using fun h => ha (Or.inl h)), Or.inr (Or.inr .refl)⟩
      · exact ⟨_, Set.subset_union_left, good_union hE hT a hr
          (fun h => ha (Or.inr h)), Or.inl (Or.inr .refl)⟩
    obtain ⟨U, hu, hU, hau⟩ := hh
    refine ⟨U, hsub.trans hu, hU, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hau
    · exact (ht x hx).imp (fun h => hu h) (fun h => hu h)

abbrev ColorLit (n : Nat) := Lit (Fin n × Fin 3)
abbrev Bank (n : Nat) := Fin n → Fin 3 → Bool
abbrev Graph (n : Nat) := Fin n → Fin n → Prop

def third (a b : Fin 3) : Fin 3 := if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2

lemma third_sym (a b : Fin 3) : third a b = third b a := by
  revert a b
  decide

lemma third_spec (a b c : Fin 3) (h : a ≠ b) :
    c = a ∨ c = b ∨ c = third a b := by
  revert a b c
  decide

lemma pair_of_third (c : Fin 3) :
    ∃ a b : Fin 3, a ≠ b ∧ third a b = c := by
  revert c
  decide

-- Positive literals name colors. A missing third color enables a two-color clause.
def block {n : Nat} (e : Graph n) (B : Bank n) (a b : Fin n × Fin 3) : Prop :=
  (a = b ∧ B a.1 a.2 = false) ∨
  (a.1 = b.1 ∧ a.2 ≠ b.2) ∨
  ((e a.1 b.1 ∨ e b.1 a.1) ∧ a.2 = b.2)

lemma block_sym {n : Nat} (e : Graph n) (B : Bank n) (a b : Fin n × Fin 3) :
    block e B a b → block e B b a := by
  rintro (⟨rfl, h⟩ | ⟨h, h'⟩ | ⟨h, h'⟩)
  · exact Or.inl ⟨rfl, h⟩
  · exact Or.inr (Or.inl ⟨h.symm, Ne.symm h'⟩)
  · exact Or.inr (Or.inr ⟨h.symm, h'.symm⟩)

def requirePair {n : Nat} (B : Bank n) (a b : Fin n × Fin 3) : Prop :=
  a.1 = b.1 ∧ a.2 ≠ b.2 ∧ B a.1 (third a.2 b.2) = false

lemma requirePair_sym {n : Nat} (B : Bank n) (a b : Fin n × Fin 3) :
    requirePair B a b → requirePair B b a := by
  rintro ⟨h, h', h''⟩
  exact ⟨h.symm, Ne.symm h', by rw [← h, third_sym]; exact h''⟩

def graph {n : Nat} (e : Graph n) (B : Bank n) :
    ColorLit n → ColorLit n → Prop
  | (a, true), (b, false) => block e B a b
  | (a, false), (b, true) => requirePair B a b
  | _, _ => False

lemma graph_flip {n : Nat} (e : Graph n) (B : Bank n) (a b : ColorLit n) :
    graph e B a b → graph e B (neg b) (neg a) := by
  rcases a with ⟨a, p⟩
  rcases b with ⟨b, q⟩
  cases p <;> cases q
  · exact id
  · exact requirePair_sym B a b
  · exact block_sym e B a b
  · exact id

def proper {n : Nat} (e : Graph n) (B : Bank n) (f : Map3 n) : Prop :=
  (∀ u v, e u v → f u ≠ f v) ∧ ∀ v, B v (f v) = true

def agrees {n : Nat} (f : Map3 n) (a : ColorLit n) : Prop :=
  match a.2 with
  | true => f a.1.1 = a.1.2
  | false => f a.1.1 ≠ a.1.2

lemma agrees_good {n : Nat} {e : Graph n} {B : Bank n} {f : Map3 n}
    (hf : proper e B f) : Good (graph e B) {a | agrees f a} := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, p⟩ ⟨b, q⟩ ha he
    cases p <;> cases q
    · exact False.elim he
    · change f a.1 ≠ a.2 at ha
      change f b.1 = b.2
      obtain ⟨h, hd, hb⟩ := he
      rw [← h]
      rcases third_spec a.2 b.2 (f a.1) hd with hh | hh | hh
      · exact False.elim (ha hh)
      · exact hh
      · exact False.elim (by have ht := hf.2 a.1; rw [hh, hb] at ht; contradiction)
    · change f a.1 = a.2 at ha
      change f b.1 ≠ b.2
      intro hb
      rcases he with ⟨rfl, he⟩ | ⟨he, hd⟩ | ⟨he, hd⟩
      · have ht := hf.2 a.1
        rw [ha, he] at ht
        contradiction
      · exact hd (ha.symm.trans (he ▸ hb))
      · have hh : f a.1 = f b.1 := ha.trans (hd.trans hb.symm)
        exact he.elim (fun h => hf.1 _ _ h hh) (fun h => hf.1 _ _ h hh.symm)
    · exact False.elim he
  · rintro ⟨a, p⟩
    cases p <;> simp [agrees, neg]

lemma good_coloring {n : Nat} {e : Graph n} {B : Bank n} {S : Set (ColorLit n)}
    (hB : ∀ v, ∃ c, B v c = false) (hS : Good (graph e B) S)
    (ht : ∀ a : ColorLit n, a ∈ S ∨ neg a ∈ S) :
    ∃ f : Map3 n, proper e B f ∧ ∀ v c, ((v,c),true) ∈ S → f v = c := by
  classical
  have pos (v : Fin n) : ∃ c : Fin 3, ((v,c),true) ∈ S := by
    obtain ⟨c,hc⟩ := hB v
    obtain ⟨a,b,hab,hc'⟩ := pair_of_third c
    rcases ht ((v,a),true) with ha | ha
    · exact ⟨a,ha⟩
    · exact ⟨b, hS.1 ((v,a),false) ((v,b),true) ha ⟨rfl,hab,hc' ▸ hc⟩⟩
  choose f hf using pos
  have unique (v : Fin n) (c : Fin 3) (h : ((v,c),true) ∈ S) : f v = c := by
    by_contra hn
    exact hS.2 ((v,c),true) h
      (hS.1 ((v,f v),true) ((v,c),false) (hf v) (Or.inr (Or.inl ⟨rfl,hn⟩)))
  refine ⟨f, ⟨?_, ?_⟩, unique⟩
  · intro u v huv h
    exact hS.2 ((v,f v),true) (hf v)
      (hS.1 ((u,f u),true) ((v,f v),false) (hf u) (Or.inr (Or.inr ⟨Or.inl huv,h⟩)))
  · intro v
    cases h : B v (f v)
    · exact False.elim (hS.2 ((v,f v),true) (hf v)
        (hS.1 ((v,f v),true) ((v,f v),false) (hf v) (Or.inl ⟨rfl,h⟩)))
    · rfl

lemma color_iff {n : Nat} {e : Graph n} {B : Bank n}
    (hB : ∀ v, ∃ c, B v c = false) (P : Set (ColorLit n))
    (hp : ∀ a ∈ P, a.2 = true) :
    ((∀ a, ¬ (Reach (graph e B) a (neg a) ∧ Reach (graph e B) (neg a) a)) ∧
     (∀ a ∈ P, ∀ b ∈ P, ¬ Reach (graph e B) a (neg b))) ↔
    ∃ f, proper e B f ∧ ∀ a ∈ P, agrees f a := by
  classical
  constructor
  · rintro ⟨hb,hp'⟩
    obtain ⟨S,hPS,hS⟩ := good_pins P (graph_flip e B) hp'
    obtain ⟨T,hST,hT,ht⟩ := good_complete (graph_flip e B) hb
      (Finset.univ : Finset (ColorLit n)).toList S hS
    obtain ⟨f,hf,hu⟩ := good_coloring hB hT (fun a => ht a (by simp))
    refine ⟨f,hf,?_⟩
    intro a ha
    have h := hu a.1.1 a.1.2
    cases a with
    | mk p b =>
      have hb' : b = true := hp (p,b) ha
      subst b
      simpa [agrees] using h (hST (hPS ha))
  · rintro ⟨f,hf,hP⟩
    have hS := agrees_good hf
    refine ⟨?_, ?_⟩
    · rintro ⟨a,b⟩ ⟨h,h'⟩
      by_cases hx : f a.1 = a.2 <;> cases b
      all_goals
        first
        | have ha : (a, true) ∈ {l | agrees f l} := by simpa [agrees] using hx
          first
          | exact hS.2 _ ha (good_reach hS ha h)
          | exact hS.2 _ ha (good_reach hS ha h')
        | have ha : (a, false) ∈ {l | agrees f l} := by simpa [agrees] using hx
          first
          | exact hS.2 _ ha (good_reach hS ha h)
          | exact hS.2 _ ha (good_reach hS ha h')
    · intro a ha b hb h
      exact hS.2 b (hP b hb) (good_reach hS (hP a ha) h)

def wires (gs : List Gate) (xs : List Bool) : List Bool :=
  (Circuit.mk gs 0).wires xs

lemma wires_append (gs hs : List Gate) (xs : List Bool) :
    wires (gs ++ hs) xs = wires hs (wires gs xs) := by
  simp [wires, Circuit.wires, List.foldl_append]

lemma wires_length (gs : List Gate) (xs : List Bool) :
    (wires gs xs).length = xs.length + gs.length := by
  induction gs generalizing xs with
  | nil => simp [wires, Circuit.wires]
  | cons g gs ih =>
    change (wires gs (xs ++ [_])).length = _
    rw [ih]
    simp
    omega

lemma wires_old (gs : List Gate) (xs : List Bool) (i : Nat) (hi : i < xs.length) :
    (wires gs xs).getD i false = xs.getD i false := by
  induction gs generalizing xs with
  | nil => rfl
  | cons g gs ih =>
    change (wires gs (xs ++ [_])).getD i false = _
    rw [ih _ (by simp; omega)]
    exact List.getD_append _ _ _ _ hi

def valid (I : Nat) (gs : List Gate) : Prop :=
  FanInTwo ⟨gs,0⟩ ∧ ReadsBack I ⟨gs,0⟩

lemma valid_emit {I : Nat} {gs : List Gate} (hgs : valid I gs)
    {g : Gate} (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      g.inputs.length ≤ 2) (hr : ∀ i ∈ g.inputs, i < I+gs.length) :
    valid I (gs ++ [g]) := by
  refine ⟨?_, ?_⟩
  · intro j hj
    rcases List.mem_append.mp hj with hj | hj
    · exact hgs.1 j hj
    · simpa using (List.mem_singleton.mp hj) ▸ hg
  · intro j hj i hi
    change i ∈ ((gs ++ [g]).getD j ⟨.or, []⟩).inputs at hi
    by_cases h : j < gs.length
    · rw [List.getD_append _ _ _ _ h] at hi
      exact hgs.2 j h i hi
    · have he : j = gs.length := by
        change j < (gs ++ [g]).length at hj
        simp at hj
        omega
      subst j
      exact hr i (by simpa using hi)

-- Recipes append gates to any valid extension of their input circuit.
section Compile

variable {X α β : Type} {I : Nat} {enc : X → List Bool}
variable {gs : List Gate} {s t : Nat}

def Real (I : Nat) (enc : X → List Bool) (gs : List Gate)
    (w : α → Nat) (F : X → α → Bool) : Prop :=
  ∀ a, w a < I + gs.length ∧ ∀ x, (wires gs (enc x)).getD (w a) false = F x a

lemma real_extend (hlen : ∀ x, (enc x).length = I) {w : α → Nat} {F : X → α → Bool}
    (hw : Real I enc gs w F) (hs : List Gate) :
    Real I enc (gs ++ hs) w F := by
  intro a
  obtain ⟨hb,hf⟩ := hw a
  refine ⟨by simp; omega, fun x => ?_⟩
  rw [wires_append, wires_old, hf]
  rwa [wires_length, hlen]

def Build (I : Nat) (enc : X → List Bool) (gs : List Gate) (s : Nat)
    (F : X → α → Bool) : Prop :=
  ∃ (hs : List Gate) (w : α → Nat),
    hs.length ≤ s ∧ valid I (gs ++ hs) ∧ Real I enc (gs ++ hs) w F

def Recipe (I : Nat) (enc : X → List Bool) (gs : List Gate) (s : Nat)
    (F : X → α → Bool) : Prop :=
  ∀ hs, valid I (gs ++ hs) → Build I enc (gs ++ hs) s F

lemma run_recipe {F : X → α → Bool} (h : Recipe I enc gs s F) (hv : valid I gs) :
    Build I enc gs s F := by simpa using h [] (by simpa using hv)

lemma recipe_extend {F : X → α → Bool} (h : Recipe I enc gs s F) (hs : List Gate) :
    Recipe I enc (gs ++ hs) s F := by
  intro ts hv
  simpa only [List.append_assoc] using h (hs ++ ts) (by simpa only [List.append_assoc] using hv)

lemma build_bind {F : X → α → Bool} {G : X → β → Bool}
    (hF : Build I enc gs s F)
    (hG : ∀ hs w, valid I (gs ++ hs) → Real I enc (gs ++ hs) w F →
      Build I enc (gs ++ hs) t G) :
    Build I enc gs (s+t) G := by
  obtain ⟨hs,w,hl,hv,hw⟩ := hF
  obtain ⟨ts,u,ht,hvt,hu⟩ := hG hs w hv hw
  refine ⟨hs ++ ts, u, by simp; omega, ?_, ?_⟩
  · simpa only [List.append_assoc] using hvt
  · simpa only [List.append_assoc] using hu

lemma recipe_congr {F G : X → α → Bool} (h : Recipe I enc gs s F)
    (he : ∀ x a, F x a = G x a) : Recipe I enc gs s G := by
  have hh : F = G := funext fun x => funext (he x)
  rwa [← hh]

lemma build_congr {F G : X → α → Bool} (h : Build I enc gs s F)
    (he : ∀ x a, F x a = G x a) : Build I enc gs s G := by
  have hh : F = G := funext fun x => funext (he x)
  rwa [← hh]

lemma recipe_mono {F : X → α → Bool} (h : Recipe I enc gs s F) (hst : s ≤ t) :
    Recipe I enc gs t F := by
  intro hs hv
  obtain ⟨ts,w,hl,hv',hw⟩ := h hs hv
  exact ⟨ts,w,hl.trans hst,hv',hw⟩

lemma build_mono {F : X → α → Bool} (h : Build I enc gs s F) (hst : s ≤ t) :
    Build I enc gs t F := by
  obtain ⟨hs,w,hl,hv,hw⟩ := h
  exact ⟨hs,w,hl.trans hst,hv,hw⟩

lemma recipe_real (hlen : ∀ x, (enc x).length = I) {F : X → α → Bool} {w : α → Nat}
    (hw : Real I enc gs w F) : Recipe I enc gs 0 F := by
  intro hs hv
  exact ⟨[], w, by simp, by simpa using hv, by simpa using real_extend hlen hw hs⟩

lemma real_select {F : X → α → Bool} {w : α → Nat}
    (hw : Real I enc gs w F) (f : β → α) :
    Real I enc gs (fun b => w (f b)) (fun x b => F x (f b)) :=
  fun b => hw (f b)

lemma emit (hlen : ∀ x, (enc x).length = I) (hv : valid I gs)
    (op : GateOp) (is : List Nat) (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hi : is.length ≤ 2) (hb : ∀ i ∈ is, i < I+gs.length) :
    Build I enc gs 1 (fun x (_ : Unit) => op.eval (is.map fun i => (wires gs (enc x)).getD i false)) := by
  refine ⟨[⟨op,is⟩], fun _ => I+gs.length, by simp, valid_emit hv ⟨hop,hi⟩ hb, fun _ => ⟨by simp, ?_⟩⟩
  intro x
  rw [wires_append]
  have h := wires_length gs (enc x)
  rw [hlen] at h
  rw [← h]
  change ((wires gs (enc x)) ++ [_]).getD (wires gs (enc x)).length false = _
  simp

abbrev Scalar (I : Nat) (enc : X → List Bool) (gs : List Gate) (s : Nat)
    (F : X → Bool) := Recipe I enc gs s (fun x (_ : Unit) => F x)

lemma signal (hlen : ∀ x, (enc x).length = I) {F : X → α → Bool} {w : α → Nat}
    (hw : Real I enc gs w F) (a : α) : Scalar I enc gs 0 (fun x => F x a) :=
  recipe_real hlen (real_select hw (fun _ => a))

lemma scalar_not (hlen : ∀ x, (enc x).length = I) {F : X → Bool}
    (hF : Scalar I enc gs s F) : Scalar I enc gs (s+1) (fun x => !F x) := by
  intro hs hv
  apply build_bind (hF hs hv)
  intro ts w hv' hw
  apply build_congr (emit hlen hv' .not [w ()] (by simp) (by simp) (by simpa using (hw ()).1))
  intro x a
  change (!(wires ((gs ++ hs) ++ ts) (enc x)).getD (w ()) false) = !F x
  rw [(hw ()).2 x]

lemma scalar_bin (hlen : ∀ x, (enc x).length = I) (op : GateOp)
    (hop : op = .and ∨ op = .or) (c : Bool → Bool → Bool)
    (hc : ∀ a b, op.eval [a,b] = c a b) {F H : X → Bool}
    (hF : Scalar I enc gs s F) (hH : Scalar I enc gs t H) :
    Scalar I enc gs (s+(t+1)) (fun x => c (F x) (H x)) := by
  intro hs hv
  apply build_bind (hF hs hv)
  intro ts w hv' hw
  have hH' := recipe_extend (recipe_extend hH hs) ts
  apply build_bind (run_recipe hH' hv')
  intro us v hv'' hu
  have hw' := real_extend hlen hw us
  apply build_congr (emit hlen hv'' op [w (),v ()] (by rcases hop with rfl | rfl <;> simp)
    (by simp) (by simpa using And.intro (hw' ()).1 (hu ()).1))
  intro x a
  simp only [List.map_cons, List.map_nil, (hw' ()).2 x, (hu ()).2 x, hc]

lemma scalar_and (hlen : ∀ x, (enc x).length = I) {F H : X → Bool}
    (hF : Scalar I enc gs s F) (hH : Scalar I enc gs t H) :
    Scalar I enc gs (s+(t+1)) (fun x => F x && H x) :=
  scalar_bin hlen .and (Or.inl rfl) (· && ·) (by intro a b; simp [GateOp.eval]) hF hH

lemma scalar_or (hlen : ∀ x, (enc x).length = I) {F H : X → Bool}
    (hF : Scalar I enc gs s F) (hH : Scalar I enc gs t H) :
    Scalar I enc gs (s+(t+1)) (fun x => F x || H x) :=
  scalar_bin hlen .or (Or.inr rfl) (· || ·) (by intro a b; simp [GateOp.eval]) hF hH

lemma tabulate_list [DecidableEq α] (hlen : ∀ x, (enc x).length = I)
    (ls : List α) {F : X → α → Bool} (hF : ∀ a ∈ ls, Scalar I enc gs s (fun x => F x a))
    (hv : valid I gs) :
    ∃ (hs : List Gate) (w : α → Nat), hs.length ≤ ls.length * s ∧ valid I (gs ++ hs) ∧
      ∀ a ∈ ls, w a < I+(gs++hs).length ∧
        ∀ x : X, (wires (gs++hs) (enc x)).getD (w a) false = F x a := by
  induction ls generalizing gs with
  | nil => exact ⟨[], fun _ => 0, by simp, by simpa using hv, by simp⟩
  | cons a ls ih =>
    obtain ⟨hs,w,hl,hv',hw⟩ := run_recipe (hF a (by simp)) hv
    obtain ⟨ts,v,ht,hv'',hu⟩ := ih
      (fun b hb => recipe_extend (hF b (List.mem_cons_of_mem _ hb)) hs) hv'
    refine ⟨hs ++ ts, fun b => if b = a then w () else v b, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, Nat.succ_mul]
      omega
    · simpa only [List.append_assoc] using hv''
    · intro b hb
      rcases eq_or_ne b a with rfl | he
      · simpa only [if_true, List.append_assoc] using real_extend hlen hw ts ()
      · have hmem : b ∈ ls := (List.mem_cons.mp hb).resolve_left he
        simpa only [he, if_false, List.append_assoc] using hu b hmem

lemma tabulate [Fintype α] [DecidableEq α] (hlen : ∀ x, (enc x).length = I)
    {F : X → α → Bool} (hF : ∀ a, Scalar I enc gs s (fun x => F x a)) :
    Recipe I enc gs (Fintype.card α * s) F := by
  intro hs hv
  obtain ⟨ts,w,ht,hv',hw⟩ := tabulate_list hlen (Finset.univ : Finset α).toList
    (fun a _ => recipe_extend (hF a) hs) hv
  exact ⟨ts,w,by simpa using ht,hv',fun a => hw a (by simp)⟩

lemma scalar_all (hlen : ∀ x, (enc x).length = I)
    (ls : List α) {F : X → α → Bool}
    (hF : ∀ a ∈ ls, Scalar I enc gs s (fun x => F x a))
    (ht : Scalar I enc gs 0 (fun _ => true)) :
    Scalar I enc gs (ls.length * (s+1)) (fun x => ls.all (F x)) := by
  induction ls with
  | nil => simpa using ht
  | cons a ls ih =>
    obtain h := scalar_and hlen (hF a (by simp)) (ih (fun b hb => hF b (List.mem_cons_of_mem _ hb)))
    simpa only [List.all_cons, List.length_cons, Nat.succ_mul, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using h

end Compile

def input {n : Nat} (A : Bank n) : List Bool :=
  ((List.finRange n).flatMap (fun v => List.ofFn (A v))) ++ [false,true]

lemma input_eq {n : Nat} (A : Bank n) :
    input A = List.ofFn (fun i : Fin (n*3) =>
      A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) ++ [false,true] := by
  unfold input
  congr 1
  rw [List.ofFn_mul]
  change (List.finRange n).flatMap _ = (List.ofFn _).flatten
  rw [List.flatMap, List.finRange, List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext v
  apply congrArg List.ofFn
  funext c
  have h : (⟨v.val*3+c.val, by omega⟩ : Fin (n*3)) = finProdFinEquiv (v,c) := by
    apply Fin.ext
    change v.val*3+c.val = c.val+3*v.val
    omega
  simp only [h, Equiv.symm_apply_apply]

lemma input_len {n : Nat} (A : Bank n) : (input A).length = 3*n+2 := by
  rw [input_eq]
  simp
  omega

abbrev Item (n : Nat) := Fin n × Fin 3

lemma input_real {n : Nat} {gs : List Gate} :
    Real (3*n+2) input gs (fun a : Item n => (finProdFinEquiv a : Fin (n*3)).val)
      (fun A a => A a.1 a.2) := by
  intro a
  have hb := (finProdFinEquiv a : Fin (n*3)).isLt
  have hbI : (finProdFinEquiv a : Fin (n*3)).val < 3*n+2 := by omega
  refine ⟨Nat.lt_of_lt_of_le hbI (Nat.le_add_right _ _), fun A => ?_⟩
  change (wires gs (input A)).getD (finProdFinEquiv a : Fin (n*3)).val false = _
  rw [wires_old _ _ _ (by rwa [input_len]), input_eq]
  rw [List.getD_append _ _ _ _ (by simpa using hb)]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hb)]
  simp only [List.getElem_ofFn, Option.getD_some]
  exact congrArg (fun t : Item n => A t.1 t.2) (finProdFinEquiv.symm_apply_apply a)

lemma const_real {n : Nat} {gs : List Gate} :
    Real (3*n+2) (@input n) gs (fun b : Bool => n*3 + b.toNat) (fun _ b => b) := by
  intro b
  have hb : b.toNat < 2 := by cases b <;> decide
  have hbI : n*3 + b.toNat < 3*n+2 := by omega
  refine ⟨Nat.lt_of_lt_of_le hbI (Nat.le_add_right _ _), fun A => ?_⟩
  change (wires gs (input A)).getD (n*3+b.toNat) false = _
  rw [wires_old _ _ _ (by rwa [input_len]), input_eq]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_ofFn, Nat.add_sub_cancel_left]
  cases b <;> decide

def full {n : Nat} (A : Bank n) (v : Fin n) : Bool := A v 0 && A v 1 && A v 2

lemma full_iff {n : Nat} (A : Bank n) (v : Fin n) :
    full A v = true ↔ ∀ c, A v c = true := by
  simp only [full, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨h0,h1⟩,h2⟩ c
    fin_cases c <;> assumption
  · exact fun h => ⟨⟨h 0,h 1⟩,h 2⟩

def denied {n : Nat} (d : Map3 n) (A : Bank n) (a : Item n) : Bool :=
  if a.2 = d a.1 then !A a.1 a.2 || full A a.1 else !A a.1 a.2

def restricted {n : Nat} (d : Map3 n) (A : Bank n) : Bank n :=
  fun v c => !denied d A (v,c)

lemma restrict_iff {n : Nat} (d : Map3 n) (A : Bank n) (v : Fin n) (c : Fin 3) :
    restricted d A v c = true ↔ A v c = true ∧ (full A v = true → c ≠ d v) := by
  by_cases h : c = d v
  · subst c
    cases hA : A v (d v) <;> cases hF : full A v <;> simp [restricted, denied, hA, hF]
  · simp [restricted, denied, h]

lemma restrict_small {n : Nat} (d : Map3 n) (A : Bank n) (v : Fin n) :
    ∃ c, restricted d A v c = false := by
  cases h : full A v
  · have hh : ¬ ∀ c, A v c = true := fun ha => by
      have ht := (full_iff A v).mpr ha
      rw [h] at ht
      contradiction
    push Not at hh
    obtain ⟨c,hc⟩ := hh
    use c
    cases e : restricted d A v c
    · rfl
    · exact False.elim (hc ((restrict_iff d A v c).mp e).1)
  · use d v
    cases e : restricted d A v (d v)
    · rfl
    · exact False.elim (((restrict_iff d A v (d v)).mp e).2 h rfl)

lemma compile_denied {n : Nat} {gs : List Gate} (d : Map3 n) (hv : valid (3*n+2) gs) :
    Build (3*n+2) input gs (Fintype.card (Item n) * 4) (denied d) := by
  apply run_recipe (tabulate input_len ?_) hv
  intro a
  have get (v : Fin n) (c : Fin 3) := signal (gs := gs) input_len input_real (v,c)
  have hnot := scalar_not input_len (get a.1 a.2)
  by_cases h : a.2 = d a.1
  · have hf := scalar_and input_len (scalar_and input_len (get a.1 0) (get a.1 1)) (get a.1 2)
    apply recipe_congr (scalar_or input_len hnot hf)
    intro A _
    simp [denied, h, full]
  · apply recipe_congr (recipe_mono hnot (by decide))
    intro A _
    simp [denied, h]

def conflict {n : Nat} (e : Graph n) (a b : Item n) : Prop :=
  (a.1 = b.1 ∧ a.2 ≠ b.2) ∨ ((e a.1 b.1 ∨ e b.1 a.1) ∧ a.2 = b.2)

noncomputable def baseBit {n : Nat} (e : Graph n) (d : Map3 n) (A : Bank n)
    (a b : ColorLit n) : Bool := open Classical in
  if a = b then true else
  match a, b with
  | (p,true), (q,false) =>
    if conflict e p q then true else if p = q then denied d A p else false
  | (p,false), (q,true) =>
    if p.1 = q.1 ∧ p.2 ≠ q.2 then denied d A (p.1,third p.2 q.2) else false
  | _, _ => false

lemma baseBit_iff {n : Nat} (e : Graph n) (d : Map3 n) (A : Bank n) (a b : ColorLit n) :
    baseBit e d A a b = true ↔ a = b ∨ graph e (restricted d A) a b := by
  classical
  by_cases hab : a = b
  · simp [baseBit, hab]
  · rcases a with ⟨p,a⟩
    rcases b with ⟨q,b⟩
    cases a <;> cases b
    · simp [baseBit, hab, graph]
    · simp only [baseBit, if_neg hab, hab, false_or, graph, requirePair, restricted]
      by_cases h : p.1 = q.1 ∧ p.2 ≠ q.2
      · rw [if_pos h]
        cases hb : denied d A (p.1,third p.2 q.2) <;> simp [h.1,h.2,hb]
      · rw [if_neg h]
        exact iff_of_false (by decide) (fun hh => h ⟨hh.1,hh.2.1⟩)
    · simp only [baseBit, if_neg hab, hab, false_or, graph]
      change (if conflict e p q then true else if p = q then denied d A p else false) = true ↔
        (p = q ∧ (!denied d A p) = false) ∨ conflict e p q
      by_cases h : conflict e p q
      · simp [h]
      · rw [if_neg h]
        by_cases he : p = q
        · rw [if_pos he]
          subst q
          cases hb : denied d A p <;> simp [h,hb]
        · simp [he,h]
    · simp [baseBit, hab, graph]

lemma scalar_base {n : Nat} {gs : List Gate} (e : Graph n) (d : Map3 n)
    {w : Item n → Nat} (hw : Real (3*n+2) input gs w (denied d))
    (a b : ColorLit n) :
    Scalar (3*n+2) input gs 0 (fun A => baseBit e d A a b) := by
  classical
  have get := signal (gs := gs) input_len (const_real (n := n))
  by_cases hab : a = b
  · apply recipe_congr (get true)
    intro A _
    simp [baseBit, hab]
  · rcases a with ⟨p,a⟩
    rcases b with ⟨q,b⟩
    cases a <;> cases b
    · apply recipe_congr (get false)
      intro A _
      simp [baseBit, hab]
    · by_cases h : p.1 = q.1 ∧ p.2 ≠ q.2
      · apply recipe_congr (signal input_len hw (p.1,third p.2 q.2))
        intro A _
        simp only [baseBit, if_neg hab, if_pos h]
      · apply recipe_congr (get false)
        intro A _
        simp only [baseBit, if_neg hab, if_neg h]
    · by_cases h : conflict e p q
      · apply recipe_congr (get true)
        intro A _
        simp only [baseBit, if_neg hab, if_pos h]
      · by_cases he : p = q
        · apply recipe_congr (signal input_len hw p)
          intro A _
          simp only [baseBit, if_neg hab, if_neg h, if_pos he]
        · apply recipe_congr (get false)
          intro A _
          simp only [baseBit, if_neg hab, if_neg h, if_neg he]
    · apply recipe_congr (get false)
      intro A _
      simp [baseBit, hab]

def closeBits {α : Type} (base : α → α → Bool) : List α → α → α → Bool
  | [], a, b => base a b
  | k::ks, a, b =>
    closeBits base ks a b || (closeBits base ks a k && closeBits base ks k b)

lemma close_iff {α : Type} {base : α → α → Bool} {E : α → α → Prop}
    (hb : ∀ a b, base a b = true ↔ a = b ∨ E a b) (ks : List α) (a b : α) :
    closeBits base ks a b = true ↔ reachOn E ks a b := by
  induction ks generalizing a b with
  | nil => exact hb a b
  | cons k ks ih => simp only [closeBits, reachOn, Bool.or_eq_true, Bool.and_eq_true, ih]

lemma compile_close {X α : Type} [Fintype α] [DecidableEq α] {I : Nat} {enc : X → List Bool}
    (hlen : ∀ x, (enc x).length = I) {gs : List Gate} (hv : valid I gs)
    (base : X → α → α → Bool) (hbase : ∀ a b, Scalar I enc gs 0 (fun x => base x a b))
    (ks : List α) :
    Build I enc gs (ks.length * (Fintype.card (α × α) * 2))
      (fun x (p : α × α) => closeBits (base x) ks p.1 p.2) := by
  induction ks with
  | nil =>
    have h := run_recipe (tabulate (α := α × α) hlen (fun p => hbase p.1 p.2)) hv
    simpa [closeBits] using h
  | cons k ks ih =>
    rw [List.length_cons, Nat.succ_mul]
    apply build_bind ih
    intro hs w hv' hw
    apply run_recipe (tabulate hlen ?_) hv'
    intro p
    exact scalar_or hlen (signal hlen hw p)
      (scalar_and hlen (signal hlen hw (p.1,k)) (signal hlen hw (k,p.2)))


-- All queries in a branch share the closure and the base satisfiability test.
abbrev Query (n : Nat) := Option (Item n × Item n)

noncomputable def litList (n : Nat) : List (ColorLit n) := (Finset.univ : Finset (ColorLit n)).toList

lemma mem_litList {n : Nat} (a : ColorLit n) : a ∈ litList n := by simp [litList]

noncomputable def closure {n : Nat} (e : Graph n) (d : Map3 n) (A : Bank n) (a b : ColorLit n) : Bool :=
  closeBits (baseBit e d A) (litList n) a b

lemma closure_iff {n : Nat} (e : Graph n) (d : Map3 n) (A : Bank n) (a b : ColorLit n) :
    closure e d A a b = true ↔ Reach (graph e (restricted d A)) a b :=
  (close_iff (baseBit_iff e d A) (litList n) a b).trans
    ⟨reachOn_sound _, reachOn_complete mem_litList⟩

noncomputable def safe {n : Nat} (R : ColorLit n → ColorLit n → Bool) : Bool :=
  (litList n).all (fun a => !(R a (neg a) && R (neg a) a))

def pinSet {n : Nat} : Query n → Set (ColorLit n)
  | none => ∅
  | some (p,q) => {a | a = (p,true) ∨ a = (q,true)}

def pinSafe {n : Nat} (R : ColorLit n → ColorLit n → Bool) : Query n → Bool
  | none => true
  | some (p,q) =>
    let a := (p,true)
    let b := (q,true)
    !((R a (neg a) || R a (neg b)) || (R b (neg a) || R b (neg b)))

def pins {n : Nat} (f : Map3 n) : Query n → Prop
  | none => True
  | some (p,q) => f p.1 = p.2 ∧ f q.1 = q.2

lemma pins_iff {n : Nat} (f : Map3 n) (q : Query n) :
    (∀ a ∈ pinSet q, agrees f a) ↔ pins f q := by
  cases q with
  | none => simp [pinSet, pins]
  | some p =>
    rcases p with ⟨a,b⟩
    constructor
    · intro h
      exact ⟨h (a,true) (Or.inl rfl), h (b,true) (Or.inr rfl)⟩
    · rintro ⟨ha,hb⟩ _ (rfl | rfl)
      · exact ha
      · exact hb

lemma pinSafe_iff {n : Nat} (e : Graph n) (d : Map3 n) (A : Bank n) (q : Query n) :
    pinSafe (closure e d A) q = true ↔
      ∀ a ∈ pinSet q, ∀ b ∈ pinSet q, ¬ Reach (graph e (restricted d A)) a (neg b) := by
  cases q with
  | none => simp [pinSet, pinSafe]
  | some p =>
    rcases p with ⟨a,b⟩
    simp only [pinSafe, Bool.not_eq_true', ← Bool.not_eq_true, Bool.or_eq_true, not_or,
      closure_iff, pinSet, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨haa, hab⟩, ⟨hba,hbb⟩⟩ _ (rfl | rfl) _ (rfl | rfl) <;> assumption
    · intro h
      exact ⟨⟨h _ (Or.inl rfl) _ (Or.inl rfl), h _ (Or.inl rfl) _ (Or.inr rfl)⟩,
        ⟨h _ (Or.inr rfl) _ (Or.inl rfl), h _ (Or.inr rfl) _ (Or.inr rfl)⟩⟩

noncomputable def branch {n : Nat} (e : Graph n) (d : Map3 n) (A : Bank n) (q : Query n) : Bool :=
  safe (closure e d A) && pinSafe (closure e d A) q

lemma branch_iff {n : Nat} (e : Graph n) (d : Map3 n) (A : Bank n) (q : Query n) :
    branch e d A q = true ↔ ∃ f, proper e (restricted d A) f ∧ pins f q := by
  have hsafe : safe (closure e d A) = true ↔
      ∀ a, ¬ (Reach (graph e (restricted d A)) a (neg a) ∧
        Reach (graph e (restricted d A)) (neg a) a) := by
    rw [safe, List.all_eq_true]
    simp only [mem_litList, forall_const, Bool.not_eq_eq_eq_not, Bool.not_true,
      ← Bool.not_eq_true, Bool.and_eq_true, closure_iff]
  rw [branch, Bool.and_eq_true, hsafe, pinSafe_iff,
    color_iff (restrict_small d A) (pinSet q)]
  · simp only [pins_iff]
  · cases q with
    | none => simp [pinSet]
    | some p =>
      rcases p with ⟨a,b⟩
      rintro _ (rfl | rfl) <;> rfl

lemma compile_safe {n : Nat} {gs : List Gate} {w : ColorLit n × ColorLit n → Nat}
    {R : Bank n → ColorLit n → ColorLit n → Bool}
    (hw : Real (3*n+2) input gs w (fun A p => R A p.1 p.2)) :
    Scalar (3*n+2) input gs ((litList n).length * 3) (fun A => safe (R A)) :=
  scalar_all input_len (litList n)
    (fun a _ => scalar_not input_len
      (scalar_and input_len (signal input_len hw (a,neg a)) (signal input_len hw (neg a,a))))
    (signal (gs := gs) input_len const_real true)

lemma compile_pin {n : Nat} {gs : List Gate} {w : ColorLit n × ColorLit n → Nat}
    {R : Bank n → ColorLit n → ColorLit n → Bool}
    (hw : Real (3*n+2) input gs w (fun A p => R A p.1 p.2))
    (q : Query n) :
    Scalar (3*n+2) input gs 4 (fun A => pinSafe (R A) q) := by
  cases q with
  | none => exact recipe_mono (signal (gs := gs) input_len const_real true) (by decide)
  | some p =>
    rcases p with ⟨a,b⟩
    let s := (a,true)
    let t := (b,true)
    exact scalar_not input_len (scalar_or input_len
      (scalar_or input_len (signal input_len hw (s,neg s)) (signal input_len hw (s,neg t)))
      (scalar_or input_len (signal input_len hw (t,neg s)) (signal input_len hw (t,neg t))))

lemma lit_card (n : Nat) : Fintype.card (ColorLit n) = 6*n := by
  simp [ColorLit, Lit]
  omega

lemma item_card (n : Nat) : Fintype.card (Item n) = 3*n := by
  simp [Item]
  omega

lemma query_card (n : Nat) : Fintype.card (Query n) = 9*n^2+1 := by
  simp only [Query, Fintype.card_option, Fintype.card_prod, Item, Fintype.card_fin]
  ring

lemma lit_len (n : Nat) : (litList n).length = 6*n := by
  rw [litList, Finset.length_toList, Finset.card_univ, lit_card]

lemma compile_branch {n : Nat} {gs : List Gate} (e : Graph n) (d : Map3 n)
    (hv : valid (3*n+2) gs) :
    Build (3*n+2) input gs (700*(n+1)^3 - Fintype.card (Query n)) (branch e d) := by
  classical
  let k := (litList n).length
  let p := Fintype.card (ColorLit n × ColorLit n)
  let q := Fintype.card (Query n)
  refine build_mono (s := Fintype.card (Item n) * 4 + (k*(p*2)+(k*3+q*5))) ?_ ?_
  · refine build_bind (t := k*(p*2)+(k*3+q*5)) (compile_denied d hv) ?_
    intro hs w hv' hw
    refine build_bind (t := k*3+q*5) (compile_close input_len hv' (baseBit e d)
      (scalar_base e d hw) (litList n)) ?_
    intro ts v hv'' hu
    refine build_bind (t := q*5) (run_recipe (compile_safe hu) hv'') ?_
    intro us w' hv''' hl
    apply run_recipe (tabulate input_len ?_) hv'''
    intro z
    exact scalar_and input_len (signal input_len hl ())
      (compile_pin (real_extend input_len hu us) z)
  · apply Nat.le_sub_of_add_le
    simp only [k, p, q, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      item_card, lit_card, lit_len, query_card]
    nlinarith only [Nat.zero_le n, Nat.zero_le (n^2), Nat.zero_le (n^3)]

noncomputable def combined {n : Nat} (e : Graph n) (ds : List (Map3 n)) (A : Bank n) (q : Query n) : Bool :=
  ds.any (fun d => branch e d A q)

lemma compile_combined {n : Nat} {gs : List Gate} (e : Graph n) (ds : List (Map3 n))
    (hv : valid (3*n+2) gs) :
    Build (3*n+2) input gs (ds.length * (700*(n+1)^3)) (combined e ds) := by
  classical
  induction ds generalizing gs with
  | nil =>
    have h := run_recipe (tabulate input_len
      (fun (_ : Query n) => signal input_len const_real false)) hv
    simpa only [List.length_nil, Nat.zero_mul, Nat.mul_zero] using
      build_congr h (fun A q => show false = combined e [] A q from rfl)
  | cons d ds ih =>
    have hh : Fintype.card (Query n) ≤ 700*(n+1)^3 := by
      rw [query_card]
      nlinarith only [Nat.zero_le n, Nat.zero_le (n^2), Nat.zero_le (n^3)]
    let m := 700*(n+1)^3
    let q := Fintype.card (Query n)
    refine build_mono (s := ds.length*m+((m-q)+q*1)) ?_ ?_
    · refine build_bind (t := (m-q)+q*1) (ih hv) ?_
      intro hs u hv' hu
      refine build_bind (t := q*1) (compile_branch e d hv') ?_
      intro ts v hv'' hvv
      apply run_recipe (tabulate input_len ?_) hv''
      intro q
      exact scalar_or input_len (signal input_len hvv q)
        (signal input_len (real_extend input_len hu ts) q)
    · change ds.length*m+((m-q)+q*1) ≤ (d::ds).length*m
      rw [Nat.mul_one, Nat.sub_add_cancel hh, List.length_cons]
      exact Nat.le_of_eq (Nat.succ_mul ds.length m).symm

lemma combined_iff {n r : Nat} (e : Graph n) (ds : List (Map3 n))
    (hds : ∀ p : Pres n, (active p).card ≤ r → ∃ d ∈ ds, avoids p d)
    (A : Bank n) [DecidablePred (fun v => ∀ c, A v c = true)]
    (hr : ((Finset.univ : Finset (Fin n)).filter (fun v => ∀ c, A v c = true)).card ≤ r)
    (q : Query n) : combined e ds A q = true ↔ ∃ f, proper e A f ∧ pins f q := by
  classical
  rw [combined, List.any_eq_true]
  constructor
  · rintro ⟨d,hd,h⟩
    obtain ⟨f,hf,hp⟩ := (branch_iff e d A q).mp h
    exact ⟨f, ⟨hf.1, fun v => ((restrict_iff d A v (f v)).mp (hf.2 v)).1⟩, hp⟩
  · rintro ⟨f,hf,hp⟩
    let p : Pres n := fun v => if full A v then some (f v) else none
    have he : active p = Finset.univ.filter (fun v => ∀ c, A v c = true) := by
      ext v
      simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, ← full_iff]
      cases h : full A v <;> simp [p, h]
    obtain ⟨d,hd,hav⟩ := hds p (by rwa [he])
    refine ⟨d,hd,(branch_iff e d A q).mpr ⟨f, ⟨hf.1, fun v => ?_⟩, hp⟩⟩
    apply (restrict_iff d A v (f v)).mpr
    refine ⟨hf.2 v, fun h => ?_⟩
    simpa [p, h] using hav v

end PEqualNP.Outside.L_lib_1969

theorem PEqualNP.Outside.L_lib_1969 : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (n r : Nat) (edge : Fin n → Fin n → Prop),
  let M := (3^r + 2^r - 1) / 2^r
  let I := 3*n+2
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin n → Fin 3 → Fin n → Fin 3 → Nat),
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack I C ∧
    C.size ≤ 10000*M*(n+1)^4 ∧ C.output < I+C.size ∧
    (∀ u a v b, tap u a v b < I+C.size) ∧
    ∀ A : Fin n → Fin 3 → Bool,
      ((Finset.univ : Finset (Fin n)).filter (fun v => ∀ c, A v c = true)).card ≤ r →
      let ws := C.wires (((List.finRange n).flatMap (fun v => List.ofFn (A v))) ++ [false,true])
      let fits := fun (f : Fin n → Fin 3) =>
        (∀ u v, edge u v → f u ≠ f v) ∧ ∀ v, A v (f v) = true
      (ws.getD C.output false = true ↔ ∃ f, fits f) ∧
      ∀ u a v b, (ws.getD (tap u a v b) false = true ↔ ∃ f, fits f ∧ f u = a ∧ f v = b) := by
  classical
  intro n r edge
  dsimp only
  obtain ⟨ds, hd, hc⟩ := L_lib_1969.cover n r
  have he : L_lib_1969.valid (3*n+2) [] := ⟨by simp [PEqualNP.MetaComplexity.FanInTwo],
    by simp [PEqualNP.MetaComplexity.NestedCover.ReadsBack]⟩
  obtain ⟨gs,w,hs,hv,hw⟩ := L_lib_1969.compile_combined edge ds he
  simp only [List.nil_append] at hv hw
  refine ⟨⟨gs,w none⟩, fun u a v b => w (some ((u,a),(v,b))),
    hv.1, hv.2, ?_, (hw none).1, fun u a v b => (hw (some ((u,a),(v,b)))).1,
    ?_⟩
  · change gs.length ≤ 10000 * L_lib_1969.quota r * (n+1)^4
    apply hs.trans
    apply (Nat.mul_le_mul_right _ hd).trans
    calc
      (2*n+1)*L_lib_1969.quota r*(700*(n+1)^3) ≤ (2*(n+1))*L_lib_1969.quota r*(700*(n+1)^3) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = 1400*L_lib_1969.quota r*(n+1)^4 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  · intro A hr
    constructor
    · change (L_lib_1969.wires gs (L_lib_1969.input A)).getD (w none) false = true ↔ ∃ f, L_lib_1969.proper edge A f
      rw [(hw none).2 A]
      simpa [L_lib_1969.pins] using @L_lib_1969.combined_iff n r edge ds hc A (fun v => Classical.propDecidable (∀ c : Fin 3, A v c = true)) hr none
    · intro u a v b
      change (L_lib_1969.wires gs (L_lib_1969.input A)).getD (w (some ((u,a),(v,b)))) false = true ↔
        ∃ f, L_lib_1969.proper edge A f ∧ f u = a ∧ f v = b
      rw [(hw (some ((u,a),(v,b)))).2 A]
      exact @L_lib_1969.combined_iff n r edge ds hc A (fun v => Classical.propDecidable (∀ c : Fin 3, A v c = true)) hr (some ((u,a),(v,b)))
