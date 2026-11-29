import PEqualNP.Defs
import Mathlib.Combinatorics.Hall.Finite

namespace PEqualNP.Outside.L_lib_2081

abbrev Board (a b : Nat) := Finset (Fin a × Fin b)
abbrev Site (a b : Nat) := Fin a ⊕ Fin b
abbrev Mask (a b : Nat) := Finset (Site a b)
abbrev Pin (a b : Nat) := Site a b → Option Bool
abbrev Reply (a b : Nat) := Option (Mask a b × Mask a b)

variable {a b : Nat}

def Fits (D : Board a b) (u : Pin a b) (W : Mask a b) : Prop :=
  (∀ v, u v = none ∨ u v = some (decide (v ∈ W))) ∧
  ∀ i j, (i,j) ∉ D → Sum.inl i ∈ W → Sum.inr j ∈ W

noncomputable def report (D : Board a b) (u : Pin a b) : Reply a b := by
  classical
  let fam := Finset.univ.filter (Fits D u)
  exact if fam.Nonempty then some (Finset.univ.filter (fun v => ∀ W ∈ fam, v ∈ W),
    Finset.univ.filter (fun v => ∃ W ∈ fam, v ∈ W)) else none

def pinWidth (u : Pin a b) := (Finset.univ.filter fun v => (u v).isSome).card

def feasible (D : Board a b) (u : Pin a b) : Prop :=
  ∀ i j, u (.inl i) = some true → u (.inr j) = some false → (i,j) ∈ D

open scoped Classical

noncomputable def lower (D : Board a b) (u : Pin a b) : Mask a b :=
  Finset.univ.filter <| Sum.elim (fun i => u (.inl i) = some true)
    (fun j => u (.inr j) = some true ∨ ∃ i, u (.inl i) = some true ∧ (i,j) ∉ D)

noncomputable def upper (D : Board a b) (u : Pin a b) : Mask a b :=
  Finset.univ.filter <| Sum.elim (fun i => u (.inl i) ≠ some false ∧
    ∀ j, u (.inr j) = some false → (i,j) ∈ D) (fun j => u (.inr j) ≠ some false)

lemma lower_left (D : Board a b) (u : Pin a b) (i : Fin a) :
    Sum.inl i ∈ lower D u ↔ u (.inl i) = some true := by simp [lower]
lemma lower_right (D : Board a b) (u : Pin a b) (j : Fin b) :
    Sum.inr j ∈ lower D u ↔ u (.inr j) = some true ∨ ∃ i, u (.inl i) = some true ∧ (i,j) ∉ D := by simp [lower]
lemma upper_left (D : Board a b) (u : Pin a b) (i : Fin a) :
    Sum.inl i ∈ upper D u ↔ u (.inl i) ≠ some false ∧ ∀ j, u (.inr j) = some false → (i,j) ∈ D := by simp [upper]
lemma upper_right (D : Board a b) (u : Pin a b) (j : Fin b) :
    Sum.inr j ∈ upper D u ↔ u (.inr j) ≠ some false := by simp [upper]

lemma pins_iff (u : Pin a b) (W : Mask a b) :
    (∀ v, u v = none ∨ u v = some (decide (v ∈ W))) ↔
    (∀ v, u v = some true → v ∈ W) ∧ (∀ v, u v = some false → v ∉ W) := by
  constructor
  · intro h
    constructor <;> intro v e <;> specialize h v <;> simp_all
  · rintro ⟨hp, hn⟩ v
    cases e : u v with
    | none => exact Or.inl rfl
    | some c =>
      cases c with
      | false => simp [hn v e]
      | true => simp [hp v e]

lemma fits_bounds {D : Board a b} {u : Pin a b} {W : Mask a b} (hw : Fits D u W) :
    feasible D u ∧ lower D u ⊆ W ∧ W ⊆ upper D u := by
  obtain ⟨h, hc⟩ := hw
  obtain ⟨hp,hn⟩ := (pins_iff u W).mp h
  refine ⟨?_, ?_, ?_⟩
  · intro i j hi hj
    by_contra hij
    exact hn _ hj (hc i j hij (hp _ hi))
  · intro v hv
    cases v with
    | inl i => exact hp _ ((lower_left ..).mp hv)
    | inr j =>
      rcases (lower_right ..).mp hv with ht | ⟨i,hi,hij⟩
      · exact hp _ ht
      · exact hc _ _ hij (hp _ hi)
  · intro v hv
    cases v with
    | inl i =>
      refine (upper_left ..).mpr ⟨fun h => hn _ h hv, ?_⟩
      intro j hj
      by_contra hij
      exact hn _ hj (hc _ _ hij hv)
    | inr j => exact (upper_right ..).mpr (fun h => hn _ h hv)

lemma bounds_fit {D : Board a b} {u : Pin a b} (h : feasible D u) :
    Fits D u (lower D u) ∧ Fits D u (upper D u) := by
  constructor <;> constructor
  · apply (pins_iff ..).mpr
    constructor
    · rintro (i|j) e
      · exact (lower_left ..).mpr e
      · exact (lower_right ..).mpr (Or.inl e)
    · rintro (i|j) e hv
      · have := (lower_left ..).mp hv; simp_all
      · rcases (lower_right ..).mp hv with ht | ⟨i,hi,hij⟩
        · simp_all
        · exact hij (h i j hi e)
  · intro i j hij hi
    exact (lower_right ..).mpr (Or.inr ⟨i,(lower_left ..).mp hi,hij⟩)
  · apply (pins_iff ..).mpr
    constructor
    · rintro (i|j) e
      · exact (upper_left ..).mpr ⟨by simp [e], fun j => h i j e⟩
      · exact (upper_right ..).mpr (by simp [e])
    · rintro (i|j) e hv
      · exact ((upper_left ..).mp hv).1 e
      · exact ((upper_right ..).mp hv) e
  · intro i j hij hi
    exact (upper_right ..).mpr (fun hj => hij (((upper_left ..).mp hi).2 j hj))

lemma report_eq (D : Board a b) (u : Pin a b) :
    report D u = if feasible D u then some (lower D u, upper D u) else none := by
  classical
  unfold report
  by_cases h : feasible D u
  · obtain ⟨hl,hu⟩ := bounds_fit h
    have hl' : lower D u ∈ Finset.univ.filter (Fits D u) := by simpa using hl
    have hu' : upper D u ∈ Finset.univ.filter (Fits D u) := by simpa using hu
    rw [if_pos ⟨_,hl'⟩, if_pos h]
    congr 2
    · ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hw => hw _ hl, fun hv W hw => (fits_bounds hw).2.1 hv⟩
    · ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨W,hw,hv⟩ => (fits_bounds hw).2.2 hv, fun hv => ⟨_,hu,hv⟩⟩
  · have he : ¬(Finset.univ.filter (Fits D u)).Nonempty := by
      rintro ⟨W,hw⟩
      exact h (fits_bounds (by simpa using hw : Fits D u W)).1
    rw [if_neg he, if_neg h]

end PEqualNP.Outside.L_lib_2081

namespace PEqualNP.Outside.L_lib_2081

abbrev Transcript (S Y : Type) (r : Nat) := Fin r → S → Option Y
abbrev Questions (S Q Y : Type) (r : Nat) := Fin r → S → Transcript S Y r → Option Q

variable {S X Q Y : Type} [Fintype S]

def calls (q : S → Option Q) : Nat := (Finset.univ.filter fun j => (q j).isSome).card

def losses (q : S → Option Q) (y : S → Option Y) : Nat :=
  (Finset.univ.filter fun j => (q j).isSome ∧ (y j).isNone).card

def Legal (v : Q → Y) (q : S → Option Q) (y : S → Option Y) : Prop :=
  (∀ j, q j = none → y j = none) ∧ ∀ j u, q j = some u → y j = none ∨ y j = some (v u)

def Flat (A : Q → Prop) (v : X → Q → Y) (r : Nat) (P : X → Prop) (z c : Nat) : Prop :=
  ∃ (f : Questions S Q Y r) (g : Transcript S Y r → X),
    (∀ i j t u, f i j t = some u → A u) ∧
    (∀ i j (s t : Transcript S Y r), (∀ l < i, ∀ b, s l b = t l b) → f i j s = f i j t) ∧
    (∀ t, (∑ i, calls (fun j => f i j t)) ≤ c) ∧
    ∀ x, P x → ∀ t, (∀ i, Legal (v x) (fun j => f i j t) (t i)) →
      (∑ i, losses (fun j => f i j t) (t i)) ≤ z → g t = x

def Win (S : Type) [Fintype S] (A : Q → Prop) (v : X → Q → Y) :
    Nat → (X → Prop) → Nat → Nat → Prop
  | 0, P, _, _ => ∃ out, ∀ x, P x → out = x
  | k+1, P, z, c => ∃ q : S → Option Q,
    (∀ j u, q j = some u → A u) ∧ calls q ≤ c ∧ ∀ y : S → Option Y,
    Win S A v k (fun x => P x ∧ Legal (v x) q y ∧ losses q y ≤ z)
      (z-losses q y) (c-calls q)

def prepend {r : Nat} (y : S → Option Y) (t : Transcript S Y r) : Transcript S Y (r+1) :=
  Fin.cases y t

def rest {r : Nat} (t : Transcript S Y (r+1)) : Transcript S Y r := fun i => t i.succ

lemma prepend_causal {r : Nat} {i : Fin r} (y : S → Option Y) (s t : Transcript S Y r)
    (h : ∀ l < i, ∀ b, s l b = t l b) :
    ∀ l < i.succ, ∀ b, prepend y s l b = prepend y t l b := by
  intro l
  refine Fin.cases (fun _ _ => rfl) (fun j hj => ?_) l
  exact h j (Fin.succ_lt_succ_iff.mp hj)

lemma flat_iff_win (A : Q → Prop) (v : X → Q → Y) (r : Nat) (P : X → Prop) (z c : Nat) :
    Flat (S := S) A v r P z c ↔ Win S A v r P z c := by
  classical
  induction r generalizing P z c with
  | zero =>
    constructor
    · rintro ⟨f,g,_,_,_,ok⟩
      let t : Transcript S Y 0 := fun _ _ => none
      exact ⟨g t, fun x hx => ok x hx t (fun i => Fin.elim0 i) (by simp)⟩
    · rintro ⟨g,hg⟩
      refine ⟨fun _ _ _ => none, fun _ => g, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun _ => by simp, fun x hx _ _ _ => hg x hx⟩
  | succ r ih =>
    constructor
    · rintro ⟨f,g,width,causal,bound,ok⟩
      let blank : Transcript S Y (r+1) := fun _ _ => none
      let q := fun j => f 0 j blank
      have first (t : Transcript S Y (r+1)) : (fun j => f 0 j t) = q := by
        funext j
        apply causal
        intro l hl
        exact (Fin.not_lt_zero l hl).elim
      have cost (y : S → Option Y) (s : Transcript S Y r) :
          calls q + (∑ i : Fin r, calls (fun j => f i.succ j (prepend y s))) ≤ c := by
        have h := bound (prepend y s)
        rwa [Fin.sum_univ_succ, first] at h
      refine ⟨q, fun j u => width 0 j blank u, ?_, ?_⟩
      · have h := cost (fun _ => none) (fun _ _ => none); omega
      · intro y
        apply (ih ..).mp
        refine ⟨fun i j t => f i.succ j (prepend y t), fun t => g (prepend y t),
          fun i j t u => width i.succ j _ u,
          fun i j s t h => causal _ j _ _ (prepend_causal y s t h), ?_, ?_⟩
        · intro t
          change (∑ i : Fin r, calls (fun j => f i.succ j (prepend y t))) ≤ c - calls q
          have h := cost y t
          omega
        · rintro x ⟨hx,hfirst,hz⟩ t ht he
          apply ok x hx (prepend y t)
          · intro i
            refine Fin.cases ?_ (fun j => ?_) i
            · simpa only [first, prepend, Fin.cases_zero] using hfirst
            · simpa only [prepend, Fin.cases_succ] using ht j
          · rw [Fin.sum_univ_succ, first]
            change losses q y + (∑ j : Fin r, losses (fun s => f j.succ s (prepend y t)) (t j)) ≤ z
            change (∑ j : Fin r, losses (fun s => f j.succ s (prepend y t)) (t j)) ≤ z - losses q y at he
            omega
    · rintro ⟨q,hq,hc,cont⟩
      have hnext (y : S → Option Y) := (ih ..).mpr (cont y)
      choose fs gs hs using hnext
      let f : Questions S Q Y (r+1) := Fin.cases (fun j _ => q j)
        (fun i j t => fs (t 0) i j (rest t))
      refine ⟨f, fun t => gs (t 0) (rest t), ?_, ?_, ?_, ?_⟩
      · intro i; refine Fin.cases (fun j _ u => hq j u) (fun i j t u => (hs (t 0)).1 i j _ u) i
      · intro i; refine Fin.cases (fun _ _ _ _ => rfl) (fun l j s t hl => ?_) i
        have hy : s 0 = t 0 := funext (hl 0 (show (0 : Nat) < l.val + 1 by omega))
        change fs (s 0) l j (rest s) = fs (t 0) l j (rest t)
        rw [hy]; apply (hs (t 0)).2.1
        intro b hb
        exact hl b.succ (Fin.succ_lt_succ_iff.mpr hb)
      · intro t
        rw [Fin.sum_univ_succ]
        have h := (hs (t 0)).2.2.1 (rest t)
        change calls q + (∑ i : Fin r, calls (fun j => fs (t 0) i j (rest t))) ≤ c
        omega
      · intro x hx t ht he
        rw [Fin.sum_univ_succ] at he
        change losses q (t 0) + (∑ i : Fin r, losses (fun j => fs (t 0) i j (rest t)) (rest t i)) ≤ z at he
        exact (hs (t 0)).2.2.2 x ⟨hx,ht 0,by omega⟩ (rest t) (fun i => ht i.succ) (by omega)

end PEqualNP.Outside.L_lib_2081

namespace PEqualNP.Outside.L_lib_2081

def spent (m p h : Nat) := h * (p/m) + (h-(m-(p % m)))

def budget : Nat → Nat → Nat → Nat → Prop
  | 0, m, _, _ => m = 0
  | r+1, m, z, c => ∃ p ≤ c, ∀ h ≤ m, spent m p h ≤ z → budget r h (z-spent m p h) (c-p)

def good : Nat → Nat → Nat → Nat → Prop :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Prop) (fun m z n => m*(z+1) ≤ n)
    (fun _ prev m z n => ∃ p ≤ n, ∀ h ≤ m, spent m p h ≤ z → prev h (z-spent m p h) (n-p))

lemma empty_budget (r z c : Nat) : budget r 0 z c := by
  induction r generalizing z c with
  | zero => rfl
  | succ r ih =>
    refine ⟨0,Nat.zero_le _,?_⟩
    intro h hh _; have he : h = 0 := by omega
    subst h; exact ih ..

lemma budget_loss_mono {r m z z' c : Nat} (hz : z' ≤ z) (hb : budget r m z c) : budget r m z' c := by
  induction r generalizing m z z' c with
  | zero => exact hb
  | succ r ih =>
    obtain ⟨p,hp,H⟩ := hb
    exact ⟨p,hp,fun h hh he => ih (Nat.sub_le_sub_right hz _) (H h hh (he.trans hz))⟩

lemma budget_one (m z c : Nat) : budget 1 m z c ↔ m*(z+1) ≤ c := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [empty_budget]
  constructor
  · rintro ⟨p,hp,H⟩
    have hr := Nat.mod_lt p hm
    have hs : spent m p 1 = p/m := by unfold spent; rw [one_mul]; omega
    have hq : z+1 ≤ p/m := by
      by_contra! h
      have := H 1 hm (by omega); change 1 = 0 at this; omega
    exact (by rw [mul_comm, ← Nat.le_div_iff_mul_le hm]; exact hq : m*(z+1) ≤ p) |>.trans hp
  · intro hn
    refine ⟨m*(z+1),hn,?_⟩
    intro h _ hz
    change h = 0
    by_contra! he
    have ht : (m*(z+1))/m = z+1 := Nat.mul_div_cancel_left _ hm
    have hs : z+1 ≤ h*(z+1) := by simpa using Nat.mul_le_mul_right (z+1) (show 1 ≤ h by omega)
    unfold spent at hz; rw [ht] at hz; omega

lemma good_eq_budget (k m z c : Nat) : good k m z c ↔ budget (k+1) m z c := by
  induction k generalizing m z c with
  | zero => exact (budget_one m z c).symm
  | succ k ih =>
    change (∃ p ≤ c, ∀ h ≤ m, spent m p h ≤ z → good k h (z-spent m p h) (c-p)) ↔ _
    simp only [ih]; rfl

def balanced (m p : Nat) (i : Fin m) := p/m + if i.val < p % m then 1 else 0

lemma prefix_card (m b : Nat) (hb : b ≤ m) : (Finset.univ.filter (fun i : Fin m => i.val < b)).card = b := by
  suffices (Finset.univ.filter (fun i : Fin m => i.val < b)).card = (Finset.range b).card by simpa using this
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi; simpa using hi
  · intro i _ j _ h; exact Fin.ext h
  · intro j hj; rw [Finset.mem_range] at hj; exact ⟨⟨j,by omega⟩,by simpa using hj,rfl⟩

lemma sum_balanced (m p : Nat) (S : Finset (Fin m)) : S.sum (balanced m p) =
    S.card * (p/m) + (S.filter fun i => i.val < p % m).card := by
  unfold balanced; rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Finset.card_filter]

lemma total_balanced {m : Nat} (hm : 0 < m) (p : Nat) : ∑ i, balanced m p i = p := by
  rw [sum_balanced,prefix_card m (p % m) (Nat.mod_lt p hm).le,Finset.card_univ,Fintype.card_fin]
  exact Nat.div_add_mod p m

lemma spread (m p : Nat) (hm : 0 < m) (S : Finset (Fin m)) : spent m p S.card ≤ S.sum (balanced m p) := by
  rw [sum_balanced]; unfold spent
  have h1 := Finset.card_filter_add_card_filter_not (s := S) (fun i : Fin m => i.val < p % m)
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m))) (fun i => i.val < p % m)
  rw [prefix_card _ _ (Nat.mod_lt p hm).le,Finset.card_univ,Fintype.card_fin] at h2
  have h3 := Finset.card_le_card (Finset.filter_subset_filter (fun i : Fin m => ¬i.val < p % m) (Finset.subset_univ S))
  omega

lemma cheapest {m p h : Nat} (hm : 0 < m) (hh : h ≤ m) (x : Fin m → Nat) (hp : ∑ i, x i ≤ p) :
    ∃ S : Finset (Fin m), S.card = h ∧ S.sum x ≤ spent m p h := by
  classical
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · exact ⟨∅,rfl,by simp [spent]⟩
  have hne : (Finset.powersetCard h (Finset.univ : Finset (Fin m))).Nonempty := Finset.powersetCard_nonempty.mpr (by simpa using hh)
  obtain ⟨S,hS,hmin⟩ := Finset.exists_min_image _ (fun S => S.sum x) hne
  have hs := (Finset.mem_powersetCard.mp hS).2
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image S x (Finset.card_pos.mp (by omega))
  have hout : ∀ b ∈ Finset.univ \ S, x a ≤ x b := by
    intro b hb
    have hbS := (Finset.mem_sdiff.mp hb).2
    have hd : b ∉ S.erase a := fun e => hbS (Finset.mem_of_mem_erase e)
    have hi : insert b (S.erase a) ∈ Finset.powersetCard h (Finset.univ : Finset (Fin m)) := by
      apply Finset.mem_powersetCard.mpr; refine ⟨Finset.subset_univ _,?_⟩
      rw [Finset.card_insert_of_notMem hd,Finset.card_erase_of_mem ha]; omega
    have h1 := hmin _ hi
    change S.sum x ≤ (insert b (S.erase a)).sum x at h1
    rw [Finset.sum_insert hd] at h1
    have h2 : x a + (S.erase a).sum x = S.sum x := Finset.add_sum_erase S x ha
    change S.sum x ≤ x b + (S.erase a).sum x at h1
    exact Nat.le_of_add_le_add_right (h2.trans_le h1)
  refine ⟨S,hs,?_⟩
  by_cases ha' : x a ≤ p/m
  · have hh1 := Finset.sum_le_card_nsmul S x (p/m) (fun i hi => (hmax i hi).trans ha')
    rw [smul_eq_mul,hs] at hh1
    unfold spent; omega
  · have hl := Finset.card_nsmul_le_sum (Finset.univ \ S) x (p/m+1) (fun b hb => (show p/m+1 ≤ x a by omega).trans (hout b hb))
    rw [smul_eq_mul,Finset.card_sdiff_of_subset (Finset.subset_univ S),Finset.card_univ,Fintype.card_fin,hs,Nat.mul_add,Nat.mul_one] at hl
    change (m-h)*(p/m) + (m-h) ≤ (Finset.univ \ S).sum x at hl
    have hrest : (Finset.univ \ S).sum x + S.sum x ≤ p := (Finset.sum_sdiff (f := x) (Finset.subset_univ S)).trans_le hp
    have hdiv := Nat.div_add_mod p m
    have hmod := Nat.mod_lt p hm
    have hsplit : (m-h)*(p/m) + h*(p/m) = m*(p/m) := by rw [← Nat.add_mul,Nat.sub_add_cancel hh]
    unfold spent; omega

end PEqualNP.Outside.L_lib_2081

namespace PEqualNP.Outside.L_lib_2081

open scoped Classical

variable {S I Q : Type} [Fintype S]

noncomputable def freq (s : S → Option I) (i : I) := (Finset.univ.filter fun j => s j = some i).card
noncomputable def bucket (s : S → Option I) (U : Finset I) : Finset S :=
  Finset.univ.filter fun j => ∃ i ∈ U, s j = some i

lemma mem_bucket (s : S → Option I) (U : Finset I) (j : S) :
    j ∈ bucket s U ↔ ∃ i ∈ U, s j = some i := by simp [bucket]

lemma freq_sum (s : S → Option I) (U : Finset I) : U.sum (freq s) = (bucket s U).card := by
  classical
  let emb : I ↪ Option I := ⟨some,fun _ _ h => Option.some.inj h⟩
  have H := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset S) (U.map emb) s
  rw [Finset.sum_map] at H
  calc
    U.sum (freq s) = (Finset.univ.filter fun j => s j ∈ U.map emb).card := H
    _ = _ := by
      apply congrArg Finset.card
      ext j; simp [bucket,emb,eq_comm] <;> rfl

lemma freq_total [Fintype I] (s : S → Option I) : ∑ i, freq s i = calls s := by
  rw [freq_sum]
  unfold bucket calls
  congr 1
  apply Finset.filter_congr
  intro j _
  cases s j <;> simp

lemma calls_map (s : S → Option I) (f : I → Q) : calls (fun j => (s j).map f) = calls s := by
  unfold calls; simp

lemma allocate {m n : Nat} (x : Fin m → Nat) (hc : ∑ i, x i ≤ n) :
    ∃ s : Fin n → Option (Fin m), ∀ i, freq s i = x i := by
  classical
  let D := (i : Fin m) × Fin (x i)
  have hcard : Fintype.card D ≤ Fintype.card (Fin n) := by simpa [D, Fintype.card_sigma] using hc
  obtain ⟨E⟩ : Nonempty (D ↪ Fin n) := Function.Embedding.nonempty_of_card_le hcard
  let s := fun j : Fin n => if h : ∃ v : D, E v = j then some (Classical.choose h).1 else none
  have atE (v : D) : s (E v) = some v.1 := by
    have h : ∃ w : D, E w = E v := ⟨v,rfl⟩
    simp only [s, dite_eq_left h, E.injective (Classical.choose_spec h)]
  refine ⟨s,?_⟩
  intro i
  let f := fun t : Fin (x i) => E ⟨i,t⟩
  have hf : Function.Injective f := by
    intro j k h
    exact Fin.ext (congrArg (fun w : D => w.2.val) (E.injective h))
  have he : freq s i = (Finset.univ.image f).card := by
    unfold freq
    apply congrArg Finset.card
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hj
      by_cases h : ∃ v : D, E v = j
      · obtain ⟨⟨k,t⟩,rfl⟩ := h
        rw [atE] at hj
        obtain rfl : k = i := Option.some.inj hj
        exact ⟨t,rfl⟩
      · simp [s,h] at hj
    · rintro ⟨t,rfl⟩; exact atE ⟨i,t⟩
  simpa only [Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_fin] using he

end PEqualNP.Outside.L_lib_2081

namespace PEqualNP.Outside.L_lib_2081

open scoped Classical
variable {X Q Y : Type} [Inhabited X]

def Separates (v : X → Q → Y) (P : X → Prop) {m : Nat} (probes : Fin m → Q) : Prop :=
  ∀ x, P x → ∀ y, P y → (∀ i, v x (probes i) = v y (probes i)) → x = y

lemma known_win {S : Type} [Fintype S] (A : Q → Prop) (v : X → Q → Y) (r : Nat) (P : X → Prop) (z c : Nat)
    (sep : ∀ x, P x → ∀ y, P y → x = y) : Win S A v r P z c := by
  classical
  induction r generalizing P z c with
  | zero =>
    by_cases h : ∃ x, P x
    · obtain ⟨x,hx⟩ := h; exact ⟨x,sep x hx⟩
    · exact ⟨default,fun x hx => (h ⟨x,hx⟩).elim⟩
  | succ r ih =>
    refine ⟨fun _ => none,fun j u h => by contradiction,by simp [calls],fun y => ?_⟩
    exact ih _ _ _ (fun x hx y hy => sep x hx.1 y hy.1)

lemma budget_strategy {n : Nat} (A : Q → Prop) (v : X → Q → Y)
    (r m z c : Nat) (P : X → Prop) (q : Fin m → Q) (allowed : ∀ i, A (q i))
    (separates : Separates v P q) (cap : c ≤ n) (hb : budget r m z c) : Win (Fin n) A v r P z c := by
  classical
  by_cases hm : m = 0
  · subst m
    exact known_win A v r P z c (fun x hx y hy => separates x hx y hy (fun i => Fin.elim0 i))
  induction r generalizing m z c P with
  | zero => exact (hm hb).elim
  | succ r ih =>
    obtain ⟨p,hp,H⟩ := hb
    have hpos : 0 < m := Nat.pos_of_ne_zero hm
    obtain ⟨sel,hsel⟩ := allocate (balanced m p) (n := n) (by rw [total_balanced hpos]; exact hp.trans cap)
    let ask := fun j => (sel j).map q
    have heq : calls ask = p := by
      change calls (fun j => (sel j).map q) = p
      rw [calls_map,← freq_total]; simpa only [hsel] using total_balanced hpos p
    refine ⟨ask,?_,heq.le.trans hp,?_⟩
    · intro j u hu
      cases e : sel j with
      | none => simp [ask,e] at hu
      | some i => have h : q i = u := by simpa [ask,e] using hu
                  exact h ▸ allowed i
    · intro y
      let U := Finset.univ.filter fun i : Fin m => ∀ j, sel j = some i → y j = none
      let P' := fun x => P x ∧ Legal (v x) ask y ∧ losses ask y ≤ z
      let q' : Fin U.card → Q := fun i => q (U.equivFin.symm i).val
      have sep' : Separates v P' q' := by
        intro x hx x' hx' eq
        apply separates x hx.1 x' hx'.1
        intro i
        by_cases hi : i ∈ U
        · simpa only [q',Equiv.symm_apply_apply] using eq (U.equivFin ⟨i,hi⟩)
        · have hj : ¬ ∀ j, sel j = some i → y j = none := by simpa [U] using hi
          push_neg at hj
          obtain ⟨j,hj,hv⟩ := hj
          have hq : ask j = some (q i) := by simp [ask,hj]
          exact Option.some.inj (((hx.2.1.2 j _ hq).resolve_left hv).symm.trans ((hx'.2.1.2 j _ hq).resolve_left hv))
      have small : spent m p U.card ≤ losses ask y := by
        apply (spread m p hpos U).trans
        rw [← show freq sel = balanced m p from funext hsel, freq_sum]
        apply Finset.card_le_card
        intro j hj
        obtain ⟨i,hi,hs⟩ := (mem_bucket sel U j).mp hj
        have erased : ∀ j, sel j = some i → y j = none := by simpa [U] using hi
        simp [ask,hs,erased j hs]
      by_cases goodY : losses ask y ≤ z
      · have hb' := H U.card (by simpa using Finset.card_le_univ U) (small.trans goodY)
        have nextBudget : budget r U.card (z-losses ask y) (c-calls ask) := by
          rw [heq]; exact budget_loss_mono (Nat.sub_le_sub_left small z) hb'
        by_cases hu : U.card = 0
        · apply known_win A v r P' _ _
          exact fun x hx x' hx' => sep' x hx x' hx' (fun i => (Nat.not_lt_zero i.val (hu ▸ i.isLt)).elim)
        · exact ih U.card _ _ P' q' (fun i => allowed _) sep' (by omega) nextBudget hu
      · exact known_win A v r P' _ _ (fun _ hx => (goodY hx.2.2).elim)

end PEqualNP.Outside.L_lib_2081

namespace PEqualNP.Outside.L_lib_2081

open scoped Classical
variable {X Q Y S : Type} [Fintype S]

def LocalReads {m : Nat} (v : X → Q → Y) (enc : (Fin m → Bool) → X) : Prop :=
  ∀ u, ∃ d : Option (Fin m), ∀ s t : Fin m → Bool, (∀ i, d = some i → s i = t i) → v (enc s) u = v (enc t) u

lemma strategy_budget (A : Q → Prop) (v : X → Q → Y) (r m z c : Nat) (P : X → Prop)
    (enc : (Fin m → Bool) → X) (inj : Function.Injective enc) (hp : ∀ s, P (enc s))
    (loc : LocalReads v enc) (win : Win S A v r P z c) : budget r m z c := by
  classical
  induction r generalizing m z c P with
  | zero =>
    obtain ⟨out,H⟩ := win
    change m = 0
    by_contra! h
    have hi : 0 < m := Nat.pos_of_ne_zero h
    have e := inj ((H _ (hp (fun _ => false))).symm.trans (H _ (hp (fun _ => true))))
    have he := congrFun e ⟨0,hi⟩; contradiction
  | succ r ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact empty_budget ..
    obtain ⟨q,hq,hc,cont⟩ := win
    choose d hd using loc
    let sel := fun j => (q j).bind d
    have hsum : (∑ i, freq sel i) ≤ calls q := by
      rw [freq_total]
      apply Finset.card_le_card
      intro j hj
      have hs := (Finset.mem_filter.mp hj).2
      apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
      cases e : q j with
      | none => simp [sel,e] at hs
      | some u => rfl
    refine ⟨calls q,hc,?_⟩
    intro h hh hcost
    obtain ⟨U,hu,hprice⟩ := cheapest hm hh _ hsum
    let idx : U ≃ Fin h := Finset.equivFinOfCardEq hu
    let ins (b : Fin h → Bool) (i : Fin m) := if hi : i ∈ U then b (idx ⟨i,hi⟩) else false
    have hinj : Function.Injective ins := by
      intro b t e; funext j
      simpa [ins] using congrFun e (idx.symm j).val
    let zer : Fin m → Bool := fun _ => false
    let y := fun j => if j ∈ bucket sel U then none else (q j).map (v (enc zer))
    have hpaid : losses q y = (bucket sel U).card := by
      unfold losses; apply congrArg Finset.card; ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      by_cases hj : j ∈ bucket sel U
      · have ⟨i,hi,e⟩ := (mem_bucket sel U j).mp hj
        cases hqj : q j <;> simp_all [sel,y]
      · cases hqj : q j <;> simp [y,hj,hqj]
    have paid : losses q y ≤ spent m (calls q) h := by rw [hpaid,← freq_sum]; exact hprice
    have lawful (b : Fin h → Bool) : Legal (v (enc (ins b))) q y := by
      constructor
      · intro j e; simp [y,e]
      · intro j u ej
        by_cases hj : j ∈ bucket sel U
        · exact Or.inl (by simp [y,hj])
        · right
          have er : v (enc zer) u = v (enc (ins b)) u := by
            apply hd
            intro i ed
            have hi : i ∉ U := fun hi => hj ((mem_bucket sel U j).mpr ⟨i,hi,by simp [sel,ej,ed]⟩)
            simp [ins,zer,hi]
          simp [y,hj,ej,er]
    have loc' : LocalReads v (fun b => enc (ins b)) := by
      intro u
      let narrow := fun i : Fin m => if hi : i ∈ U then some (idx ⟨i,hi⟩) else none
      refine ⟨(d u).bind narrow,?_⟩
      intro b t H
      apply hd
      intro i ed
      by_cases hi : i ∈ U
      · exact (by simpa only [ins,dite_eq_left hi] using (H (idx ⟨i,hi⟩) (by simp [ed,narrow,hi])))
      · simp [ins,hi]
    have H := ih h (z-losses q y) (c-calls q) _ (fun b => enc (ins b)) (inj.comp hinj)
      (fun b => ⟨hp _,lawful b,paid.trans hcost⟩) loc' (cont y)
    exact budget_loss_mono (Nat.sub_le_sub_left paid z) H

lemma cannot_separate (A : Q → Prop) (v : X → Q → Y) {x x' : X}
    (eq : ∀ u, A u → v x u = v x' u) (r : Nat) (P : X → Prop) (z c : Nat)
    (hx : P x) (hx' : P x') (win : Win S A v r P z c) : x = x' := by
  classical
  induction r generalizing P z c with
  | zero => obtain ⟨out,ok⟩ := win; exact (ok x hx).symm.trans (ok x' hx')
  | succ r ih =>
    obtain ⟨q,hq,_,cont⟩ := win
    let y := fun j => (q j).map (v x)
    have hl : losses q y = 0 := by
      unfold losses; apply Finset.card_eq_zero.mpr; ext j
      cases e : q j <;> simp [y,e]
    have leg {b : X} (H : ∀ u, A u → v x u = v b u) : Legal (v b) q y := by
      exact ⟨fun j e => by simp [y,e],fun j u e => Or.inr (by simp [y,e,H u (hq j u e)])⟩
    exact ih _ _ _ ⟨hx,leg (fun _ _ => rfl),by omega⟩ ⟨hx',leg eq,by omega⟩ (cont y)

end PEqualNP.Outside.L_lib_2081

namespace PEqualNP.Outside.L_lib_2081

open scoped Classical
variable {a b m : Nat}

def rowOK (D : Board a b) (u : Pin a b) (j : Fin b) := ∀ i, u (.inl i) = some true → (i,j) ∈ D
def colOK (D : Board a b) (u : Pin a b) (i : Fin a) := ∀ j, u (.inr j) = some false → (i,j) ∈ D

lemma report_congr {D E : Board a b} {u : Pin a b}
    (hr : ∀ j, rowOK D u j ↔ rowOK E u j) (hc : ∀ i, colOK D u i ↔ colOK E u i) : report D u = report E u := by
  classical
  have hf (B : Board a b) : feasible B u ↔ ∀ j, u (.inr j) = some false → rowOK B u j := by
    unfold feasible rowOK; grind
  have he : feasible D u ↔ feasible E u := by simp only [hf,hr]
  rw [report_eq,report_eq,propext he]
  split <;> try rfl
  congr 2
  · ext v; cases v with
    | inl i => rw [lower_left,lower_left]
    | inr j =>
      have hn (B : Board a b) : (∃ i, u (.inl i) = some true ∧ (i,j) ∉ B) ↔ ¬rowOK B u j := by
        simp [rowOK]
      simp only [lower_right,hn,hr]
  · ext v; cases v with
    | inl i => simp only [upper_left]; exact and_congr_right (fun _ => hc i)
    | inr j => rw [upper_right,upper_right]

noncomputable def codeBoard (l : Fin m → Fin a) (r : Fin m → Fin b) (s : Fin m → Bool) : Board a b :=
  (Finset.univ.filter fun k => s k = true).image fun k => (l k,r k)

lemma in_code {l : Fin m → Fin a} {r : Fin m → Fin b} {s : Fin m → Bool} {i j} :
    (i,j) ∈ codeBoard l r s ↔ ∃ k, s k = true ∧ l k = i ∧ r k = j := by
  simp [codeBoard]

lemma code_inj {l : Fin m → Fin a} {r : Fin m → Fin b} (hl : Function.Injective l) :
    Function.Injective (codeBoard l r) := by
  intro s t h; funext k
  have aux (w : Fin m → Bool) : (l k,r k) ∈ codeBoard l r w ↔ w k = true := by
    rw [in_code]; constructor
    · rintro ⟨j,hj,e,_⟩; simpa [hl e] using hj
    · intro hk; exact ⟨k,hk,rfl,rfl⟩
  exact Bool.eq_iff_iff.mpr (by rw [← aux s, h, aux t])

def leftFocus (l : Fin m → Fin a) (u : Pin a b) (k : Fin m) : Prop :=
  u (.inl (l k)) = some true ∧ ∀ i, u (.inl i) = some true → i = l k

def rightFocus (r : Fin m → Fin b) (u : Pin a b) (k : Fin m) : Prop :=
  u (.inr (r k)) = some false ∧ ∀ j, u (.inr j) = some false → j = r k

lemma row_move {l : Fin m → Fin a} {r : Fin m → Fin b} (hr : Function.Injective r)
    {u : Pin a b} {s t : Fin m → Bool} (h : ∀ k, leftFocus l u k → s k = t k) (j : Fin b) :
    rowOK (codeBoard l r s) u j → rowOK (codeBoard l r t) u j := by
  intro H i hi
  obtain ⟨k,hk,hlk,hrk⟩ := in_code.mp (H i hi)
  have fok : leftFocus l u k := by
    refine ⟨hlk ▸ hi,?_⟩
    intro i' hi'; obtain ⟨k',_,h1,h2⟩ := in_code.mp (H i' hi')
    have he := hr (h2.trans hrk.symm); subst k'; exact h1.symm
  exact in_code.mpr ⟨k,(h k fok).symm.trans hk,hlk,hrk⟩

lemma col_move {l : Fin m → Fin a} {r : Fin m → Fin b} (hl : Function.Injective l)
    {u : Pin a b} {s t : Fin m → Bool} (h : ∀ k, rightFocus r u k → s k = t k) (i : Fin a) :
    colOK (codeBoard l r s) u i → colOK (codeBoard l r t) u i := by
  intro H j hj
  obtain ⟨k,hk,hlk,hrk⟩ := in_code.mp (H j hj)
  have fok : rightFocus r u k := by
    refine ⟨hrk ▸ hj,?_⟩
    intro j' hj'; obtain ⟨k',_,h1,h2⟩ := in_code.mp (H j' hj')
    have he := hl (h1.trans hlk.symm); subst k'; exact h2.symm
  exact in_code.mpr ⟨k,(h k fok).symm.trans hk,hlk,hrk⟩

lemma coupled {l : Fin m → Fin a} {r : Fin m → Fin b} (hl : Function.Injective l) (hr : Function.Injective r)
    (u : Pin a b) : ∃ d : Option (Fin m), ∀ s t : Fin m → Bool,
    (∀ i, d = some i → s i = t i) → report (codeBoard l r s) u = report (codeBoard l r t) u := by
  classical
  have same {s t : Fin m → Bool} (h : ∀ k, leftFocus l u k ∨ rightFocus r u k → s k = t k) :
      report (codeBoard l r s) u = report (codeBoard l r t) u := by
    apply report_congr
    · exact fun j => ⟨row_move hr (fun k h' => h k (Or.inl h')) j,
        row_move hr (fun k h' => (h k (Or.inl h')).symm) j⟩
    · exact fun i => ⟨col_move hl (fun k h' => h k (Or.inr h')) i,
        col_move hl (fun k h' => (h k (Or.inr h')).symm) i⟩
  by_cases hf : ∃ k, leftFocus l u k ∨ rightFocus r u k
  · obtain ⟨k,hk⟩ := hf
    by_cases uniq : ∀ j, leftFocus l u j ∨ rightFocus r u j → j = k
    · exact ⟨some k,fun _ _ h => same (fun j hj => h j (congrArg some (uniq j hj).symm))⟩
    · push_neg at uniq
      obtain ⟨j,hj,hne⟩ := uniq
      have conflict : ∃ i j, u (.inl (l i)) = some true ∧ u (.inr (r j)) = some false ∧ i ≠ j := by
        rcases hk with hkl | hkr <;> rcases hj with hjl | hjr
        · exact (hne (hl (hkl.2 _ hjl.1))).elim
        · exact ⟨k,j,hkl.1,hjr.1,Ne.symm hne⟩
        · exact ⟨j,k,hjl.1,hkr.1,hne⟩
        · exact (hne (hr (hkr.2 _ hjr.1))).elim
      obtain ⟨x,y,hx,hy,hxy⟩ := conflict
      have bad (w : Fin m → Bool) : ¬feasible (codeBoard l r w) u := by
        intro H; obtain ⟨z,_,e,e'⟩ := in_code.mp (H _ _ hx hy)
        exact hxy ((hl e).symm.trans (hr e'))
      exact ⟨none, fun s t _ => by simp only [report_eq,ite_eq_right (bad s),ite_eq_right (bad t)]⟩
  · exact ⟨none,fun _ _ _ => same (fun k hk => (hf ⟨k,hk⟩).elim)⟩

end PEqualNP.Outside.L_lib_2081

namespace PEqualNP.Outside.L_lib_2081

open scoped Classical
variable {a b : Nat}

def matched (M : Board a b) := (M.image Prod.fst).card = M.card ∧ (M.image Prod.snd).card = M.card
noncomputable def points (M : Board a b) : Nat := if matched M then M.card else 0
noncomputable def matchingNum (H : Board a b) := H.powerset.sup points

def covers (H : Board a b) (C : Mask a b) : Prop := ∀ i j, (i,j) ∈ H → Sum.inl i ∈ C ∨ Sum.inr j ∈ C

lemma matching_le {H M : Board a b} (hm : M ⊆ H) (h : matched M) : M.card ≤ matchingNum H := by
  have he := Finset.le_sup (f := points) (Finset.mem_powerset.mpr hm)
  simpa only [points,ite_eq_left h,matchingNum] using he

lemma get_matching (H : Board a b) : ∃ (l : Fin (matchingNum H) → Fin a) (r : Fin (matchingNum H) → Fin b),
    Function.Injective l ∧ Function.Injective r ∧ ∀ i, (l i,r i) ∈ H := by
  classical
  obtain ⟨M,hm,hq⟩ := Finset.exists_mem_eq_sup H.powerset ⟨∅,by simp⟩ points
  have chooseM : ∃ M : Board a b, M ⊆ H ∧ matched M ∧ M.card = matchingNum H := by
    change matchingNum H = points M at hq
    by_cases h : matched M
    · exact ⟨M,Finset.mem_powerset.mp hm,h,by simpa [points,h] using hq.symm⟩
    · refine ⟨∅,Finset.empty_subset _,by simp [matched],?_⟩; simpa [points,h] using hq.symm
  obtain ⟨M,hsub,⟨hl,hr⟩,hsize⟩ := chooseM
  let e : Fin (matchingNum H) ≃ M := (Finset.equivFinOfCardEq hsize).symm
  refine ⟨fun i => (e i).val.1,fun i => (e i).val.2,?_,?_,fun i => hsub (e i).property⟩
  · intro i j eq; apply e.injective; apply Subtype.ext
    exact (Finset.card_image_iff.mp hl) (e i).property (e j).property eq
  · intro i j eq; apply e.injective; apply Subtype.ext
    exact (Finset.card_image_iff.mp hr) (e i).property (e j).property eq

lemma get_cover (H : Board a b) : ∃ C : Mask a b, covers H C ∧ C.card ≤ matchingNum H := by
  classical
  let m := matchingNum H
  let N := fun i : Fin a => Finset.univ.filter (fun j : Fin b => (i,j) ∈ H)
  by_cases hsmall : ∃ U : Finset (Fin a), (Finset.univ \ U).card + (U.biUnion N).card ≤ m
  · obtain ⟨U,hu⟩ := hsmall
    refine ⟨(Finset.univ \ U).disjSum (U.biUnion N),?_,by simpa only [Finset.card_disjSum] using hu⟩
    intro i j hij; by_cases hi : i ∈ U
    · right; apply Finset.inr_mem_disjSum.mpr; exact Finset.mem_biUnion.mpr ⟨i,hi,by simpa [N] using hij⟩
    · left; simp [hi]
  exfalso
  have large (U : Finset (Fin a)) : m < a - U.card + (U.biUnion N).card := by
    have h := not_le.mp (fun he => hsmall ⟨U,he⟩)
    simpa only [Finset.card_sdiff_of_subset (Finset.subset_univ U),Finset.card_univ,Fintype.card_fin] using h
  have hma : m < a := by simpa using large ∅
  let d := a-(m+1)
  let N' := fun i : Fin a => (N i).disjSum (Finset.univ : Finset (Fin d))
  have hall (U : Finset (Fin a)) : U.card ≤ (U.biUnion N').card := by
    rcases U.eq_empty_or_nonempty with rfl | hu
    · simp
    have eq : U.biUnion N' = (U.biUnion N).disjSum (Finset.univ : Finset (Fin d)) := by
      ext z; cases z with
      | inl j => simp [N']
      | inr j => simpa [N',Finset.Nonempty] using hu
    rw [eq,Finset.card_disjSum,Finset.card_univ,Fintype.card_fin]
    have hc : U.card ≤ a := by simpa using Finset.card_le_univ U
    have h := large U; dsimp [d]; omega
  obtain ⟨f,hf,hadj⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N').mp hall
  let M := H.filter (fun e => f e.1 = Sum.inl e.2)
  have hm : matched M := by
    constructor <;> apply Finset.card_image_iff.mpr
    · intro p hp q hq e
      have hp' := (Finset.mem_filter.mp hp).2
      have hq' := (Finset.mem_filter.mp hq).2
      exact Prod.ext e (Sum.inl.inj (hp'.symm.trans ((congrArg f e).trans hq')))
    · intro p hp q hq e
      have hp' := (Finset.mem_filter.mp hp).2
      have hq' := (Finset.mem_filter.mp hq).2
      exact Prod.ext (hf (hp'.trans ((congrArg Sum.inl e).trans hq'.symm))) e
  let val : M ⊕ Fin d → Fin b ⊕ Fin d := Sum.elim (fun e => Sum.inl e.val.2) Sum.inr
  have pre (i : Fin a) : ∃ t, val t = f i := by
    cases e : f i with
    | inr k => exact ⟨Sum.inr k,rfl⟩
    | inl j =>
      have hn := hadj i; rw [e] at hn
      have hij : (i,j) ∈ H := by simpa [N',N] using hn
      exact ⟨Sum.inl ⟨(i,j),Finset.mem_filter.mpr ⟨hij,e⟩⟩,rfl⟩
  choose g hg using pre
  have hg' : Function.Injective g := fun i j he => hf ((hg i).symm.trans ((congrArg val he).trans (hg j)))
  have hh : a ≤ M.card + d := by simpa using Fintype.card_le_of_injective _ hg'
  have hlim : M.card ≤ m := matching_le (Finset.filter_subset _ _) hm
  dsimp [d] at hh; omega

end PEqualNP.Outside.L_lib_2081

namespace PEqualNP.Outside.L_lib_2081

open scoped Classical
variable {a b : Nat}

def probe (v : Site a b) : Pin a b := fun x =>
  if x = v then some (Sum.elim (fun _ => true) (fun _ => false) v) else none

lemma probe_width (v : Site a b) : pinWidth (probe v) = 1 := by
  have h : Finset.univ.filter (fun x => (probe v x).isSome) = {v} := by
    ext x; by_cases e : x = v <;> simp [probe,e]
  unfold pinWidth; rw [h]; simp

lemma left_true (i x : Fin a) : probe (b := b) (.inl i) (.inl x) = some true ↔ x = i := by
  by_cases h : x = i <;> simp [probe,h]
lemma right_false (j y : Fin b) : probe (a := a) (.inr j) (.inr y) = some false ↔ y = j := by
  by_cases h : y = j <;> simp [probe,h]

lemma read_row (D E : Board a b) (i : Fin a) (j : Fin b)
    (eq : report D (probe (.inl i)) = report E (probe (.inl i))) : (i,j) ∈ D ↔ (i,j) ∈ E := by
  classical
  have hfeas (A : Board a b) : feasible A (probe (.inl i)) := by simp [feasible,probe]
  rw [report_eq,report_eq,ite_eq_left (hfeas D),ite_eq_left (hfeas E)] at eq
  have e := congrArg Prod.fst (Option.some.inj eq)
  change lower D (probe (.inl i)) = lower E (probe (.inl i)) at e
  have mem (A : Board a b) : Sum.inr j ∈ lower A (probe (.inl i)) ↔ (i,j) ∉ A := by
    rw [lower_right]; simp [left_true,show probe (b := b) (.inl i) (.inr j) = none by simp [probe]]
  exact not_iff_not.mp ((mem D).symm.trans (e ▸ mem E))

lemma read_col (D E : Board a b) (i : Fin a) (j : Fin b)
    (eq : report D (probe (.inr j)) = report E (probe (.inr j))) : (i,j) ∈ D ↔ (i,j) ∈ E := by
  classical
  have hfeas (A : Board a b) : feasible A (probe (.inr j)) := by simp [feasible,probe]
  rw [report_eq,report_eq,ite_eq_left (hfeas D),ite_eq_left (hfeas E)] at eq
  have e := congrArg Prod.snd (Option.some.inj eq)
  change upper D (probe (.inr j)) = upper E (probe (.inr j)) at e
  have mem (A : Board a b) : Sum.inl i ∈ upper A (probe (.inr j)) ↔ (i,j) ∈ A := by
    rw [upper_left]; simp [right_false,show probe (a := a) (.inr j) (.inl i) = none by simp [probe]]
  exact (mem D).symm.trans (e ▸ mem E)

lemma covering_probes (H : Board a b) : ∃ q : Fin (matchingNum H) → Pin a b,
    (∀ i, pinWidth (q i) ≤ 1) ∧ Separates report (fun D => D ⊆ H) q := by
  classical
  obtain ⟨C,hcovers,hsize⟩ := get_cover H
  obtain ⟨e⟩ : Nonempty (C ↪ Fin (matchingNum H)) := Function.Embedding.nonempty_of_card_le (by simpa using hsize)
  let q := fun i : Fin (matchingNum H) => if h : ∃ v : C, e v = i then probe (Classical.choose h).val else fun _ => none
  have atV (v : C) : q (e v) = probe v.val := by
    have h : ∃ w, e w = e v := ⟨v,rfl⟩
    simp only [q,dite_eq_left h,e.injective (Classical.choose_spec h)]
  refine ⟨q,?_,?_⟩
  · intro i; unfold q; split
    · exact (probe_width _).le
    · simp [pinWidth]
  · intro D hD E hE agrees; ext ⟨i,j⟩
    by_cases h : (i,j) ∈ H
    · rcases hcovers i j h with hi | hj
      · exact read_row D E i j (by simpa only [atV] using agrees (e ⟨Sum.inl i,hi⟩))
      · exact read_col D E i j (by simpa only [atV] using agrees (e ⟨Sum.inr j,hj⟩))
    · exact ⟨fun hd => (h (hD hd)).elim,fun he => (h (hE he)).elim⟩

lemma width_zero_const (D E : Board a b) (u : Pin a b) (hw : pinWidth u ≤ 0) : report D u = report E u := by
  have hem : Finset.univ.filter (fun v => (u v).isSome) = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hw)
  have hu (v : Site a b) : u v = none := by
    cases e : u v with
    | none => rfl
    | some t =>
      have hv : v ∈ Finset.univ.filter (fun s => (u s).isSome) := by simp [e]
      rw [hem] at hv; contradiction
  apply report_congr <;> simp [rowOK,colOK,hu]

lemma board_game (H : Board a b) (w k z n : Nat) :
    Flat (S := Fin n) (fun u => pinWidth u ≤ w) report (k+1) (fun D => D ⊆ H) z n ↔
    H = ∅ ∨ 0 < w ∧ good k (matchingNum H) z n := by
  classical
  rw [flat_iff_win,good_eq_budget]
  constructor
  · intro win
    by_cases he : H = ∅
    · exact Or.inl he
    right
    have hw : 0 < w := by
      by_contra! h
      have hh := cannot_separate (S := Fin n) (fun u => pinWidth u ≤ w) report (x := H) (x' := ∅)
        (fun u hu => width_zero_const _ _ u (hu.trans h)) (k+1) (fun D => D ⊆ H) z n
        (Finset.Subset.rfl) (Finset.empty_subset _) win
      exact he hh
    obtain ⟨l,r,hl,hr,sub⟩ := get_matching H
    refine ⟨hw,strategy_budget (S := Fin n) _ report (k+1) _ z n (fun D => D ⊆ H) (codeBoard l r) (code_inj hl) ?_ (coupled hl hr) win⟩
    intro s ⟨i,j⟩ h
    obtain ⟨t,_,rfl,rfl⟩ := in_code.mp h; exact sub t
  · rintro (rfl | ⟨hw,hb⟩)
    · apply known_win
      intro D hD E hE
      exact (Finset.subset_empty.mp hD).trans (Finset.subset_empty.mp hE).symm
    · obtain ⟨q,width,sep⟩ := covering_probes H
      exact budget_strategy _ report _ _ _ _ _ q (fun i => (width i).trans hw) sep le_rfl hb

end PEqualNP.Outside.L_lib_2081

namespace PEqualNP.Outside.L_lib_2081

variable {X Q Y : Type}

def Listed (S : Type) [Fintype S] (A : Q → Prop) (v : X → Q → Y) (r : Nat) (P : X → Prop) (z c : Nat) : Prop :=
  ∃ (f : Questions S Q Y r) (g : Transcript S Y r → X),
    (∀ i j t u, f i j t = some u → A u) ∧
    (∀ i j (s t : Transcript S Y r), (∀ l < i, ∀ b, s l b = t l b) → f i j s = f i j t) ∧
    (∀ t, ((Finset.univ : Finset (Fin r × S)).filter (fun ij => (f ij.1 ij.2 t).isSome)).card ≤ c) ∧
    ∀ x, P x → ∀ t,
      (∀ i j, f i j t = none → t i j = none) →
      (∀ i j u, f i j t = some u → t i j = none ∨ t i j = some (v x u)) →
      ((Finset.univ : Finset (Fin r × S)).filter (fun ij => (f ij.1 ij.2 t).isSome ∧ (t ij.1 ij.2).isNone)).card ≤ z →
      g t = x

lemma listed_iff_flat (S : Type) [Fintype S] (A : Q → Prop) (v : X → Q → Y) (r : Nat) (P : X → Prop) (z c : Nat) :
    Listed S A v r P z c ↔ Flat (S := S) A v r P z c := by
  simp only [Listed, Flat, Legal, calls, losses, Finset.card_filter, Fintype.sum_prod_type, forall_and, and_imp]

lemma desk_answer {a b : Nat} (H : Board a b) (w k z n : Nat) :
    Listed (Fin n) (fun u => pinWidth u ≤ w) report (k+1) (fun D => D ⊆ H) z n ↔
    H = ∅ ∨ 0 < w ∧ good k (matchingNum H) z n :=
  (listed_iff_flat ..).trans (board_game H w k z n)

end PEqualNP.Outside.L_lib_2081

theorem PEqualNP.Outside.L_lib_2081 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let good : Nat → Nat → Nat → Nat → Prop :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Prop)
    (fun m z n => m*(z+1) ≤ n)
    (fun _ prev m z n => ∃ p ≤ n, ∀ h ≤ m,
      let spent := h*(p/m)+(h-(m-(p % m)))
      spent ≤ z → prev h (z-spent) (n-p))
∀ a b w k z n : Nat,
let L := Fin a
let R := Fin b
let Board := Finset (L × R)
let Site := Sum L R
let Mask := Finset Site
let Pin := Site → Option Bool
let Reply := Option (Mask × Mask)
let ans := fun (D : Board) (u : Pin) =>
  let fam := (Finset.univ : Finset Mask).filter (fun W =>
    (∀ v, u v = none ∨ u v = some (decide (v ∈ W))) ∧
    ∀ i j, (i,j) ∉ D → Sum.inl i ∈ W → Sum.inr j ∈ W)
  if fam.Nonempty then some (
    (Finset.univ : Mask).filter (fun v => ∀ W ∈ fam, v ∈ W),
    (Finset.univ : Mask).filter (fun v => ∃ W ∈ fam, v ∈ W))
  else (none : Reply)
let width := fun u : Pin => ((Finset.univ : Mask).filter (fun v => (u v).isSome)).card
∀ H : Board,
let m := H.powerset.sup (fun s =>
  if (s.image Prod.fst).card = s.card ∧ (s.image Prod.snd).card = s.card then s.card else 0)
let Rnd := Fin (k+1)
let Slot := Fin n
let T := Rnd → Slot → Option Reply
let solve := ∃ (f : Rnd → Slot → T → Option Pin) (g : T → Board),
  (∀ i j t u, f i j t = some u → width u ≤ w) ∧
  (∀ i j (s t : T), (∀ earlier : Rnd, earlier < i → ∀ v, s earlier v = t earlier v) → f i j s = f i j t) ∧
  (∀ t : T, ((Finset.univ : Finset (Rnd × Slot)).filter
    (fun ij => (f ij.1 ij.2 t).isSome)).card ≤ n) ∧
  ∀ D ⊆ H, ∀ t : T,
    (∀ i j, f i j t = none → t i j = none) →
    (∀ i j u, f i j t = some u → t i j = none ∨ t i j = some (ans D u)) →
    ((Finset.univ : Finset (Rnd × Slot)).filter
      (fun ij => (f ij.1 ij.2 t).isSome ∧ (t ij.1 ij.2).isNone)).card ≤ z →
    g t = D
solve ↔ H = ∅ ∨ 0 < w ∧ good k m z n) := by
  dsimp only
  intro a b w k z n H
  classical
  have h := PEqualNP.Outside.L_lib_2081.desk_answer H w k z n
  simp only [PEqualNP.Outside.L_lib_2081.Listed, PEqualNP.Outside.L_lib_2081.report,
    PEqualNP.Outside.L_lib_2081.Fits, PEqualNP.Outside.L_lib_2081.pinWidth,
    PEqualNP.Outside.L_lib_2081.good, PEqualNP.Outside.L_lib_2081.spent,
    PEqualNP.Outside.L_lib_2081.matchingNum] at h
  convert! h using 0 <;> congr!
  all_goals first
    | (unfold PEqualNP.Outside.L_lib_2081.Fits; congr! <;> first | rfl | subsingleton)
    | (unfold PEqualNP.Outside.L_lib_2081.points PEqualNP.Outside.L_lib_2081.matched
       congr! <;> first | rfl | subsingleton)
