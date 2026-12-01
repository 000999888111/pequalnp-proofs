import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2113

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

end PEqualNP.Outside.L_lib_2113

namespace PEqualNP.Outside.L_lib_2113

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

end PEqualNP.Outside.L_lib_2113

namespace PEqualNP.Outside.L_lib_2113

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

end PEqualNP.Outside.L_lib_2113

namespace PEqualNP.Outside.L_lib_2113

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

end PEqualNP.Outside.L_lib_2113

namespace PEqualNP.Outside.L_lib_2113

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

end PEqualNP.Outside.L_lib_2113

namespace PEqualNP.Outside.L_lib_2113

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

end PEqualNP.Outside.L_lib_2113

namespace PEqualNP.Outside.L_lib_2113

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

end PEqualNP.Outside.L_lib_2113

namespace PEqualNP.Outside.L_lib_2113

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

end PEqualNP.Outside.L_lib_2113

namespace PEqualNP.Outside.L_lib_2113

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

end PEqualNP.Outside.L_lib_2113

namespace PEqualNP.Outside.L_lib_2113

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

end PEqualNP.Outside.L_lib_2113

namespace PEqualNP.Outside.L_lib_2113

/-! ## The abstract game with wrong answers (lies) as well as missing answers.
A candidate x stays possible together with the number of lies it still allows: P : X → Nat → Prop. -/

variable {S X Q Y : Type} [Fintype S]

/-- answers that came back but differ from the true reply for x -/
noncomputable def wrongs (v : Q → Y) (q : S → Option Q) (y : S → Option Y) : Nat := by
  classical
  exact (Finset.univ.filter fun j => (y j).isSome ∧ ∃ u, q j = some u ∧ y j ≠ some (v u)).card

def Asked (q : S → Option Q) (y : S → Option Y) : Prop := ∀ j, q j = none → y j = none

def FlatE (A : Q → Prop) (v : X → Q → Y) (r : Nat) (P : X → Nat → Prop) (z c : Nat) : Prop :=
  ∃ (f : Questions S Q Y r) (g : Transcript S Y r → X),
    (∀ i j t u, f i j t = some u → A u) ∧
    (∀ i j (s t : Transcript S Y r), (∀ l < i, ∀ b, s l b = t l b) → f i j s = f i j t) ∧
    (∀ t, (∑ i, calls (fun j => f i j t)) ≤ c) ∧
    ∀ x e, P x e → ∀ t, (∀ i, Asked (fun j => f i j t) (t i)) →
      (∑ i, wrongs (v x) (fun j => f i j t) (t i)) ≤ e →
      (∑ i, losses (fun j => f i j t) (t i)) ≤ z → g t = x

/-- after answers y to the questions q (legal: only asked slots answered, losses within z), candidate x with budget e
continues with budget e - (its lies), provided its lies fit -/
def after (v : X → Q → Y) (P : X → Nat → Prop) (q : S → Option Q) (y : S → Option Y) (z : Nat) : X → Nat → Prop :=
  fun x e' => Asked q y ∧ losses q y ≤ z ∧ ∃ e, P x e ∧ wrongs (v x) q y ≤ e ∧ e' = e - wrongs (v x) q y

def WinE (S : Type) [Fintype S] (A : Q → Prop) (v : X → Q → Y) :
    Nat → (X → Nat → Prop) → Nat → Nat → Prop
  | 0, P, _, _ => ∃ out, ∀ x e, P x e → out = x
  | k+1, P, z, c => ∃ q : S → Option Q,
    (∀ j u, q j = some u → A u) ∧ calls q ≤ c ∧ ∀ y : S → Option Y,
    WinE S A v k (after v P q y z) (z - losses q y) (c - calls q)

end PEqualNP.Outside.L_lib_2113

namespace PEqualNP.Outside.L_lib_2113

variable {S X Q Y : Type} [Fintype S]

lemma flat_iff_winE (A : Q → Prop) (v : X → Q → Y) (r : Nat) (P : X → Nat → Prop) (z c : Nat) :
    FlatE (S := S) A v r P z c ↔ WinE S A v r P z c := by
  classical
  induction r generalizing P z c with
  | zero =>
    constructor
    · rintro ⟨f,g,_,_,_,ok⟩
      let t : Transcript S Y 0 := fun _ _ => none
      exact ⟨g t, fun x e hx => ok x e hx t (fun i => Fin.elim0 i) (by simp) (by simp)⟩
    · rintro ⟨g,hg⟩
      refine ⟨fun _ _ _ => none, fun _ => g, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun _ => by simp, fun x e hx _ _ _ _ => hg x e hx⟩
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
        · rintro x e' ⟨hy,hz,e,hx,hw,rfl⟩ t ht hwe he
          apply ok x e hx (prepend y t)
          · intro i
            refine Fin.cases ?_ (fun j => ?_) i
            · simpa only [first, prepend, Fin.cases_zero] using hy
            · simpa only [prepend, Fin.cases_succ] using ht j
          · rw [Fin.sum_univ_succ, first]
            have h1 : (∑ j : Fin r, wrongs (v x) (fun s => f j.succ s (prepend y t)) (t j)) ≤ e - wrongs (v x) q y := hwe
            change wrongs (v x) q y + (∑ j : Fin r, wrongs (v x) (fun s => f j.succ s (prepend y t)) (t j)) ≤ e
            omega
          · rw [Fin.sum_univ_succ, first]
            have h1 : (∑ j : Fin r, losses (fun s => f j.succ s (prepend y t)) (t j)) ≤ z - losses q y := he
            change losses q y + (∑ j : Fin r, losses (fun s => f j.succ s (prepend y t)) (t j)) ≤ z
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
      · intro x e hx t ht hwe he
        rw [Fin.sum_univ_succ] at hwe he
        change losses q (t 0) + (∑ i : Fin r, losses (fun j => fs (t 0) i j (rest t)) (rest t i)) ≤ z at he
        change wrongs (v x) q (t 0) + (∑ i : Fin r, wrongs (v x) (fun j => fs (t 0) i j (rest t)) (rest t i)) ≤ e at hwe
        exact (hs (t 0)).2.2.2 x (e - wrongs (v x) q (t 0))
          ⟨ht 0, by omega, e, hx, by omega, rfl⟩ (rest t) (fun i => ht i.succ) (by omega) (by omega)

end PEqualNP.Outside.L_lib_2113

namespace PEqualNP.Outside.L_lib_2113

/-- the balance recurrence of L-lib-2113 (same as in the upper-bound file) -/
def W (m : ℕ) : ℕ → (Fin m → ℕ) → ℕ → ℕ → ℕ → Prop
  | 0, g, E, _, _ => ∀ i, E < g i
  | k + 1, g, E, Z, cap => ∃ r : Fin m → ℕ, (∑ i, r i) ≤ cap ∧
      ∀ l v : Fin m → ℕ, (∀ i, l i ≤ r i ∧ v i ≤ r i - l i ∧ 2 * v i ≤ g i + (r i - l i)) →
        (∑ i, l i) ≤ Z → (∑ i, v i) ≤ E →
        W m k (fun i => g i + (r i - l i) - 2 * v i) (E - ∑ i, v i) (Z - ∑ i, l i) (cap - ∑ i, r i)

lemma W_mono_cap {m : ℕ} : ∀ (k : ℕ) (g : Fin m → ℕ) (E Z c c' : ℕ), W m k g E Z c → c ≤ c' → W m k g E Z c'
  | 0, g, E, Z, c, c', hw, _ => hw
  | k + 1, g, E, Z, c, c', hw, hc => by
    obtain ⟨r, hr, cont⟩ := hw
    exact ⟨r, le_trans hr hc, fun l v h1 h2 h3 =>
      W_mono_cap k _ _ _ _ _ (cont l v h1 h2 h3) (Nat.sub_le_sub_right hc _)⟩

/-- extra lies charged to code s against the base code: the balances of the coordinates where s differs -/
def cost {m : ℕ} (base s : Fin m → Bool) (g : Fin m → ℕ) : ℕ :=
  ∑ i, if s i = base i then 0 else g i

/-- the lies the adversary's answers charge to code s in one round -/
def charged {m : ℕ} (base s : Fin m → Bool) (A v : Fin m → ℕ) : ℕ :=
  ∑ i, if s i = base i then v i else A i - v i

/-- accounting identity: cost + charged = (sum of lies) + new cost, when v i <= A i and 2 v i <= g i + A i -/
lemma cost_charged {m : ℕ} (base s : Fin m → Bool) (g A v : Fin m → ℕ)
    (hv : ∀ i, v i ≤ A i ∧ 2 * v i ≤ g i + A i) :
    cost base s g + charged base s A v = (∑ i, v i) + cost base s (fun i => g i + A i - 2 * v i) := by
  unfold cost charged
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have := hv i
  by_cases h : s i = base i <;> simp [h] <;> omega

end PEqualNP.Outside.L_lib_2113

namespace PEqualNP.Outside.L_lib_2113

variable {S X Q Y : Type} [Fintype S]

lemma cost_base {m : ℕ} (base : Fin m → Bool) (g : Fin m → ℕ) : cost base base g = 0 := by
  simp [cost]

lemma cost_flip {m : ℕ} (base : Fin m → Bool) (g : Fin m → ℕ) (i : Fin m) :
    cost base (Function.update base i (!base i)) g = g i := by
  classical
  unfold cost
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [Function.update_of_ne hk]
  · simp

/-- Lower bound core (lies and erasures): a winning round-by-round game on codes whose queries each read at most one
bit forces the balance recurrence. Candidates: every code s with every budget e <= E - cost s. -/
lemma strategy_W (A : Q → Prop) (v : X → Q → Y) {m : ℕ} (enc : (Fin m → Bool) → X)
    (inj : Function.Injective enc) (loc : LocalReads v enc) :
    ∀ (r : ℕ) (P : X → ℕ → Prop) (base : Fin m → Bool) (g : Fin m → ℕ) (E z c : ℕ),
    (∀ s e, cost base s g + e ≤ E → P (enc s) e) →
    WinE S A v r P z c → W m r g E z c := by
  classical
  intro r
  induction r with
  | zero =>
    intro P base g E z c hp win i
    obtain ⟨out, H⟩ := win
    by_contra hle
    push_neg at hle
    have h1 := H _ _ (hp base 0 (by simp [cost_base]))
    have h2 := H _ _ (hp (Function.update base i (!base i)) 0 (by rw [cost_flip]; omega))
    have := congrFun (inj (h1.symm.trans h2)) i
    simp at this
  | succ k ih =>
    intro P base g E z c hp win
    obtain ⟨q, hq, hc, cont⟩ := win
    choose d hd using loc
    let sel : S → Option (Fin m) := fun j => (q j).bind d
    let Qs : Fin m → Finset S := fun i => Finset.univ.filter (fun j => sel j = some i)
    let ρ : Fin m → ℕ := fun i => (Qs i).card
    have hsum : (∑ i, ρ i) ≤ calls q := by
      have : (∑ i, freq sel i) = calls sel := freq_total sel
      have hcs : calls sel ≤ calls q := by
        apply Finset.card_le_card
        intro j hj
        have hs := (Finset.mem_filter.mp hj).2
        apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _, ?_⟩
        cases e : q j with
        | none => simp [sel, e] at hs
        | some u => rfl
      have hf : (∑ i, ρ i) = ∑ i, freq sel i := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [ρ, Qs, freq]; congr 1; ext j; simp
      omega
    refine ⟨ρ, le_trans hsum hc, fun l vv hlv hl hvE => ?_⟩
    -- erase l i of coordinate i's slots, answer vv i of the rest against the base
    have hL : ∀ i, ∃ L ⊆ Qs i, L.card = l i := fun i => Finset.exists_subset_card_eq (hlv i).1
    choose L hLsub hLcard using hL
    have hV : ∀ i, ∃ V ⊆ Qs i \ L i, V.card = vv i := fun i => by
      apply Finset.exists_subset_card_eq
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hLsub i), hLcard i]; exact (hlv i).2.1
    choose V hVsub hVcard using hV
    let flip : Fin m → Fin m → Bool := fun i => Function.update base i (!base i)
    let y : S → Option Y := fun j =>
      match sel j with
      | none => (q j).map (v (enc base))
      | some i => if j ∈ L i then none else if j ∈ V i then (q j).map (v (enc (flip i))) else (q j).map (v (enc base))
    have ysome : ∀ j i, sel j = some i → y j = if j ∈ L i then none else if j ∈ V i then (q j).map (v (enc (flip i))) else (q j).map (v (enc base)) := by
      intro j i e; simp only [y]; rw [e]
    have ynone : ∀ j, sel j = none → y j = (q j).map (v (enc base)) := by
      intro j e; simp only [y]; rw [e]
    have selq : ∀ j i, sel j = some i → ∃ u, q j = some u ∧ d u = some i := by
      intro j i e
      cases hq : q j with
      | none => simp [sel, hq] at e
      | some u => exact ⟨u, rfl, by simpa [sel, hq] using e⟩
    have memQs : ∀ i j, j ∈ Qs i ↔ sel j = some i := fun i j => by simp [Qs]
    -- the erased slots are exactly the union of the L i
    have hloss : losses q y = ∑ i, l i := by
      have hset : (Finset.univ.filter fun j => (q j).isSome ∧ (y j).isNone) = Finset.univ.biUnion L := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · rintro ⟨hs, hn⟩
          cases e : sel j with
          | none =>
            rw [ynone j e] at hn
            cases hq : q j <;> simp_all
          | some i =>
            refine ⟨i, ?_⟩
            by_contra hj
            rw [ysome j i e, if_neg hj] at hn
            obtain ⟨u, hu, _⟩ := selq j i e
            split_ifs at hn <;> simp_all
        · rintro ⟨i, hi⟩
          have e : sel j = some i := (memQs i j).1 (hLsub i hi)
          obtain ⟨u, hu, _⟩ := selq j i e
          rw [ysome j i e, if_pos hi]; simp [hu]
      have hdisj : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint L := by
        intro i _ k _ hik
        rw [Function.onFun, Finset.disjoint_left]
        intro j h1 h2
        have := ((memQs i j).1 (hLsub i h1)).symm.trans ((memQs k j).1 (hLsub k h2))
        exact hik (Option.some.inj this)
      unfold losses; rw [hset, Finset.card_biUnion hdisj]
      exact Finset.sum_congr rfl (fun i _ => hLcard i)
    have hcalls : (∑ i, ρ i) ≤ calls q := by
      have : (∑ i, freq sel i) = calls sel := freq_total sel
      have hcs : calls sel ≤ calls q := by
        apply Finset.card_le_card
        intro j hj
        have hs := (Finset.mem_filter.mp hj).2
        apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _, ?_⟩
        cases e : q j with
        | none => simp [sel, e] at hs
        | some u => rfl
      have hf : (∑ i, ρ i) = ∑ i, freq sel i := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [ρ, Qs, freq]; congr 1; ext j; simp
      omega
    -- lies charged to code s
    have hwr : ∀ s' : Fin m → Bool, wrongs (v (enc s')) q y ≤ charged base s' (fun i => ρ i - l i) vv := by
      intro s'
      let T : Fin m → Finset S := fun i => if s' i = base i then V i else (Qs i \ L i) \ V i
      have hsub : (Finset.univ.filter fun j => (y j).isSome ∧ ∃ u, q j = some u ∧ y j ≠ some (v (enc s') u)) ⊆
          Finset.univ.biUnion T := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        obtain ⟨hs, u, hu, hne⟩ := hj
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        cases e : sel j with
        | none =>
          exfalso
          have hdu : d u = none := by simpa [sel, hu] using e
          apply hne
          rw [ynone j e, hu]; simp only [Option.map_some]
          congr 1; exact hd u base s' (fun i h => by simp [hdu] at h)
        | some i =>
          refine ⟨i, ?_⟩
          obtain ⟨u', hu', hdi⟩ := selq j i e
          rw [hu] at hu'; cases hu'
          have hjQ : j ∈ Qs i := (memQs i j).2 e
          rw [ysome j i e] at hs hne
          by_cases hL : j ∈ L i
          · simp [hL] at hs
          rw [if_neg hL] at hs hne
          by_cases hV : j ∈ V i
          · rw [if_pos hV, hu] at hne
            simp only [T]
            by_cases hb : s' i = base i
            · rw [if_pos hb]; exact hV
            · exfalso; apply hne; simp only [Option.map_some]
              congr 1
              apply hd u
              intro k hk; rw [hdi] at hk; cases hk
              simp only [flip, Function.update_self]
              cases h1 : s' i <;> cases h2 : base i <;> simp_all
          · rw [if_neg hV, hu] at hne
            simp only [T]
            by_cases hb : s' i = base i
            · exfalso; apply hne; simp only [Option.map_some]
              congr 1; apply hd u
              intro k hk; rw [hdi] at hk; cases hk; exact hb.symm
            · rw [if_neg hb]; simp [hjQ, hL, hV]
      unfold wrongs
      refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le (le_of_eq ?_))
      unfold charged
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [T]
      by_cases hb : s' i = base i
      · rw [if_pos hb, if_pos hb, hVcard i]
      · rw [if_neg hb, if_neg hb, Finset.card_sdiff, Finset.inter_eq_left.mpr (hVsub i), hVcard i,
          Finset.card_sdiff, Finset.inter_eq_left.mpr (hLsub i), hLcard i]
    have hAsk : Asked q y := by
      intro j hq
      cases e : sel j with
      | none => rw [ynone j e, hq]; rfl
      | some i => obtain ⟨u, hu, _⟩ := selq j i e; rw [hq] at hu; cases hu
    have hv2 : ∀ i, vv i ≤ ρ i - l i ∧ 2 * vv i ≤ g i + (ρ i - l i) := fun i => ⟨(hlv i).2.1, (hlv i).2.2⟩
    have hnext := ih (after v P q y z) base (fun i => g i + (ρ i - l i) - 2 * vv i) (E - ∑ i, vv i)
      (z - losses q y) (c - calls q) ?_ (cont y)
    · rw [hloss] at hnext
      exact W_mono_cap k _ _ _ _ _ hnext (Nat.sub_le_sub_left hcalls c)
    · intro s' e' hce
      have hid := cost_charged base s' g (fun i => ρ i - l i) vv hv2
      have hw := hwr s'
      refine ⟨hAsk, by rw [hloss]; exact hl, e' + wrongs (v (enc s')) q y, hp s' _ ?_, by omega, by omega⟩
      omega

end PEqualNP.Outside.L_lib_2113

namespace PEqualNP.Outside.L_lib_2113

lemma flatE_flat {S X Q Y : Type} [Fintype S] (A : Q → Prop) (v : X → Q → Y) (r : ℕ) (P : X → ℕ → Prop) (z c : ℕ)
    (hF : FlatE (S := S) A v r P z c) : Flat (S := S) A v r (fun x => P x 0) z c := by
  classical
  obtain ⟨f, g, hA, hc, hcalls, hok⟩ := hF
  refine ⟨f, g, hA, hc, hcalls, fun x hx t hleg hz => hok x 0 hx t (fun i => (hleg i).1) ?_ hz⟩
  apply le_of_eq
  refine Finset.sum_eq_zero (fun i _ => ?_)
  unfold wrongs
  refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
  rintro j - ⟨hs, u, hu, hne⟩
  rcases (hleg i).2 j u hu with h | h
  · rw [h] at hs; simp at hs
  · exact hne h

variable {a b : ℕ}

lemma cost_zero {m : ℕ} (base s : Fin m → Bool) : cost base s (fun _ => 0) = 0 := by
  simp [cost]

lemma lower_board (H : Board a b) (w z rounds e n : ℕ)
    (hF : FlatE (S := Fin n) (fun u => pinWidth u ≤ w) report rounds (fun D e' => D ⊆ H ∧ e' ≤ e) z n) :
    H = ∅ ∨ 0 < w ∧ W (matchingNum H) rounds (fun _ => 0) e z n := by
  classical
  by_cases he : H = ∅
  · exact Or.inl he
  right
  have hw : 0 < w := by
    by_contra! h
    have win := (flat_iff_win (S := Fin n) _ _ _ _ _ _).mp (flatE_flat _ _ _ _ _ _ hF)
    have hh := cannot_separate (S := Fin n) (fun u => pinWidth u ≤ w) report (x := H) (x' := ∅)
      (fun u hu => width_zero_const _ _ u (hu.trans h)) rounds _ z n
      ⟨Finset.Subset.rfl, Nat.zero_le _⟩ ⟨Finset.empty_subset _, Nat.zero_le _⟩ win
    exact he hh
  obtain ⟨lm, rm, hl, hr, sub⟩ := get_matching H
  refine ⟨hw, ?_⟩
  have win := (flat_iff_winE (S := Fin n) _ _ _ _ _ _).mp hF
  refine strategy_W (S := Fin n) (fun u => pinWidth u ≤ w) report (codeBoard lm rm) (code_inj hl) (coupled hl hr)
    rounds _ (fun _ => false) (fun _ => 0) e z n ?_ win
  intro s e' hse
  rw [cost_zero] at hse
  refine ⟨?_, by omega⟩
  intro ⟨i, j⟩ h
  obtain ⟨t, _, rfl, rfl⟩ := in_code.mp h
  exact sub t

end PEqualNP.Outside.L_lib_2113


namespace PEqualNP.Outside.L_lib_2113_aux

open scoped Classical

section ImplicationBoard

variable {a b : ℕ}

abbrev L (a : ℕ) := Fin a
abbrev R (b : ℕ) := Fin b
abbrev Board (a b : ℕ) := Finset (L a × R b)
abbrev Site (a b : ℕ) := Sum (L a) (R b)
abbrev Mask (a b : ℕ) := Finset (Site a b)
abbrev Pin (a b : ℕ) := Site a b → Option Bool
abbrev Reply (a b : ℕ) := Option (Mask a b × Mask a b)

def ans (D : Board a b) (u : Pin a b) : Reply a b :=
  let fam := (Finset.univ : Finset (Mask a b)).filter (fun W =>
    (∀ v, u v = none ∨ u v = some (decide (v ∈ W))) ∧
    ∀ i j, (i, j) ∉ D → Sum.inl i ∈ W → Sum.inr j ∈ W)
  if fam.Nonempty then some (
    (Finset.univ : Mask a b).filter (fun v => ∀ W ∈ fam, v ∈ W),
    (Finset.univ : Mask a b).filter (fun v => ∃ W ∈ fam, v ∈ W))
  else none

def width (u : Pin a b) : ℕ :=
  ((Finset.univ : Mask a b).filter (fun v => (u v).isSome)).card

def isMatching (s : Board a b) : Prop :=
  (s.image Prod.fst).card = s.card ∧ (s.image Prod.snd).card = s.card

instance instDecidableIsMatching (s : Board a b) : Decidable (isMatching s) := by
  unfold isMatching; infer_instance

def maxMatching (H : Board a b) : ℕ :=
  H.powerset.sup (fun s => if isMatching s then s.card else 0)

def isVertexCover (H : Board a b) (CL : Finset (L a)) (CR : Finset (R b)) : Prop :=
  ∀ e ∈ H, e.1 ∈ CL ∨ e.2 ∈ CR

lemma matching_card_le_cover {H : Board a b} {s : Board a b} (hs : s ⊆ H) (hm : isMatching s)
    {CL : Finset (L a)} {CR : Finset (R b)} (hc : isVertexCover H CL CR) :
    s.card ≤ CL.card + CR.card := by
  let sL := s.filter (fun e => e.1 ∈ CL)
  let sR := s.filter (fun e => e.1 ∉ CL)
  have hdisj : Disjoint sL sR := by
    rw [Finset.disjoint_left]; intro e he1 he2
    exact (Finset.mem_filter.mp he2).2 (Finset.mem_filter.mp he1).2
  have hunion : sL ∪ sR = s := by
    ext e; simp only [Finset.mem_union, sL, sR, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases h1 : e.1 ∈ CL
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, h1⟩
  have hcard : s.card = sL.card + sR.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hinj1 : Set.InjOn Prod.fst (s : Set (L a × R b)) :=
    Finset.injOn_of_card_image_eq hm.1
  have hinj2 : Set.InjOn Prod.snd (s : Set (L a × R b)) :=
    Finset.injOn_of_card_image_eq hm.2
  have h1 : sL.card ≤ CL.card := by
    have hsub : sL.image Prod.fst ⊆ CL := by
      intro i hi; rcases Finset.mem_image.mp hi with ⟨e, he, rfl⟩
      exact (Finset.mem_filter.mp he).2
    have heq : (sL.image Prod.fst).card = sL.card :=
      Finset.card_image_of_injOn (hinj1.mono (by intro e he; exact (Finset.mem_filter.mp he).1))
    rw [← heq]; exact Finset.card_le_card hsub
  have h2 : sR.card ≤ CR.card := by
    have hsub : sR.image Prod.snd ⊆ CR := by
      intro j hj; rcases Finset.mem_image.mp hj with ⟨e, he, rfl⟩
      have he1 := Finset.mem_filter.mp he
      rcases hc e (hs he1.1) with hL | hR
      · exact absurd hL he1.2
      · exact hR
    have heq : (sR.image Prod.snd).card = sR.card :=
      Finset.card_image_of_injOn (hinj2.mono (by intro e he; exact (Finset.mem_filter.mp he).1))
    rw [← heq]; exact Finset.card_le_card hsub
  omega

lemma exists_max_matching (H : Board a b) :
    ∃ s ⊆ H, isMatching s ∧ s.card = maxMatching H := by
  have hne : H.powerset.Nonempty := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset H)⟩
  obtain ⟨s, hs, hmax⟩ := Finset.exists_mem_eq_sup H.powerset hne
    (fun s => if isMatching s then s.card else 0)
  by_cases hm : isMatching s
  · exact ⟨s, Finset.mem_powerset.mp hs, hm, by simpa [maxMatching, hm] using hmax.symm⟩
  · have hzero : maxMatching H = 0 := by
      dsimp only [maxMatching]; rw [hmax, if_neg hm]
    exact ⟨∅, Finset.empty_subset H, by simp [isMatching], by simp [hzero]⟩

lemma konig_vertex_cover (H : Board a b) :
    ∃ (CL : Finset (L a)) (CR : Finset (R b)),
      isVertexCover H CL CR ∧ CL.card + CR.card = maxMatching H := by
  classical
  let covers : Finset (Finset (L a) × Finset (R b)) :=
    Finset.univ.filter (fun p => isVertexCover H p.1 p.2)
  have hne : covers.Nonempty := by
    refine ⟨(Finset.univ, ∅), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e _ => Or.inl (Finset.mem_univ _)⟩⟩
  obtain ⟨⟨CL, CR⟩, hmem, hmin⟩ := Finset.exists_min_image covers (fun p => p.1.card + p.2.card) hne
  have hcov : isVertexCover H CL CR := (Finset.mem_filter.mp hmem).2
  have hhall1 : ∀ s : Finset ↥CL, s.card ≤ (s.biUnion (fun i : ↥CL => (Finset.univ \ CR).filter (fun j => (i.1, j) ∈ H))).card := by
    intro s
    let A : Finset (L a) := s.image Subtype.val
    have hA : A ⊆ CL := fun x hx => by rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact i.2
    have hAc : A.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
    let N := s.biUnion (fun i : ↥CL => (Finset.univ \ CR).filter (fun j => (i.1, j) ∈ H))
    have hcov' : isVertexCover H (CL \ A) (CR ∪ N) := by
      intro e he
      rcases hcov e he with hL | hR
      · by_cases heA : e.1 ∈ A
        · right
          by_cases heCR : e.2 ∈ CR
          · exact Finset.mem_union_left N heCR
          · apply Finset.mem_union_right
            rcases Finset.mem_image.mp heA with ⟨i, hi, heq⟩
            exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, heCR⟩, heq.symm ▸ he⟩⟩
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨hL, heA⟩)
      · exact Or.inr (Finset.mem_union_left N hR)
    have hmem' : (CL \ A, CR ∪ N) ∈ covers := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcov'⟩
    have hle := hmin (CL \ A, CR ∪ N) hmem'
    dsimp only at hle
    have h1 : (CL \ A).card = CL.card - A.card := Finset.card_sdiff_of_subset hA
    have h2 : (CR ∪ N).card ≤ CR.card + N.card := Finset.card_union_le CR N
    have h3 : A.card ≤ CL.card := Finset.card_le_card hA
    change s.card ≤ N.card; omega
  obtain ⟨f1, hf1_inj, hf1_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective
      (t := fun i : ↥CL => (Finset.univ \ CR).filter (fun j => (i.1, j) ∈ H))).mp hhall1
  have hhall2 : ∀ s : Finset ↥CR, s.card ≤ (s.biUnion (fun j : ↥CR => (Finset.univ \ CL).filter (fun i => (i, j.1) ∈ H))).card := by
    intro s
    let B : Finset (R b) := s.image Subtype.val
    have hB : B ⊆ CR := fun y hy => by rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩; exact j.2
    have hBc : B.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
    let N := s.biUnion (fun j : ↥CR => (Finset.univ \ CL).filter (fun i => (i, j.1) ∈ H))
    have hcov' : isVertexCover H (CL ∪ N) (CR \ B) := by
      intro e he
      rcases hcov e he with hL | hR
      · exact Or.inl (Finset.mem_union_left N hL)
      · by_cases heB : e.2 ∈ B
        · left
          by_cases heCL : e.1 ∈ CL
          · exact Finset.mem_union_left N heCL
          · apply Finset.mem_union_right
            rcases Finset.mem_image.mp heB with ⟨j, hj, heq⟩
            exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, heCL⟩, heq.symm ▸ he⟩⟩
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨hR, heB⟩)
    have hmem' : (CL ∪ N, CR \ B) ∈ covers := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcov'⟩
    have hle := hmin (CL ∪ N, CR \ B) hmem'
    dsimp only at hle
    have h1 : (CR \ B).card = CR.card - B.card := Finset.card_sdiff_of_subset hB
    have h2 : (CL ∪ N).card ≤ CL.card + N.card := Finset.card_union_le CL N
    have h3 : B.card ≤ CR.card := Finset.card_le_card hB
    change s.card ≤ N.card; omega
  obtain ⟨f2, hf2_inj, hf2_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective
      (t := fun j : ↥CR => (Finset.univ \ CL).filter (fun i => (i, j.1) ∈ H))).mp hhall2
  let M1 : Board a b := CL.attach.image (fun i => (i.1, f1 i))
  let M2 : Board a b := CR.attach.image (fun j => (f2 j, j.1))
  let M : Board a b := M1 ∪ M2
  have hM1_sub : M1 ⊆ H := by
    intro e he; rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    exact (Finset.mem_filter.mp (hf1_mem i)).2
  have hM2_sub : M2 ⊆ H := by
    intro e he; rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
    exact (Finset.mem_filter.mp (hf2_mem j)).2
  have hM_sub : M ⊆ H := Finset.union_subset hM1_sub hM2_sub
  have hM1_card : M1.card = CL.card := by
    rw [Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Prod.fst h)),
      Finset.card_attach]
  have hM2_card : M2.card = CR.card := by
    rw [Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Prod.snd h)),
      Finset.card_attach]
  have hdisj : Disjoint M1 M2 := by
    rw [Finset.disjoint_left]; intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨j, _, heq⟩
    have hf2L : f2 j ∉ CL := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hf2_mem j)).1).2
    have hfst : f2 j = i.1 := congrArg Prod.fst heq
    exact hf2L (hfst ▸ i.2)
  have hM_card : M.card = CL.card + CR.card := by
    rw [Finset.card_union_of_disjoint hdisj, hM1_card, hM2_card]
  have hM_match : isMatching M := by
    constructor
    · apply Finset.card_image_of_injOn
      intro e1 he1 e2 he2 hfst
      rcases Finset.mem_union.mp he1 with h1 | h1 <;> rcases Finset.mem_union.mp he2 with h2 | h2
      · rcases Finset.mem_image.mp h1 with ⟨i1, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨i2, _, rfl⟩
        have : i1 = i2 := Subtype.ext hfst
        rw [this]
      · rcases Finset.mem_image.mp h1 with ⟨i1, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨j2, _, rfl⟩
        dsimp only at hfst
        have hf2L : f2 j2 ∉ CL := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hf2_mem j2)).1).2
        exact absurd (hfst ▸ i1.2) hf2L
      · rcases Finset.mem_image.mp h1 with ⟨j1, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨i2, _, rfl⟩
        dsimp only at hfst
        have hf2L : f2 j1 ∉ CL := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hf2_mem j1)).1).2
        exact absurd (hfst.symm ▸ i2.2) hf2L
      · rcases Finset.mem_image.mp h1 with ⟨j1, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨j2, _, rfl⟩
        have : j1 = j2 := hf2_inj hfst
        rw [this]
    · apply Finset.card_image_of_injOn
      intro e1 he1 e2 he2 hsnd
      rcases Finset.mem_union.mp he1 with h1 | h1 <;> rcases Finset.mem_union.mp he2 with h2 | h2
      · rcases Finset.mem_image.mp h1 with ⟨i1, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨i2, _, rfl⟩
        have : i1 = i2 := hf1_inj hsnd
        rw [this]
      · rcases Finset.mem_image.mp h1 with ⟨i1, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨j2, _, rfl⟩
        dsimp only at hsnd
        have hf1R : f1 i1 ∉ CR := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hf1_mem i1)).1).2
        exact absurd (hsnd.symm ▸ j2.2) hf1R
      · rcases Finset.mem_image.mp h1 with ⟨j1, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨i2, _, rfl⟩
        dsimp only at hsnd
        have hf1R : f1 i2 ∉ CR := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hf1_mem i2)).1).2
        exact absurd (hsnd ▸ j1.2) hf1R
      · rcases Finset.mem_image.mp h1 with ⟨j1, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨j2, _, rfl⟩
        have : j1 = j2 := Subtype.ext hsnd
        rw [this]
  have hle1 : CL.card + CR.card ≤ maxMatching H := by
    rw [← hM_card]
    have hmemM : M ∈ H.powerset := Finset.mem_powerset.mpr hM_sub
    have hsup : (if isMatching M then M.card else 0) ≤ maxMatching H :=
      Finset.le_sup (f := fun s : Board a b => if isMatching s then s.card else 0) hmemM
    simpa [hM_match] using hsup
  obtain ⟨s, hs, hsm, hsc⟩ := exists_max_matching H
  have hle2 : maxMatching H ≤ CL.card + CR.card := by
    rw [← hsc]; exact matching_card_le_cover hs hsm hcov
  exact ⟨CL, CR, hcov, le_antisymm hle1 hle2⟩

def leftPin (i : L a) : Pin a b := fun v => if v = Sum.inl i then some true else none

def rightPin (j : R b) : Pin a b := fun v => if v = Sum.inr j then some false else none

lemma width_leftPin (i : L a) : width (leftPin (b := b) i) = 1 := by
  dsimp only [width, leftPin]
  have hEq : (Finset.univ : Mask a b).filter (fun v => (if v = Sum.inl i then some true else none).isSome) = {Sum.inl i} := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hv : v = Sum.inl i <;> simp [hv]
  exact (congrArg Finset.card hEq).trans (Finset.card_singleton _)

lemma width_rightPin (j : R b) : width (rightPin (a := a) j) = 1 := by
  dsimp only [width, rightPin]
  have hEq : (Finset.univ : Mask a b).filter (fun v => (if v = Sum.inr j then some false else none).isSome) = {Sum.inr j} := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hv : v = Sum.inr j <;> simp [hv]
  exact (congrArg Finset.card hEq).trans (Finset.card_singleton _)

lemma leftPin_determines_row (D1 D2 : Board a b) (i : L a)
    (h : ans D1 (leftPin i) = ans D2 (leftPin i)) (j : R b) :
    (i, j) ∈ D1 ↔ (i, j) ∈ D2 := by
  have hchar : ∀ (D : Board a b),
      ∃ U : Mask a b, ans D (leftPin i) = some ((Finset.univ : Mask a b).filter (fun v =>
        v = Sum.inl i ∨ ∃ j', v = Sum.inr j' ∧ (i, j') ∉ D), U) := by
    intro D
    dsimp only [ans]
    let fam := (Finset.univ : Finset (Mask a b)).filter (fun W =>
      (∀ v, leftPin i v = none ∨ leftPin i v = some (decide (v ∈ W))) ∧
      ∀ i' j', (i', j') ∉ D → Sum.inl i' ∈ W → Sum.inr j' ∈ W)
    let W0 : Mask a b := (Finset.univ : Mask a b).filter (fun v =>
      v = Sum.inl i ∨ ∃ j', v = Sum.inr j' ∧ (i, j') ∉ D)
    have hW0_mem : W0 ∈ fam := by
      simp only [fam, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun v => ?_, fun i' j' hnd hi' => ?_⟩
      · dsimp only [leftPin]
        by_cases hv : v = Sum.inl i
        · right; subst hv; simp [W0]
        · left; simp [hv]
      · simp only [W0, Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
        rcases hi' with heq | ⟨j'', heq, _⟩
        · have hi_eq : i' = i := Sum.inl.inj heq
          subst hi_eq; exact Or.inr ⟨j', rfl, hnd⟩
        · exact absurd heq (by simp)
    have hne : fam.Nonempty := ⟨W0, hW0_mem⟩
    refine ⟨(Finset.univ : Mask a b).filter (fun v => ∃ W ∈ fam, v ∈ W), ?_⟩
    rw [if_pos hne]
    congr 1; congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hall
      have hv0 := hall W0 (Finset.mem_filter.mp hW0_mem).2
      simpa [W0] using hv0
    · rintro (rfl | ⟨j', rfl, hnd⟩) W hW
      · have h1 := hW.1 (Sum.inl i)
        simp only [leftPin, ↓reduceIte, Option.some.injEq, reduceCtorEq, false_or] at h1
        exact of_decide_eq_true h1.symm
      · have h1 := hW.1 (Sum.inl i)
        simp only [leftPin, ↓reduceIte, Option.some.injEq, decide_eq_true_eq, reduceCtorEq, false_or] at h1
        have hiW : Sum.inl i ∈ W := by
          have : decide (Sum.inl i ∈ W) = true := h1.symm
          exact of_decide_eq_true this
        exact hW.2 i j' hnd hiW
  obtain ⟨U1, h1⟩ := hchar D1
  obtain ⟨U2, h2⟩ := hchar D2
  rw [h1, h2] at h
  have hfst := congrArg Prod.fst (Option.some.inj h)
  dsimp only at hfst
  have hmem : Sum.inr j ∈ (Finset.univ : Mask a b).filter (fun v =>
      v = Sum.inl i ∨ ∃ j', v = Sum.inr j' ∧ (i, j') ∉ D1) ↔
      Sum.inr j ∈ (Finset.univ : Mask a b).filter (fun v =>
      v = Sum.inl i ∨ ∃ j', v = Sum.inr j' ∧ (i, j') ∉ D2) := by rw [hfst]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, reduceCtorEq, Sum.inr.injEq, exists_eq_left', false_or] at hmem
  exact not_iff_not.mp hmem

lemma rightPin_determines_col (D1 D2 : Board a b) (j : R b)
    (h : ans D1 (rightPin j) = ans D2 (rightPin j)) (i : L a) :
    (i, j) ∈ D1 ↔ (i, j) ∈ D2 := by
  have hchar : ∀ (D : Board a b),
      ∃ I : Mask a b, ans D (rightPin j) = some (I, (Finset.univ : Mask a b).filter (fun v =>
        v ≠ Sum.inr j ∧ ∀ i', v = Sum.inl i' → (i', j) ∈ D)) := by
    intro D
    dsimp only [ans]
    let fam := (Finset.univ : Finset (Mask a b)).filter (fun W =>
      (∀ v, rightPin j v = none ∨ rightPin j v = some (decide (v ∈ W))) ∧
      ∀ i' j', (i', j') ∉ D → Sum.inl i' ∈ W → Sum.inr j' ∈ W)
    let W1 : Mask a b := (Finset.univ : Mask a b).filter (fun v =>
      v ≠ Sum.inr j ∧ ∀ i', v = Sum.inl i' → (i', j) ∈ D)
    have hW1_mem : W1 ∈ fam := by
      simp only [fam, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun v => ?_, fun i' j' hnd hi' => ?_⟩
      · dsimp only [rightPin]
        by_cases hv : v = Sum.inr j
        · right; subst hv; simp [W1]
        · left; simp [hv]
      · simp only [W1, Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
        refine ⟨fun heq => ?_, fun _ h => absurd h (by simp)⟩
        have hj_eq : j' = j := Sum.inr.inj heq
        subst hj_eq
        exact hnd (hi'.2 i' rfl)
    have hne : fam.Nonempty := ⟨W1, hW1_mem⟩
    refine ⟨(Finset.univ : Mask a b).filter (fun v => ∀ W ∈ fam, v ∈ W), ?_⟩
    rw [if_pos hne]
    congr 1; congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨W, hW, hvW⟩
      have h1 := hW.1 (Sum.inr j)
      simp only [rightPin, ↓reduceIte, Option.some.injEq, reduceCtorEq, false_or] at h1
      have hjW : Sum.inr j ∉ W := by
        intro hmem; have : decide (Sum.inr j ∈ W) = true := decide_eq_true hmem
        rw [this] at h1; exact Bool.false_ne_true h1
      refine ⟨fun heq => hjW (heq ▸ hvW), fun i' heq => ?_⟩
      by_contra hnd
      exact hjW (hW.2 i' j hnd (heq ▸ hvW))
    · intro hv
      exact ⟨W1, (Finset.mem_filter.mp hW1_mem).2, by simpa [W1] using hv⟩
  obtain ⟨I1, h1⟩ := hchar D1
  obtain ⟨I2, h2⟩ := hchar D2
  rw [h1, h2] at h
  have hsnd := congrArg Prod.snd (Option.some.inj h)
  dsimp only at hsnd
  have hmem : Sum.inl i ∈ (Finset.univ : Mask a b).filter (fun v =>
      v ≠ Sum.inr j ∧ ∀ i', v = Sum.inl i' → (i', j) ∈ D1) ↔
      Sum.inl i ∈ (Finset.univ : Mask a b).filter (fun v =>
      v ≠ Sum.inr j ∧ ∀ i', v = Sum.inl i' → (i', j) ∈ D2) := by rw [hsnd]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, reduceCtorEq, not_false_eq_true,
    Sum.inl.injEq, forall_eq'] at hmem
  exact hmem

lemma exists_cover_queries (H : Board a b) :
    ∃ q : Fin (maxMatching H) → Pin a b,
      (∀ k, width (q k) = 1) ∧
      (∀ D1 ⊆ H, ∀ D2 ⊆ H, (∀ k, ans D1 (q k) = ans D2 (q k)) → D1 = D2) := by
  obtain ⟨CL, CR, hcov, hcard⟩ := konig_vertex_cover H
  have hcL : Fintype.card ↥CL = CL.card := Fintype.card_coe CL
  have hcR : Fintype.card ↥CR = CR.card := Fintype.card_coe CR
  let e1 : Fin CL.card ≃ ↥CL := (Fintype.equivFinOfCardEq hcL).symm
  let e2 : Fin CR.card ≃ ↥CR := (Fintype.equivFinOfCardEq hcR).symm
  let q : Fin (maxMatching H) → Pin a b := fun k =>
    if h : k.val < CL.card then leftPin (e1 ⟨k.val, h⟩).1
    else rightPin (e2 ⟨k.val - CL.card, by omega⟩).1
  refine ⟨q, fun k => ?_, fun D1 hD1 D2 hD2 hall => ?_⟩
  · dsimp only [q]
    split_ifs
    · exact width_leftPin _
    · exact width_rightPin _
  · ext ⟨i, j⟩
    by_cases hH : (i, j) ∈ H
    · rcases hcov (i, j) hH with hiL | hjR
      · let idx := e1.symm ⟨i, hiL⟩
        let k : Fin (maxMatching H) := ⟨idx.val, by have := idx.isLt; omega⟩
        have hk := hall k
        have hqk : q k = leftPin i := by
          dsimp only [q, k]
          rw [dif_pos idx.isLt]
          have : e1 ⟨idx.val, idx.isLt⟩ = ⟨i, hiL⟩ := by
            show e1 idx = ⟨i, hiL⟩
            exact e1.apply_symm_apply ⟨i, hiL⟩
          rw [this]
        rw [hqk] at hk
        exact leftPin_determines_row D1 D2 i hk j
      · let idx := e2.symm ⟨j, hjR⟩
        let k : Fin (maxMatching H) := ⟨CL.card + idx.val, by have := idx.isLt; omega⟩
        have hk := hall k
        have hqk : q k = rightPin j := by
          dsimp only [q, k]
          rw [dif_neg (by omega)]
          have : (⟨CL.card + idx.val - CL.card, by have := idx.isLt; omega⟩ : Fin CR.card) = idx := by
            apply Fin.ext; dsimp only; omega
          rw [this]
          have h2 : e2 idx = ⟨j, hjR⟩ := e2.apply_symm_apply ⟨j, hjR⟩
          rw [h2]
        rw [hqk] at hk
        exact rightPin_determines_col D1 D2 j hk i
    · exact ⟨fun h1 => absurd (hD1 h1) hH, fun h2 => absurd (hD2 h2) hH⟩

structure MatchingEmb (H : Board a b) (m : ℕ) where
  edge : Fin m → L a × R b
  mem_H : ∀ k, edge k ∈ H
  fst_inj : Function.Injective (fun k => (edge k).1)
  snd_inj : Function.Injective (fun k => (edge k).2)

lemma exists_matching_emb (H : Board a b) : Nonempty (MatchingEmb H (maxMatching H)) := by
  obtain ⟨s, hs, hsm, hsc⟩ := exists_max_matching H
  let e : Fin (maxMatching H) ≃ ↥s := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hsc])).symm
  refine ⟨⟨fun k => (e k).1, fun k => hs (e k).2, ?_, ?_⟩⟩
  · intro k1 k2 h
    have hinj := Finset.injOn_of_card_image_eq hsm.1
    exact e.injective (Subtype.ext (hinj (e k1).2 (e k2).2 h))
  · intro k1 k2 h
    have hinj := Finset.injOn_of_card_image_eq hsm.2
    exact e.injective (Subtype.ext (hinj (e k1).2 (e k2).2 h))

def boardOf {H : Board a b} {m : ℕ} (M : MatchingEmb H m) (x : Fin m → Bool) : Board a b :=
  (Finset.univ.filter (fun k : Fin m => x k = true)).image M.edge

lemma boardOf_subset {H : Board a b} {m : ℕ} (M : MatchingEmb H m) (x : Fin m → Bool) :
    boardOf M x ⊆ H := by
  intro e he; rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩; exact M.mem_H k

lemma mem_boardOf_iff {H : Board a b} {m : ℕ} (M : MatchingEmb H m) (x : Fin m → Bool) (k : Fin m) :
    M.edge k ∈ boardOf M x ↔ x k = true := by
  simp only [boardOf, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k', hk', heq⟩
    have : k' = k := M.fst_inj (congrArg Prod.fst heq)
    rw [← this]; exact hk'
  · intro h; exact ⟨k, h, rfl⟩

lemma boardOf_injective {H : Board a b} {m : ℕ} (M : MatchingEmb H m) :
    Function.Injective (boardOf M) := by
  intro x y h
  funext k
  have h1 : M.edge k ∈ boardOf M x ↔ M.edge k ∈ boardOf M y := by rw [h]
  rw [mem_boardOf_iff, mem_boardOf_iff] at h1
  cases hx : x k <;> cases hy : y k <;> simp_all

lemma matching_one_site {H : Board a b} {m : ℕ} (M : MatchingEmb H m) (u : Pin a b) :
    (∀ x y : Fin m → Bool, ans (boardOf M x) u = ans (boardOf M y) u) ∨
    ∃ k : Fin m, ∀ x y : Fin m → Bool, x k = y k → ans (boardOf M x) u = ans (boardOf M y) u := by
  let L1 : Finset (L a) := Finset.univ.filter (fun i => u (Sum.inl i) = some true)
  let R0 : Finset (R b) := Finset.univ.filter (fun j => u (Sum.inr j) = some false)
  have hnotM : ∀ (x : Fin m → Bool) (i : L a) (j : R b),
      (∀ k : Fin m, M.edge k ≠ (i, j)) → (i, j) ∉ boardOf M x := by
    intro x i j hne hmem
    rcases Finset.mem_image.mp hmem with ⟨k, _, heq⟩
    exact hne k heq
  have hfam_eq : ∀ (x y : Fin m → Bool),
      (∀ W : Mask a b,
        ((∀ v, u v = none ∨ u v = some (decide (v ∈ W))) ∧
          ∀ i j, (i, j) ∉ boardOf M x → Sum.inl i ∈ W → Sum.inr j ∈ W) ↔
        ((∀ v, u v = none ∨ u v = some (decide (v ∈ W))) ∧
          ∀ i j, (i, j) ∉ boardOf M y → Sum.inl i ∈ W → Sum.inr j ∈ W)) →
      ans (boardOf M x) u = ans (boardOf M y) u := by
    intro x y hiff
    dsimp only [ans]
    have hEq : (Finset.univ : Finset (Mask a b)).filter (fun W =>
        (∀ v, u v = none ∨ u v = some (decide (v ∈ W))) ∧
        ∀ i j, (i, j) ∉ boardOf M x → Sum.inl i ∈ W → Sum.inr j ∈ W) =
      (Finset.univ : Finset (Mask a b)).filter (fun W =>
        (∀ v, u v = none ∨ u v = some (decide (v ∈ W))) ∧
        ∀ i j, (i, j) ∉ boardOf M y → Sum.inl i ∈ W → Sum.inr j ∈ W) := by
      ext W; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff W
    rw [hEq]
  by_cases hL1_2 : 2 ≤ L1.card
  · left; intro x y; apply hfam_eq; intro W
    have hallR : ∀ z : Fin m → Bool,
        ((∀ v, u v = none ∨ u v = some (decide (v ∈ W))) ∧
          ∀ i j, (i, j) ∉ boardOf M z → Sum.inl i ∈ W → Sum.inr j ∈ W) →
        ∀ j : R b, Sum.inr j ∈ W := by
      intro z ⟨hu, himp⟩ j
      obtain ⟨i1, hi1, i2, hi2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < L1.card)
      have hi1W : Sum.inl i1 ∈ W := by
        have h1 := hu (Sum.inl i1)
        have h2 := (Finset.mem_filter.mp hi1).2
        rw [h2] at h1
        rcases h1 with h1 | h1
        · exact absurd h1 (by simp)
        · exact of_decide_eq_true (Option.some.inj h1).symm
      have hi2W : Sum.inl i2 ∈ W := by
        have h1 := hu (Sum.inl i2)
        have h2 := (Finset.mem_filter.mp hi2).2
        rw [h2] at h1
        rcases h1 with h1 | h1
        · exact absurd h1 (by simp)
        · exact of_decide_eq_true (Option.some.inj h1).symm
      by_cases hm1 : (i1, j) ∈ boardOf M z
      · have hm2 : (i2, j) ∉ boardOf M z := by
          intro h2
          rcases Finset.mem_image.mp hm1 with ⟨k1, _, hk1⟩
          rcases Finset.mem_image.mp h2 with ⟨k2, _, hk2⟩
          have hk : k1 = k2 := M.snd_inj (by dsimp only; rw [congrArg Prod.snd hk1, congrArg Prod.snd hk2])
          subst hk
          exact hne ((congrArg Prod.fst hk1).symm.trans (congrArg Prod.fst hk2))
        exact himp i2 j hm2 hi2W
      · exact himp i1 j hm1 hi1W
    constructor
    · intro h; exact ⟨h.1, fun i j _ _ => hallR x h j⟩
    · intro h; exact ⟨h.1, fun i j _ _ => hallR y h j⟩
  · by_cases hR0_2 : 2 ≤ R0.card
    · left; intro x y; apply hfam_eq; intro W
      have hallL : ∀ z : Fin m → Bool,
          ((∀ v, u v = none ∨ u v = some (decide (v ∈ W))) ∧
            ∀ i j, (i, j) ∉ boardOf M z → Sum.inl i ∈ W → Sum.inr j ∈ W) →
          ∀ i : L a, Sum.inl i ∉ W := by
        intro z ⟨hu, himp⟩ i hiW
        obtain ⟨j1, hj1, j2, hj2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < R0.card)
        have hj1W : Sum.inr j1 ∉ W := by
          have h1 := hu (Sum.inr j1)
          have h2 := (Finset.mem_filter.mp hj1).2
          rw [h2] at h1
          rcases h1 with h1 | h1
          · exact absurd h1 (by simp)
          · intro hmem; have := decide_eq_true hmem; rw [this] at h1; exact Bool.false_ne_true (Option.some.inj h1)
        have hj2W : Sum.inr j2 ∉ W := by
          have h1 := hu (Sum.inr j2)
          have h2 := (Finset.mem_filter.mp hj2).2
          rw [h2] at h1
          rcases h1 with h1 | h1
          · exact absurd h1 (by simp)
          · intro hmem; have := decide_eq_true hmem; rw [this] at h1; exact Bool.false_ne_true (Option.some.inj h1)
        by_cases hm1 : (i, j1) ∈ boardOf M z
        · have hm2 : (i, j2) ∉ boardOf M z := by
            intro h2
            rcases Finset.mem_image.mp hm1 with ⟨k1, _, hk1⟩
            rcases Finset.mem_image.mp h2 with ⟨k2, _, hk2⟩
            have hk : k1 = k2 := M.fst_inj (by dsimp only; rw [congrArg Prod.fst hk1, congrArg Prod.fst hk2])
            subst hk
            exact hne ((congrArg Prod.snd hk1).symm.trans (congrArg Prod.snd hk2))
          exact hj2W (himp i j2 hm2 hiW)
        · exact hj1W (himp i j1 hm1 hiW)
      constructor
      · intro h; exact ⟨h.1, fun i j _ hiW => absurd hiW (hallL x h i)⟩
      · intro h; exact ⟨h.1, fun i j _ hiW => absurd hiW (hallL y h i)⟩
    · by_cases hL1_1 : L1.card = 1
      · obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hL1_1
        have hi0_mem : u (Sum.inl i0) = some true := by
          have : i0 ∈ L1 := by rw [hi0]; exact Finset.mem_singleton_self i0
          exact (Finset.mem_filter.mp this).2
        by_cases hexk : ∃ k : Fin m, (M.edge k).1 = i0
        · obtain ⟨k, hk⟩ := hexk
          by_cases hR0_1 : R0.card = 1
          · obtain ⟨j0, hj0⟩ := Finset.card_eq_one.mp hR0_1
            have hj0_mem : u (Sum.inr j0) = some false := by
              have : j0 ∈ R0 := by rw [hj0]; exact Finset.mem_singleton_self j0
              exact (Finset.mem_filter.mp this).2
            by_cases hj0_eq : (M.edge k).2 = j0
            · right; refine ⟨k, fun x y hxy => ?_⟩
              apply hfam_eq; intro W
              have hchar : ∀ z : Fin m → Bool,
                  ((∀ v, u v = none ∨ u v = some (decide (v ∈ W))) ∧
                    ∀ i j, (i, j) ∉ boardOf M z → Sum.inl i ∈ W → Sum.inr j ∈ W) ↔
                  ((∀ v, u v = none ∨ u v = some (decide (v ∈ W))) ∧
                    z k = true ∧ (∀ j ≠ j0, Sum.inr j ∈ W) ∧ (∀ i ≠ i0, Sum.inl i ∉ W)) := by
                intro z
                constructor
                · rintro ⟨hu, himp⟩
                  have hi0W : Sum.inl i0 ∈ W := by
                    have h1 := hu (Sum.inl i0); rw [hi0_mem] at h1
                    rcases h1 with h1 | h1
                    · exact absurd h1 (by simp)
                    · exact of_decide_eq_true (Option.some.inj h1).symm
                  have hj0W : Sum.inr j0 ∉ W := by
                    have h1 := hu (Sum.inr j0); rw [hj0_mem] at h1
                    rcases h1 with h1 | h1
                    · exact absurd h1 (by simp)
                    · intro hmem; have := decide_eq_true hmem; rw [this] at h1; exact Bool.false_ne_true (Option.some.inj h1)
                  have hzk : z k = true := by
                    by_contra hnf
                    have hnd : (i0, j0) ∉ boardOf M z := by
                      intro hmem
                      rcases Finset.mem_image.mp hmem with ⟨k', hk', heq⟩
                      have hk'k : k' = k := M.fst_inj (by dsimp only; rw [congrArg Prod.fst heq, hk])
                      subst hk'k
                      exact hnf (Finset.mem_filter.mp hk').2
                    exact hj0W (himp i0 j0 hnd hi0W)
                  refine ⟨hu, hzk, fun j hjne => ?_, fun i hine hiW => ?_⟩
                  · apply himp i0 j _ hi0W
                    intro hmem
                    rcases Finset.mem_image.mp hmem with ⟨k', _, heq⟩
                    have hk'k : k' = k := M.fst_inj (by dsimp only; rw [congrArg Prod.fst heq, hk])
                    subst hk'k
                    exact hjne ((congrArg Prod.snd heq).symm.trans hj0_eq)
                  · apply hj0W (himp i j0 _ hiW)
                    intro hmem
                    rcases Finset.mem_image.mp hmem with ⟨k', _, heq⟩
                    have hk'k : k' = k := M.snd_inj (by dsimp only; rw [congrArg Prod.snd heq, hj0_eq])
                    subst hk'k
                    exact hine ((congrArg Prod.fst heq).symm.trans hk)
                · rintro ⟨hu, hzk, hR, hL⟩
                  refine ⟨hu, fun i j hnd hiW => ?_⟩
                  by_cases hj : j = j0
                  · by_cases hi : i = i0
                    · have hmem : (i, j) ∈ boardOf M z := by
                        have hmk : M.edge k = (i, j) := Prod.ext (hk.trans hi.symm) (hj0_eq.trans hj.symm)
                        rw [← hmk, mem_boardOf_iff]; exact hzk
                      exact absurd hmem hnd
                    · exact absurd hiW (hL i hi)
                  · exact hR j hj
              rw [hchar x, hchar y, hxy]
            · left; intro x y
              apply hfam_eq; intro W
              have hemp : ∀ z : Fin m → Bool,
                  ¬ ((∀ v, u v = none ∨ u v = some (decide (v ∈ W))) ∧
                    ∀ i j, (i, j) ∉ boardOf M z → Sum.inl i ∈ W → Sum.inr j ∈ W) := by
                intro z ⟨hu, himp⟩
                have hi0W : Sum.inl i0 ∈ W := by
                  have h1 := hu (Sum.inl i0); rw [hi0_mem] at h1
                  rcases h1 with h1 | h1
                  · exact absurd h1 (by simp)
                  · exact of_decide_eq_true (Option.some.inj h1).symm
                have hj0W : Sum.inr j0 ∉ W := by
                  have h1 := hu (Sum.inr j0); rw [hj0_mem] at h1
                  rcases h1 with h1 | h1
                  · exact absurd h1 (by simp)
                  · intro hmem; have := decide_eq_true hmem; rw [this] at h1; exact Bool.false_ne_true (Option.some.inj h1)
                have hnd : (i0, j0) ∉ boardOf M z := by
                  intro hmem
                  rcases Finset.mem_image.mp hmem with ⟨k', _, heq⟩
                  have hk'k : k' = k := M.fst_inj (by dsimp only; rw [congrArg Prod.fst heq, hk])
                  subst hk'k
                  exact hj0_eq (congrArg Prod.snd heq)
                exact hj0W (himp i0 j0 hnd hi0W)
              exact ⟨fun h => absurd h (hemp x), fun h => absurd h (hemp y)⟩
          · have hR0_0 : R0 = ∅ := Finset.card_eq_zero.mp (by omega)
            right; refine ⟨k, fun x y hxy => ?_⟩
            have hchar : ∀ z : Fin m → Bool,
                ∃ (I U : Mask a b),
                  ans (boardOf M z) u = some (I, U) ∧
                  (∀ v, v ∈ I ↔ u v = some true ∨
                    (∃ j, v = Sum.inr j ∧ (j ≠ (M.edge k).2 ∨ z k = false))) ∧
                  (∀ v, v ∈ U ↔ u v ≠ some false) := by
              intro z
              dsimp only [ans]
              let fam := (Finset.univ : Finset (Mask a b)).filter (fun W =>
                (∀ v, u v = none ∨ u v = some (decide (v ∈ W))) ∧
                ∀ i j, (i, j) ∉ boardOf M z → Sum.inl i ∈ W → Sum.inr j ∈ W)
              let Wmin : Mask a b := (Finset.univ : Mask a b).filter (fun v =>
                u v = some true ∨ (∃ j, v = Sum.inr j ∧ (j ≠ (M.edge k).2 ∨ z k = false)))
              let Wmax : Mask a b := (Finset.univ : Mask a b).filter (fun v => u v ≠ some false)
              have hWmin_mem : Wmin ∈ fam := by
                simp only [fam, Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨fun v => ?_, fun i j hnd hiW => ?_⟩
                · cases hv : u v with
                  | none => exact Or.inl rfl
                  | some bv =>
                    right; congr 1
                    cases bv
                    · symm; simp only [Wmin, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not, not_or]
                      refine ⟨by rw [hv]; simp, ?_⟩
                      rintro ⟨j, rfl, _⟩
                      have : j ∈ R0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
                      rw [hR0_0] at this; exact Finset.notMem_empty j this
                    · simp [Wmin, hv]
                · simp only [Wmin, Finset.mem_filter, Finset.mem_univ, true_and] at hiW ⊢
                  rcases hiW with hu_t | ⟨_, h, _⟩
                  · have hi_eq : i = i0 := by
                      have : i ∈ L1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_t⟩
                      rw [hi0] at this; exact Finset.mem_singleton.mp this
                    right; refine ⟨j, rfl, ?_⟩
                    by_cases hj : j = (M.edge k).2
                    · right
                      by_contra hzk
                      have hzk' : z k = true := by cases h : z k <;> simp_all
                      have hmem : (i, j) ∈ boardOf M z := by
                        have hmk : M.edge k = (i, j) := Prod.ext (hk.trans hi_eq.symm) hj.symm
                        rw [← hmk, mem_boardOf_iff]; exact hzk'
                      exact hnd hmem
                    · exact Or.inl hj
                  · exact absurd h (by simp)
              have hWmax_mem : Wmax ∈ fam := by
                simp only [fam, Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨fun v => ?_, fun i j _ _ => ?_⟩
                · cases hv : u v with
                  | none => exact Or.inl rfl
                  | some bv =>
                    right; congr 1
                    cases bv <;> simp [Wmax, hv]
                · simp only [Wmax, Finset.mem_filter, Finset.mem_univ, true_and]
                  intro hf
                  have : j ∈ R0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
                  rw [hR0_0] at this; exact Finset.notMem_empty j this
              have hne : fam.Nonempty := ⟨Wmin, hWmin_mem⟩
              refine ⟨_, _, if_pos hne, fun v => ?_, fun v => ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · intro hall; simpa [Wmin] using hall Wmin (Finset.mem_filter.mp hWmin_mem).2
                · rintro (hu_t | ⟨j, rfl, hj⟩) W hW
                  · have h1 := hW.1 v; rw [hu_t] at h1
                    rcases h1 with h1 | h1
                    · exact absurd h1 (by simp)
                    · exact of_decide_eq_true (Option.some.inj h1).symm
                  · have hi0W : Sum.inl i0 ∈ W := by
                      have h1 := hW.1 (Sum.inl i0); rw [hi0_mem] at h1
                      rcases h1 with h1 | h1
                      · exact absurd h1 (by simp)
                      · exact of_decide_eq_true (Option.some.inj h1).symm
                    apply hW.2 i0 j _ hi0W
                    intro hmem
                    rcases Finset.mem_image.mp hmem with ⟨k', hk', heq⟩
                    have hk'k : k' = k := M.fst_inj (by dsimp only; rw [congrArg Prod.fst heq, hk])
                    subst hk'k
                    rcases hj with hjne | hzk
                    · exact hjne (congrArg Prod.snd heq).symm
                    · have := (Finset.mem_filter.mp hk').2; rw [hzk] at this; exact Bool.false_ne_true this
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨W, hW, hvW⟩ hf
                  have h1 := hW.1 v; rw [hf] at h1
                  rcases h1 with h1 | h1
                  · exact absurd h1 (by simp)
                  · have := decide_eq_true hvW; rw [this] at h1; exact Bool.false_ne_true (Option.some.inj h1)
                · intro hnf; exact ⟨Wmax, (Finset.mem_filter.mp hWmax_mem).2, by simpa [Wmax] using hnf⟩
            obtain ⟨Ix, Ux, hx1, hx2, hx3⟩ := hchar x
            obtain ⟨Iy, Uy, hy1, hy2, hy3⟩ := hchar y
            rw [hx1, hy1]
            congr 1; ext v
            · rw [hx2, hy2, hxy]
            · rw [hx3, hy3]
        · left; intro x y; apply hfam_eq; intro W
          have hallR : ∀ z : Fin m → Bool,
              ((∀ v, u v = none ∨ u v = some (decide (v ∈ W))) ∧
                ∀ i j, (i, j) ∉ boardOf M z → Sum.inl i ∈ W → Sum.inr j ∈ W) →
              ∀ j : R b, Sum.inr j ∈ W := by
            intro z ⟨hu, himp⟩ j
            have hi0W : Sum.inl i0 ∈ W := by
              have h1 := hu (Sum.inl i0); rw [hi0_mem] at h1
              rcases h1 with h1 | h1
              · exact absurd h1 (by simp)
              · exact of_decide_eq_true (Option.some.inj h1).symm
            exact himp i0 j (hnotM z i0 j (fun k heq => hexk ⟨k, congrArg Prod.fst heq⟩)) hi0W
          constructor
          · intro h; exact ⟨h.1, fun i j _ _ => hallR x h j⟩
          · intro h; exact ⟨h.1, fun i j _ _ => hallR y h j⟩
      · have hL1_0 : L1 = ∅ := Finset.card_eq_zero.mp (by omega)
        by_cases hR0_1 : R0.card = 1
        · obtain ⟨j0, hj0⟩ := Finset.card_eq_one.mp hR0_1
          have hj0_mem : u (Sum.inr j0) = some false := by
            have : j0 ∈ R0 := by rw [hj0]; exact Finset.mem_singleton_self j0
            exact (Finset.mem_filter.mp this).2
          by_cases hexk : ∃ k : Fin m, (M.edge k).2 = j0
          · obtain ⟨k, hk⟩ := hexk
            right; refine ⟨k, fun x y hxy => ?_⟩
            have hchar : ∀ z : Fin m → Bool,
                ∃ (I U : Mask a b),
                  ans (boardOf M z) u = some (I, U) ∧
                  (∀ v, v ∈ I ↔ u v = some true) ∧
                  (∀ v, v ∈ U ↔ u v ≠ some false ∧
                    ∀ i, v = Sum.inl i → i = (M.edge k).1 ∧ z k = true) := by
              intro z
              dsimp only [ans]
              let fam := (Finset.univ : Finset (Mask a b)).filter (fun W =>
                (∀ v, u v = none ∨ u v = some (decide (v ∈ W))) ∧
                ∀ i j, (i, j) ∉ boardOf M z → Sum.inl i ∈ W → Sum.inr j ∈ W)
              let Wmin : Mask a b := (Finset.univ : Mask a b).filter (fun v => u v = some true)
              let Wmax : Mask a b := (Finset.univ : Mask a b).filter (fun v =>
                u v ≠ some false ∧ ∀ i, v = Sum.inl i → i = (M.edge k).1 ∧ z k = true)
              have hWmin_mem : Wmin ∈ fam := by
                simp only [fam, Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨fun v => ?_, fun i j _ hiW => ?_⟩
                · cases hv : u v with
                  | none => exact Or.inl rfl
                  | some bv =>
                    right; congr 1
                    cases bv <;> simp [Wmin, hv]
                · simp only [Wmin, Finset.mem_filter, Finset.mem_univ, true_and] at hiW
                  have : i ∈ L1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiW⟩
                  rw [hL1_0] at this; exact absurd this (Finset.notMem_empty i)
              have hWmax_mem : Wmax ∈ fam := by
                simp only [fam, Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨fun v => ?_, fun i j hnd hiW => ?_⟩
                · cases hv : u v with
                  | none => exact Or.inl rfl
                  | some bv =>
                    right; congr 1
                    cases bv
                    · simp [Wmax, hv]
                    · symm; simp only [Wmax, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
                      refine ⟨by rw [hv]; simp, ?_⟩
                      intro i heq; subst heq
                      have : i ∈ L1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
                      rw [hL1_0] at this; exact absurd this (Finset.notMem_empty i)
                · simp only [Wmax, Finset.mem_filter, Finset.mem_univ, true_and] at hiW ⊢
                  obtain ⟨hi_eq, hzk⟩ := hiW.2 i rfl
                  refine ⟨fun hf => ?_, fun _ h => absurd h (by simp)⟩
                  have hj_eq : j = j0 := by
                    have : j ∈ R0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
                    rw [hj0] at this; exact Finset.mem_singleton.mp this
                  have hmem : (i, j) ∈ boardOf M z := by
                    have hmk : M.edge k = (i, j) := Prod.ext hi_eq.symm (hk.trans hj_eq.symm)
                    rw [← hmk, mem_boardOf_iff]; exact hzk
                  exact hnd hmem
              have hne : fam.Nonempty := ⟨Wmin, hWmin_mem⟩
              refine ⟨_, _, if_pos hne, fun v => ?_, fun v => ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · intro hall; simpa [Wmin] using hall Wmin (Finset.mem_filter.mp hWmin_mem).2
                · intro hu_t W hW
                  have h1 := hW.1 v; rw [hu_t] at h1
                  rcases h1 with h1 | h1
                  · exact absurd h1 (by simp)
                  · exact of_decide_eq_true (Option.some.inj h1).symm
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨W, hW, hvW⟩
                  refine ⟨fun hf => ?_, fun i heq => ?_⟩
                  · have h1 := hW.1 v; rw [hf] at h1
                    rcases h1 with h1 | h1
                    · exact absurd h1 (by simp)
                    · have := decide_eq_true hvW; rw [this] at h1; exact Bool.false_ne_true (Option.some.inj h1)
                  · subst heq
                    have hj0W : Sum.inr j0 ∉ W := by
                      have h1 := hW.1 (Sum.inr j0); rw [hj0_mem] at h1
                      rcases h1 with h1 | h1
                      · exact absurd h1 (by simp)
                      · intro hmem; have := decide_eq_true hmem; rw [this] at h1; exact Bool.false_ne_true (Option.some.inj h1)
                    have hmem : (i, j0) ∈ boardOf M z := by
                      by_contra hnd; exact hj0W (hW.2 i j0 hnd hvW)
                    rcases Finset.mem_image.mp hmem with ⟨k', hk', heq⟩
                    have hk'k : k' = k := M.snd_inj (by dsimp only; rw [congrArg Prod.snd heq, hk])
                    subst hk'k
                    exact ⟨(congrArg Prod.fst heq).symm, (Finset.mem_filter.mp hk').2⟩
                · intro hv; exact ⟨Wmax, (Finset.mem_filter.mp hWmax_mem).2, by simpa [Wmax] using hv⟩
            obtain ⟨Ix, Ux, hx1, hx2, hx3⟩ := hchar x
            obtain ⟨Iy, Uy, hy1, hy2, hy3⟩ := hchar y
            rw [hx1, hy1]
            congr 1; ext v
            · rw [hx2, hy2]
            · rw [hx3, hy3, hxy]
          · left; intro x y; apply hfam_eq; intro W
            have hallL : ∀ z : Fin m → Bool,
                ((∀ v, u v = none ∨ u v = some (decide (v ∈ W))) ∧
                  ∀ i j, (i, j) ∉ boardOf M z → Sum.inl i ∈ W → Sum.inr j ∈ W) →
                ∀ i : L a, Sum.inl i ∉ W := by
              intro z ⟨hu, himp⟩ i hiW
              have hj0W : Sum.inr j0 ∉ W := by
                have h1 := hu (Sum.inr j0); rw [hj0_mem] at h1
                rcases h1 with h1 | h1
                · exact absurd h1 (by simp)
                · intro hmem; have := decide_eq_true hmem; rw [this] at h1; exact Bool.false_ne_true (Option.some.inj h1)
              exact hj0W (himp i j0 (hnotM z i j0 (fun k heq => hexk ⟨k, congrArg Prod.snd heq⟩)) hiW)
            constructor
            · intro h; exact ⟨h.1, fun i j _ hiW => absurd hiW (hallL x h i)⟩
            · intro h; exact ⟨h.1, fun i j _ hiW => absurd hiW (hallL y h i)⟩
        · have hR0_0 : R0 = ∅ := Finset.card_eq_zero.mp (by omega)
          left; intro x y
          have hchar : ∀ z : Fin m → Bool,
              ∃ (I U : Mask a b),
                ans (boardOf M z) u = some (I, U) ∧
                (∀ v, v ∈ I ↔ u v = some true) ∧
                (∀ v, v ∈ U ↔ u v ≠ some false) := by
            intro z
            dsimp only [ans]
            let fam := (Finset.univ : Finset (Mask a b)).filter (fun W =>
              (∀ v, u v = none ∨ u v = some (decide (v ∈ W))) ∧
              ∀ i j, (i, j) ∉ boardOf M z → Sum.inl i ∈ W → Sum.inr j ∈ W)
            let Wmin : Mask a b := (Finset.univ : Mask a b).filter (fun v => u v = some true)
            let Wmax : Mask a b := (Finset.univ : Mask a b).filter (fun v => u v ≠ some false)
            have hWmin_mem : Wmin ∈ fam := by
              simp only [fam, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨fun v => ?_, fun i j _ hiW => ?_⟩
              · cases hv : u v with
                | none => exact Or.inl rfl
                | some bv => right; congr 1; cases bv <;> simp [Wmin, hv]
              · simp only [Wmin, Finset.mem_filter, Finset.mem_univ, true_and] at hiW
                have : i ∈ L1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiW⟩
                rw [hL1_0] at this; exact absurd this (Finset.notMem_empty i)
            have hWmax_mem : Wmax ∈ fam := by
              simp only [fam, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨fun v => ?_, fun i j _ _ => ?_⟩
              · cases hv : u v with
                | none => exact Or.inl rfl
                | some bv => right; congr 1; cases bv <;> simp [Wmax, hv]
              · simp only [Wmax, Finset.mem_filter, Finset.mem_univ, true_and]
                intro hf
                have : j ∈ R0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
                rw [hR0_0] at this; exact Finset.notMem_empty j this
            have hne : fam.Nonempty := ⟨Wmin, hWmin_mem⟩
            refine ⟨_, _, if_pos hne, fun v => ?_, fun v => ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro hall; simpa [Wmin] using hall Wmin (Finset.mem_filter.mp hWmin_mem).2
              · intro hu_t W hW
                have h1 := hW.1 v; rw [hu_t] at h1
                rcases h1 with h1 | h1
                · exact absurd h1 (by simp)
                · exact of_decide_eq_true (Option.some.inj h1).symm
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨W, hW, hvW⟩ hf
                have h1 := hW.1 v; rw [hf] at h1
                rcases h1 with h1 | h1
                · exact absurd h1 (by simp)
                · have := decide_eq_true hvW; rw [this] at h1; exact Bool.false_ne_true (Option.some.inj h1)
              · intro hnf; exact ⟨Wmax, (Finset.mem_filter.mp hWmax_mem).2, by simpa [Wmax] using hnf⟩
          obtain ⟨Ix, Ux, hx1, hx2, hx3⟩ := hchar x
          obtain ⟨Iy, Uy, hy1, hy2, hy3⟩ := hchar y
          rw [hx1, hy1]
          congr 1; ext v
          · rw [hx2, hy2]
          · rw [hx3, hy3]

end ImplicationBoard

section PureGame

def Win : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, k, _, _ => k ≤ 1
  | 1, k, _, _ => k ≤ 1
  | r + 2, k, z, s =>
    k ≤ 1 ∨ ∃ a : Fin k → ℕ,
      (∀ i : Fin k, (Finset.univ.erase i).sum a ≤ s) ∧
      ∀ (S : Finset (Fin k)), 2 ≤ S.card →
        S.sum (fun i => a i + 1) ≤ z →
        Win (r + 1) S.card (z - S.sum (fun i => a i + 1)) (s - (Finset.univ \ S).sum a)

lemma Win_mono {r k k' z z' s s' : ℕ} (h : Win r k z s) (hk : k' ≤ k) (hz : z' ≤ z) (hs : s ≤ s') :
    Win r k' z' s' := by
  induction r generalizing k k' z z' s s' with
  | zero => dsimp only [Win] at h ⊢; omega
  | succ r ih =>
    cases r with
    | zero => dsimp only [Win] at h ⊢; omega
    | succ r =>
      dsimp only [Win] at h ⊢
      rcases h with hk1 | ⟨a, ha_one, ha_rec⟩
      · exact Or.inl (by omega)
      · right
        let emb : Fin k' ↪ Fin k := ⟨Fin.castLE hk, fun x y hxy => Fin.ext (congrArg (fun z : Fin k => z.val) hxy)⟩
        let a' : Fin k' → ℕ := fun i => a (emb i)
        refine ⟨a', fun i => ?_, fun S' hS' hsum' => ?_⟩
        · have hsub : (Finset.univ.erase i).map emb ⊆ Finset.univ.erase (emb i) := by
            intro x hx
            rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
            exact Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_erase.mp hy).1 (emb.injective heq), Finset.mem_univ _⟩
          have hsum_le : (Finset.univ.erase i).sum a' ≤ (Finset.univ.erase (emb i)).sum a := by
            rw [← Finset.sum_map (Finset.univ.erase i) emb a]
            exact Finset.sum_le_sum_of_subset hsub
          exact le_trans hsum_le (le_trans (ha_one (emb i)) hs)
        · let S : Finset (Fin k) := S'.map emb
          have hSc : S.card = S'.card := Finset.card_map emb
          have hsum_eq : S.sum (fun i => a i + 1) = S'.sum (fun i => a' i + 1) :=
            Finset.sum_map S' emb (fun i => a i + 1)
          have hrest_le : (Finset.univ \ S').sum a' ≤ (Finset.univ \ S).sum a := by
            have hsub : (Finset.univ \ S').map emb ⊆ Finset.univ \ S := by
              intro x hx
              rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
              rcases Finset.mem_map.mp hmem with ⟨y', hy', heq⟩
              exact (Finset.mem_sdiff.mp hy).2 (emb.injective heq ▸ hy')
            rw [← Finset.sum_map (Finset.univ \ S') emb a]
            exact Finset.sum_le_sum_of_subset hsub
          have hwin := ha_rec S (by omega) (by omega)
          rw [hSc, hsum_eq] at hwin
          exact ih hwin (le_refl _) (by omega) (by omega)

lemma Win_two_iff (m z s : ℕ) (hm : 2 ≤ m) :
    Win 2 m z s ↔ (m - 1) * (z / 2) ≤ s := by
  dsimp only [Win]
  have hm1 : ¬ m ≤ 1 := by omega
  simp only [hm1, false_or]
  constructor
  · rintro ⟨a, ha_one, ha_rec⟩
    have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨i1, _, hi1⟩ := Finset.exists_min_image Finset.univ a hne
    have hne2 : (Finset.univ.erase i1 : Finset (Fin m)).Nonempty := by
      have hc : (Finset.univ.erase i1 : Finset (Fin m)).card = m - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      exact Finset.card_pos.mp (by omega)
    obtain ⟨i2, hi2_mem, hi2⟩ := Finset.exists_min_image (Finset.univ.erase i1) a hne2
    have hne12 : i2 ≠ i1 := (Finset.mem_erase.mp hi2_mem).1
    have hpair : z < (a i1 + 1) + (a i2 + 1) := by
      by_contra hle
      push_neg at hle
      let S : Finset (Fin m) := {i1, i2}
      have hSc : S.card = 2 := Finset.card_pair hne12.symm
      have hSsum : S.sum (fun i => a i + 1) = (a i1 + 1) + (a i2 + 1) :=
        Finset.sum_pair hne12.symm
      have hwin := ha_rec S (by omega) (by rw [hSsum]; exact hle)
      change S.card ≤ 1 at hwin
      omega
    have ha12 : a i1 ≤ a i2 := hi1 i2 (Finset.mem_univ _)
    have ha2_ge : z / 2 ≤ a i2 := by omega
    have hsum_ge : (m - 1) * (z / 2) ≤ (Finset.univ.erase i1).sum a := by
      calc (m - 1) * (z / 2)
          = (Finset.univ.erase i1).card * (z / 2) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        _ = (Finset.univ.erase i1).sum (fun _ => z / 2) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (Finset.univ.erase i1).sum a := Finset.sum_le_sum (fun j hj => le_trans ha2_ge (hi2 j hj))
    exact le_trans hsum_ge (ha_one i1)
  · intro hle
    refine ⟨fun _ => z / 2, fun i => ?_, fun S hSc hsum => ?_⟩
    · rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
      exact hle
    · rw [Finset.sum_const, smul_eq_mul] at hsum
      have : 2 * (z / 2 + 1) ≤ S.card * (z / 2 + 1) := Nat.mul_le_mul_right _ hSc
      omega

end PureGame

section UpperBound

variable {a b : ℕ}

def solve (H : Board a b) (w z rounds n errors : ℕ) : Prop :=
  let Rnd := Fin rounds
  let Slot := Fin n
  let T := Rnd → Slot → Option (Reply a b)
  ∃ (f : Rnd → Slot → T → Option (Pin a b)) (g : T → Board a b),
    (∀ i j t u, f i j t = some u → width u ≤ w) ∧
    (∀ i j (s t : T), (∀ earlier : Rnd, earlier < i → ∀ v, s earlier v = t earlier v) → f i j s = f i j t) ∧
    (∀ t : T, ((Finset.univ : Finset (Rnd × Slot)).filter
      (fun ij => (f ij.1 ij.2 t).isSome)).card ≤ n) ∧
    ∀ D ⊆ H, ∀ t : T,
      (∀ i j, f i j t = none → t i j = none) →
      ((Finset.univ : Finset (Rnd × Slot)).filter (fun ij => (t ij.1 ij.2).isSome ∧
        ∃ u, f ij.1 ij.2 t = some u ∧ t ij.1 ij.2 ≠ some (ans D u))).card ≤ errors →
      ((Finset.univ : Finset (Rnd × Slot)).filter
        (fun ij => (f ij.1 ij.2 t).isSome ∧ (t ij.1 ij.2).isNone)).card ≤ z →
      g t = D

def Hist (a b m : ℕ) := Fin m → List (Reply a b)

def disCount {a b m : ℕ} (h : Hist a b m) (i : Fin m) (y : Reply a b) : ℕ :=
  ((h i).filter (fun r => decide (r ≠ y))).length

lemma disCount_le_len {a b m : ℕ} (h : Hist a b m) (i : Fin m) (y : Reply a b) :
    disCount h i y ≤ (h i).length := by
  dsimp only [disCount]; exact List.length_filter_le _ _

noncomputable def majVal {a b m : ℕ} (h : Hist a b m) (i : Fin m) : Reply a b :=
  let cands : Finset (Reply a b) := (h i).toFinset ∪ {none}
  have hne : cands.Nonempty := ⟨none, Finset.mem_union_right _ (Finset.mem_singleton_self none)⟩
  (Finset.exists_min_image cands (disCount h i) hne).choose

noncomputable def minDisVal {a b m : ℕ} (h : Hist a b m) (i : Fin m) : ℕ :=
  disCount h i (majVal h i)

lemma minDisVal_le {a b m : ℕ} (h : Hist a b m) (i : Fin m) (y : Reply a b) :
    minDisVal h i ≤ disCount h i y := by
  dsimp only [minDisVal, majVal]
  let cands : Finset (Reply a b) := (h i).toFinset ∪ {none}
  have hne : cands.Nonempty := ⟨none, Finset.mem_union_right _ (Finset.mem_singleton_self none)⟩
  have hspec := (Finset.exists_min_image cands (disCount h i) hne).choose_spec
  by_cases hy : y ∈ cands
  · exact hspec.2 y hy
  · have hy_not : y ∉ h i := fun hm => hy (Finset.mem_union_left _ (List.mem_toFinset.mpr hm))
    have hfull : disCount h i y = (h i).length := by
      dsimp only [disCount]
      have hfilt : (h i).filter (fun r => decide (r ≠ y)) = h i := by
        rw [List.filter_eq_self]
        intro r hr; exact decide_eq_true (fun heq => hy_not (heq ▸ hr))
      rw [hfilt]
    rw [hfull]
    exact disCount_le_len h i _

lemma disCount_add_ge_len {a b m : ℕ} (h : Hist a b m) (i : Fin m) {y1 y2 : Reply a b} (hne : y1 ≠ y2) :
    (h i).length ≤ disCount h i y1 + disCount h i y2 := by
  dsimp only [disCount]
  induction h i with
  | nil => simp
  | cons r l ih =>
    simp only [List.filter_cons, List.length_cons]
    cases hr1 : decide (r ≠ y1) <;> cases hr2 : decide (r ≠ y2)
    · have e1 : r = y1 := by simpa using hr1
      have e2 : r = y2 := by simpa using hr2
      exact absurd (e1.symm.trans e2) hne
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    · simp only [↓reduceIte, List.length_cons]; omega

lemma minDisVal_congr {a b m : ℕ} {h1 h2 : Hist a b m} {i : Fin m} (heq : h1 i = h2 i) :
    minDisVal h1 i = minDisVal h2 i := by
  have hd : ∀ y, disCount h1 i y = disCount h2 i y := fun y => by dsimp only [disCount]; rw [heq]
  exact le_antisymm (le_trans (minDisVal_le h1 i (majVal h2 i)) (by rw [hd]; rfl))
    (le_trans (minDisVal_le h2 i (majVal h1 i)) (by rw [← hd]; rfl))

lemma disCount_append {a b m : ℕ} (h : Hist a b m) (extra : Fin m → List (Reply a b))
    (i : Fin m) (y : Reply a b) :
    disCount (fun k => h k ++ extra k) i y =
      disCount h i y + ((extra i).filter (fun r => decide (r ≠ y))).length := by
  dsimp only [disCount]; rw [List.filter_append, List.length_append]

lemma minDisVal_mono_append {a b m : ℕ} (h : Hist a b m) (extra : Fin m → List (Reply a b)) (i : Fin m) :
    minDisVal h i ≤ minDisVal (fun k => h k ++ extra k) i := by
  let y := majVal (fun k => h k ++ extra k) i
  calc minDisVal h i ≤ disCount h i y := minDisVal_le h i y
    _ ≤ disCount h i y + ((extra i).filter (fun r => decide (r ≠ y))).length := Nat.le_add_right _ _
    _ = disCount (fun k => h k ++ extra k) i y := (disCount_append h extra i y).symm
    _ = minDisVal (fun k => h k ++ extra k) i := rfl

inductive Strat (a b m : ℕ) : ℕ → Type
  | done (guess : Fin m → Reply a b) : Strat a b m 0
  | step {r : ℕ} (cnt : Fin m → ℕ) (next : (Fin m → List (Reply a b)) → Strat a b m r) : Strat a b m (r + 1)

def Strat.withinBudget {a b m : ℕ} : {r : ℕ} → Strat a b m r → ℕ → Prop
  | 0, Strat.done _, _ => True
  | _ + 1, Strat.step cnt next, budget =>
    (∑ i : Fin m, cnt i) ≤ budget ∧ ∀ extra, (next extra).withinBudget (budget - ∑ i : Fin m, cnt i)

def Strat.valid {a b m : ℕ} (e : ℕ) :
    {r : ℕ} → Strat a b m r → Hist a b m → ℕ → ℕ → Prop
  | 0, Strat.done guess, h, _, _ =>
    ∀ y : Fin m → Reply a b, (∑ i : Fin m, disCount h i (y i)) ≤ e → guess = y
  | _ + 1, Strat.step cnt next, h, budget, z =>
    (∑ i : Fin m, cnt i) ≤ budget ∧
    (∀ extra, (next extra).withinBudget (budget - ∑ i : Fin m, cnt i)) ∧
    ∀ (extra : Fin m → List (Reply a b)),
      (∀ i, (extra i).length ≤ cnt i) →
      (∑ i : Fin m, (cnt i - (extra i).length)) ≤ z →
      (next extra).valid e (fun i => h i ++ extra i)
        (budget - ∑ i : Fin m, cnt i)
        (z - ∑ i : Fin m, (cnt i - (extra i).length))

def dummyStrat {a b m : ℕ} : (r : ℕ) → Strat a b m r
  | 0 => Strat.done (fun _ => none)
  | r + 1 => Strat.step (fun _ => 0) (fun _ => dummyStrat r)

lemma dummyStrat_withinBudget {a b m : ℕ} :
    ∀ (r : ℕ) (bud : ℕ), (dummyStrat (a := a) (b := b) (m := m) r).withinBudget bud
  | 0, _ => trivial
  | r + 1, bud => ⟨by simp, fun _ => dummyStrat_withinBudget r _⟩

lemma Strat.valid_withinBudget {a b m e : ℕ} :
    ∀ {r : ℕ} {st : Strat a b m r} {h : Hist a b m} {bud z : ℕ},
      st.valid e h bud z → st.withinBudget bud
  | 0, Strat.done _, _, _, _, _ => trivial
  | _ + 1, Strat.step _ _, _, _, _, h => ⟨h.1, h.2.1⟩

lemma strat_zero {a b m : ℕ} (e : ℕ) :
    ∀ (r : ℕ) (h : Hist a b m) (budget z : ℕ),
      (∀ y : Fin m → Reply a b, (∑ i : Fin m, disCount h i (y i)) ≤ e → majVal h = y) →
      ∃ st : Strat a b m r, st.valid e h budget z := by
  intro r
  induction r with
  | zero => intro h _ _ huniq; exact ⟨Strat.done (majVal h), huniq⟩
  | succ r ih =>
    intro h budget z huniq
    have hnext : ∀ (extra : Fin m → List (Reply a b)),
        (∀ i, (extra i).length ≤ 0) →
        ∃ st : Strat a b m r, st.valid e (fun i => h i ++ extra i) (budget - ∑ _ : Fin m, 0) (z - ∑ i : Fin m, (0 - (extra i).length)) := by
      intro extra hex
      have hemp : ∀ i, extra i = [] := fun i => List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hex i))
      have hEq : (fun i => h i ++ extra i) = h := by funext i; rw [hemp i, List.append_nil]
      rw [hEq]
      exact ih h _ _ huniq
    refine ⟨Strat.step (fun _ => 0) (fun extra => if h0 : ∀ i, (extra i).length ≤ 0 then (hnext extra h0).choose else dummyStrat r), ?_⟩
    refine ⟨by simp, fun extra => ?_, fun extra hex _ => ?_⟩
    · dsimp only
      by_cases h0 : ∀ i, (extra i).length ≤ 0
      · rw [dif_pos h0]; exact Strat.valid_withinBudget (hnext extra h0).choose_spec
      · rw [dif_neg h0]; exact dummyStrat_withinBudget r _
    · dsimp only; rw [dif_pos hex]
      exact (hnext extra hex).choose_spec

lemma strat_of_one_survivor {a b m : ℕ} (e : ℕ) (r : ℕ) (hr : 1 ≤ r)
    (h : Hist a b m) (budget z : ℕ)
    (hcond :
      let M := ∑ i : Fin m, minDisVal h i
      let S := (Finset.univ : Finset (Fin m)).filter (fun i =>
        M + (h i).length ≤ e + 2 * minDisVal h i)
      e < M ∨ (S.card ≤ 1 ∧
        ∀ i ∈ S, (e - M) + ((e - M) + 2 * minDisVal h i - (h i).length) + 1 + z ≤ budget)) :
    ∃ st : Strat a b m r, st.valid e h budget z := by
  cases r with
  | zero => omega
  | succ r =>
    let M := ∑ j : Fin m, minDisVal h j
    let S := (Finset.univ : Finset (Fin m)).filter (fun j =>
      M + (h j).length ≤ e + 2 * minDisVal h j)
    rcases hcond with hgt | ⟨hSc, hbud⟩
    · apply strat_zero e (r + 1) h budget z
      intro y hy
      have hle : M ≤ e := le_trans (Finset.sum_le_sum (fun j _ => minDisVal_le h j (y j))) hy
      omega
    · by_cases hM : M ≤ e
      · let cnt : Fin m → ℕ := fun i =>
          if i ∈ S then (e - M) + ((e - M) + 2 * minDisVal h i - (h i).length) + 1 + z else 0
        have hsum_le : (∑ i : Fin m, cnt i) ≤ budget := by
          dsimp only [cnt]
          rw [Finset.sum_ite_mem, Finset.univ_inter]
          change S.card ≤ 1 at hSc
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hSc with h0 | h1'
          · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]; exact Nat.zero_le _
          · obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp h1'
            rw [hi0, Finset.sum_singleton]
            exact hbud i0 (by change i0 ∈ S; rw [hi0]; exact Finset.mem_singleton_self i0)
        have hstep : ∀ (extra : Fin m → List (Reply a b)),
            (∀ i, (extra i).length ≤ cnt i) →
            (∑ i : Fin m, (cnt i - (extra i).length)) ≤ z →
            ∃ st : Strat a b m r, st.valid e (fun i => h i ++ extra i)
              (budget - ∑ i : Fin m, cnt i) (z - ∑ i : Fin m, (cnt i - (extra i).length)) := by
          intro extra hex hz
          apply strat_zero
          intro y hy
          funext i
          by_contra hne
          let h' : Hist a b m := fun k => h k ++ extra k
          by_cases hiS : i ∈ S
          · have hcnt_i : cnt i = (e - M) + ((e - M) + 2 * minDisVal h i - (h i).length) + 1 + z := by
              dsimp only [cnt]; simp [hiS]
            have hzi_le : cnt i - (extra i).length ≤ z :=
              le_trans (Finset.single_le_sum (f := fun j => cnt j - (extra j).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hz
            have hlen_ge : (e - M) + ((e - M) + 2 * minDisVal h i - (h i).length) + 1 ≤ (extra i).length := by omega
            have hlen'_ge : 2 * (e - (M - minDisVal h i)) + 1 ≤ (h' i).length := by
              have hlen_app : (h' i).length = (h i).length + (extra i).length := List.length_append
              have hmi_le : minDisVal h i ≤ M :=
                Finset.single_le_sum (f := fun j => minDisVal h j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              have hS_i : M + (h i).length ≤ e + 2 * minDisVal h i := (Finset.mem_filter.mp hiS).2
              omega
            have hpair : (h' i).length ≤ disCount h' i (majVal h' i) + disCount h' i (y i) :=
              disCount_add_ge_len h' i hne
            have hmin_le : disCount h' i (majVal h' i) ≤ disCount h' i (y i) := minDisVal_le h' i (y i)
            have hother : M - minDisVal h i ≤ ∑ j ∈ Finset.univ.erase i, disCount h' j (y j) := by
              have h1 : M - minDisVal h i = ∑ j ∈ Finset.univ.erase i, minDisVal h j := by
                have hsum := Finset.add_sum_erase Finset.univ (fun j => minDisVal h j) (Finset.mem_univ i)
                omega
              rw [h1]
              exact Finset.sum_le_sum (fun j _ => le_trans (minDisVal_mono_append h extra j) (minDisVal_le h' j (y j)))
            have hsum_split : disCount h' i (y i) + ∑ j ∈ Finset.univ.erase i, disCount h' j (y j) =
                ∑ j : Fin m, disCount h' j (y j) :=
              Finset.add_sum_erase Finset.univ (fun j => disCount h' j (y j)) (Finset.mem_univ i)
            have hy' : ∑ j : Fin m, disCount h' j (y j) ≤ e := hy
            omega
          · have hnotS : e + 2 * minDisVal h i < M + (h i).length := by
              have := Finset.mem_filter.not.mp hiS
              simp only [Finset.mem_univ, true_and, not_le] at this
              exact this
            have hcnt_0 : cnt i = 0 := by dsimp only [cnt]; simp [hiS]
            have hemp_i : extra i = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hcnt_0 ▸ hex i))
            have h'i_eq : h' i = h i := by dsimp only [h']; rw [hemp_i, List.append_nil]
            have hpair : (h i).length ≤ minDisVal h i + disCount h i (y i) := by
              have h1 : (h' i).length ≤ minDisVal h' i + disCount h' i (y i) := disCount_add_ge_len h' i hne
              have h2 : minDisVal h' i = minDisVal h i := minDisVal_congr h'i_eq
              have h3 : disCount h' i (y i) = disCount h i (y i) := by dsimp only [disCount]; rw [h'i_eq]
              rw [h'i_eq, h2, h3] at h1; exact h1
            have hdis_eq : disCount h' i (y i) = disCount h i (y i) := by
              dsimp only [disCount]; rw [h'i_eq]
            have hother : M - minDisVal h i ≤ ∑ j ∈ Finset.univ.erase i, disCount h' j (y j) := by
              have h1 : M - minDisVal h i = ∑ j ∈ Finset.univ.erase i, minDisVal h j := by
                have hsum := Finset.add_sum_erase Finset.univ (fun j => minDisVal h j) (Finset.mem_univ i)
                omega
              rw [h1]
              exact Finset.sum_le_sum (fun j _ => le_trans (minDisVal_mono_append h extra j) (minDisVal_le h' j (y j)))
            have hsum_split : disCount h' i (y i) + ∑ j ∈ Finset.univ.erase i, disCount h' j (y j) =
                ∑ j : Fin m, disCount h' j (y j) :=
              Finset.add_sum_erase Finset.univ (fun j => disCount h' j (y j)) (Finset.mem_univ i)
            have hmi_le : minDisVal h i ≤ M :=
              Finset.single_le_sum (f := fun j => minDisVal h j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            have hy' : ∑ j : Fin m, disCount h' j (y j) ≤ e := hy
            omega
        refine ⟨Strat.step cnt (fun extra =>
          if hok : (∀ i, (extra i).length ≤ cnt i) ∧ (∑ i : Fin m, (cnt i - (extra i).length)) ≤ z
          then (hstep extra hok.1 hok.2).choose
          else dummyStrat r), ?_⟩
        refine ⟨hsum_le, fun extra => ?_, fun extra hex hz => by
          dsimp only; rw [dif_pos ⟨hex, hz⟩]
          exact (hstep extra hex hz).choose_spec⟩
        dsimp only
        by_cases hok : (∀ i, (extra i).length ≤ cnt i) ∧ (∑ i : Fin m, (cnt i - (extra i).length)) ≤ z
        · rw [dif_pos hok]; exact Strat.valid_withinBudget (hstep extra hok.1 hok.2).choose_spec
        · rw [dif_neg hok]; exact dummyStrat_withinBudget r _
      · apply strat_zero e (r + 1) h budget z
        intro y hy
        have hle : M ≤ e := le_trans (Finset.sum_le_sum (fun j _ => minDisVal_le h j (y j))) hy
        omega

lemma win_to_strat {a b m : ℕ} (e : ℕ) (r : ℕ) (hr : 1 ≤ r) :
    ∀ (k z s : ℕ) (h : Hist a b m) (budget : ℕ), Win r k z s →
      (let M := ∑ i : Fin m, minDisVal h i
       let S := (Finset.univ : Finset (Fin m)).filter (fun i =>
         M + (h i).length ≤ e + 2 * minDisVal h i)
       e < M ∨ (S.card ≤ k ∧
         (∑ i ∈ S, ((e - M) + 2 * minDisVal h i - (h i).length + 1)) + (e - M) + z + s ≤ budget)) →
      ∃ st : Strat a b m r, st.valid e h budget z := by
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      intro k z s h budget hwin hcond
      dsimp only [Win] at hwin
      apply strat_of_one_survivor e 1 (le_refl 1) h budget z
      rcases hcond with hgt | ⟨hSc, hbud⟩
      · exact Or.inl hgt
      · refine Or.inr ⟨le_trans hSc hwin, fun i hi => ?_⟩
        have h1 : (e - ∑ j, minDisVal h j) + 2 * minDisVal h i - (h i).length + 1 ≤
            ∑ j ∈ (Finset.univ : Finset (Fin m)).filter (fun j =>
              (∑ l, minDisVal h l) + (h j).length ≤ e + 2 * minDisVal h j),
              ((e - ∑ l, minDisVal h l) + 2 * minDisVal h j - (h j).length + 1) :=
          Finset.single_le_sum (f := fun j => (e - ∑ l, minDisVal h l) + 2 * minDisVal h j - (h j).length + 1)
            (fun _ _ => Nat.zero_le _) hi
        omega
    | succ r =>
      intro k z s h budget hwin hcond
      dsimp only [Win] at hwin
      rcases hwin with hk1 | ⟨a_vec, ha_one, ha_rec⟩
      · apply strat_of_one_survivor e (r + 2) (by omega) h budget z
        rcases hcond with hgt | ⟨hSc, hbud⟩
        · exact Or.inl hgt
        · refine Or.inr ⟨le_trans hSc hk1, fun i hi => ?_⟩
          have h1 : (e - ∑ j, minDisVal h j) + 2 * minDisVal h i - (h i).length + 1 ≤
              ∑ j ∈ (Finset.univ : Finset (Fin m)).filter (fun j =>
                (∑ l, minDisVal h l) + (h j).length ≤ e + 2 * minDisVal h j),
                ((e - ∑ l, minDisVal h l) + 2 * minDisVal h j - (h j).length + 1) :=
            Finset.single_le_sum (f := fun j => (e - ∑ l, minDisVal h l) + 2 * minDisVal h j - (h j).length + 1)
              (fun _ _ => Nat.zero_le _) hi
          omega
      · let M := ∑ i : Fin m, minDisVal h i
        let S := (Finset.univ : Finset (Fin m)).filter (fun i =>
          M + (h i).length ≤ e + 2 * minDisVal h i)
        rcases hcond with hgt | ⟨hSc, hbud⟩
        · exact strat_of_one_survivor e (r + 2) (by omega) h budget z (Or.inl hgt)
        · by_cases hM : M ≤ e
          · let iso := S.orderIsoOfFin rfl
            let emb : Fin S.card ↪ Fin k := ⟨Fin.castLE hSc, fun x y hxy => Fin.ext (congrArg (fun z : Fin k => z.val) hxy)⟩
            let aS : Fin m → ℕ := fun i =>
              if hi : i ∈ S then min (a_vec (emb (iso.symm ⟨i, hi⟩))) z else 0
            have haS_le_z : ∀ i, aS i ≤ z := by
              intro i; dsimp only [aS]; split_ifs
              · exact Nat.min_le_right _ _
              · exact Nat.zero_le _
            have haS_one : ∀ i ∈ S, (S.erase i).sum aS ≤ s := by
              intro i hi
              let idx0 := iso.symm ⟨i, hi⟩
              have hsum_le1 : (S.erase i).sum aS ≤
                  ((Finset.univ : Finset (Fin S.card)).erase idx0).sum (fun j => a_vec (emb j)) := by
                have h1 : (S.erase i).sum aS ≤
                    (S.erase i).sum (fun x => if hx : x ∈ S then a_vec (emb (iso.symm ⟨x, hx⟩)) else 0) :=
                  Finset.sum_le_sum (fun x _ => by show aS x ≤ _; dsimp only [aS]; split_ifs; exact Nat.min_le_left _ _; exact le_refl 0)
                refine le_trans h1 (le_of_eq ?_)
                refine Finset.sum_bij (fun x hx => iso.symm ⟨x, Finset.mem_of_mem_erase hx⟩) ?_ ?_ ?_ ?_
                · intro x hx
                  refine Finset.mem_erase.mpr ⟨fun heq => ?_, Finset.mem_univ _⟩
                  have := congrArg (fun t => (iso t).1) heq
                  simp only [idx0, OrderIso.apply_symm_apply] at this
                  exact (Finset.mem_erase.mp hx).1 this
                · intro x1 hx1 x2 hx2 heq
                  have := congrArg (fun t => (iso t).1) heq
                  simpa only [OrderIso.apply_symm_apply] using this
                · intro j hj
                  refine ⟨(iso j).1, Finset.mem_erase.mpr ⟨fun heq => ?_, (iso j).2⟩, ?_⟩
                  · exact (Finset.mem_erase.mp hj).1 (iso.injective (Subtype.ext (heq.trans (by simp [idx0]))))
                  · simp [OrderIso.symm_apply_apply]
                · intro x hx
                  have hxS : x ∈ S := Finset.mem_of_mem_erase hx
                  simp [hxS]
              have hsub : ((Finset.univ : Finset (Fin S.card)).erase idx0).map emb ⊆ Finset.univ.erase (emb idx0) := by
                intro x hx; rcases Finset.mem_map.mp hx with ⟨j, hj, rfl⟩
                exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hj).1 (emb.injective h), Finset.mem_univ _⟩
              have hle : ((Finset.univ : Finset (Fin S.card)).erase idx0).sum (fun j => a_vec (emb j)) ≤
                  (Finset.univ.erase (emb idx0)).sum a_vec := by
                rw [← Finset.sum_map _ emb a_vec]
                exact Finset.sum_le_sum_of_subset hsub
              exact le_trans hsum_le1 (le_trans hle (ha_one (emb idx0)))
            by_cases hS1 : S.card ≤ 1
            · apply strat_of_one_survivor e (r + 2) (by omega) h budget z
              refine Or.inr ⟨hS1, fun i hi => ?_⟩
              have h1 : (e - M) + 2 * minDisVal h i - (h i).length + 1 ≤
                  ∑ j ∈ S, ((e - M) + 2 * minDisVal h j - (h j).length + 1) :=
                Finset.single_le_sum (f := fun j => (e - M) + 2 * minDisVal h j - (h j).length + 1)
                  (fun _ _ => Nat.zero_le _) hi
              change (∑ j ∈ S, ((e - M) + 2 * minDisVal h j - (h j).length + 1)) + (e - M) + z + s ≤ budget at hbud
              omega
            · have hS2 : 2 ≤ S.card := by omega
              let cnt : Fin m → ℕ := fun i =>
                if i ∈ S then (e - M) + 2 * minDisVal h i - (h i).length + 1 + aS i else 0
              have hcnt_sum : ∑ i : Fin m, cnt i =
                  (∑ i ∈ S, ((e - M) + 2 * minDisVal h i - (h i).length + 1)) + S.sum aS := by
                dsimp only [cnt]
                rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_add_distrib]
              have hsum_aS_le : S.sum aS ≤ z + s := by
                obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
                have h1 := haS_one i0 hi0
                have h2 := haS_le_z i0
                have hsplit : aS i0 + (S.erase i0).sum aS = S.sum aS := Finset.add_sum_erase S aS hi0
                omega
              have hbud'0 : (∑ i ∈ S, ((e - M) + 2 * minDisVal h i - (h i).length + 1)) + (e - M) + z + s ≤ budget := hbud
              have hcnt_le : ∑ i : Fin m, cnt i ≤ budget := by omega
              have hstep : ∀ (extra : Fin m → List (Reply a b)),
                  (∀ i, (extra i).length ≤ cnt i) →
                  (∑ i : Fin m, (cnt i - (extra i).length)) ≤ z →
                  ∃ st : Strat a b m (r + 1), st.valid e (fun i => h i ++ extra i)
                    (budget - ∑ i : Fin m, cnt i) (z - ∑ i : Fin m, (cnt i - (extra i).length)) := by
                intro extra hex hz
                let h' : Hist a b m := fun i => h i ++ extra i
                let M' := ∑ i : Fin m, minDisVal h' i
                let S' := (Finset.univ : Finset (Fin m)).filter (fun i =>
                  M' + (h' i).length ≤ e + 2 * minDisVal h' i)
                by_cases hM' : M' ≤ e
                · have hM_mono : M ≤ M' := Finset.sum_le_sum (fun j _ => minDisVal_mono_append h extra j)
                  let δ : Fin m → ℕ := fun i => minDisVal h' i - minDisVal h i
                  have hδ_eq : ∀ i, minDisVal h' i = minDisVal h i + δ i := fun i => by
                    have hmon : minDisVal h i ≤ minDisVal h' i := minDisVal_mono_append h extra i
                    dsimp only [δ]; omega
                  have hM'_eq : M' = M + ∑ i : Fin m, δ i := by
                    dsimp only [M', M]; rw [← Finset.sum_add_distrib]
                    exact Finset.sum_congr rfl (fun i _ => hδ_eq i)
                  have hS'_sub : S' ⊆ S := by
                    intro i hi
                    by_contra hnot
                    have hcnt0 : cnt i = 0 := by dsimp only [cnt]; simp [hnot]
                    have hemp : extra i = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hcnt0 ▸ hex i))
                    have h'i : h' i = h i := by dsimp only [h']; rw [hemp, List.append_nil]
                    have hmi : minDisVal h' i = minDisVal h i := minDisVal_congr h'i
                    have h1 := (Finset.mem_filter.mp hi).2
                    have h2 := Finset.mem_filter.not.mp hnot
                    simp only [Finset.mem_univ, true_and, not_le] at h2
                    rw [h'i, hmi] at h1
                    omega
                  have hδ_zero : ∀ i ∉ S, δ i = 0 := by
                    intro i hi
                    have hcnt0 : cnt i = 0 := by dsimp only [cnt]; simp [hi]
                    have hemp : extra i = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hcnt0 ▸ hex i))
                    have h'i : h' i = h i := by dsimp only [h']; rw [hemp, List.append_nil]
                    have hmi : minDisVal h' i = minDisVal h i := minDisVal_congr h'i
                    dsimp only [δ]; omega
                  have hΔ_sum : ∑ i : Fin m, δ i = S.sum δ := by
                    rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => hδ_zero i hi)]
                  have hM'_S : M' = M + S.sum δ := by rw [hM'_eq, hΔ_sum]
                  let zi : Fin m → ℕ := fun i => cnt i - (extra i).length
                  have hzi_zero : ∀ i ∉ S, zi i = 0 := by
                    intro i hi; dsimp only [zi, cnt]; simp [hi]
                  have hz_sum : ∑ i : Fin m, zi i = S.sum zi := by
                    rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => hzi_zero i hi)]
                  have hSzi_le : S.sum zi ≤ z := by rw [← hz_sum]; exact hz
                  have hsurv_eq : ∀ i ∈ S',
                      ((e - M') + 2 * minDisVal h' i - (h' i).length + 1) + (aS i + 1) + S.sum δ =
                      zi i + 2 * δ i + 1 := by
                    intro i hi
                    have hiS : i ∈ S := hS'_sub hi
                    have hSi : M + (h i).length ≤ e + 2 * minDisVal h i := (Finset.mem_filter.mp hiS).2
                    have hS'i : M' + (h' i).length ≤ e + 2 * minDisVal h' i := (Finset.mem_filter.mp hi).2
                    have hcnt_i : cnt i = (e - M) + 2 * minDisVal h i - (h i).length + 1 + aS i := by
                      dsimp only [cnt]; simp [hiS]
                    have hlen_app : (h' i).length = (h i).length + (extra i).length := List.length_append
                    have hlen_le : (extra i).length ≤ cnt i := hex i
                    have hzi_i : zi i = cnt i - (extra i).length := rfl
                    have hmi_eq := hδ_eq i
                    omega
                  by_cases hS'1 : S'.card ≤ 1
                  · apply strat_of_one_survivor e (r + 1) (by omega) h'
                      (budget - ∑ i : Fin m, cnt i) (z - ∑ i : Fin m, zi i)
                    refine Or.inr ⟨hS'1, fun i hi => ?_⟩
                    have hiS : i ∈ S := hS'_sub hi
                    have heq_i := hsurv_eq i hi
                    have hδi_le : δ i ≤ S.sum δ := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hiS
                    have hzi_le : zi i ≤ S.sum zi := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hiS
                    have ha_other : (S.erase i).sum aS ≤ s := haS_one i hiS
                    have ha_split : aS i + (S.erase i).sum aS = S.sum aS := Finset.add_sum_erase S aS hiS
                    omega
                  · have hS'2 : 2 ≤ S'.card := by omega
                    have hsum_surv :
                        (∑ i ∈ S', ((e - M') + 2 * minDisVal h' i - (h' i).length + 1)) +
                        S'.sum (fun i => aS i + 1) + S'.card * S.sum δ =
                        S'.sum zi + 2 * S'.sum δ + S'.card := by
                      have h1 := Finset.sum_congr rfl (fun i hi => hsurv_eq i hi)
                      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.mul_sum] at h1 ⊢
                      exact h1
                    have hδ_sub : S'.sum δ ≤ S.sum δ := Finset.sum_le_sum_of_subset hS'_sub
                    have hδ_ineq : 2 * S'.sum δ ≤ S'.card * S.sum δ := by
                      calc 2 * S'.sum δ ≤ 2 * S.sum δ := Nat.mul_le_mul_left 2 hδ_sub
                        _ ≤ S'.card * S.sum δ := Nat.mul_le_mul_right _ hS'2
                    have hzi_sub : S'.sum zi ≤ S.sum zi := Finset.sum_le_sum_of_subset hS'_sub
                    have ha_le_z : S'.sum (fun i => aS i + 1) ≤ z := by
                      have hcard_le : S'.card ≤ ∑ i ∈ S', ((e - M') + 2 * minDisVal h' i - (h' i).length + 1) := by
                        calc S'.card = S'.sum (fun _ => 1) := by simp
                          _ ≤ _ := Finset.sum_le_sum (fun _ _ => by omega)
                      omega
                    have hrest_z : z - S.sum zi ≤ z - S'.sum (fun i => aS i + 1) := by
                      have hcard_le : S'.card ≤ ∑ i ∈ S', ((e - M') + 2 * minDisVal h' i - (h' i).length + 1) := by
                        calc S'.card = S'.sum (fun _ => 1) := by simp
                          _ ≤ _ := Finset.sum_le_sum (fun _ _ => by omega)
                      omega
                    let gT : {x // x ∈ S'} → Fin k := fun x => emb (iso.symm ⟨x.1, hS'_sub x.2⟩)
                    have hgT_inj : Function.Injective gT := fun x1 x2 heq =>
                      Subtype.ext (congrArg (fun z : ↥S => z.1) (iso.symm.injective (emb.injective heq)))
                    let T : Finset (Fin k) := S'.attach.image gT
                    have hT_card : T.card = S'.card := by
                      dsimp only [T]
                      rw [Finset.card_image_of_injective _ hgT_inj, Finset.card_attach]
                    have hT_sum : T.sum (fun i => a_vec i + 1) = S'.sum (fun i => aS i + 1) := by
                      dsimp only [T]
                      rw [Finset.sum_image (fun x1 _ x2 _ heq => hgT_inj heq)]
                      rw [← Finset.sum_attach S' (fun i => aS i + 1)]
                      refine Finset.sum_congr rfl (fun x _ => ?_)
                      have hx_lt : aS x.1 + 1 ≤ z :=
                        le_trans (Finset.single_le_sum (f := fun i => aS i + 1) (fun _ _ => Nat.zero_le _) x.2) ha_le_z
                      simp only [aS, hS'_sub x.2, ↓reduceDIte, gT] at hx_lt ⊢
                      have hmin : min (a_vec (emb (iso.symm ⟨x.1, hS'_sub x.2⟩))) z = a_vec (emb (iso.symm ⟨x.1, hS'_sub x.2⟩)) := by omega
                      rw [hmin]
                    have hrest_le : (S \ S').sum aS ≤ (Finset.univ \ T).sum a_vec := by
                      let f : {x // x ∈ S \ S'} → Fin k := fun x => emb (iso.symm ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩)
                      have hf_inj : Function.Injective f := fun x1 x2 heq =>
                        Subtype.ext (congrArg (fun z : ↥S => z.1) (iso.symm.injective (emb.injective heq)))
                      have himg_sub : (S \ S').attach.image f ⊆ Finset.univ \ T := by
                        intro y hy
                        rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
                        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
                        rcases Finset.mem_image.mp hmem with ⟨x', _, heq⟩
                        have hval : x'.1 = x.1 := congrArg (fun z : ↥S => z.1) (iso.symm.injective (emb.injective heq))
                        exact (Finset.mem_sdiff.mp x.2).2 (hval ▸ x'.2)
                      have h1 : (S \ S').sum aS ≤ ((S \ S').attach.image f).sum a_vec := by
                        rw [Finset.sum_image (fun x1 _ x2 _ heq => hf_inj heq), ← Finset.sum_attach (S \ S') aS]
                        refine Finset.sum_le_sum (fun x _ => ?_)
                        simp only [aS, (Finset.mem_sdiff.mp x.2).1, ↓reduceDIte, f]
                        exact Nat.min_le_left _ _
                      exact le_trans h1 (Finset.sum_le_sum_of_subset himg_sub)
                    have hwinT := ha_rec T (by omega) (by rw [hT_sum]; exact ha_le_z)
                    rw [hT_card, hT_sum] at hwinT
                    have hwinT' := Win_mono hwinT (le_refl _) hrest_z (by omega : s - (Finset.univ \ T).sum a_vec ≤ s - (S \ S').sum aS)
                    have hS_split_a : S'.sum aS + (S \ S').sum aS = S.sum aS := (add_comm _ _).trans (Finset.sum_sdiff hS'_sub)
                    have hS'_sum_a1 : S'.sum (fun i => aS i + 1) = S'.sum aS + S'.card := by
                      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
                    have hbud' :
                        (∑ i ∈ S', ((e - M') + 2 * minDisVal h' i - (h' i).length + 1)) +
                        (e - M') + (z - S.sum zi) + (s - (S \ S').sum aS) ≤ budget - ∑ i : Fin m, cnt i := by
                      have hs_ge : (S \ S').sum aS ≤ s := by
                        obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (by omega : 0 < S'.card)
                        have hsub_er : S \ S' ⊆ S.erase i0 := by
                          intro x hx
                          exact Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_sdiff.mp hx).2 (heq ▸ hi0), (Finset.mem_sdiff.mp hx).1⟩
                        exact le_trans (Finset.sum_le_sum_of_subset hsub_er) (haS_one i0 (hS'_sub hi0))
                      omega
                    have hres := ih (by omega) S'.card (z - S.sum zi) (s - (S \ S').sum aS) h'
                      (budget - ∑ i : Fin m, cnt i) hwinT' (Or.inr ⟨le_refl _, hbud'⟩)
                    rw [← hz_sum] at hres; exact hres
                · exact strat_of_one_survivor e (r + 1) (by omega) h'
                    (budget - ∑ i : Fin m, cnt i) (z - ∑ i : Fin m, (cnt i - (extra i).length)) (Or.inl (by omega))
              refine ⟨Strat.step cnt (fun extra =>
                if hok : (∀ i, (extra i).length ≤ cnt i) ∧ (∑ i : Fin m, (cnt i - (extra i).length)) ≤ z
                then (hstep extra hok.1 hok.2).choose
                else dummyStrat (r + 1)), ?_⟩
              refine ⟨hcnt_le, fun extra => ?_, fun extra hex hz => by
                dsimp only; rw [dif_pos ⟨hex, hz⟩]
                exact (hstep extra hex hz).choose_spec⟩
              dsimp only
              by_cases hok : (∀ i, (extra i).length ≤ cnt i) ∧ (∑ i : Fin m, (cnt i - (extra i).length)) ≤ z
              · rw [dif_pos hok]; exact Strat.valid_withinBudget (hstep extra hok.1 hok.2).choose_spec
              · rw [dif_neg hok]; exact dummyStrat_withinBudget (r + 1) _
          · exact strat_of_one_survivor e (r + 2) (by omega) h budget z (Or.inl (by omega))

def prefSum {m : ℕ} (cnt : Fin m → ℕ) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => i.val < k)).sum cnt

lemma prefSum_zero {m : ℕ} (cnt : Fin m → ℕ) : prefSum cnt 0 = 0 := by
  simp [prefSum]

lemma prefSum_succ {m : ℕ} (cnt : Fin m → ℕ) {k : ℕ} (hk : k < m) :
    prefSum cnt (k + 1) = prefSum cnt k + cnt ⟨k, hk⟩ := by
  dsimp only [prefSum]
  have hEq : Finset.univ.filter (fun i : Fin m => i.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin m => i.val < k)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h; by_cases hx : x.val = k
      · exact Or.inl (Fin.ext hx)
      · exact Or.inr (by omega)
    · rintro (rfl | h)
      · simp
      · omega
  rw [hEq, Finset.sum_insert (by simp), add_comm]

lemma prefSum_full {m : ℕ} (cnt : Fin m → ℕ) : prefSum cnt m = ∑ i : Fin m, cnt i := by
  dsimp only [prefSum]
  have hEq : Finset.univ.filter (fun i : Fin m => i.val < m) = Finset.univ := by
    ext x; simp [x.isLt]
  rw [hEq]

lemma prefSum_mono {m : ℕ} (cnt : Fin m → ℕ) {k1 k2 : ℕ} (h : k1 ≤ k2) :
    prefSum cnt k1 ≤ prefSum cnt k2 :=
  Finset.sum_le_sum_of_subset (fun x hx => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hx).2 h⟩)

def slotToSite {m : ℕ} (cnt : Fin m → ℕ) (j : ℕ) : Option (Fin m) :=
  let s := Finset.univ.filter (fun i : Fin m => prefSum cnt i.val ≤ j ∧ j < prefSum cnt (i.val + 1))
  if h : s.Nonempty then some (s.min' h) else none

lemma slotToSite_eq_some_iff {m : ℕ} (cnt : Fin m → ℕ) (j : ℕ) (i : Fin m) :
    slotToSite cnt j = some i ↔ prefSum cnt i.val ≤ j ∧ j < prefSum cnt (i.val + 1) := by
  dsimp only [slotToSite]
  let s := Finset.univ.filter (fun l : Fin m => prefSum cnt l.val ≤ j ∧ j < prefSum cnt (l.val + 1))
  have huniq : ∀ l1 ∈ s, ∀ l2 ∈ s, l1 = l2 := by
    intro l1 h1 l2 h2
    have p1 := (Finset.mem_filter.mp h1).2
    have p2 := (Finset.mem_filter.mp h2).2
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := prefSum_mono cnt (show l1.val + 1 ≤ l2.val by omega); omega
    · have := prefSum_mono cnt (show l2.val + 1 ≤ l1.val by omega); omega
  constructor
  · intro heq
    by_cases hne : s.Nonempty
    · rw [dif_pos hne] at heq
      have hi : i = s.min' hne := (Option.some.inj heq).symm
      rw [hi]
      exact (Finset.mem_filter.mp (Finset.min'_mem s hne)).2
    · rw [dif_neg hne] at heq; exact absurd heq (by simp)
  · intro hi
    have him : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hne : s.Nonempty := ⟨i, him⟩
    rw [dif_pos hne]
    congr 1
    exact huniq (s.min' hne) (Finset.min'_mem s hne) i him

lemma slotToSite_isSome_iff {m : ℕ} (cnt : Fin m → ℕ) (j : ℕ) :
    (slotToSite cnt j).isSome ↔ j < ∑ i : Fin m, cnt i := by
  rw [← prefSum_full cnt]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp h
    have h1 := (slotToSite_eq_some_iff cnt j i).mp hi
    exact lt_of_lt_of_le h1.2 (prefSum_mono cnt i.isLt)
  · intro hlt
    have haux : ∀ k ≤ m, j < prefSum cnt k → ∃ i : Fin m, i.val < k ∧ prefSum cnt i.val ≤ j ∧ j < prefSum cnt (i.val + 1) := by
      intro k
      induction k with
      | zero => intro _ h; rw [prefSum_zero] at h; omega
      | succ k ih =>
        intro hk h
        by_cases hprev : j < prefSum cnt k
        · obtain ⟨i, hi1, hi2, hi3⟩ := ih (by omega) hprev
          exact ⟨i, by omega, hi2, hi3⟩
        · exact ⟨⟨k, by omega⟩, by dsimp only; omega, by dsimp only; omega, by dsimp only; exact h⟩
    obtain ⟨i, _, hi2, hi3⟩ := haux m (le_refl m) hlt
    rw [(slotToSite_eq_some_iff cnt j i).mpr ⟨hi2, hi3⟩]; rfl

lemma slotToSite_card {m n : ℕ} (cnt : Fin m → ℕ) (hsum : (∑ i : Fin m, cnt i) ≤ n) :
    (∀ i : Fin m, ((Finset.univ : Finset (Fin n)).filter (fun j => slotToSite cnt j.val = some i)).card = cnt i) ∧
    ((Finset.univ : Finset (Fin n)).filter (fun j => (slotToSite cnt j.val).isSome)).card = ∑ i : Fin m, cnt i := by
  constructor
  · intro i
    have hEq : (Finset.univ : Finset (Fin n)).filter (fun j => slotToSite cnt j.val = some i) =
        (Finset.range (cnt i)).attach.image (fun t => ⟨prefSum cnt i.val + t.1, by
          have ht : t.1 < cnt i := Finset.mem_range.mp t.2
          have h1 : prefSum cnt (i.val + 1) = prefSum cnt i.val + cnt i := prefSum_succ cnt i.isLt
          have h2 : prefSum cnt (i.val + 1) ≤ prefSum cnt m := prefSum_mono cnt i.isLt
          rw [prefSum_full] at h2; omega⟩) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, slotToSite_eq_some_iff, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
      have hsucc : prefSum cnt (i.val + 1) = prefSum cnt i.val + cnt i := prefSum_succ cnt i.isLt
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨j.val - prefSum cnt i.val, by omega, Fin.ext (by dsimp only; omega)⟩
      · rintro ⟨t, ht, heq⟩
        have hv : prefSum cnt i.val + t = j.val := congrArg Fin.val heq
        omega
    rw [hEq, Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
    intro t1 t2 heq
    have hv := congrArg Fin.val heq; dsimp only at hv
    exact Subtype.ext (by omega)
  · have hEq : (Finset.univ : Finset (Fin n)).filter (fun j => (slotToSite cnt j.val).isSome) =
        (Finset.range (∑ i : Fin m, cnt i)).attach.image (fun t => ⟨t.1, by
          have := Finset.mem_range.mp t.2; omega⟩) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, slotToSite_isSome_iff, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
      exact ⟨fun h => ⟨j.val, h, Fin.ext rfl⟩, fun ⟨t, ht, heq⟩ => by have := congrArg Fin.val heq; dsimp only at this; omega⟩
    rw [hEq, Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
    intro t1 t2 heq; exact Subtype.ext (congrArg Fin.val heq)

def extractExtra {a b m n : ℕ} (cnt : Fin m → ℕ) (row : Fin n → Option (Reply a b)) (i : Fin m) :
    List (Reply a b) :=
  (List.finRange n).filterMap (fun j => if slotToSite cnt j.val = some i then row j else none)

lemma extractExtra_props {a b m n : ℕ} (cnt : Fin m → ℕ) (hsum : (∑ i : Fin m, cnt i) ≤ n)
    (row : Fin n → Option (Reply a b)) :
    (∀ i : Fin m, (extractExtra cnt row i).length ≤ cnt i) ∧
    (∑ i : Fin m, (cnt i - (extractExtra cnt row i).length)) =
      ((Finset.univ : Finset (Fin n)).filter (fun j => (slotToSite cnt j.val).isSome ∧ (row j).isNone)).card ∧
    (∀ (y : Fin m → Reply a b),
      (∑ i : Fin m, ((extractExtra cnt row i).filter (fun r => decide (r ≠ y i))).length) =
      ((Finset.univ : Finset (Fin n)).filter (fun j => (row j).isSome ∧
        ∃ i, slotToSite cnt j.val = some i ∧ row j ≠ some (y i))).card) := by
  have hlen_each : ∀ i : Fin m,
      (extractExtra cnt row i).length =
        ((Finset.univ : Finset (Fin n)).filter (fun j => slotToSite cnt j.val = some i ∧ (row j).isSome)).card := by
    intro i
    dsimp only [extractExtra]
    have h1 : ∀ (L : List (Fin n)), L.Nodup →
        (L.filterMap (fun j => if slotToSite cnt j.val = some i then row j else none)).length =
        (L.toFinset.filter (fun j => slotToSite cnt j.val = some i ∧ (row j).isSome)).card := by
      intro L hnd
      induction L with
      | nil => simp
      | cons x xs ih =>
        obtain ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd
        rw [List.filterMap_cons, List.toFinset_cons, Finset.filter_insert]
        by_cases hcond : slotToSite cnt x.val = some i ∧ (row x).isSome
        · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hcond.2
          simp only [hcond.1, ↓reduceIte, hr, List.length_cons, Option.isSome_some, and_self]
          rw [Finset.card_insert_of_notMem (by simp [hx_not]), ih hnd_xs]
        · have hnone : (if slotToSite cnt x.val = some i then row x else none) = none := by
            by_cases h1 : slotToSite cnt x.val = some i
            · simp only [h1, ↓reduceIte]
              have h2 : ¬ (row x).isSome := fun hs => hcond ⟨h1, hs⟩
              cases hrx : row x with
              | none => rfl
              | some _ => simp [hrx] at h2
            · simp [h1]
          rw [hnone]
          simp only [hcond, ↓reduceIte]
          exact ih hnd_xs
    rw [h1 (List.finRange n) (List.nodup_finRange n)]
    congr 1; ext j; simp
  have hcards := slotToSite_card cnt hsum
  refine ⟨fun i => ?_, ?_, fun y => ?_⟩
  · rw [hlen_each i, ← hcards.1 i]
    exact Finset.card_le_card (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩)
  · have heach_diff : ∀ i : Fin m, cnt i - (extractExtra cnt row i).length =
        ((Finset.univ : Finset (Fin n)).filter (fun j => slotToSite cnt j.val = some i ∧ (row j).isNone)).card := by
      intro i
      rw [hlen_each i, ← hcards.1 i]
      have hdisj : Disjoint
          ((Finset.univ : Finset (Fin n)).filter (fun j => slotToSite cnt j.val = some i ∧ (row j).isSome))
          ((Finset.univ : Finset (Fin n)).filter (fun j => slotToSite cnt j.val = some i ∧ (row j).isNone)) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        cases hrx : row j <;> simp_all
      have hunion :
          ((Finset.univ : Finset (Fin n)).filter (fun j => slotToSite cnt j.val = some i ∧ (row j).isSome)) ∪
          ((Finset.univ : Finset (Fin n)).filter (fun j => slotToSite cnt j.val = some i ∧ (row j).isNone)) =
          (Finset.univ : Finset (Fin n)).filter (fun j => slotToSite cnt j.val = some i) := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases hrx : row j <;> simp
      have hsum_c := Finset.card_union_of_disjoint hdisj
      rw [hunion] at hsum_c; omega
    simp_rw [heach_diff]
    rw [← Finset.card_biUnion]
    · congr 1; ext j
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨i, hi, hnone⟩; exact ⟨by rw [hi]; rfl, hnone⟩
      · rintro ⟨hsome, hnone⟩; obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hsome; exact ⟨i, hi, hnone⟩
    · intro i1 _ i2 _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]; intro j h1 h2
      have e1 := (Finset.mem_filter.mp h1).2.1
      have e2 := (Finset.mem_filter.mp h2).2.1
      rw [e1] at e2; exact hne (Option.some.inj e2)
  · have heach_err : ∀ i : Fin m,
        ((extractExtra cnt row i).filter (fun r => decide (r ≠ y i))).length =
        ((Finset.univ : Finset (Fin n)).filter (fun j =>
          (row j).isSome ∧ slotToSite cnt j.val = some i ∧ row j ≠ some (y i))).card := by
      intro i
      dsimp only [extractExtra]
      have h1 : ∀ (L : List (Fin n)), L.Nodup →
          ((L.filterMap (fun j => if slotToSite cnt j.val = some i then row j else none)).filter
            (fun r => decide (r ≠ y i))).length =
          (L.toFinset.filter (fun j => (row j).isSome ∧ slotToSite cnt j.val = some i ∧ row j ≠ some (y i))).card := by
        intro L hnd
        induction L with
        | nil => simp
        | cons x xs ih =>
          obtain ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd
          rw [List.filterMap_cons, List.toFinset_cons, Finset.filter_insert]
          by_cases hsi : slotToSite cnt x.val = some i
          · cases hrx : row x with
            | none =>
              simp only [hsi, ↓reduceIte, hrx, Option.isSome_none, Bool.false_eq_true, false_and]
              exact ih hnd_xs
            | some r =>
              simp only [hsi, ↓reduceIte, hrx, List.filter_cons, Option.isSome_some, true_and, Option.some.injEq]
              by_cases hry : r = y i
              · simp only [hry, ne_eq, not_true_eq_false, decide_false, ↓reduceIte]
                exact ih hnd_xs
              · simp only [hry, ne_eq, not_false_eq_true, decide_true, Option.some.injEq, ↓reduceIte, List.length_cons]
                rw [Finset.card_insert_of_notMem (by simp [hx_not]), ih hnd_xs]
          · simp only [hsi, ↓reduceIte, false_and, and_false]
            exact ih hnd_xs
      rw [h1 (List.finRange n) (List.nodup_finRange n)]
      congr 1; ext j; simp
    simp_rw [heach_err]
    rw [← Finset.card_biUnion]
    · congr 1; ext j
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨i, hs, hsi, hne⟩ => ⟨hs, i, hsi, hne⟩, fun ⟨hs, i, hsi, hne⟩ => ⟨i, hs, hsi, hne⟩⟩
    · intro i1 _ i2 _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]; intro j h1 h2
      have e1 := (Finset.mem_filter.mp h1).2.2.1
      have e2 := (Finset.mem_filter.mp h2).2.2.1
      rw [e1] at e2; exact hne (Option.some.inj e2)

def runStrat {a b m n : ℕ} :
    {r : ℕ} → Strat a b m r → (Fin r → Fin n → Option (Reply a b)) →
      (Fin r → Fin n → Option (Fin m)) × (Fin m → Reply a b)
  | 0, Strat.done guess, _ => (fun i => Fin.elim0 i, guess)
  | _ + 1, Strat.step cnt next, t =>
    let extra := extractExtra cnt (t 0)
    let rest := runStrat (next extra) (fun i => t i.succ)
    (fun i j => Fin.cases (slotToSite cnt j.val) (fun i' => rest.1 i' j) i, rest.2)

lemma runStrat_nonanticip {a b m n : ℕ} :
    ∀ {r : ℕ} (st : Strat a b m r) (i : Fin r) (j : Fin n) (s t : Fin r → Fin n → Option (Reply a b)),
      (∀ earlier : Fin r, earlier < i → ∀ v, s earlier v = t earlier v) →
      (runStrat st s).1 i j = (runStrat st t).1 i j := by
  intro r
  induction r with
  | zero => intro _ i; exact Fin.elim0 i
  | succ r ih =>
    intro st i j s t hprev
    cases st with
    | step cnt next =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i' =>
        have h0 : s 0 = t 0 := by
          funext v
          exact hprev 0 (Fin.succ_pos i') v
        simp only [runStrat, Fin.cases_succ]
        rw [h0]
        exact ih (next (extractExtra cnt (t 0))) i' j (fun k => s k.succ) (fun k => t k.succ)
          (fun earlier he v => hprev earlier.succ (Fin.succ_lt_succ_iff.mpr he) v)

lemma runStrat_withinBudget {a b m n : ℕ} :
    ∀ {r : ℕ} (st : Strat a b m r) (budget : ℕ),
      budget ≤ n →
      st.withinBudget budget →
      ∀ (t : Fin r → Fin n → Option (Reply a b)),
        ((Finset.univ : Finset (Fin r × Fin n)).filter (fun ij => ((runStrat st t).1 ij.1 ij.2).isSome)).card ≤ budget := by
  intro r
  induction r with
  | zero => intro st _ _ _ _; cases st; simp
  | succ r ih =>
    intro st budget hbn hwb t
    cases st with
    | step cnt next =>
      obtain ⟨hcnt_le, hnext_wb⟩ := hwb
      have hsum_le_n : (∑ i : Fin m, cnt i) ≤ n := le_trans hcnt_le hbn
      let extra := extractExtra cnt (t 0)
      have hcard0 := (slotToSite_card cnt hsum_le_n).2
      have hsplit : ((Finset.univ : Finset (Fin (r + 1) × Fin n)).filter
          (fun ij => ((runStrat (Strat.step cnt next) t).1 ij.1 ij.2).isSome)).card =
          ((Finset.univ : Finset (Fin n)).filter (fun j => ((runStrat (Strat.step cnt next) t).1 0 j).isSome)).card +
          ((Finset.univ : Finset (Fin r × Fin n)).filter (fun ij => ((runStrat (next extra) (fun i => t i.succ)).1 ij.1 ij.2).isSome)).card := by
        let P : Fin (r + 1) → Fin n → Prop := fun i j => ((runStrat (Strat.step cnt next) t).1 i j).isSome
        let A := (Finset.univ : Finset (Fin (r + 1) × Fin n)).filter (fun ij => ij.1 = 0 ∧ P ij.1 ij.2)
        let B := (Finset.univ : Finset (Fin (r + 1) × Fin n)).filter (fun ij => ij.1 ≠ 0 ∧ P ij.1 ij.2)
        have hdisj : Disjoint A B := by
          rw [Finset.disjoint_left]; intro ij h1 h2
          exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
        have hunion : A ∪ B = (Finset.univ : Finset (Fin (r + 1) × Fin n)).filter (fun ij => P ij.1 ij.2) := by
          ext ij; simp only [Finset.mem_union, A, B, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h0 : ij.1 = 0 <;> simp [h0]
        have hA : A.card = ((Finset.univ : Finset (Fin n)).filter (fun j => P 0 j)).card := by
          refine Finset.card_bij (fun ij _ => ij.2) ?_ ?_ ?_
          · intro ij hij; have h1 := (Finset.mem_filter.mp hij).2; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1 ▸ h1.2⟩
          · intro ij1 h1 ij2 h2 heq
            exact Prod.ext ((Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm) heq
          · intro j hj; exact ⟨(0, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp hj).2⟩, rfl⟩
        have hB : B.card = ((Finset.univ : Finset (Fin r × Fin n)).filter (fun ij => P ij.1.succ ij.2)).card := by
          refine Finset.card_bij (fun ij hij => (ij.1.pred (Finset.mem_filter.mp hij).2.1, ij.2)) ?_ ?_ ?_
          · intro ij hij; have h1 := (Finset.mem_filter.mp hij).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩; rw [Fin.succ_pred]; exact h1.2
          · intro ij1 h1 ij2 h2 heq
            have hfst : ij1.1.pred (Finset.mem_filter.mp h1).2.1 = ij2.1.pred (Finset.mem_filter.mp h2).2.1 := congrArg Prod.fst heq
            have hfst' : ij1.1 = ij2.1 := by
              have := congrArg Fin.succ hfst; rwa [Fin.succ_pred, Fin.succ_pred] at this
            exact Prod.ext hfst' (congrArg (fun p : Fin r × Fin n => p.2) heq)
          · intro ij hij
            refine ⟨(ij.1.succ, ij.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_ne_zero _, (Finset.mem_filter.mp hij).2⟩,
              Prod.ext (Fin.ext (by simp)) rfl⟩
        rw [← hunion, Finset.card_union_of_disjoint hdisj, hA, hB]; rfl
      rw [hsplit]
      have h0_eq : ((Finset.univ : Finset (Fin n)).filter (fun j => ((runStrat (Strat.step cnt next) t).1 0 j).isSome)).card =
          ∑ i : Fin m, cnt i := hcard0
      have hrec := ih (next extra) (budget - ∑ i : Fin m, cnt i) (by omega) (hnext_wb extra) (fun i => t i.succ)
      omega

lemma runStrat_valid {a b m n e : ℕ} :
    ∀ {r : ℕ} (st : Strat a b m r) (h : Hist a b m) (budget z : ℕ),
      budget ≤ n →
      st.valid e h budget z →
      ∀ (t : Fin r → Fin n → Option (Reply a b)),
        ((Finset.univ : Finset (Fin r × Fin n)).filter (fun ij => ((runStrat st t).1 ij.1 ij.2).isSome)).card ≤ budget ∧
        (∀ y : Fin m → Reply a b,
          (∑ i : Fin m, disCount h i (y i)) +
            ((Finset.univ : Finset (Fin r × Fin n)).filter (fun ij => (t ij.1 ij.2).isSome ∧
              ∃ k, (runStrat st t).1 ij.1 ij.2 = some k ∧ t ij.1 ij.2 ≠ some (y k))).card ≤ e →
          ((Finset.univ : Finset (Fin r × Fin n)).filter (fun ij =>
            ((runStrat st t).1 ij.1 ij.2).isSome ∧ (t ij.1 ij.2).isNone)).card ≤ z →
          (runStrat st t).2 = y) := by
  intro r
  induction r with
  | zero =>
    intro st h budget z _ hval t
    cases st with
    | done guess =>
      refine ⟨by simp, fun y hy _ => ?_⟩
      apply hval y
      simpa using hy
  | succ r ih =>
    intro st h budget z hbn hval t
    have hcard_le := runStrat_withinBudget st budget hbn (Strat.valid_withinBudget hval) t
    cases st with
    | step cnt next =>
      obtain ⟨hcnt_le, _, hnext⟩ := hval
      have hsum_le_n : (∑ i : Fin m, cnt i) ≤ n := le_trans hcnt_le hbn
      let extra := extractExtra cnt (t 0)
      obtain ⟨hex_len, hex_er, hex_err⟩ := extractExtra_props cnt hsum_le_n (t 0)
      have hsplit_card : ∀ (P : Fin (r + 1) → Fin n → Prop) [∀ i j, Decidable (P i j)],
          ((Finset.univ : Finset (Fin (r + 1) × Fin n)).filter (fun ij => P ij.1 ij.2)).card =
          ((Finset.univ : Finset (Fin n)).filter (fun j => P 0 j)).card +
          ((Finset.univ : Finset (Fin r × Fin n)).filter (fun ij => P ij.1.succ ij.2)).card := by
        intro P _
        let A := (Finset.univ : Finset (Fin (r + 1) × Fin n)).filter (fun ij => ij.1 = 0 ∧ P ij.1 ij.2)
        let B := (Finset.univ : Finset (Fin (r + 1) × Fin n)).filter (fun ij => ij.1 ≠ 0 ∧ P ij.1 ij.2)
        have hdisj : Disjoint A B := by
          rw [Finset.disjoint_left]; intro ij h1 h2
          exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
        have hunion : A ∪ B = (Finset.univ : Finset (Fin (r + 1) × Fin n)).filter (fun ij => P ij.1 ij.2) := by
          ext ij; simp only [Finset.mem_union, A, B, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h0 : ij.1 = 0 <;> simp [h0]
        have hA : A.card = ((Finset.univ : Finset (Fin n)).filter (fun j => P 0 j)).card := by
          refine Finset.card_bij (fun ij _ => ij.2) ?_ ?_ ?_
          · intro ij hij; have h1 := (Finset.mem_filter.mp hij).2; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1 ▸ h1.2⟩
          · intro ij1 h1 ij2 h2 heq
            exact Prod.ext ((Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm) heq
          · intro j hj; exact ⟨(0, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp hj).2⟩, rfl⟩
        have hB : B.card = ((Finset.univ : Finset (Fin r × Fin n)).filter (fun ij => P ij.1.succ ij.2)).card := by
          refine Finset.card_bij (fun ij hij => (ij.1.pred (Finset.mem_filter.mp hij).2.1, ij.2)) ?_ ?_ ?_
          · intro ij hij
            have h1 := (Finset.mem_filter.mp hij).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [Fin.succ_pred]; exact h1.2
          · intro ij1 h1 ij2 h2 heq
            have hfst : ij1.1.pred (Finset.mem_filter.mp h1).2.1 = ij2.1.pred (Finset.mem_filter.mp h2).2.1 := congrArg Prod.fst heq
            have hfst' : ij1.1 = ij2.1 := by
              have := congrArg Fin.succ hfst; rwa [Fin.succ_pred, Fin.succ_pred] at this
            exact Prod.ext hfst' (congrArg (fun p : Fin r × Fin n => p.2) heq)
          · intro ij hij
            refine ⟨(ij.1.succ, ij.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_ne_zero _, (Finset.mem_filter.mp hij).2⟩,
              Prod.ext (Fin.ext (by simp)) rfl⟩
        rw [← hunion, Finset.card_union_of_disjoint hdisj, hA, hB]
      refine ⟨hcard_le, fun y hy hz => ?_⟩
      rw [hsplit_card (fun i j => ((runStrat (Strat.step cnt next) t).1 i j).isSome ∧ (t i j).isNone)] at hz
      rw [hsplit_card (fun i j => (t i j).isSome ∧ ∃ k, (runStrat (Strat.step cnt next) t).1 i j = some k ∧ t i j ≠ some (y k))] at hy
      simp only [runStrat, Fin.cases_zero, Fin.cases_succ] at hy hz ⊢
      have hz0 : (∑ i : Fin m, (cnt i - (extra i).length)) ≤ z := by dsimp only [extra]; rw [hex_er]; omega
      have hrec := (ih (next extra) (fun i => h i ++ extra i) (budget - ∑ i : Fin m, cnt i)
        (z - ∑ i : Fin m, (cnt i - (extra i).length)) (by omega) (hnext extra hex_len hz0) (fun i => t i.succ)).2
      apply hrec y
      · have hdis_sum : ∑ i : Fin m, disCount (fun k => h k ++ extra k) i (y i) =
            (∑ i : Fin m, disCount h i (y i)) +
            ∑ i : Fin m, ((extra i).filter (fun r => decide (r ≠ y i))).length := by
          simp_rw [disCount_append]; rw [Finset.sum_add_distrib]
        rw [hdis_sum]; dsimp only [extra]; rw [hex_err y]
        omega
      · dsimp only [extra]; rw [hex_er]; omega

lemma win_implies_solve (H : Board a b) (w z r e spare : ℕ) (hw : 0 < w) (hr : 1 ≤ r)
    (hwin : Win r (maxMatching H) z spare) :
    solve H w z r (maxMatching H * (e + 1) + e + z + spare) e := by
  let m := maxMatching H
  let n := m * (e + 1) + e + z + spare
  obtain ⟨q, hq_w, hq_inj⟩ := exists_cover_queries H
  let h0 : Hist a b m := fun _ => []
  have hM0 : ∑ i : Fin m, minDisVal h0 i = 0 := by
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have hle : minDisVal h0 i ≤ 0 := by simpa [minDisVal, h0] using disCount_le_len h0 i (majVal h0 i)
    omega
  have hS0 : (Finset.univ : Finset (Fin m)).filter (fun i =>
      (∑ j : Fin m, minDisVal h0 j) + (h0 i).length ≤ e + 2 * minDisVal h0 i) = Finset.univ := by
    ext i; simp [hM0, h0]
  have hbud0 : (∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i =>
      (∑ j : Fin m, minDisVal h0 j) + (h0 i).length ≤ e + 2 * minDisVal h0 i),
      ((e - ∑ j : Fin m, minDisVal h0 j) + 2 * minDisVal h0 i - (h0 i).length + 1)) +
      (e - ∑ j : Fin m, minDisVal h0 j) + z + spare ≤ n := by
    rw [hS0, hM0]
    have hmi0 : ∀ i : Fin m, minDisVal h0 i = 0 := fun i => by
      have hle : minDisVal h0 i ≤ 0 := by simpa [minDisVal, h0] using disCount_le_len h0 i (majVal h0 i)
      omega
    simp only [hmi0, h0, List.length_nil, mul_zero, add_zero, Nat.sub_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    dsimp only [n]; omega
  obtain ⟨st, hst⟩ := win_to_strat (a := a) (b := b) (m := m) e r hr m z spare h0 n hwin
    (Or.inr ⟨by rw [hS0, Finset.card_univ, Fintype.card_fin], hbud0⟩)
  let f : Fin r → Fin n → (Fin r → Fin n → Option (Reply a b)) → Option (Pin a b) :=
    fun i j t => ((runStrat st t).1 i j).map q
  let g : (Fin r → Fin n → Option (Reply a b)) → Board a b := fun t =>
    let y := (runStrat st t).2
    if hex : ∃ D ∈ H.powerset, ∀ k : Fin m, ans D (q k) = y k then hex.choose else ∅
  refine ⟨f, g, ?_, ?_, ?_, ?_⟩
  · intro i j t u hu
    dsimp only [f] at hu
    rcases Option.map_eq_some_iff.mp hu with ⟨k, _, rfl⟩
    rw [hq_w k]; exact hw
  · intro i j s t hprev
    dsimp only [f]
    rw [runStrat_nonanticip st i j s t hprev]
  · intro t
    have h1 := (runStrat_valid st h0 n z (le_refl n) hst t).1
    have hEq : (Finset.univ : Finset (Fin r × Fin n)).filter (fun ij => (f ij.1 ij.2 t).isSome) =
        (Finset.univ : Finset (Fin r × Fin n)).filter (fun ij => ((runStrat st t).1 ij.1 ij.2).isSome) := by
      ext ij; simp [f]
    rw [hEq]; exact h1
  · intro D hDH t _ herr her
    have hval := (runStrat_valid st h0 n z (le_refl n) hst t).2 (fun k => ans D (q k))
    have hdis0 : ∑ i : Fin m, disCount h0 i (ans D (q i)) = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have hle : disCount h0 i (ans D (q i)) ≤ 0 := by simpa [h0] using disCount_le_len h0 i (ans D (q i))
      omega
    have herr' : ((Finset.univ : Finset (Fin r × Fin n)).filter (fun ij => (t ij.1 ij.2).isSome ∧
        ∃ k, (runStrat st t).1 ij.1 ij.2 = some k ∧ t ij.1 ij.2 ≠ some (ans D (q k)))).card ≤ e := by
      refine le_trans (Finset.card_le_card (fun ij hij => ?_)) (by convert herr)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
      obtain ⟨hs, k, hk, hne⟩ := hij
      exact ⟨hs, q k, by simp [f, hk], hne⟩
    have her' : ((Finset.univ : Finset (Fin r × Fin n)).filter (fun ij =>
        ((runStrat st t).1 ij.1 ij.2).isSome ∧ (t ij.1 ij.2).isNone)).card ≤ z := by
      have hEq : (Finset.univ : Finset (Fin r × Fin n)).filter (fun ij =>
          ((runStrat st t).1 ij.1 ij.2).isSome ∧ (t ij.1 ij.2).isNone) =
          (Finset.univ : Finset (Fin r × Fin n)).filter (fun ij =>
          (f ij.1 ij.2 t).isSome ∧ (t ij.1 ij.2).isNone) := by
        ext ij; simp [f]
      rw [hEq]; exact her
    have hy : (runStrat st t).2 = fun k => ans D (q k) := hval (by rw [hdis0, zero_add]; exact herr') her'
    have hex : ∃ D' ∈ H.powerset, ∀ k : Fin m, ans D' (q k) = (runStrat st t).2 k :=
      ⟨D, Finset.mem_powerset.mpr hDH, fun k => by rw [hy]⟩
    dsimp only [g]
    rw [dif_pos hex]
    have hspec := hex.choose_spec
    exact hq_inj hex.choose (Finset.mem_powerset.mp hspec.1) D hDH (fun k => by rw [hspec.2 k, hy])

/-- C1: any strategy over the m cover coordinates that is valid from the empty history (e lies, n calls, z erasures)
gives a solving query plan on the board. Lifted from the generic part of `win_implies_solve`. -/
lemma strat_implies_solve (H : Board a b) (w z r e n : ℕ) (hw : 0 < w)
    (st : Strat a b (maxMatching H) r) (hst : st.valid e (fun _ => []) n z) :
    solve H w z r n e := by
  let m := maxMatching H
  obtain ⟨q, hq_w, hq_inj⟩ := exists_cover_queries H
  let h0 : Hist a b m := fun _ => []
  let f : Fin r → Fin n → (Fin r → Fin n → Option (Reply a b)) → Option (Pin a b) :=
    fun i j t => ((runStrat st t).1 i j).map q
  let g : (Fin r → Fin n → Option (Reply a b)) → Board a b := fun t =>
    let y := (runStrat st t).2
    if hex : ∃ D ∈ H.powerset, ∀ k : Fin m, ans D (q k) = y k then hex.choose else ∅
  refine ⟨f, g, ?_, ?_, ?_, ?_⟩
  · intro i j t u hu
    dsimp only [f] at hu
    rcases Option.map_eq_some_iff.mp hu with ⟨k, _, rfl⟩
    rw [hq_w k]; exact hw
  · intro i j s t hprev
    dsimp only [f]
    rw [runStrat_nonanticip st i j s t hprev]
  · intro t
    have h1 := (runStrat_valid st h0 n z (le_refl n) hst t).1
    have hEq : (Finset.univ : Finset (Fin r × Fin n)).filter (fun ij => (f ij.1 ij.2 t).isSome) =
        (Finset.univ : Finset (Fin r × Fin n)).filter (fun ij => ((runStrat st t).1 ij.1 ij.2).isSome) := by
      ext ij; simp [f]
    rw [hEq]; exact h1
  · intro D hDH t _ herr her
    have hval := (runStrat_valid st h0 n z (le_refl n) hst t).2 (fun k => ans D (q k))
    have hdis0 : ∑ i : Fin m, disCount h0 i (ans D (q i)) = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have hle : disCount h0 i (ans D (q i)) ≤ 0 := by simpa [h0] using disCount_le_len h0 i (ans D (q i))
      omega
    have herr' : ((Finset.univ : Finset (Fin r × Fin n)).filter (fun ij => (t ij.1 ij.2).isSome ∧
        ∃ k, (runStrat st t).1 ij.1 ij.2 = some k ∧ t ij.1 ij.2 ≠ some (ans D (q k)))).card ≤ e := by
      refine le_trans (Finset.card_le_card (fun ij hij => ?_)) (by convert herr)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
      obtain ⟨hs, k, hk, hne⟩ := hij
      exact ⟨hs, q k, by simp [f, hk], hne⟩
    have her' : ((Finset.univ : Finset (Fin r × Fin n)).filter (fun ij =>
        ((runStrat st t).1 ij.1 ij.2).isSome ∧ (t ij.1 ij.2).isNone)).card ≤ z := by
      have hEq : (Finset.univ : Finset (Fin r × Fin n)).filter (fun ij =>
          ((runStrat st t).1 ij.1 ij.2).isSome ∧ (t ij.1 ij.2).isNone) =
          (Finset.univ : Finset (Fin r × Fin n)).filter (fun ij =>
          (f ij.1 ij.2 t).isSome ∧ (t ij.1 ij.2).isNone) := by
        ext ij; simp [f]
      rw [hEq]; exact her
    have hy : (runStrat st t).2 = fun k => ans D (q k) := hval (by rw [hdis0, zero_add]; exact herr') her'
    have hex : ∃ D' ∈ H.powerset, ∀ k : Fin m, ans D' (q k) = (runStrat st t).2 k :=
      ⟨D, Finset.mem_powerset.mpr hDH, fun k => by rw [hy]⟩
    dsimp only [g]
    rw [dif_pos hex]
    have hspec := hex.choose_spec
    exact hq_inj hex.choose (Finset.mem_powerset.mp hspec.1) D hDH (fun k => by rw [hspec.2 k, hy])

end UpperBound


section LowerBound

noncomputable section

variable {a b : ℕ}

def siteOf {H : Board a b} {m : ℕ} (M : MatchingEmb H m) (u : Pin a b) : Option (Fin m) :=
  if h : ∀ x y : Fin m → Bool, ans (boardOf M x) u = ans (boardOf M y) u then none
  else some ((matching_one_site M u).resolve_left h).choose

lemma siteOf_spec {H : Board a b} {m : ℕ} (M : MatchingEmb H m) (u : Pin a b) :
    match siteOf M u with
    | none => ∀ x y : Fin m → Bool, ans (boardOf M x) u = ans (boardOf M y) u
    | some k => ∀ x y : Fin m → Bool, x k = y k → ans (boardOf M x) u = ans (boardOf M y) u := by
  dsimp only [siteOf]
  split_ifs with h
  · exact h
  · exact ((matching_one_site M u).resolve_left h).choose_spec

def zeroX (m : ℕ) : Fin m → Bool := fun _ => false

def flipX {m : ℕ} (k : Fin m) : Fin m → Bool := fun i => decide (i = k)

lemma ans_eq_zero_of_siteOf {H : Board a b} {m : ℕ} (M : MatchingEmb H m) (u : Pin a b)
    (k : Fin m) (hsite : siteOf M u ≠ some k) :
    ans (boardOf M (flipX k)) u = ans (boardOf M (zeroX m)) u := by
  have hspec := siteOf_spec M u
  cases hs : siteOf M u with
  | none => rw [hs] at hspec; exact hspec (flipX k) (zeroX m)
  | some k' =>
    rw [hs] at hspec
    have hne : k' ≠ k := fun h => hsite (by rw [hs, h])
    exact hspec (flipX k) (zeroX m) (by simp [flipX, zeroX, hne])

def activeBefore {r n : ℕ} (f : Fin r → Fin n → (Fin r → Fin n → Option (Reply a b)) → Option (Pin a b))
    (t : Fin r → Fin n → Option (Reply a b)) (rnd : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin r × Fin n)).filter (fun ij => ij.1.val < rnd ∧ (f ij.1 ij.2 t).isSome)).card

def errBefore {r n : ℕ} (f : Fin r → Fin n → (Fin r → Fin n → Option (Reply a b)) → Option (Pin a b))
    (t : Fin r → Fin n → Option (Reply a b)) (rnd : ℕ) (D : Board a b) : ℕ :=
  ((Finset.univ : Finset (Fin r × Fin n)).filter (fun ij =>
    ij.1.val < rnd ∧ (t ij.1 ij.2).isSome ∧ ∃ u, f ij.1 ij.2 t = some u ∧ t ij.1 ij.2 ≠ some (ans D u))).card

def erBefore {r n : ℕ} (f : Fin r → Fin n → (Fin r → Fin n → Option (Reply a b)) → Option (Pin a b))
    (t : Fin r → Fin n → Option (Reply a b)) (rnd : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin r × Fin n)).filter (fun ij =>
    ij.1.val < rnd ∧ (f ij.1 ij.2 t).isSome ∧ (t ij.1 ij.2).isNone)).card

def siteSlots {H : Board a b} {m r n : ℕ} (M : MatchingEmb H m)
    (f : Fin r → Fin n → (Fin r → Fin n → Option (Reply a b)) → Option (Pin a b))
    (t : Fin r → Fin n → Option (Reply a b)) (i : Fin r) (k : Fin m) : Finset (Fin n) :=
  Finset.univ.filter (fun j => ∃ u, f i j t = some u ∧ siteOf M u = some k)

def setRow {r n : ℕ} (t0 : Fin r → Fin n → Option (Reply a b)) (rnd : Fin r)
    (row : Fin n → Option (Reply a b)) : Fin r → Fin n → Option (Reply a b) :=
  fun i j => if i = rnd then row j else t0 i j

lemma setRow_agree {r n : ℕ} (f : Fin r → Fin n → (Fin r → Fin n → Option (Reply a b)) → Option (Pin a b))
    (hnonant : ∀ i j s t, (∀ earlier : Fin r, earlier < i → ∀ v, s earlier v = t earlier v) → f i j s = f i j t)
    (t0 : Fin r → Fin n → Option (Reply a b)) (rnd : Fin r) (row : Fin n → Option (Reply a b)) :
    (∀ i : Fin r, i.val ≤ rnd.val → ∀ j, f i j (setRow t0 rnd row) = f i j t0) ∧
    (∀ i : Fin r, i.val < rnd.val → ∀ j, setRow t0 rnd row i j = t0 i j) := by
  refine ⟨fun i hi j => hnonant i j (setRow t0 rnd row) t0 (fun e he v => ?_), fun i hi j => ?_⟩
  · have hne : e ≠ rnd := fun h => by subst h; have := Fin.lt_def.mp he; omega
    simp [setRow, hne]
  · have hne : i ≠ rnd := fun h => by subst h; omega
    simp [setRow, hne]

lemma activeBefore_succ {r n : ℕ} (f : Fin r → Fin n → (Fin r → Fin n → Option (Reply a b)) → Option (Pin a b))
    (t : Fin r → Fin n → Option (Reply a b)) (rnd : Fin r) :
    activeBefore f t (rnd.val + 1) = activeBefore f t rnd.val +
      ((Finset.univ : Finset (Fin n)).filter (fun j => (f rnd j t).isSome)).card := by
  dsimp only [activeBefore]
  let A := (Finset.univ : Finset (Fin r × Fin n)).filter (fun ij => ij.1.val < rnd.val ∧ (f ij.1 ij.2 t).isSome)
  let B := (Finset.univ : Finset (Fin r × Fin n)).filter (fun ij => ij.1 = rnd ∧ (f ij.1 ij.2 t).isSome)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro ij h1 h2
    have e1 := (Finset.mem_filter.mp h1).2.1
    have e2 := (Finset.mem_filter.mp h2).2.1
    rw [e2] at e1; omega
  have hunion : A ∪ B = (Finset.univ : Finset (Fin r × Fin n)).filter
      (fun ij => ij.1.val < rnd.val + 1 ∧ (f ij.1 ij.2 t).isSome) := by
    ext ij; simp only [Finset.mem_union, A, B, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨rfl, h2⟩) <;> exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases heq : ij.1.val = rnd.val
      · exact Or.inr ⟨Fin.ext heq, h2⟩
      · exact Or.inl ⟨by omega, h2⟩
  have hB : B.card = ((Finset.univ : Finset (Fin n)).filter (fun j => (f rnd j t).isSome)).card := by
    refine Finset.card_bij (fun ij _ => ij.2) ?_ ?_ ?_
    · intro ij hij; have h1 := (Finset.mem_filter.mp hij).2; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1 ▸ h1.2⟩
    · intro ij1 h1 ij2 h2 heq
      exact Prod.ext ((Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm) heq
    · intro j hj; exact ⟨(rnd, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp hj).2⟩, rfl⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hB]

lemma errBefore_succ {r n : ℕ} (f : Fin r → Fin n → (Fin r → Fin n → Option (Reply a b)) → Option (Pin a b))
    (t : Fin r → Fin n → Option (Reply a b)) (rnd : Fin r) (D : Board a b) :
    errBefore f t (rnd.val + 1) D = errBefore f t rnd.val D +
      ((Finset.univ : Finset (Fin n)).filter (fun j =>
        (t rnd j).isSome ∧ ∃ u, f rnd j t = some u ∧ t rnd j ≠ some (ans D u))).card := by
  dsimp only [errBefore]
  let P : Fin r → Fin n → Prop := fun i j => (t i j).isSome ∧ ∃ u, f i j t = some u ∧ t i j ≠ some (ans D u)
  let A := (Finset.univ : Finset (Fin r × Fin n)).filter (fun ij => ij.1.val < rnd.val ∧ P ij.1 ij.2)
  let B := (Finset.univ : Finset (Fin r × Fin n)).filter (fun ij => ij.1 = rnd ∧ P ij.1 ij.2)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro ij h1 h2
    have e1 := (Finset.mem_filter.mp h1).2.1; have e2 := (Finset.mem_filter.mp h2).2.1; rw [e2] at e1; omega
  have hunion : A ∪ B = (Finset.univ : Finset (Fin r × Fin n)).filter (fun ij => ij.1.val < rnd.val + 1 ∧ P ij.1 ij.2) := by
    ext ij; simp only [Finset.mem_union, A, B, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨rfl, h2⟩) <;> exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩; by_cases heq : ij.1.val = rnd.val; exact Or.inr ⟨Fin.ext heq, h2⟩; exact Or.inl ⟨by omega, h2⟩
  have hB : B.card = ((Finset.univ : Finset (Fin n)).filter (fun j => P rnd j)).card := by
    refine Finset.card_bij (fun ij _ => ij.2) ?_ ?_ ?_
    · intro ij hij; have h1 := (Finset.mem_filter.mp hij).2; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1 ▸ h1.2⟩
    · intro ij1 h1 ij2 h2 heq
      exact Prod.ext ((Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm) heq
    · intro j hj; exact ⟨(rnd, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp hj).2⟩, rfl⟩
  dsimp only [A, P] at hunion hdisj hB
  convert (congrArg Finset.card hunion.symm).trans ((Finset.card_union_of_disjoint hdisj).trans (by rw [hB]))

lemma erBefore_succ {r n : ℕ} (f : Fin r → Fin n → (Fin r → Fin n → Option (Reply a b)) → Option (Pin a b))
    (t : Fin r → Fin n → Option (Reply a b)) (rnd : Fin r) :
    erBefore f t (rnd.val + 1) = erBefore f t rnd.val +
      ((Finset.univ : Finset (Fin n)).filter (fun j => (f rnd j t).isSome ∧ (t rnd j).isNone)).card := by
  dsimp only [erBefore]
  let P : Fin r → Fin n → Prop := fun i j => (f i j t).isSome ∧ (t i j).isNone
  let A := (Finset.univ : Finset (Fin r × Fin n)).filter (fun ij => ij.1.val < rnd.val ∧ P ij.1 ij.2)
  let B := (Finset.univ : Finset (Fin r × Fin n)).filter (fun ij => ij.1 = rnd ∧ P ij.1 ij.2)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro ij h1 h2
    have e1 := (Finset.mem_filter.mp h1).2.1; have e2 := (Finset.mem_filter.mp h2).2.1; rw [e2] at e1; omega
  have hunion : A ∪ B = (Finset.univ : Finset (Fin r × Fin n)).filter (fun ij => ij.1.val < rnd.val + 1 ∧ P ij.1 ij.2) := by
    ext ij; simp only [Finset.mem_union, A, B, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨rfl, h2⟩) <;> exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩; by_cases heq : ij.1.val = rnd.val; exact Or.inr ⟨Fin.ext heq, h2⟩; exact Or.inl ⟨by omega, h2⟩
  have hB : B.card = ((Finset.univ : Finset (Fin n)).filter (fun j => P rnd j)).card := by
    refine Finset.card_bij (fun ij _ => ij.2) ?_ ?_ ?_
    · intro ij hij; have h1 := (Finset.mem_filter.mp hij).2; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1 ▸ h1.2⟩
    · intro ij1 h1 ij2 h2 heq
      exact Prod.ext ((Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm) heq
    · intro j hj; exact ⟨(rnd, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp hj).2⟩, rfl⟩
  dsimp only [A, P] at hunion hdisj hB
  convert (congrArg Finset.card hunion.symm).trans ((Finset.card_union_of_disjoint hdisj).trans (by rw [hB]))

lemma sum_siteSlots_le {H : Board a b} {m r n : ℕ} (M : MatchingEmb H m)
    (f : Fin r → Fin n → (Fin r → Fin n → Option (Reply a b)) → Option (Pin a b))
    (t : Fin r → Fin n → Option (Reply a b)) (i : Fin r) (S : Finset (Fin m)) :
    (∑ k ∈ S, (siteSlots M f t i k).card) ≤ ((Finset.univ : Finset (Fin n)).filter (fun j => (f i j t).isSome)).card := by
  rw [← Finset.card_biUnion]
  · refine Finset.card_le_card (fun j hj => ?_)
    rcases Finset.mem_biUnion.mp hj with ⟨k, _, hjk⟩
    obtain ⟨u, hu, _⟩ := (Finset.mem_filter.mp hjk).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hu]; rfl⟩
  · intro k1 _ k2 _ hne
    show Disjoint _ _
    rw [Finset.disjoint_left]; intro j h1 h2
    obtain ⟨u1, hu1, hs1⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨u2, hu2, hs2⟩ := (Finset.mem_filter.mp h2).2
    rw [hu1] at hu2; have := Option.some.inj hu2; subst this
    rw [hs1] at hs2; exact hne (Option.some.inj hs2)

lemma single_site_adversary {H : Board a b} {m r n e z : ℕ} (M : MatchingEmb H m)
    (f : Fin r → Fin n → (Fin r → Fin n → Option (Reply a b)) → Option (Pin a b))
    (g : (Fin r → Fin n → Option (Reply a b)) → Board a b)
    (hnonant : ∀ i j s t, (∀ earlier : Fin r, earlier < i → ∀ v, s earlier v = t earlier v) → f i j s = f i j t)
    (hbud : ∀ t, ((Finset.univ : Finset (Fin r × Fin n)).filter (fun ij => (f ij.1 ij.2 t).isSome)).card ≤ n)
    (hcorr : ∀ D ⊆ H, ∀ t, (∀ i j, f i j t = none → t i j = none) →
      ((Finset.univ : Finset (Fin r × Fin n)).filter (fun ij => (t ij.1 ij.2).isSome ∧
        ∃ u, f ij.1 ij.2 t = some u ∧ t ij.1 ij.2 ≠ some (ans D u))).card ≤ e →
      ((Finset.univ : Finset (Fin r × Fin n)).filter (fun ij => (f ij.1 ij.2 t).isSome ∧ (t ij.1 ij.2).isNone)).card ≤ z →
      g t = D)
    (rnd : ℕ) (hrnd : rnd ≤ r) (t0 : Fin r → Fin n → Option (Reply a b))
    (hpref : ∀ i : Fin r, i.val < rnd → ∀ j, f i j t0 = none → t0 i j = none)
    (k : Fin m) (ck zrem : ℕ) (hck : ck ≤ e)
    (her0 : erBefore f t0 rnd + zrem ≤ z)
    (herr0 : errBefore f t0 rnd (boardOf M (zeroX m)) = 0)
    (herrk : errBefore f t0 rnd (boardOf M (flipX k)) ≤ ck) :
    ∃ t : Fin r → Fin n → Option (Reply a b),
      (∀ i : Fin r, i.val < rnd → ∀ j, t i j = t0 i j) ∧
      (∀ i : Fin r, i.val ≤ rnd → ∀ j, f i j t = f i j t0) ∧
      (e - ck) + e + 1 + zrem ≤
        ((Finset.univ : Finset (Fin r × Fin n)).filter (fun ij =>
          rnd ≤ ij.1.val ∧ ∃ u, f ij.1 ij.2 t = some u ∧ siteOf M u = some k)).card := by
  have hbuild : ∀ (rem : ℕ) (hrem : rnd + rem ≤ r)
      (tcur : Fin r → Fin n → Option (Reply a b))
      (hpref_c : ∀ i : Fin r, i.val < rnd + rem → ∀ j, f i j tcur = none → tcur i j = none)
      (hagree_c : ∀ i : Fin r, i.val < rnd → ∀ j, tcur i j = t0 i j)
      (zleft e0left ekleft : ℕ)
      (hz_c : erBefore f tcur (rnd + rem) + zleft ≤ z)
      (he0_c : errBefore f tcur (rnd + rem) (boardOf M (zeroX m)) + e0left ≤ e)
      (hek_c : errBefore f tcur (rnd + rem) (boardOf M (flipX k)) + ekleft ≤ e),
      ∃ t : Fin r → Fin n → Option (Reply a b),
        (∀ i : Fin r, i.val < rnd + rem → ∀ j, t i j = tcur i j) ∧
        (∀ i : Fin r, i.val ≤ rnd + rem → ∀ j, f i j t = f i j tcur) ∧
        zleft + ekleft + e0left + 1 ≤
          ((Finset.univ : Finset (Fin r × Fin n)).filter (fun ij =>
            rnd + rem ≤ ij.1.val ∧ ∃ u, f ij.1 ij.2 t = some u ∧ siteOf M u = some k)).card := by
    intro rem
    induction hdiff : r - (rnd + rem) generalizing rem with
    | zero =>
      intro hrem tcur hpref_c hagree_c zleft e0left ekleft hz_c he0_c hek_c
      have heq_r : rnd + rem = r := by omega
      have hnone : ∀ i j, f i j tcur = none → tcur i j = none := fun i j => hpref_c i (by omega) j
      have hfull_er : ((Finset.univ : Finset (Fin r × Fin n)).filter (fun ij =>
          (f ij.1 ij.2 tcur).isSome ∧ (tcur ij.1 ij.2).isNone)).card = erBefore f tcur (rnd + rem) := by
        dsimp only [erBefore]; congr 1; ext ij; simp [heq_r, ij.1.isLt]
      have hfull_err : ∀ D, ((Finset.univ : Finset (Fin r × Fin n)).filter (fun ij =>
          (tcur ij.1 ij.2).isSome ∧ ∃ u, f ij.1 ij.2 tcur = some u ∧ tcur ij.1 ij.2 ≠ some (ans D u))).card =
          errBefore f tcur (rnd + rem) D := by
        intro D; dsimp only [errBefore]; congr 1; ext ij; simp [heq_r, ij.1.isLt]
      have hg0 : g tcur = boardOf M (zeroX m) :=
        hcorr (boardOf M (zeroX m)) (boardOf_subset M _) tcur hnone
          (by rw [hfull_err]; omega) (by rw [hfull_er]; omega)
      have hgk : g tcur = boardOf M (flipX k) :=
        hcorr (boardOf M (flipX k)) (boardOf_subset M _) tcur hnone
          (by rw [hfull_err]; omega) (by rw [hfull_er]; omega)
      have heq_x : zeroX m = flipX k := boardOf_injective M (hg0.symm.trans hgk)
      have hfk := congrFun heq_x k
      simp [zeroX, flipX] at hfk
    | succ d ih =>
      intro hrem tcur hpref_c hagree_c zleft e0left ekleft hz_c he0_c hek_c
      let curRnd : Fin r := ⟨rnd + rem, by omega⟩
      let slots := siteSlots M f tcur curRnd k
      let iso := slots.orderIsoOfFin rfl
      let row : Fin n → Option (Reply a b) := fun j =>
        match f curRnd j tcur with
        | none => none
        | some u =>
          if hmem : j ∈ slots then
            let idx := (iso.symm ⟨j, hmem⟩).val
            if idx < zleft then none
            else if idx < zleft + ekleft then some (ans (boardOf M (zeroX m)) u)
            else some (ans (boardOf M (flipX k)) u)
          else some (ans (boardOf M (zeroX m)) u)
      let tnext : Fin r → Fin n → Option (Reply a b) := setRow tcur curRnd row
      have hf_eq : ∀ i : Fin r, i.val ≤ curRnd.val → ∀ j, f i j tnext = f i j tcur := (setRow_agree f hnonant tcur curRnd row).1
      have ht_eq : ∀ i : Fin r, i.val < curRnd.val → ∀ j, tnext i j = tcur i j := (setRow_agree f hnonant tcur curRnd row).2
      have hpref_n : ∀ i : Fin r, i.val < rnd + (rem + 1) → ∀ j, f i j tnext = none → tnext i j = none := by
        intro i hi j hfn
        have hfeq := hf_eq i (by dsimp only [curRnd]; omega) j
        rw [hfeq] at hfn
        by_cases hir : i = curRnd
        · subst hir; simp [tnext, setRow, row, hfn]
        · have : i.val < rnd + rem := by
            have : i.val ≠ rnd + rem := fun h => hir (Fin.ext h); omega
          rw [ht_eq i this j]; exact hpref_c i this j hfn
      have her_prev : erBefore f tnext (rnd + rem) = erBefore f tcur (rnd + rem) := by
        dsimp only [erBefore]; congr 1; ext ij
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hlt : ij.1.val < rnd + rem
        · rw [hf_eq ij.1 (by dsimp only [curRnd]; omega) ij.2, ht_eq ij.1 hlt ij.2]
        · simp [hlt]
      have herr_prev : ∀ D, errBefore f tnext (rnd + rem) D = errBefore f tcur (rnd + rem) D := by
        intro D; dsimp only [errBefore]; congr 1; ext ij
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hlt : ij.1.val < rnd + rem
        · rw [hf_eq ij.1 (by dsimp only [curRnd]; omega) ij.2, ht_eq ij.1 hlt ij.2]
        · simp [hlt]
      let c := slots.card
      let dz := min c zleft
      let dek := min (c - dz) ekleft
      let de0 := c - dz - dek
      have her_step : ((Finset.univ : Finset (Fin n)).filter (fun j => (f curRnd j tnext).isSome ∧ (tnext curRnd j).isNone)).card = dz := by
        have hEq : (Finset.univ : Finset (Fin n)).filter (fun j => (f curRnd j tnext).isSome ∧ (tnext curRnd j).isNone) =
            (Finset.range dz).attach.image (fun t => (iso ⟨t.1, by have := Finset.mem_range.mp t.2; omega⟩).1) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
            Subtype.exists, Finset.mem_range]
          rw [hf_eq curRnd (le_refl _) j]
          simp only [tnext, setRow, ↓reduceIte, row]
          constructor
          · rintro ⟨hs, hn⟩
            obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hs
            rw [hu] at hn
            by_cases hmem : j ∈ slots
            · simp only [hmem, ↓reduceDIte] at hn
              split_ifs at hn with h1 h2
              · refine ⟨(iso.symm ⟨j, hmem⟩).val, by have := (iso.symm ⟨j, hmem⟩).isLt; omega, ?_⟩
                have := iso.apply_symm_apply ⟨j, hmem⟩; exact congrArg Subtype.val this
              · simp at hn
              · simp at hn
            · simp [hmem] at hn
          · rintro ⟨t, ht, rfl⟩
            have hmem : (iso ⟨t, by omega⟩).1 ∈ slots := (iso ⟨t, by omega⟩).2
            obtain ⟨u, hu, _⟩ := (Finset.mem_filter.mp hmem).2
            refine ⟨by rw [hu]; rfl, ?_⟩
            rw [hu]; simp only [hmem, ↓reduceDIte]
            have hidx : (iso.symm ⟨(iso ⟨t, by omega⟩).1, hmem⟩).val = t := by
              have : (⟨(iso ⟨t, by omega⟩).1, hmem⟩ : ↥slots) = iso ⟨t, by omega⟩ := Subtype.ext rfl
              rw [this, iso.symm_apply_apply]
            rw [hidx, if_pos (by omega)]; rfl
        rw [hEq, Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
        intro t1 t2 heq
        have := iso.injective (Subtype.ext heq)
        exact Subtype.ext (congrArg Fin.val this)
      have herr0_step : ((Finset.univ : Finset (Fin n)).filter (fun j =>
          (tnext curRnd j).isSome ∧ ∃ u, f curRnd j tnext = some u ∧ tnext curRnd j ≠ some (ans (boardOf M (zeroX m)) u))).card ≤ de0 := by
        have hsub : (Finset.univ : Finset (Fin n)).filter (fun j =>
            (tnext curRnd j).isSome ∧ ∃ u, f curRnd j tnext = some u ∧ tnext curRnd j ≠ some (ans (boardOf M (zeroX m)) u)) ⊆
            (Finset.Ico (dz + dek) c).attach.image (fun t => (iso ⟨t.1, by have := (Finset.mem_Ico.mp t.2).2; omega⟩).1) := by
          intro j hj
          obtain ⟨hs, u, hu, hne⟩ := (Finset.mem_filter.mp hj).2
          rw [hf_eq curRnd (le_refl _) j] at hu
          simp only [tnext, setRow, ↓reduceIte, row, hu] at hs hne
          by_cases hmem : j ∈ slots
          · simp only [hmem, ↓reduceDIte] at hs hne
            split_ifs at hs hne with h1 h2
            · simp at hs
            · exact absurd rfl hne
            · simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico]
              refine ⟨(iso.symm ⟨j, hmem⟩).val, ⟨by omega, (iso.symm ⟨j, hmem⟩).isLt⟩, ?_⟩
              exact congrArg Subtype.val (iso.apply_symm_apply ⟨j, hmem⟩)
          · simp only [hmem, ↓reduceDIte] at hne; exact absurd rfl hne
        refine le_trans (Finset.card_le_card hsub) ?_
        rw [Finset.card_image_of_injective, Finset.card_attach, Nat.card_Ico]
        · omega
        · intro t1 t2 heq; exact Subtype.ext (congrArg Fin.val (iso.injective (Subtype.ext heq)))
      have herrk_step : ((Finset.univ : Finset (Fin n)).filter (fun j =>
          (tnext curRnd j).isSome ∧ ∃ u, f curRnd j tnext = some u ∧ tnext curRnd j ≠ some (ans (boardOf M (flipX k)) u))).card ≤ dek := by
        have hsub : (Finset.univ : Finset (Fin n)).filter (fun j =>
            (tnext curRnd j).isSome ∧ ∃ u, f curRnd j tnext = some u ∧ tnext curRnd j ≠ some (ans (boardOf M (flipX k)) u)) ⊆
            (Finset.Ico dz (dz + dek)).attach.image (fun t => (iso ⟨t.1, by have := (Finset.mem_Ico.mp t.2).2; omega⟩).1) := by
          intro j hj
          obtain ⟨hs, u, hu, hne⟩ := (Finset.mem_filter.mp hj).2
          rw [hf_eq curRnd (le_refl _) j] at hu
          simp only [tnext, setRow, ↓reduceIte, row, hu] at hs hne
          by_cases hmem : j ∈ slots
          · simp only [hmem, ↓reduceDIte] at hs hne
            split_ifs at hs hne with h1 h2
            · simp at hs
            · simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico]
              refine ⟨(iso.symm ⟨j, hmem⟩).val, ⟨by omega, by omega⟩, ?_⟩
              exact congrArg Subtype.val (iso.apply_symm_apply ⟨j, hmem⟩)
            · exact absurd rfl hne
          · simp only [hmem, ↓reduceDIte] at hne
            have hns : siteOf M u ≠ some k := fun h => hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, h⟩)
            rw [ans_eq_zero_of_siteOf M u k hns] at hne
            exact absurd rfl hne
        refine le_trans (Finset.card_le_card hsub) ?_
        rw [Finset.card_image_of_injective, Finset.card_attach, Nat.card_Ico]
        · omega
        · intro t1 t2 heq; exact Subtype.ext (congrArg Fin.val (iso.injective (Subtype.ext heq)))
      by_cases hbig : zleft + ekleft + e0left + 1 ≤ c
      · refine ⟨tcur, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_⟩
        have hsub : slots.image (fun j => (curRnd, j)) ⊆
            (Finset.univ : Finset (Fin r × Fin n)).filter (fun ij =>
              rnd + rem ≤ ij.1.val ∧ ∃ u, f ij.1 ij.2 tcur = some u ∧ siteOf M u = some k) := by
          intro ij hij
          rcases Finset.mem_image.mp hij with ⟨j, hj, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl _, (Finset.mem_filter.mp hj).2⟩
        have hc_eq : (slots.image (fun j => (curRnd, j))).card = c :=
          Finset.card_image_of_injective _ (fun j1 j2 h => congrArg Prod.snd h)
        exact le_trans hbig (by rw [← hc_eq]; convert Finset.card_le_card hsub)
      · have hle_all : de0 ≤ e0left := by omega
        have her_n : erBefore f tnext (rnd + (rem + 1)) + (zleft - dz) ≤ z := by
          have h1 : rnd + (rem + 1) = curRnd.val + 1 := by dsimp only [curRnd]; omega
          rw [h1, erBefore_succ, show curRnd.val = rnd + rem from rfl, her_prev, her_step]; omega
        have he0_n : errBefore f tnext (rnd + (rem + 1)) (boardOf M (zeroX m)) + (e0left - de0) ≤ e := by
          have h1 : rnd + (rem + 1) = curRnd.val + 1 := by dsimp only [curRnd]; omega
          rw [h1, errBefore_succ, show curRnd.val = rnd + rem from rfl, herr_prev]; omega
        have hek_n : errBefore f tnext (rnd + (rem + 1)) (boardOf M (flipX k)) + (ekleft - dek) ≤ e := by
          have h1 : rnd + (rem + 1) = curRnd.val + 1 := by dsimp only [curRnd]; omega
          rw [h1, errBefore_succ, show curRnd.val = rnd + rem from rfl, herr_prev]; omega
        obtain ⟨t, ht_ag, hf_ag, hcnt⟩ := ih (rem + 1) (by omega) (by omega) tnext hpref_n
          (fun i hi j => by rw [ht_eq i (by dsimp only [curRnd]; omega) j]; exact hagree_c i hi j)
          (zleft - dz) (e0left - de0) (ekleft - dek) her_n he0_n hek_n
        refine ⟨t, fun i hi j => by rw [ht_ag i (by omega) j, ht_eq i (by dsimp only [curRnd]; omega) j],
          fun i hi j => by rw [hf_ag i (by omega) j, hf_eq i (by dsimp only [curRnd]; omega) j], ?_⟩
        let A := (Finset.univ : Finset (Fin r × Fin n)).filter (fun ij =>
          ij.1 = curRnd ∧ ∃ u, f ij.1 ij.2 t = some u ∧ siteOf M u = some k)
        let B := (Finset.univ : Finset (Fin r × Fin n)).filter (fun ij =>
          rnd + (rem + 1) ≤ ij.1.val ∧ ∃ u, f ij.1 ij.2 t = some u ∧ siteOf M u = some k)
        have hdisj : Disjoint A B := by
          rw [Finset.disjoint_left]; intro ij h1 h2
          simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          have e1 := h1.1; have e2 := h2.1
          rw [e1] at e2; dsimp only [curRnd] at e2; omega
        have hsub : A ∪ B ⊆ (Finset.univ : Finset (Fin r × Fin n)).filter (fun ij =>
            rnd + rem ≤ ij.1.val ∧ ∃ u, f ij.1 ij.2 t = some u ∧ siteOf M u = some k) := by
          intro ij hij
          simp only [Finset.mem_union, A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
          rcases hij with ⟨heq, hrest⟩ | ⟨hle, hrest⟩
          · exact ⟨by rw [heq], hrest⟩
          · exact ⟨by omega, hrest⟩
        have hA_card : A.card = c := by
          refine Finset.card_bij (fun ij _ => ij.2) ?_ ?_ ?_
          · intro ij hij
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hij
            obtain ⟨heq, u, hu, hsk⟩ := hij
            rw [heq, hf_ag curRnd (by dsimp only [curRnd]; omega) ij.2, hf_eq curRnd (le_refl _) ij.2] at hu
            simp only [slots, siteSlots, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨u, hu, hsk⟩
          · intro ij1 h1 ij2 h2 heq
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            exact Prod.ext (h1.1.trans h2.1.symm) heq
          · intro j hj
            simp only [slots, siteSlots, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            obtain ⟨u, hu, hsk⟩ := hj
            refine ⟨(curRnd, j), ?_, rfl⟩
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨u, ?_, hsk⟩
            rw [hf_ag curRnd (by dsimp only [curRnd]; omega) j, hf_eq curRnd (le_refl _) j]; exact hu
        have htot : c + B.card ≤ ((Finset.univ : Finset (Fin r × Fin n)).filter (fun ij =>
            rnd + rem ≤ ij.1.val ∧ ∃ u, f ij.1 ij.2 t = some u ∧ siteOf M u = some k)).card := by
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj, hA_card] at h1
          convert h1
        have hB_ge : (zleft - dz) + (ekleft - dek) + (e0left - de0) + 1 ≤ B.card := by convert hcnt
        dsimp only [dz, dek, de0] at hB_ge ⊢
        omega
  obtain ⟨t, ht1, ht2, hcnt⟩ := hbuild 0 (by omega) t0 (by simpa using hpref) (fun _ _ _ => rfl)
    zrem e (e - ck) (by simpa using her0) (by simp [herr0]) (by simpa using (by omega : errBefore f t0 rnd (boardOf M (flipX k)) + (e - ck) ≤ e))
  refine ⟨t, by simpa using ht1, by simpa using ht2, ?_⟩
  have hcnt' : zrem + (e - ck) + e + 1 ≤ ((Finset.univ : Finset (Fin r × Fin n)).filter (fun ij =>
      rnd ≤ ij.1.val ∧ ∃ u, f ij.1 ij.2 t = some u ∧ siteOf M u = some k)).card := by
    convert hcnt using 1
  omega

lemma baseline_lower_bound {H : Board a b} {m r n e z : ℕ} (M : MatchingEmb H m)
    (f : Fin r → Fin n → (Fin r → Fin n → Option (Reply a b)) → Option (Pin a b))
    (g : (Fin r → Fin n → Option (Reply a b)) → Board a b)
    (hnonant : ∀ i j s t, (∀ earlier : Fin r, earlier < i → ∀ v, s earlier v = t earlier v) → f i j s = f i j t)
    (hbud : ∀ t, ((Finset.univ : Finset (Fin r × Fin n)).filter (fun ij => (f ij.1 ij.2 t).isSome)).card ≤ n)
    (hcorr : ∀ D ⊆ H, ∀ t, (∀ i j, f i j t = none → t i j = none) →
      ((Finset.univ : Finset (Fin r × Fin n)).filter (fun ij => (t ij.1 ij.2).isSome ∧
        ∃ u, f ij.1 ij.2 t = some u ∧ t ij.1 ij.2 ≠ some (ans D u))).card ≤ e →
      ((Finset.univ : Finset (Fin r × Fin n)).filter (fun ij => (f ij.1 ij.2 t).isSome ∧ (t ij.1 ij.2).isNone)).card ≤ z →
      g t = D) :
    ∀ (rem rnd : ℕ), rnd + rem = r →
      ∀ (t0 : Fin r → Fin n → Option (Reply a b)) (U : Finset (Fin m)) (c : Fin m → ℕ) (zrem : ℕ),
        U.Nonempty →
        (∀ i : Fin r, i.val < rnd → ∀ j, f i j t0 = none → t0 i j = none) →
        (∀ i ∈ U, c i ≤ e) →
        erBefore f t0 rnd + zrem ≤ z →
        errBefore f t0 rnd (boardOf M (zeroX m)) = 0 →
        (∀ i ∈ U, errBefore f t0 rnd (boardOf M (flipX i)) ≤ c i) →
        (∑ i ∈ U, (e - c i + 1)) + e + zrem ≤ n - activeBefore f t0 rnd := by
  intro rem
  induction rem with
  | zero =>
    intro rnd hrnd t0 U c zrem hUne hpref hc her0 herr0 herrU
    obtain ⟨k, hk⟩ := hUne
    obtain ⟨t, _, _, hcnt⟩ := single_site_adversary M f g hnonant hbud hcorr rnd (by omega) t0 hpref k (c k) zrem
      (hc k hk) her0 herr0 (herrU k hk)
    have h0 : ((Finset.univ : Finset (Fin r × Fin n)).filter (fun ij =>
        rnd ≤ ij.1.val ∧ ∃ u, f ij.1 ij.2 t = some u ∧ siteOf M u = some k)).card = 0 := by
      refine Finset.card_eq_zero.mpr ?_
      ext ij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have := ij.1.isLt; omega
    have hcnt' : (e - c k) + e + 1 + zrem ≤ 0 := by
      rw [← h0]; convert hcnt using 1
    omega
  | succ rem ih =>
    intro rnd hrnd t0 U c zrem hUne hpref hc her0 herr0 herrU
    let curRnd : Fin r := ⟨rnd, by omega⟩
    let nSlot : Fin m → ℕ := fun i => (siteSlots M f t0 curRnd i).card
    let U' := U.filter (fun i => nSlot i ≤ e - c i)
    by_cases hU' : U'.Nonempty
    · let row : Fin n → Option (Reply a b) := fun j =>
        match f curRnd j t0 with
        | none => none
        | some u => some (ans (boardOf M (zeroX m)) u)
      let t1 : Fin r → Fin n → Option (Reply a b) := setRow t0 curRnd row
      have hf_eq : ∀ i : Fin r, i.val ≤ curRnd.val → ∀ j, f i j t1 = f i j t0 := (setRow_agree f hnonant t0 curRnd row).1
      have ht_eq : ∀ i : Fin r, i.val < curRnd.val → ∀ j, t1 i j = t0 i j := (setRow_agree f hnonant t0 curRnd row).2
      have hpref1 : ∀ i : Fin r, i.val < rnd + 1 → ∀ j, f i j t1 = none → t1 i j = none := by
        intro i hi j hfn
        rw [hf_eq i (by dsimp only [curRnd]; omega) j] at hfn
        by_cases hir : i = curRnd
        · subst hir; simp [t1, setRow, row, hfn]
        · have : i.val < rnd := by have : i.val ≠ rnd := fun h => hir (Fin.ext h); omega
          rw [ht_eq i this j]; exact hpref i this j hfn
      have hact_prev : activeBefore f t1 rnd = activeBefore f t0 rnd := by
        dsimp only [activeBefore]; congr 1; ext ij; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hlt : ij.1.val < rnd
        · rw [hf_eq ij.1 (by dsimp only [curRnd]; omega) ij.2]
        · simp [hlt]
      have her_prev : erBefore f t1 rnd = erBefore f t0 rnd := by
        dsimp only [erBefore]; congr 1; ext ij; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hlt : ij.1.val < rnd
        · rw [hf_eq ij.1 (by dsimp only [curRnd]; omega) ij.2, ht_eq ij.1 hlt ij.2]
        · simp [hlt]
      have herr_prev : ∀ D, errBefore f t1 rnd D = errBefore f t0 rnd D := by
        intro D; dsimp only [errBefore]; congr 1; ext ij; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hlt : ij.1.val < rnd
        · rw [hf_eq ij.1 (by dsimp only [curRnd]; omega) ij.2, ht_eq ij.1 hlt ij.2]
        · simp [hlt]
      have her1 : erBefore f t1 (rnd + 1) + zrem ≤ z := by
        rw [show rnd + 1 = curRnd.val + 1 from rfl, erBefore_succ, show curRnd.val = rnd from rfl, her_prev]
        have h0 : ((Finset.univ : Finset (Fin n)).filter (fun j => (f curRnd j t1).isSome ∧ (t1 curRnd j).isNone)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _; rw [hf_eq curRnd (le_refl _) j]; simp only [t1, setRow, ↓reduceIte, row]
          cases f curRnd j t0 <;> simp
        rw [h0, add_zero]; exact her0
      have herr0_1 : errBefore f t1 (rnd + 1) (boardOf M (zeroX m)) = 0 := by
        rw [show rnd + 1 = curRnd.val + 1 from rfl, errBefore_succ, show curRnd.val = rnd from rfl, herr_prev, herr0, zero_add]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _; rw [hf_eq curRnd (le_refl _) j]; simp only [t1, setRow, ↓reduceIte, row]
        cases f curRnd j t0 <;> simp
      have herrU_1 : ∀ i ∈ U', errBefore f t1 (rnd + 1) (boardOf M (flipX i)) ≤ c i + nSlot i := by
        intro i hi
        have hiU : i ∈ U := (Finset.mem_filter.mp hi).1
        rw [show rnd + 1 = curRnd.val + 1 from rfl, errBefore_succ, show curRnd.val = rnd from rfl, herr_prev]
        have hle : ((Finset.univ : Finset (Fin n)).filter (fun j =>
            (t1 curRnd j).isSome ∧ ∃ u, f curRnd j t1 = some u ∧ t1 curRnd j ≠ some (ans (boardOf M (flipX i)) u))).card ≤ nSlot i := by
          refine Finset.card_le_card (fun j hj => ?_)
          obtain ⟨_, u, hu, hne⟩ := (Finset.mem_filter.mp hj).2
          rw [hf_eq curRnd (le_refl _) j] at hu
          simp only [t1, setRow, ↓reduceIte, row, hu] at hne
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, ?_⟩
          by_contra hns
          rw [ans_eq_zero_of_siteOf M u i hns] at hne
          exact hne rfl
        have := herrU i hiU; omega
      have hih := ih (rnd + 1) (by omega) t1 U' (fun i => c i + nSlot i) zrem hU' hpref1
        (fun i hi => by have h1 := (Finset.mem_filter.mp hi).1; have h2 := (Finset.mem_filter.mp hi).2; have := hc i h1; omega)
        her1 herr0_1 herrU_1
      have hact1 : activeBefore f t1 (rnd + 1) ≥ activeBefore f t0 rnd + ∑ i ∈ U, nSlot i := by
        rw [show rnd + 1 = curRnd.val + 1 from rfl, activeBefore_succ, show curRnd.val = rnd from rfl, hact_prev]
        have hfeq : ((Finset.univ : Finset (Fin n)).filter (fun j => (f curRnd j t1).isSome)).card =
            ((Finset.univ : Finset (Fin n)).filter (fun j => (f curRnd j t0).isSome)).card := by
          congr 1; ext j; simp [hf_eq curRnd (le_refl _) j]
        rw [hfeq]
        have hle : ∑ i ∈ U, nSlot i ≤ ((Finset.univ : Finset (Fin n)).filter (fun j => (f curRnd j t0).isSome)).card :=
          sum_siteSlots_le M f t0 curRnd U
        omega
      have hU_split : ∑ i ∈ U, nSlot i = ∑ i ∈ U', nSlot i + ∑ j ∈ U \ U', nSlot j :=
        (Finset.sum_sdiff (Finset.filter_subset _ U)).symm.trans (add_comm _ _)
      have hU_base_split : ∑ i ∈ U, (e - c i + 1) = ∑ i ∈ U', (e - c i + 1) + ∑ j ∈ U \ U', (e - c j + 1) :=
        (Finset.sum_sdiff (Finset.filter_subset _ U)).symm.trans (add_comm _ _)
      have hU'_eq : ∑ i ∈ U', (e - (c i + nSlot i) + 1) + ∑ i ∈ U', nSlot i = ∑ i ∈ U', (e - c i + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have h1 := (Finset.mem_filter.mp hi).2
        have h2 := hc i (Finset.mem_filter.mp hi).1
        omega
      have hrest_ge : ∑ j ∈ U \ U', (e - c j + 1) ≤ ∑ j ∈ U \ U', nSlot j := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        have hjU : j ∈ U := (Finset.mem_sdiff.mp hj).1
        have hjn : j ∉ U' := (Finset.mem_sdiff.mp hj).2
        simp only [U', Finset.mem_filter, hjU, true_and, not_le] at hjn
        omega
      have hpos : 1 ≤ ∑ i ∈ U', (e - (c i + nSlot i) + 1) := by
        obtain ⟨i0, hi0⟩ := hU'
        exact le_trans (by omega) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi0)
      omega
    · have hall_ge : ∀ i ∈ U, e - c i + 1 ≤ nSlot i := by
        intro i hi
        by_contra hlt
        exact hU' ⟨i, Finset.mem_filter.mpr ⟨hi, by omega⟩⟩
      obtain ⟨k, hk⟩ := hUne
      obtain ⟨t, ht_ag, hf_ag, hcnt⟩ := single_site_adversary M f g hnonant hbud hcorr rnd (by omega) t0 hpref k (c k) zrem
        (hc k hk) her0 herr0 (herrU k hk)
      let A := (Finset.univ : Finset (Fin r × Fin n)).filter (fun ij => ij.1.val < rnd ∧ (f ij.1 ij.2 t).isSome)
      let B := (Finset.univ : Finset (Fin r × Fin n)).filter (fun ij =>
        rnd ≤ ij.1.val ∧ ∃ u, f ij.1 ij.2 t = some u ∧ siteOf M u = some k)
      let C := (U.erase k).biUnion (fun j => (siteSlots M f t0 curRnd j).image (fun s => (curRnd, s)))
      have hsubA : A ⊆ (Finset.univ : Finset (Fin r × Fin n)).filter (fun ij => (f ij.1 ij.2 t).isSome) :=
        fun ij hij => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hij).2.2⟩
      have hsubB : B ⊆ (Finset.univ : Finset (Fin r × Fin n)).filter (fun ij => (f ij.1 ij.2 t).isSome) := by
        intro ij hij; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
        obtain ⟨_, u, hu, _⟩ := hij; rw [hu]; rfl
      have hsubC : C ⊆ (Finset.univ : Finset (Fin r × Fin n)).filter (fun ij => (f ij.1 ij.2 t).isSome) := by
        intro ij hij
        rcases Finset.mem_biUnion.mp hij with ⟨j, _, hj⟩
        rcases Finset.mem_image.mp hj with ⟨s, hs, rfl⟩
        obtain ⟨u, hu, _⟩ := (Finset.mem_filter.mp hs).2
        rw [← hf_ag curRnd (le_refl _) s] at hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hu]; rfl⟩
      have hdisjAB : Disjoint A B := by
        rw [Finset.disjoint_left]; intro ij h1 h2
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      have hdisjAC : Disjoint A C := by
        rw [Finset.disjoint_left]; intro ij h1 h2
        have e1 := (Finset.mem_filter.mp h1).2.1
        rcases Finset.mem_biUnion.mp h2 with ⟨j, _, hj⟩
        rcases Finset.mem_image.mp hj with ⟨s, _, rfl⟩
        dsimp only [curRnd] at e1; omega
      have hdisjBC : Disjoint B C := by
        rw [Finset.disjoint_left]; intro ij h1 h2
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at h1
        obtain ⟨_, u1, hu1, hs1⟩ := h1
        rcases Finset.mem_biUnion.mp h2 with ⟨j, hjU, hj⟩
        rcases Finset.mem_image.mp hj with ⟨s, hs, rfl⟩
        obtain ⟨u2, hu2, hs2⟩ := (Finset.mem_filter.mp hs).2
        rw [hf_ag curRnd (le_refl _) s] at hu1
        rw [hu1] at hu2; have := Option.some.inj hu2; subst this
        rw [hs1] at hs2
        exact (Finset.mem_erase.mp hjU).1 (Option.some.inj hs2).symm
      have hA_card : A.card = activeBefore f t0 rnd := by
        dsimp only [A, activeBefore]; congr 1; ext ij; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hlt : ij.1.val < rnd
        · rw [hf_ag ij.1 (by omega) ij.2]
        · simp [hlt]
      have hC_card : C.card = ∑ j ∈ U.erase k, nSlot j := by
        dsimp only [C]
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl (fun j _ => Finset.card_image_of_injective _ (fun s1 s2 h => congrArg Prod.snd h))
        · intro j1 _ j2 _ hne
          show Disjoint _ _
          rw [Finset.disjoint_left]; intro ij h1 h2
          rcases Finset.mem_image.mp h1 with ⟨s1, hs1, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨s2, hs2, heq⟩
          have : s2 = s1 := congrArg Prod.snd heq; subst this
          obtain ⟨u1, hu1, hsk1⟩ := (Finset.mem_filter.mp hs1).2
          obtain ⟨u2, hu2, hsk2⟩ := (Finset.mem_filter.mp hs2).2
          rw [hu1] at hu2; have := Option.some.inj hu2; subst this
          rw [hsk1] at hsk2; exact hne (Option.some.inj hsk2)
      have htot : A.card + B.card + C.card ≤ n := by
        have h1 : (A ∪ B ∪ C).card ≤ n :=
          le_trans (Finset.card_le_card (Finset.union_subset (Finset.union_subset hsubA hsubB) hsubC)) (hbud t)
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisjAC, hdisjBC⟩),
          Finset.card_union_of_disjoint hdisjAB] at h1
        exact h1
      have hC_ge : ∑ j ∈ U.erase k, (e - c j + 1) ≤ C.card := by
        rw [hC_card]
        exact Finset.sum_le_sum (fun j hj => hall_ge j (Finset.mem_of_mem_erase hj))
      have hB_ge : (e - c k) + e + 1 + zrem ≤ B.card := by convert hcnt
      have hU_split := Finset.add_sum_erase U (fun j => e - c j + 1) hk
      omega

lemma solve_to_win_aux {H : Board a b} {m r n e z : ℕ} (M : MatchingEmb H m)
    (f : Fin r → Fin n → (Fin r → Fin n → Option (Reply a b)) → Option (Pin a b))
    (g : (Fin r → Fin n → Option (Reply a b)) → Board a b)
    (hnonant : ∀ i j s t, (∀ earlier : Fin r, earlier < i → ∀ v, s earlier v = t earlier v) → f i j s = f i j t)
    (hbud : ∀ t, ((Finset.univ : Finset (Fin r × Fin n)).filter (fun ij => (f ij.1 ij.2 t).isSome)).card ≤ n)
    (hcorr : ∀ D ⊆ H, ∀ t, (∀ i j, f i j t = none → t i j = none) →
      ((Finset.univ : Finset (Fin r × Fin n)).filter (fun ij => (t ij.1 ij.2).isSome ∧
        ∃ u, f ij.1 ij.2 t = some u ∧ t ij.1 ij.2 ≠ some (ans D u))).card ≤ e →
      ((Finset.univ : Finset (Fin r × Fin n)).filter (fun ij => (f ij.1 ij.2 t).isSome ∧ (t ij.1 ij.2).isNone)).card ≤ z →
      g t = D) :
    ∀ (rem : ℕ), 1 ≤ rem → ∀ (rnd : ℕ), rnd + rem = r →
      ∀ (t0 : Fin r → Fin n → Option (Reply a b)) (S : Finset (Fin m)) (c : Fin m → ℕ) (zrem s : ℕ),
        2 ≤ S.card → s < e →
        (∀ i : Fin r, i.val < rnd → ∀ j, f i j t0 = none → t0 i j = none) →
        (∀ i ∈ S, c i ≤ e) →
        erBefore f t0 rnd + zrem ≤ z →
        errBefore f t0 rnd (boardOf M (zeroX m)) = 0 →
        (∀ i ∈ S, errBefore f t0 rnd (boardOf M (flipX i)) ≤ c i) →
        n - activeBefore f t0 rnd ≤ (∑ i ∈ S, (e - c i + 1)) + e + zrem + s →
        Win rem S.card zrem s := by
  intro rem
  induction rem with
  | zero => intro h; omega
  | succ rem ih =>
    cases rem with
    | zero =>
      intro _ rnd hrnd t0 S c zrem s hS2 hse hpref hc her0 herr0 herrS hrem_bud
      let curRnd : Fin r := ⟨rnd, by omega⟩
      have heach : ∀ i ∈ S, (e - c i + 1) + e + zrem ≤ (siteSlots M f t0 curRnd i).card := by
        intro i hi
        obtain ⟨t, _, hf_ag, hcnt⟩ := single_site_adversary M f g hnonant hbud hcorr rnd (by omega) t0 hpref i (c i) zrem
          (hc i hi) her0 herr0 (herrS i hi)
        have hEq : (Finset.univ : Finset (Fin r × Fin n)).filter (fun ij =>
            rnd ≤ ij.1.val ∧ ∃ u, f ij.1 ij.2 t = some u ∧ siteOf M u = some i) =
            (siteSlots M f t0 curRnd i).image (fun j => (curRnd, j)) := by
          ext ij
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, siteSlots]
          constructor
          · rintro ⟨hle, u, hu, hsi⟩
            have heq1 : ij.1 = curRnd := Fin.ext (by have := ij.1.isLt; dsimp only [curRnd]; omega)
            rw [heq1, hf_ag curRnd (le_refl _) ij.2] at hu
            exact ⟨ij.2, ⟨u, hu, hsi⟩, Prod.ext heq1.symm rfl⟩
          · rintro ⟨j, ⟨u, hu, hsi⟩, rfl⟩
            refine ⟨le_refl _, u, ?_, hsi⟩
            rw [hf_ag curRnd (le_refl _) j]; exact hu
        rw [hEq, Finset.card_image_of_injective _ (fun j1 j2 h => congrArg Prod.snd h)] at hcnt
        omega
      have hsum_ge : (∑ i ∈ S, (e - c i + 1)) + S.card * e + S.card * zrem ≤
          ∑ i ∈ S, (siteSlots M f t0 curRnd i).card := by
        have h1 := Finset.sum_le_sum heach
        simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h1 ⊢
        exact h1
      have hact_cur : activeBefore f t0 rnd + ∑ i ∈ S, (siteSlots M f t0 curRnd i).card ≤ n := by
        have h1 := sum_siteSlots_le M f t0 curRnd S
        have h2 : activeBefore f t0 (rnd + 1) = activeBefore f t0 rnd +
            ((Finset.univ : Finset (Fin n)).filter (fun j => (f curRnd j t0).isSome)).card := activeBefore_succ f t0 curRnd
        have hfull : activeBefore f t0 (rnd + 1) ≤ n := by
          dsimp only [activeBefore]
          exact le_trans (Finset.card_le_card (fun ij hij => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hij).2.2⟩)) (hbud t0)
        omega
      have hge2 : 2 * e ≤ S.card * e := Nat.mul_le_mul_right e hS2
      have hge2z : 1 * zrem ≤ S.card * zrem := Nat.mul_le_mul_right zrem (by omega)
      omega
    | succ rem =>
      intro _ rnd hrnd t0 S c zrem s hS2 hse hpref hc her0 herr0 herrS hrem_bud
      dsimp only [Win]
      right
      let curRnd : Fin r := ⟨rnd, by omega⟩
      let nSlot : Fin m → ℕ := fun i => (siteSlots M f t0 curRnd i).card
      let eShort : Fin m → ℕ := fun i => e - c i
      let U := S.filter (fun i => nSlot i ≤ eShort i)
      let aSite : Fin m → ℕ := fun i => nSlot i - (eShort i + 1)
      let iso := S.orderIsoOfFin rfl
      let a_vec : Fin S.card → ℕ := fun idx => aSite (iso idx).1
      have ha_one_S : ∀ i ∈ S, (S.erase i).sum aSite ≤ s := by
        by_cases hU : U.Nonempty
        · let row : Fin n → Option (Reply a b) := fun j =>
            match f curRnd j t0 with
            | none => none
            | some u => some (ans (boardOf M (zeroX m)) u)
          let t1 : Fin r → Fin n → Option (Reply a b) := setRow t0 curRnd row
          have hf_eq : ∀ i : Fin r, i.val ≤ curRnd.val → ∀ j, f i j t1 = f i j t0 := (setRow_agree f hnonant t0 curRnd row).1
          have ht_eq : ∀ i : Fin r, i.val < curRnd.val → ∀ j, t1 i j = t0 i j := (setRow_agree f hnonant t0 curRnd row).2
          have hpref1 : ∀ i : Fin r, i.val < rnd + 1 → ∀ j, f i j t1 = none → t1 i j = none := by
            intro i hi j hfn; rw [hf_eq i (by dsimp only [curRnd]; omega) j] at hfn
            by_cases hir : i = curRnd
            · subst hir; simp [t1, setRow, row, hfn]
            · have : i.val < rnd := by have : i.val ≠ rnd := fun h => hir (Fin.ext h); omega
              rw [ht_eq i this j]; exact hpref i this j hfn
          have hact_prev : activeBefore f t1 rnd = activeBefore f t0 rnd := by
            dsimp only [activeBefore]; congr 1; ext ij; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hlt : ij.1.val < rnd; rw [hf_eq ij.1 (by dsimp only [curRnd]; omega) ij.2]; simp [hlt]
          have her_prev : erBefore f t1 rnd = erBefore f t0 rnd := by
            dsimp only [erBefore]; congr 1; ext ij; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hlt : ij.1.val < rnd; rw [hf_eq ij.1 (by dsimp only [curRnd]; omega) ij.2, ht_eq ij.1 hlt ij.2]; simp [hlt]
          have herr_prev : ∀ D, errBefore f t1 rnd D = errBefore f t0 rnd D := by
            intro D; dsimp only [errBefore]; congr 1; ext ij; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hlt : ij.1.val < rnd; rw [hf_eq ij.1 (by dsimp only [curRnd]; omega) ij.2, ht_eq ij.1 hlt ij.2]; simp [hlt]
          have her1 : erBefore f t1 (rnd + 1) + zrem ≤ z := by
            rw [show rnd + 1 = curRnd.val + 1 from rfl, erBefore_succ, show curRnd.val = rnd from rfl, her_prev]
            have h0 : ((Finset.univ : Finset (Fin n)).filter (fun j => (f curRnd j t1).isSome ∧ (t1 curRnd j).isNone)).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro j _; rw [hf_eq curRnd (le_refl _) j]; simp only [t1, setRow, ↓reduceIte, row]; cases f curRnd j t0 <;> simp
            rw [h0, add_zero]; exact her0
          have herr0_1 : errBefore f t1 (rnd + 1) (boardOf M (zeroX m)) = 0 := by
            rw [show rnd + 1 = curRnd.val + 1 from rfl, errBefore_succ, show curRnd.val = rnd from rfl, herr_prev, herr0, zero_add]
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro j _; rw [hf_eq curRnd (le_refl _) j]; simp only [t1, setRow, ↓reduceIte, row]; cases f curRnd j t0 <;> simp
          have herrU_1 : ∀ i ∈ U, errBefore f t1 (rnd + 1) (boardOf M (flipX i)) ≤ c i + nSlot i := by
            intro i hi
            have hiS : i ∈ S := (Finset.mem_filter.mp hi).1
            rw [show rnd + 1 = curRnd.val + 1 from rfl, errBefore_succ, show curRnd.val = rnd from rfl, herr_prev]
            have hle : ((Finset.univ : Finset (Fin n)).filter (fun j =>
                (t1 curRnd j).isSome ∧ ∃ u, f curRnd j t1 = some u ∧ t1 curRnd j ≠ some (ans (boardOf M (flipX i)) u))).card ≤ nSlot i := by
              refine Finset.card_le_card (fun j hj => ?_)
              obtain ⟨_, u, hu, hne⟩ := (Finset.mem_filter.mp hj).2
              rw [hf_eq curRnd (le_refl _) j] at hu
              simp only [t1, setRow, ↓reduceIte, row, hu] at hne
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, ?_⟩
              by_contra hns; rw [ans_eq_zero_of_siteOf M u i hns] at hne; exact hne rfl
            have := herrS i hiS; omega
          have hbase := baseline_lower_bound M f g hnonant hbud hcorr (rem + 1) (rnd + 1) (by omega) t1 U
            (fun i => c i + nSlot i) zrem hU hpref1
            (fun i hi => by
              have h1 := (Finset.mem_filter.mp hi).1
              have h2 := (Finset.mem_filter.mp hi).2
              dsimp only [eShort] at h2
              have := hc i h1; omega)
            her1 herr0_1 herrU_1
          have hact1 : activeBefore f t0 rnd + ∑ i ∈ S, nSlot i ≤ activeBefore f t1 (rnd + 1) := by
            rw [show rnd + 1 = curRnd.val + 1 from rfl, activeBefore_succ, show curRnd.val = rnd from rfl, hact_prev]
            have hfeq : ((Finset.univ : Finset (Fin n)).filter (fun j => (f curRnd j t1).isSome)).card =
                ((Finset.univ : Finset (Fin n)).filter (fun j => (f curRnd j t0).isSome)).card := by
              congr 1; ext j; simp [hf_eq curRnd (le_refl _) j]
            rw [hfeq]
            have hle : ∑ i ∈ S, nSlot i ≤ ((Finset.univ : Finset (Fin n)).filter (fun j => (f curRnd j t0).isSome)).card :=
              sum_siteSlots_le M f t0 curRnd S
            omega
          have hS_split_n : ∑ i ∈ S, nSlot i = ∑ i ∈ U, nSlot i + ∑ j ∈ S \ U, nSlot j :=
            (Finset.sum_sdiff (Finset.filter_subset _ S)).symm.trans (add_comm _ _)
          have hS_split_e : ∑ i ∈ S, (eShort i + 1) = ∑ i ∈ U, (eShort i + 1) + ∑ j ∈ S \ U, (eShort j + 1) :=
            (Finset.sum_sdiff (Finset.filter_subset _ S)).symm.trans (add_comm _ _)
          have hU_eq : ∑ i ∈ U, (e - (c i + nSlot i) + 1) + ∑ i ∈ U, nSlot i = ∑ i ∈ U, (eShort i + 1) := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun i hi => ?_)
            have h1 := (Finset.mem_filter.mp hi).2; have h2 := hc i (Finset.mem_filter.mp hi).1; dsimp only [eShort] at h1 ⊢; omega
          have hrest_eq : ∑ j ∈ S \ U, nSlot j = ∑ j ∈ S \ U, (eShort j + 1) + ∑ j ∈ S \ U, aSite j := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun j hj => ?_)
            have hjS := (Finset.mem_sdiff.mp hj).1; have hjn := (Finset.mem_sdiff.mp hj).2
            simp only [U, Finset.mem_filter, hjS, true_and, not_le] at hjn
            dsimp only [aSite]; omega
          have hU_a0 : ∑ i ∈ U, aSite i = 0 := Finset.sum_eq_zero (fun i hi => by
            have := (Finset.mem_filter.mp hi).2; dsimp only [aSite]; omega)
          have hS_a : ∑ i ∈ S, aSite i = ∑ i ∈ S \ U, aSite i := by
            have := Finset.sum_sdiff (Finset.filter_subset (fun i => nSlot i ≤ eShort i) S) (f := aSite)
            rw [hU_a0, add_zero] at this; exact this.symm
          have hrem_bud' : n - activeBefore f t0 rnd ≤ ∑ i ∈ S, (eShort i + 1) + e + zrem + s := hrem_bud
          have hSa_le : S.sum aSite ≤ s := by change ∑ i ∈ S, aSite i ≤ s; omega
          intro i _
          exact le_trans (Finset.sum_le_sum_of_subset (Finset.erase_subset i S)) hSa_le
        · intro i hi
          have hall_ge : ∀ j ∈ S, eShort j + 1 ≤ nSlot j := by
            intro j hj; by_contra hlt; exact hU ⟨j, Finset.mem_filter.mpr ⟨hj, by omega⟩⟩
          obtain ⟨t, _, hf_ag, hcnt⟩ := single_site_adversary M f g hnonant hbud hcorr rnd (by omega) t0 hpref i (c i) zrem
            (hc i hi) her0 herr0 (herrS i hi)
          let A := (Finset.univ : Finset (Fin r × Fin n)).filter (fun ij => ij.1.val < rnd ∧ (f ij.1 ij.2 t).isSome)
          let B := (Finset.univ : Finset (Fin r × Fin n)).filter (fun ij =>
            rnd ≤ ij.1.val ∧ ∃ u, f ij.1 ij.2 t = some u ∧ siteOf M u = some i)
          let C := (S.erase i).biUnion (fun j => (siteSlots M f t0 curRnd j).image (fun sl => (curRnd, sl)))
          have hsubA : A ⊆ (Finset.univ : Finset (Fin r × Fin n)).filter (fun ij => (f ij.1 ij.2 t).isSome) :=
            fun ij hij => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hij).2.2⟩
          have hsubB : B ⊆ (Finset.univ : Finset (Fin r × Fin n)).filter (fun ij => (f ij.1 ij.2 t).isSome) := by
            intro ij hij; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
            obtain ⟨_, u, hu, _⟩ := hij; rw [hu]; rfl
          have hsubC : C ⊆ (Finset.univ : Finset (Fin r × Fin n)).filter (fun ij => (f ij.1 ij.2 t).isSome) := by
            intro ij hij; rcases Finset.mem_biUnion.mp hij with ⟨j, _, hj⟩
            rcases Finset.mem_image.mp hj with ⟨sl, hs, rfl⟩
            obtain ⟨u, hu, _⟩ := (Finset.mem_filter.mp hs).2
            rw [← hf_ag curRnd (le_refl _) sl] at hu
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hu]; rfl⟩
          have hdisjAB : Disjoint A B := by
            rw [Finset.disjoint_left]; intro ij h1 h2
            simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
          have hdisjAC : Disjoint A C := by
            rw [Finset.disjoint_left]; intro ij h1 h2
            have e1 := (Finset.mem_filter.mp h1).2.1
            rcases Finset.mem_biUnion.mp h2 with ⟨j, _, hj⟩; rcases Finset.mem_image.mp hj with ⟨sl, _, rfl⟩
            dsimp only [curRnd] at e1; omega
          have hdisjBC : Disjoint B C := by
            rw [Finset.disjoint_left]; intro ij h1 h2
            simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at h1
            obtain ⟨_, u1, hu1, hs1⟩ := h1
            rcases Finset.mem_biUnion.mp h2 with ⟨j, hjS, hj⟩; rcases Finset.mem_image.mp hj with ⟨sl, hs, rfl⟩
            obtain ⟨u2, hu2, hs2⟩ := (Finset.mem_filter.mp hs).2
            rw [hf_ag curRnd (le_refl _) sl] at hu1; rw [hu1] at hu2; have := Option.some.inj hu2; subst this
            rw [hs1] at hs2; exact (Finset.mem_erase.mp hjS).1 (Option.some.inj hs2).symm
          have hA_card : A.card = activeBefore f t0 rnd := by
            dsimp only [A, activeBefore]; congr 1; ext ij; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hlt : ij.1.val < rnd; rw [hf_ag ij.1 (by omega) ij.2]; simp [hlt]
          have hC_card : C.card = ∑ j ∈ S.erase i, nSlot j := by
            dsimp only [C]; rw [Finset.card_biUnion]
            · refine Finset.sum_congr rfl (fun j _ => Finset.card_image_of_injective _ (fun s1 s2 h => congrArg Prod.snd h))
            · intro j1 _ j2 _ hne; show Disjoint _ _; rw [Finset.disjoint_left]; intro ij h1 h2
              rcases Finset.mem_image.mp h1 with ⟨s1, hs1, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨s2, hs2, heq⟩
              have : s2 = s1 := congrArg Prod.snd heq; subst this
              obtain ⟨u1, hu1, hsk1⟩ := (Finset.mem_filter.mp hs1).2; obtain ⟨u2, hu2, hsk2⟩ := (Finset.mem_filter.mp hs2).2
              rw [hu1] at hu2; have := Option.some.inj hu2; subst this; rw [hsk1] at hsk2; exact hne (Option.some.inj hsk2)
          have htot : A.card + B.card + C.card ≤ n := by
            have h1 := le_trans (Finset.card_le_card (Finset.union_subset (Finset.union_subset hsubA hsubB) hsubC)) (hbud t)
            rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisjAC, hdisjBC⟩),
              Finset.card_union_of_disjoint hdisjAB] at h1
            exact h1
          have hC_eq : ∑ j ∈ S.erase i, nSlot j = ∑ j ∈ S.erase i, (eShort j + 1) + ∑ j ∈ S.erase i, aSite j := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun j hj => ?_)
            have := hall_ge j (Finset.mem_of_mem_erase hj); dsimp only [aSite]; omega
          have hB_ge : (eShort i + 1) + e + zrem ≤ B.card := by
            have h1 : (e - c i) + e + 1 + zrem ≤ B.card := by convert hcnt
            dsimp only [eShort]; omega
          have hrem_bud' : n - activeBefore f t0 rnd ≤ ∑ j ∈ S, (eShort j + 1) + e + zrem + s := hrem_bud
          have hS_split := Finset.add_sum_erase S (fun j => eShort j + 1) hi
          change ∑ j ∈ S.erase i, aSite j ≤ s
          omega
      refine ⟨a_vec, fun idx => ?_, fun T_idx hT2 hTsum => ?_⟩
      · have hsum_eq : (Finset.univ.erase idx).sum a_vec = (S.erase (iso idx).1).sum aSite := by
          refine Finset.sum_bij (fun j _ => (iso j).1) ?_ ?_ ?_ ?_
          · intro j hj
            exact Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_erase.mp hj).1 (iso.injective (Subtype.ext heq)), (iso j).2⟩
          · intro j1 _ j2 _ heq; exact iso.injective (Subtype.ext heq)
          · intro x hx
            refine ⟨iso.symm ⟨x, Finset.mem_of_mem_erase hx⟩,
              Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_erase.mp hx).1 (by have := congrArg (fun t => (iso t).1) heq; simpa using this), Finset.mem_univ _⟩,
              by simp⟩
          · intro j _; rfl
        rw [hsum_eq]; exact ha_one_S (iso idx).1 (iso idx).2
      · let T : Finset (Fin m) := T_idx.image (fun idx => (iso idx).1)
        have hT_sub : T ⊆ S := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨idx, _, rfl⟩; exact (iso idx).2
        have hT_card : T.card = T_idx.card :=
          Finset.card_image_of_injective _ (fun i1 i2 h => iso.injective (Subtype.ext h))
        have hT_sum : T.sum (fun i => aSite i + 1) = T_idx.sum (fun idx => a_vec idx + 1) :=
          Finset.sum_image (fun i1 _ i2 _ h => iso.injective (Subtype.ext h))
        have hrest_eq : (S \ T).sum aSite = (Finset.univ \ T_idx).sum a_vec := by
          refine Finset.sum_bij (fun x hx => iso.symm ⟨x, (Finset.mem_sdiff.mp hx).1⟩) ?_ ?_ ?_ ?_
          · intro x hx
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => (Finset.mem_sdiff.mp hx).2 ?_⟩
            exact Finset.mem_image.mpr ⟨iso.symm ⟨x, (Finset.mem_sdiff.mp hx).1⟩, hmem, by simp⟩
          · intro x1 h1 x2 h2 heq
            have := congrArg (fun t => (iso t).1) heq; simpa using this
          · intro idx hidx
            refine ⟨(iso idx).1, Finset.mem_sdiff.mpr ⟨(iso idx).2, fun hmem => ?_⟩, by simp⟩
            rcases Finset.mem_image.mp hmem with ⟨idx', hidx', heq⟩
            exact (Finset.mem_sdiff.mp hidx).2 ((iso.injective (Subtype.ext heq)) ▸ hidx')
          · intro x hx; simp only [a_vec, OrderIso.apply_symm_apply]; rfl
        let T' := T ∪ U
        have hT'_sub : T' ⊆ S := Finset.union_subset hT_sub (Finset.filter_subset _ S)
        have hT_sub_T' : T ⊆ T' := Finset.subset_union_left
        have hT'_card_ge : T.card ≤ T'.card := Finset.card_le_card hT_sub_T'
        let erSite : Fin m → Finset (Fin n) := fun i =>
          if hi : i ∈ T \ U then
            ((Finset.range (aSite i + 1)).attach.image (fun t =>
              ((siteSlots M f t0 curRnd i).orderIsoOfFin rfl ⟨t.1, by
                have ht := Finset.mem_range.mp t.2
                have hiS : i ∈ S := hT_sub (Finset.mem_sdiff.mp hi).1
                have hinU : i ∉ U := (Finset.mem_sdiff.mp hi).2
                simp only [U, Finset.mem_filter, hiS, true_and, not_le] at hinU
                dsimp only [aSite, nSlot, eShort] at ht hinU ⊢; omega⟩).1))
          else ∅
        have herSite_sub : ∀ i, erSite i ⊆ siteSlots M f t0 curRnd i := by
          intro i j hj; dsimp only [erSite] at hj
          split_ifs at hj with hi
          · rcases Finset.mem_image.mp hj with ⟨t, _, rfl⟩; exact ((siteSlots M f t0 curRnd i).orderIsoOfFin rfl _).2
          · exact absurd hj (Finset.notMem_empty j)
        have herSite_card : ∀ i ∈ T \ U, (erSite i).card = aSite i + 1 := by
          intro i hi; dsimp only [erSite]; rw [dif_pos hi]
          rw [Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
          intro t1 t2 heq
          exact Subtype.ext (congrArg Fin.val (((siteSlots M f t0 curRnd i).orderIsoOfFin rfl).injective (Subtype.ext heq)))
        let allEr : Finset (Fin n) := (T \ U).biUnion erSite
        have hallEr_card : allEr.card = (T \ U).sum (fun i => aSite i + 1) := by
          dsimp only [allEr]
          rw [Finset.card_biUnion]
          · exact Finset.sum_congr rfl herSite_card
          · intro i1 _ i2 _ hne
            show Disjoint _ _
            rw [Finset.disjoint_left]; intro j h1 h2
            have s1 := herSite_sub i1 h1; have s2 := herSite_sub i2 h2
            obtain ⟨u1, hu1, hk1⟩ := (Finset.mem_filter.mp s1).2
            obtain ⟨u2, hu2, hk2⟩ := (Finset.mem_filter.mp s2).2
            rw [hu1] at hu2; have := Option.some.inj hu2; subst this
            rw [hk1] at hk2; exact hne (Option.some.inj hk2)
        let row : Fin n → Option (Reply a b) := fun j =>
          match f curRnd j t0 with
          | none => none
          | some u => if j ∈ allEr then none else some (ans (boardOf M (zeroX m)) u)
        let t1 : Fin r → Fin n → Option (Reply a b) := setRow t0 curRnd row
        have hf_eq : ∀ i : Fin r, i.val ≤ curRnd.val → ∀ j, f i j t1 = f i j t0 := (setRow_agree f hnonant t0 curRnd row).1
        have ht_eq : ∀ i : Fin r, i.val < curRnd.val → ∀ j, t1 i j = t0 i j := (setRow_agree f hnonant t0 curRnd row).2
        have hpref1 : ∀ i : Fin r, i.val < rnd + 1 → ∀ j, f i j t1 = none → t1 i j = none := by
          intro i hi j hfn; rw [hf_eq i (by dsimp only [curRnd]; omega) j] at hfn
          by_cases hir : i = curRnd
          · subst hir; simp [t1, setRow, row, hfn]
          · have : i.val < rnd := by have : i.val ≠ rnd := fun h => hir (Fin.ext h); omega
            rw [ht_eq i this j]; exact hpref i this j hfn
        have hact_prev : activeBefore f t1 rnd = activeBefore f t0 rnd := by
          dsimp only [activeBefore]; congr 1; ext ij; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hlt : ij.1.val < rnd; rw [hf_eq ij.1 (by dsimp only [curRnd]; omega) ij.2]; simp [hlt]
        have her_prev : erBefore f t1 rnd = erBefore f t0 rnd := by
          dsimp only [erBefore]; congr 1; ext ij; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hlt : ij.1.val < rnd; rw [hf_eq ij.1 (by dsimp only [curRnd]; omega) ij.2, ht_eq ij.1 hlt ij.2]; simp [hlt]
        have herr_prev : ∀ D, errBefore f t1 rnd D = errBefore f t0 rnd D := by
          intro D; dsimp only [errBefore]; congr 1; ext ij; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hlt : ij.1.val < rnd; rw [hf_eq ij.1 (by dsimp only [curRnd]; omega) ij.2, ht_eq ij.1 hlt ij.2]; simp [hlt]
        have her_step : ((Finset.univ : Finset (Fin n)).filter (fun j => (f curRnd j t1).isSome ∧ (t1 curRnd j).isNone)).card = allEr.card := by
          congr 1; ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hf_eq curRnd (le_refl _) j]; simp only [t1, setRow, ↓reduceIte, row]
          constructor
          · rintro ⟨hs, hn⟩; obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hs
            rw [hu] at hn; by_cases hje : j ∈ allEr; exact hje; simp [hje] at hn
          · intro hje
            rcases Finset.mem_biUnion.mp hje with ⟨i, _, hi⟩
            obtain ⟨u, hu, _⟩ := (Finset.mem_filter.mp (herSite_sub i hi)).2
            rw [hu]; simp [hje]
        let z' := zrem - allEr.card
        have hz_used_le : allEr.card ≤ T.sum (fun i => aSite i + 1) := by
          rw [hallEr_card]; exact Finset.sum_le_sum_of_subset Finset.sdiff_subset
        have her1 : erBefore f t1 (rnd + 1) + z' ≤ z := by
          rw [show rnd + 1 = curRnd.val + 1 from rfl, erBefore_succ, show curRnd.val = rnd from rfl, her_prev, her_step]
          omega
        have herr0_1 : errBefore f t1 (rnd + 1) (boardOf M (zeroX m)) = 0 := by
          rw [show rnd + 1 = curRnd.val + 1 from rfl, errBefore_succ, show curRnd.val = rnd from rfl, herr_prev, herr0, zero_add]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _; rw [hf_eq curRnd (le_refl _) j]; simp only [t1, setRow, ↓reduceIte, row]
          cases f curRnd j t0 with
          | none => simp
          | some u => by_cases hje : j ∈ allEr <;> simp [hje]
        let c' : Fin m → ℕ := fun i => if i ∈ U then c i + nSlot i else e
        have hc' : ∀ i ∈ T', c' i ≤ e := by
          intro i hi; dsimp only [c']
          split_ifs with hiU
          · have h1 := (Finset.mem_filter.mp hiU).2; have h2 := hc i (Finset.mem_filter.mp hiU).1
            dsimp only [eShort] at h1; omega
          · exact le_refl e
        have herrT'_1 : ∀ i ∈ T', errBefore f t1 (rnd + 1) (boardOf M (flipX i)) ≤ c' i := by
          intro i hi
          have hiS : i ∈ S := hT'_sub hi
          rw [show rnd + 1 = curRnd.val + 1 from rfl, errBefore_succ, show curRnd.val = rnd from rfl, herr_prev]
          have hsub_sdiff : (Finset.univ : Finset (Fin n)).filter (fun j =>
              (t1 curRnd j).isSome ∧ ∃ u, f curRnd j t1 = some u ∧ t1 curRnd j ≠ some (ans (boardOf M (flipX i)) u)) ⊆
              siteSlots M f t0 curRnd i \ erSite i := by
            intro j hj
            obtain ⟨hs, u, hu, hne⟩ := (Finset.mem_filter.mp hj).2
            rw [hf_eq curRnd (le_refl _) j] at hu
            simp only [t1, setRow, ↓reduceIte, row, hu] at hs hne
            have hnotEr : j ∉ allEr := by intro hje; simp [hje] at hs
            simp only [hnotEr, ↓reduceIte] at hne
            have hsi : j ∈ siteSlots M f t0 curRnd i := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, ?_⟩
              by_contra hns; rw [ans_eq_zero_of_siteOf M u i hns] at hne; exact hne rfl
            refine Finset.mem_sdiff.mpr ⟨hsi, fun hje => ?_⟩
            by_cases hiTU : i ∈ T \ U
            · exact hnotEr (Finset.mem_biUnion.mpr ⟨i, hiTU, hje⟩)
            · dsimp only [erSite] at hje; rw [dif_neg hiTU] at hje; exact Finset.notMem_empty j hje
          have hcard_le : ((Finset.univ : Finset (Fin n)).filter (fun j =>
              (t1 curRnd j).isSome ∧ ∃ u, f curRnd j t1 = some u ∧ t1 curRnd j ≠ some (ans (boardOf M (flipX i)) u))).card ≤
              nSlot i - (erSite i).card := by
            rw [← Finset.card_sdiff_of_subset (herSite_sub i)]
            exact Finset.card_le_card hsub_sdiff
          have herr_old := herrS i hiS
          dsimp only [c']
          by_cases hiU : i ∈ U
          · simp only [hiU, ↓reduceIte]; omega
          · simp only [hiU, ↓reduceIte]
            have hiTU : i ∈ T \ U := Finset.mem_sdiff.mpr ⟨by
              rcases Finset.mem_union.mp hi with h1 | h2; exact h1; exact absurd h2 hiU, hiU⟩
            have her_c := herSite_card i hiTU
            have hge : eShort i + 1 ≤ nSlot i := by
              have := Finset.mem_filter.not.mp hiU
              simp only [hiS, true_and, not_le] at this; omega
            dsimp only [aSite, eShort] at her_c hge ⊢
            have := hc i hiS
            omega
        let s' := s - (S \ T).sum aSite
        have hs'_lt : s' < e := by omega
        have hact1 : activeBefore f t0 rnd + ∑ i ∈ S, nSlot i ≤ activeBefore f t1 (rnd + 1) := by
          rw [show rnd + 1 = curRnd.val + 1 from rfl, activeBefore_succ, show curRnd.val = rnd from rfl, hact_prev]
          have hfeq : ((Finset.univ : Finset (Fin n)).filter (fun j => (f curRnd j t1).isSome)).card =
              ((Finset.univ : Finset (Fin n)).filter (fun j => (f curRnd j t0).isSome)).card := by
            congr 1; ext j; simp [hf_eq curRnd (le_refl _) j]
          rw [hfeq]
          have hle : ∑ i ∈ S, nSlot i ≤ ((Finset.univ : Finset (Fin n)).filter (fun j => (f curRnd j t0).isSome)).card :=
            sum_siteSlots_le M f t0 curRnd S
          omega
        have hrem_bud1 : n - activeBefore f t1 (rnd + 1) ≤ (∑ i ∈ T', (e - c' i + 1)) + e + z' + s' := by
          have hST'_split_n : ∑ i ∈ S, nSlot i = ∑ i ∈ T', nSlot i + ∑ j ∈ S \ T', nSlot j :=
            (Finset.sum_sdiff hT'_sub).symm.trans (add_comm _ _)
          have hST'_split_e : ∑ i ∈ S, (eShort i + 1) = ∑ i ∈ T', (eShort i + 1) + ∑ j ∈ S \ T', (eShort j + 1) :=
            (Finset.sum_sdiff hT'_sub).symm.trans (add_comm _ _)
          have hT'_split : ∑ i ∈ T', (eShort i + 1) = ∑ i ∈ U, (eShort i + 1) + ∑ i ∈ T \ U, (eShort i + 1) := by
            have hEq : T' = U ∪ (T \ U) := by ext x; simp only [T', Finset.mem_union, Finset.mem_sdiff]; tauto
            rw [hEq, Finset.sum_union (Finset.disjoint_sdiff)]
          have hT'_n_split : ∑ i ∈ T', nSlot i = ∑ i ∈ U, nSlot i + ∑ i ∈ T \ U, nSlot i := by
            have hEq : T' = U ∪ (T \ U) := by ext x; simp only [T', Finset.mem_union, Finset.mem_sdiff]; tauto
            rw [hEq, Finset.sum_union (Finset.disjoint_sdiff)]
          have hT'_c'_split : ∑ i ∈ T', (e - c' i + 1) = ∑ i ∈ U, (e - (c i + nSlot i) + 1) + (T \ U).card := by
            have hEq : T' = U ∪ (T \ U) := by ext x; simp only [T', Finset.mem_union, Finset.mem_sdiff]; tauto
            rw [hEq, Finset.sum_union (Finset.disjoint_sdiff)]
            congr 1
            · refine Finset.sum_congr rfl (fun i hi => by simp [c', hi])
            · rw [Finset.sum_congr rfl (fun i hi => show e - c' i + 1 = 1 by
                simp only [c', (Finset.mem_sdiff.mp hi).2, ↓reduceIte, Nat.sub_self, zero_add]),
                Finset.sum_const, smul_eq_mul, mul_one]
          have hU_eq : ∑ i ∈ U, (e - (c i + nSlot i) + 1) + ∑ i ∈ U, nSlot i = ∑ i ∈ U, (eShort i + 1) := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun i hi => ?_)
            have h1 := (Finset.mem_filter.mp hi).2; have h2 := hc i (Finset.mem_filter.mp hi).1; dsimp only [eShort] at h1 ⊢; omega
          have hTU_eq : ∑ i ∈ T \ U, nSlot i = ∑ i ∈ T \ U, (eShort i + 1) + ∑ i ∈ T \ U, aSite i := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun i hi => ?_)
            have hiS := hT_sub (Finset.mem_sdiff.mp hi).1; have hinU := (Finset.mem_sdiff.mp hi).2
            simp only [U, Finset.mem_filter, hiS, true_and, not_le] at hinU; dsimp only [aSite]; omega
          have hrest_eq : ∑ j ∈ S \ T', nSlot j = ∑ j ∈ S \ T', (eShort j + 1) + ∑ j ∈ S \ T', aSite j := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun j hj => ?_)
            have hjS := (Finset.mem_sdiff.mp hj).1; have hjnT' := (Finset.mem_sdiff.mp hj).2
            have hjnU : j ∉ U := fun h => hjnT' (Finset.mem_union_right T h)
            simp only [U, Finset.mem_filter, hjS, true_and, not_le] at hjnU; dsimp only [aSite]; omega
          have hrest_a_eq : ∑ j ∈ S \ T', aSite j = ∑ j ∈ S \ T, aSite j := by
            have hsub : S \ T' ⊆ S \ T := Finset.sdiff_subset_sdiff (le_refl S) hT_sub_T'
            refine Finset.sum_subset hsub (fun j hjS hjn => ?_)
            have hjT' : j ∈ T' := by
              by_contra hnt; exact hjn (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hjS).1, hnt⟩)
            have hjU : j ∈ U := by
              rcases Finset.mem_union.mp hjT' with h1 | h2
              · exact absurd h1 (Finset.mem_sdiff.mp hjS).2
              · exact h2
            have hle := (Finset.mem_filter.mp hjU).2; show aSite j = 0; dsimp only [aSite]; omega
          have hallEr_eq : allEr.card = ∑ i ∈ T \ U, aSite i + (T \ U).card := by
            rw [hallEr_card, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
          have hrest_le_s : ∑ j ∈ S \ T, aSite j ≤ s := by
            obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
            have hsub_er : S \ T ⊆ S.erase i0 := fun x hx =>
              Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_sdiff.mp hx).2 (heq ▸ hi0), (Finset.mem_sdiff.mp hx).1⟩
            exact le_trans (Finset.sum_le_sum_of_subset hsub_er) (ha_one_S i0 (hT_sub hi0))
          have hallEr_le : allEr.card ≤ zrem := by rw [← hT_sum] at hTsum; omega
          have hrem_bud' : n - activeBefore f t0 rnd ≤ ∑ i ∈ S, (eShort i + 1) + e + zrem + s := hrem_bud
          change n - activeBefore f t1 (rnd + 1) ≤ (∑ i ∈ T', (e - c' i + 1)) + e + (zrem - allEr.card) + (s - ∑ j ∈ S \ T, aSite j)
          omega
        have hwinT' := ih (by omega) (rnd + 1) (by omega) t1 T' c' z' s' (by omega) hs'_lt hpref1 hc' her1 herr0_1 herrT'_1 hrem_bud1
        have hwinT := Win_mono hwinT' (by omega : T_idx.card ≤ T'.card)
          (by dsimp only [z']; rw [← hT_sum]; omega : zrem - T_idx.sum (fun i => a_vec i + 1) ≤ z')
          (by dsimp only [s']; rw [← hrest_eq] : s' ≤ s - (Finset.univ \ T_idx).sum a_vec)
        exact hwinT

lemma solve_implies_win (H : Board a b) (w z r e spare : ℕ) (hr : 1 ≤ r)
    (hm : 2 ≤ maxMatching H) (hse : spare < e)
    (hsol : solve H w z r (maxMatching H * (e + 1) + e + z + spare) e) :
    Win r (maxMatching H) z spare := by
  let m := maxMatching H
  let n := m * (e + 1) + e + z + spare
  obtain ⟨M⟩ := exists_matching_emb H
  obtain ⟨f, g, _, hnonant, hbud, hcorr⟩ := hsol
  let t0 : Fin r → Fin n → Option (Reply a b) := fun _ _ => none
  have hact0 : activeBefore f t0 0 = 0 := by simp [activeBefore]
  have her0 : erBefore f t0 0 = 0 := by simp [erBefore]
  have herr0 : ∀ D, errBefore f t0 0 D = 0 := fun D => by simp [errBefore]
  have hwin := solve_to_win_aux M f g hnonant hbud hcorr r hr 0 (by omega) t0 Finset.univ (fun _ => 0) z spare
    (by rw [Finset.card_univ, Fintype.card_fin]; exact hm) hse
    (fun i hi => by omega) (fun _ _ => Nat.zero_le e)
    (by rw [her0, zero_add]) (herr0 _) (fun _ _ => by rw [herr0])
    (by
      rw [hact0, Nat.sub_zero]
      simp only [Nat.sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact le_refl _)
  simpa using hwin

end

end LowerBound



section Recurrence

/-- the balance recurrence of L-lib-2113 (pattern-matching form of the statement's `win`) -/
def W (m : ℕ) : ℕ → (Fin m → ℕ) → ℕ → ℕ → ℕ → Prop
  | 0, g, E, _, _ => ∀ i, E < g i
  | k + 1, g, E, Z, cap => ∃ r : Fin m → ℕ, (∑ i, r i) ≤ cap ∧
      ∀ l v : Fin m → ℕ, (∀ i, l i ≤ r i ∧ v i ≤ r i - l i ∧ 2 * v i ≤ g i + (r i - l i)) →
        (∑ i, l i) ≤ Z → (∑ i, v i) ≤ E →
        W m k (fun i => g i + (r i - l i) - 2 * v i) (E - ∑ i, v i) (Z - ∑ i, l i) (cap - ∑ i, r i)

/-- shift: trading s_i units of balance on coordinate i for s_i units of the lie budget keeps a win -/
lemma W_shift {m : ℕ} : ∀ (k : ℕ) (g : Fin m → ℕ) (E Z c : ℕ) (s : Fin m → ℕ),
    W m k g E Z c → (∀ i, s i ≤ g i) → (∑ i, s i) ≤ E →
    W m k (fun i => g i - s i) (E - ∑ i, s i) Z c
  | 0, g, E, Z, c, s, hw, hs, hE => by
    intro i
    show E - ∑ j, s j < g i - s i
    have h1 := hw i
    have h2 : s i ≤ ∑ j, s j := Finset.single_le_sum (fun j _ => Nat.zero_le (s j)) (Finset.mem_univ i)
    have h3 := hs i
    omega
  | k + 1, g, E, Z, c, s, hw, hs, hE => by
    obtain ⟨r, hr, cont⟩ := hw
    refine ⟨r, hr, fun l v hlv hl hv => ?_⟩
    have hlvr : ∀ i, l i ≤ r i ∧ v i ≤ r i - l i ∧ 2 * v i ≤ g i - s i + (r i - l i) := hlv
    have hlv' : ∀ i, l i ≤ r i ∧ v i ≤ r i - l i ∧ 2 * v i ≤ g i + (r i - l i) := fun i => by
      have := hlvr i; have := hs i; omega
    have hv0 : (∑ i, v i) ≤ E - ∑ i, s i := hv
    have hv' : (∑ i, v i) ≤ E := by omega
    have hnext := cont l v hlv' hl hv'
    have hs' : ∀ i, s i ≤ g i + (r i - l i) - 2 * v i := fun i => by
      have := hlvr i; have := hs i; omega
    have hE' : (∑ i, s i) ≤ E - ∑ i, v i := by omega
    have := W_shift k _ _ _ _ s hnext hs' hE'
    have hg : (fun i => g i + (r i - l i) - 2 * v i - s i) = (fun i => g i - s i + (r i - l i) - 2 * v i) := by
      funext i; have := hlvr i; have := hs i; omega
    have hE2 : E - ∑ i, v i - ∑ i, s i = E - ∑ i, s i - ∑ i, v i := by omega
    simpa only [hg, hE2] using this

end Recurrence


section GapInvariant

variable {a b : ℕ}

/-- total of the best disagreement counts: lies any explanation of the history must use -/
noncomputable def Mtot {m : ℕ} (h : Hist a b m) : ℕ := ∑ i, minDisVal h i

/-- gap invariant: on every coordinate the best value leads every other value by at least g i -/
def Gap {m : ℕ} (h : Hist a b m) (g : Fin m → ℕ) : Prop :=
  ∀ i y, y ≠ majVal h i → minDisVal h i + g i ≤ disCount h i y

lemma minDisVal_eq {m : ℕ} (h : Hist a b m) (i : Fin m) : minDisVal h i = disCount h i (majVal h i) := rfl

lemma Mtot_le_sum {m : ℕ} (h : Hist a b m) (y : Fin m → Reply a b) :
    Mtot h ≤ ∑ i, disCount h i (y i) :=
  Finset.sum_le_sum (fun i _ => minDisVal_le h i (y i))

/-- pair inequality: appending answers ex to coordinate i, for any value y other than the new best -/
lemma pair_step {m : ℕ} (h : Hist a b m) (extra : Fin m → List (Reply a b)) (g : Fin m → ℕ)
    (hG : Gap h g) (i : Fin m) (y : Reply a b) (hy : y ≠ majVal (fun k => h k ++ extra k) i) :
    minDisVal h i + minDisVal h i + g i + (extra i).length ≤
      minDisVal (fun k => h k ++ extra k) i + disCount (fun k => h k ++ extra k) i y := by
  set h' : Hist a b m := fun k => h k ++ extra k
  set ys := majVal h' i
  have e1 : minDisVal h' i = disCount h' i ys := rfl
  have dy := disCount_append h extra i y
  have dys := disCount_append h extra i ys
  have hne : ys ≠ y := fun e => hy e.symm
  have hpair := disCount_add_ge_len extra i hne
  have hold : minDisVal h i + minDisVal h i + g i ≤ disCount h i ys + disCount h i y := by
    by_cases h1 : ys = majVal h i
    · have hy0 : y ≠ majVal h i := fun e => hne (h1.trans e.symm)
      have := hG i y hy0
      have := minDisVal_le h i ys
      omega
    · have := hG i ys h1
      have := minDisVal_le h i y
      omega
  simp only [disCount] at hpair
  rw [e1, dys, dy]
  have hl1 : ((extra i).filter (fun r => decide (r ≠ ys))).length + ((extra i).filter (fun r => decide (r ≠ y))).length ≥ (extra i).length := hpair
  omega

/-- the gap invariant after appending answers, with gap g + a - 2*(rise of the best count) -/
lemma gap_after {m : ℕ} (h : Hist a b m) (extra : Fin m → List (Reply a b)) (g : Fin m → ℕ)
    (hG : Gap h g) :
    Gap (fun k => h k ++ extra k)
      (fun i => g i + (extra i).length - 2 * (minDisVal (fun k => h k ++ extra k) i - minDisVal h i)) := by
  intro i y hy
  have hp := pair_step h extra g hG i y hy
  have hmono := minDisVal_mono_append h extra i
  have hle := minDisVal_le (fun k => h k ++ extra k) i y
  show minDisVal (fun k => h k ++ extra k) i +
      (g i + (extra i).length - 2 * (minDisVal (fun k => h k ++ extra k) i - minDisVal h i)) ≤ _
  omega

/-- the rise of the best count is at most the number of new answers -/
lemma rise_le {m : ℕ} (h : Hist a b m) (extra : Fin m → List (Reply a b)) (i : Fin m) :
    minDisVal (fun k => h k ++ extra k) i ≤ minDisVal h i + (extra i).length := by
  have h1 := minDisVal_le (fun k => h k ++ extra k) i (majVal h i)
  have h2 := disCount_append h extra i (majVal h i)
  have h3 : ((extra i).filter (fun r => decide (r ≠ majVal h i))).length ≤ (extra i).length :=
    List.length_filter_le _ _
  have h4 : minDisVal h i = disCount h i (majVal h i) := rfl
  omega

/-- once the forced lies exceed e, the do-nothing strategy is valid -/
lemma dummy_valid {m : ℕ} (e : ℕ) : ∀ (r : ℕ) (h : Hist a b m) (bud z : ℕ), e < Mtot h →
    (dummyStrat (a := a) (b := b) (m := m) r).valid e h bud z
  | 0, h, bud, z, hM => by
    intro y hy
    have := Mtot_le_sum h y
    omega
  | r + 1, h, bud, z, hM => by
    refine ⟨by simp, fun _ => dummyStrat_withinBudget r _, fun extra _ _ => ?_⟩
    apply dummy_valid e r
    have : Mtot h ≤ Mtot (fun k => h k ++ extra k) :=
      Finset.sum_le_sum (fun i _ => minDisVal_mono_append h extra i)
    simp only [Finset.sum_const_zero, Nat.sub_zero] at *
    omega

end GapInvariant


section WinToStrat

variable {a b : ℕ}

lemma gap_mono {m : ℕ} {h : Hist a b m} {g g' : Fin m → ℕ} (hG : Gap h g) (hle : ∀ i, g' i ≤ g i) :
    Gap h g' := fun i y hy => le_trans (Nat.add_le_add_left (hle i) _) (hG i y hy)

lemma sum_ge_with_bump {m : ℕ} (h : Hist a b m) (y : Fin m → Reply a b) (i : Fin m) (c : ℕ)
    (hi : minDisVal h i + c ≤ disCount h i (y i)) :
    Mtot h + c ≤ ∑ k, disCount h k (y k) := by
  classical
  have : (∑ k, (minDisVal h k + if k = i then c else 0)) ≤ ∑ k, disCount h k (y k) := by
    refine Finset.sum_le_sum (fun k _ => ?_)
    by_cases hk : k = i
    · subst hk; simpa using hi
    · simpa [hk] using minDisVal_le h k (y k)
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i (fun _ => c)] at this
  simpa [Mtot] using this

lemma W_to_strat {m : ℕ} (e : ℕ) : ∀ (r : ℕ) (g : Fin m → ℕ) (E Z cap : ℕ) (h : Hist a b m),
    W m r g E Z cap → e ≤ Mtot h + E → Gap h g → ∃ st : Strat a b m r, st.valid e h cap Z
  | 0, g, E, Z, cap, h, hW, hE, hG => by
    refine ⟨Strat.done (majVal h), fun y hy => ?_⟩
    funext i
    by_contra hne
    have h1 := hG i (y i) (Ne.symm hne)
    have h2 := sum_ge_with_bump h y i (g i) h1
    have h3 := hW i
    omega
  | r + 1, g, E, Z, cap, h, hW, hE, hG => by
    classical
    obtain ⟨ρ, hρ, cont⟩ := hW
    -- continuation for every possible set of answers
    have hcont : ∀ extra : Fin m → List (Reply a b),
        ∃ st : Strat a b m r, st.withinBudget (cap - ∑ i, ρ i) ∧
          ((∀ i, (extra i).length ≤ ρ i) → (∑ i, (ρ i - (extra i).length)) ≤ Z →
            st.valid e (fun i => h i ++ extra i) (cap - ∑ i, ρ i) (Z - ∑ i, (ρ i - (extra i).length))) := by
      intro extra
      set h' : Hist a b m := fun i => h i ++ extra i
      by_cases hleg : (∀ i, (extra i).length ≤ ρ i) ∧ (∑ i, (ρ i - (extra i).length)) ≤ Z
      swap
      · exact ⟨dummyStrat r, dummyStrat_withinBudget r _, fun h1 h2 => absurd ⟨h1, h2⟩ hleg⟩
      by_cases hvac : e < Mtot h'
      · exact ⟨dummyStrat r, dummyStrat_withinBudget r _, fun _ _ => dummy_valid e r h' _ _ hvac⟩
      push_neg at hvac
      obtain ⟨hlen, hZ⟩ := hleg
      let μ : Fin m → ℕ := fun i => minDisVal h' i - minDisVal h i
      let A : Fin m → ℕ := fun i => (extra i).length
      let l : Fin m → ℕ := fun i => ρ i - A i
      let v : Fin m → ℕ := fun i => min (μ i) ((g i + A i) / 2)
      let sft : Fin m → ℕ := fun i => (g i + A i - 2 * v i) - (g i + A i - 2 * μ i)
      have hmono : ∀ i, minDisVal h i ≤ minDisVal h' i := fun i => minDisVal_mono_append h extra i
      have hrise : ∀ i, μ i ≤ A i := fun i => by
        have h1 : minDisVal h' i ≤ minDisVal h i + (extra i).length := rise_le h extra i
        show minDisVal h' i - minDisVal h i ≤ (extra i).length
        omega
      have hvs : ∀ i, v i + sft i ≤ μ i := fun i => by
        simp only [v, sft]; have := hrise i
        rcases le_total (μ i) ((g i + A i) / 2) with hc | hc
        · rw [min_eq_left hc]; omega
        · rw [min_eq_right hc]; omega
      have hsumμ : (∑ i, μ i) = Mtot h' - Mtot h := by
        simp only [μ, Mtot]
        exact Finset.sum_tsub_distrib _ (fun i _ => hmono i)
      have hMle : Mtot h ≤ Mtot h' := Finset.sum_le_sum (fun i _ => hmono i)
      have hvsum : (∑ i, v i) + (∑ i, sft i) ≤ ∑ i, μ i := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum (fun i _ => hvs i)
      have hvE : (∑ i, v i) + (∑ i, sft i) ≤ E := by omega
      have hRL : ∀ i, ρ i - l i = A i := fun i => by have := hlen i; simp only [l, A]; omega
      have hprem : ∀ i, l i ≤ ρ i ∧ v i ≤ ρ i - l i ∧ 2 * v i ≤ g i + (ρ i - l i) := fun i => by
        rw [hRL i]
        refine ⟨by simp only [l]; omega, ?_, ?_⟩
        · have := hvs i; have := hrise i; omega
        · simp only [v]; have := Nat.min_le_right (μ i) ((g i + A i) / 2); omega
      have hnext := cont l v hprem (by simpa [l, A] using hZ) (by omega)
      have hs_le : ∀ i, sft i ≤ g i + (ρ i - l i) - 2 * v i := fun i => by
        rw [hRL i]; simp only [sft]; omega
      have hs_sum : (∑ i, sft i) ≤ E - ∑ i, v i := by omega
      have hshift := W_shift r _ _ _ _ sft hnext hs_le hs_sum
      have hGap' : Gap h' (fun i => g i + (ρ i - l i) - 2 * v i - sft i) := by
        refine gap_mono (gap_after h extra g hG) (fun i => ?_)
        rw [hRL i]
        have hv : v i + sft i ≤ μ i := hvs i
        show g i + A i - 2 * v i - sft i ≤ g i + (extra i).length - 2 * (minDisVal h' i - minDisVal h i)
        simp only [sft, μ, A] at hv ⊢
        omega
      have hE' : e ≤ Mtot h' + (E - ∑ i, v i - ∑ i, sft i) := by omega
      obtain ⟨st, hst⟩ := W_to_strat e r _ _ _ _ h' hshift hE' hGap'
      refine ⟨st, Strat.valid_withinBudget hst, fun _ _ => ?_⟩
      have hl : (∑ i, l i) = ∑ i, (ρ i - (extra i).length) := rfl
      rw [← hl]; exact hst
    choose next hnext using hcont
    refine ⟨Strat.step ρ next, hρ, fun extra => (hnext extra).1, fun extra hl hz => (hnext extra).2 hl hz⟩

end WinToStrat


section UpperDone

variable {a b : ℕ}

/-- Upper bound of L-lib-2113: the balance recurrence from the empty start gives a solving strategy (w > 0). -/
lemma W_implies_solve (H : Board a b) (w z rounds e n : ℕ) (hw : 0 < w)
    (hW : W (maxMatching H) rounds (fun _ => 0) e z n) :
    solve H w z rounds n e := by
  let h0 : Hist a b (maxMatching H) := fun _ => []
  have hM : Mtot h0 = 0 := by
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have := disCount_le_len h0 i (majVal h0 i)
    simpa [minDisVal, h0] using this
  have hG : Gap h0 (fun _ => 0) := fun i y _ => by simpa using minDisVal_le h0 i y
  obtain ⟨st, hst⟩ := W_to_strat e rounds (fun _ => 0) e z n h0 hW (by omega) hG
  exact strat_implies_solve H w z rounds e n hw st hst

end UpperDone

end PEqualNP.Outside.L_lib_2113_aux


namespace PEqualNP.Outside.L_lib_2113_aux

open scoped Classical

variable {a b : ℕ}

lemma report_eq_ans (D : Board a b) (u : Pin a b) : PEqualNP.Outside.L_lib_2113.report D u = ans D u := by
  unfold PEqualNP.Outside.L_lib_2113.report ans
  have hfam : Finset.univ.filter (PEqualNP.Outside.L_lib_2113.Fits D u) =
      (Finset.univ : Finset (Mask a b)).filter (fun W =>
        (∀ v, u v = none ∨ u v = some (decide (v ∈ W))) ∧
        ∀ i j, (i, j) ∉ D → Sum.inl i ∈ W → Sum.inr j ∈ W) := by
    ext W; simp only [Finset.mem_filter, Finset.mem_univ, true_and, PEqualNP.Outside.L_lib_2113.Fits]
  simp only [hfam]

lemma pinWidth_eq_width (u : Pin a b) : PEqualNP.Outside.L_lib_2113.pinWidth u = width u := by
  unfold PEqualNP.Outside.L_lib_2113.pinWidth width; congr 1

lemma matchingNum_eq (H : Board a b) : PEqualNP.Outside.L_lib_2113.matchingNum H = maxMatching H := by
  unfold PEqualNP.Outside.L_lib_2113.matchingNum maxMatching
  congr 1; funext s
  unfold PEqualNP.Outside.L_lib_2113.points PEqualNP.Outside.L_lib_2113.matched isMatching
  split_ifs <;> first | rfl | contradiction

lemma W_eq (m : ℕ) : ∀ (k : ℕ) (g : Fin m → ℕ) (E Z c : ℕ),
    PEqualNP.Outside.L_lib_2113.W m k g E Z c ↔ W m k g E Z c
  | 0, g, E, Z, c => Iff.rfl
  | k + 1, g, E, Z, c => by
    simp only [PEqualNP.Outside.L_lib_2113.W, W]
    exact exists_congr fun r => and_congr Iff.rfl (forall_congr' fun l => forall_congr' fun v =>
      imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ => W_eq m k _ _ _ _)

lemma W_rec (m : ℕ) : ∀ (k : ℕ) (g : Fin m → ℕ) (E Z c : ℕ),
    W m k g E Z c ↔
    (Nat.rec (motive := fun _ => (Fin m → Nat) → Nat → Nat → Nat → Prop)
      (fun g E _ _ => ∀ i, E < g i)
      (fun _ prev g E Z cap => ∃ r : Fin m → Nat, Finset.univ.sum r ≤ cap ∧
        ∀ l v : Fin m → Nat, (∀ i, l i ≤ r i ∧ v i ≤ r i-l i ∧ 2*v i ≤ g i+(r i-l i)) →
        Finset.univ.sum l ≤ Z → Finset.univ.sum v ≤ E →
        prev (fun i => g i+(r i-l i)-2*v i) (E-Finset.univ.sum v)
          (Z-Finset.univ.sum l) (cap-Finset.univ.sum r)) k g E Z c)
  | 0, g, E, Z, c => Iff.rfl
  | k + 1, g, E, Z, c => by
    simp only [W]
    exact exists_congr fun r => and_congr Iff.rfl (forall_congr' fun l => forall_congr' fun v =>
      imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ => W_rec m k _ _ _ _)

lemma card_pairs {r n : ℕ} (p : Fin r → Fin n → Prop) :
    ((Finset.univ : Finset (Fin r × Fin n)).filter (fun ij => p ij.1 ij.2)).card =
      ∑ i, ((Finset.univ : Finset (Fin n)).filter (fun j => p i j)).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun i _ => (Finset.card_filter _ _).symm)

lemma solve_flatE (H : Board a b) (w z rounds n e : ℕ) (hs : solve H w z rounds n e) :
    PEqualNP.Outside.L_lib_2113.FlatE (S := Fin n) (fun u => PEqualNP.Outside.L_lib_2113.pinWidth u ≤ w)
      PEqualNP.Outside.L_lib_2113.report rounds (fun D e' => D ⊆ H ∧ e' ≤ e) z n := by
  obtain ⟨f, g, hA, hc, hcalls, hok⟩ := hs
  refine ⟨f, g, fun i j t u h => by show PEqualNP.Outside.L_lib_2113.pinWidth u ≤ w; rw [pinWidth_eq_width]; exact hA i j t u h,
    hc, fun t => ?_, fun D e' ⟨hD, he⟩ t hask hwr hz => hok D hD t (fun i j => hask i j) ?_ ?_⟩
  · have h1 := hcalls t
    unfold PEqualNP.Outside.L_lib_2113.calls
    simp only [Finset.card_filter, Fintype.sum_prod_type] at h1 ⊢
    convert h1
  · have h2 := hwr.trans he
    unfold PEqualNP.Outside.L_lib_2113.wrongs at h2
    simp only [report_eq_ans, Finset.card_filter, Fintype.sum_prod_type] at h2 ⊢
    convert h2
  · unfold PEqualNP.Outside.L_lib_2113.losses at hz
    simp only [Finset.card_filter, Fintype.sum_prod_type] at hz ⊢
    convert hz

lemma empty_solve (H : Board a b) (w z rounds n e : ℕ) (hH : H = ∅) : solve H w z rounds n e := by
  subst hH
  refine ⟨fun _ _ _ => none, fun _ => ∅, by simp, fun _ _ _ _ _ => rfl, fun t => by simp, ?_⟩
  intro D hD _ _ _ _
  exact (Finset.subset_empty.mp hD).symm

theorem desk (H : Board a b) (w z rounds n e m : ℕ) (hm : m = maxMatching H) :
    solve H w z rounds n e ↔ H = ∅ ∨ 0 < w ∧ W m rounds (fun _ => 0) e z n := by
  subst hm
  constructor
  · intro hs
    have h := PEqualNP.Outside.L_lib_2113.lower_board H w z rounds e n (solve_flatE H w z rounds n e hs)
    rw [matchingNum_eq, W_eq] at h
    exact h
  · rintro (hH | ⟨hw, hW⟩)
    · exact empty_solve H w z rounds n e hH
    · exact W_implies_solve H w z rounds e n hw hW

end PEqualNP.Outside.L_lib_2113_aux

theorem PEqualNP.Outside.L_lib_2113 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ a b w rounds n e z : Nat,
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
let Rnd := Fin rounds
let Slot := Fin n
let T := Rnd → Slot → Option Reply
let solve := ∃ (f : Rnd → Slot → T → Option Pin) (g : T → Board),
  (∀ i j t u, f i j t = some u → width u ≤ w) ∧
  (∀ i j (s t : T), (∀ earlier : Rnd, earlier < i → ∀ v, s earlier v = t earlier v) → f i j s = f i j t) ∧
  (∀ t : T, ((Finset.univ : Finset (Rnd × Slot)).filter
    (fun ij => (f ij.1 ij.2 t).isSome)).card ≤ n) ∧
  ∀ D ⊆ H, ∀ t : T,
    (∀ i j, f i j t = none → t i j = none) →
    ((Finset.univ : Finset (Rnd × Slot)).filter (fun ij => (t ij.1 ij.2).isSome ∧
      ∃ u, f ij.1 ij.2 t = some u ∧ t ij.1 ij.2 ≠ some (ans D u))).card ≤ e →
    ((Finset.univ : Finset (Rnd × Slot)).filter
      (fun ij => (f ij.1 ij.2 t).isSome ∧ (t ij.1 ij.2).isNone)).card ≤ z →
    g t = D
let I := Fin m
let win : Nat → (I → Nat) → Nat → Nat → Nat → Prop :=
  Nat.rec (motive := fun _ => (I → Nat) → Nat → Nat → Nat → Prop)
    (fun g E _ _ => ∀ i, E < g i)
    (fun _ prev g E Z cap => ∃ r : I → Nat, Finset.univ.sum r ≤ cap ∧
      ∀ l v : I → Nat, (∀ i, l i ≤ r i ∧ v i ≤ r i-l i ∧ 2*v i ≤ g i+(r i-l i)) →
      Finset.univ.sum l ≤ Z → Finset.univ.sum v ≤ E →
      prev (fun i => g i+(r i-l i)-2*v i) (E-Finset.univ.sum v)
        (Z-Finset.univ.sum l) (cap-Finset.univ.sum r))
solve ↔ H = ∅ ∨ 0 < w ∧ win rounds (fun _ => 0) e z n) := by
  classical
  intro a b w rounds n e z L R Board Site Mask Pin Reply ans width H m Rnd Slot T solve I win
  have hm_eq : m = PEqualNP.Outside.L_lib_2113_aux.maxMatching H := by
    dsimp only [m, PEqualNP.Outside.L_lib_2113_aux.maxMatching, PEqualNP.Outside.L_lib_2113_aux.isMatching]
    congr 1; funext s
    have hfst : @Finset.image (L × R) L (fun _ _ => Classical.propDecidable _) Prod.fst s = Finset.image Prod.fst s := by
      ext x; simp
    have hsnd : @Finset.image (L × R) R (fun _ _ => Classical.propDecidable _) Prod.snd s = Finset.image Prod.snd s := by
      ext x; simp
    simp only [hfst, hsnd]
    split_ifs <;> first | rfl | contradiction
  have hans_eq : ∀ D u, ans D u = PEqualNP.Outside.L_lib_2113_aux.ans D u := fun D u => by
    dsimp only [ans, PEqualNP.Outside.L_lib_2113_aux.ans]
    have hfam :
        @Finset.filter Mask (fun W =>
          (∀ v, u v = none ∨ u v = some (@decide (v ∈ W) (Classical.propDecidable _))) ∧
          ∀ i j, (i, j) ∉ D → Sum.inl i ∈ W → Sum.inr j ∈ W) (fun _ => Classical.propDecidable _) Finset.univ =
        (Finset.univ : Finset (PEqualNP.Outside.L_lib_2113_aux.Mask a b)).filter (fun W =>
          (∀ v, u v = none ∨ u v = some (decide (v ∈ W))) ∧
          ∀ i j, (i, j) ∉ D → Sum.inl i ∈ W → Sum.inr j ∈ W) := by
      ext W; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hd : ∀ v, @decide (v ∈ W) (Classical.propDecidable (v ∈ W)) = @decide (v ∈ W) (Finset.decidableMem v W) :=
        fun v => congrArg (@decide (v ∈ W)) (Subsingleton.elim _ _)
      simp only [hd]
    simp only [hfam]
    split_ifs <;> first | rfl | contradiction | (congr 1; apply Prod.ext <;> (ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; try exact Iff.rfl))
  have hwid_eq : ∀ u, width u = PEqualNP.Outside.L_lib_2113_aux.width u := fun u => by
    dsimp only [width, PEqualNP.Outside.L_lib_2113_aux.width]; congr 1; ext v; simp
  have hsol_eq : solve ↔ PEqualNP.Outside.L_lib_2113_aux.solve H w z rounds n e := by
    dsimp only [solve, PEqualNP.Outside.L_lib_2113_aux.solve]
    refine exists_congr fun f => exists_congr fun g => ?_
    simp only [hwid_eq, hans_eq]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr (forall_congr' fun t => ?_)
      (forall_congr' fun D => imp_congr Iff.rfl (forall_congr' fun t => imp_congr Iff.rfl
        (imp_congr ?_ (imp_congr ?_ Iff.rfl))))))
    · exact eq_iff_iff.mp (congrArg (· ≤ n) (congrArg Finset.card (by ext ij; simp only [Finset.mem_filter, Finset.mem_univ, true_and])))
    · exact eq_iff_iff.mp (congrArg (· ≤ e) (congrArg Finset.card (by ext ij; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Iff.rfl)))
    · exact eq_iff_iff.mp (congrArg (· ≤ z) (congrArg Finset.card (by ext ij; simp only [Finset.mem_filter, Finset.mem_univ, true_and])))
  have hwin : win rounds (fun _ => 0) e z n ↔ PEqualNP.Outside.L_lib_2113_aux.W m rounds (fun _ => 0) e z n :=
    (PEqualNP.Outside.L_lib_2113_aux.W_rec m rounds _ _ _ _).symm
  rw [hsol_eq, hwin]
  exact PEqualNP.Outside.L_lib_2113_aux.desk H w z rounds n e m hm_eq
