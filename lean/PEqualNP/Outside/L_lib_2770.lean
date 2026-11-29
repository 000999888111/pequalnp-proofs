import Mathlib
import PEqualNP.Defs



namespace PEqualNP.Outside.L_lib_2770_aux

open PEqualNP.ProofComplexity PEqualNP.Search Finset

noncomputable section

variable {B : Type} [Fintype B] [DecidableEq B]

def fits (P : Finset (Literal (B))) (a : B → Bool) : Prop := ∀ l ∈ P, a l.1 = l.2

def IsCore (R : Finset (B → Bool)) (P : Finset (Literal (B))) : Prop :=
  (∃ a, fits P a) ∧ (¬∃ a ∈ R, fits P a) ∧ ∀ e ∈ P, ∃ a ∈ R, fits (P.erase e) a

def coresOf (R : Finset (B → Bool)) : Finset (Finset (Literal (B))) :=
  @Finset.filter _ (IsCore R) (Classical.decPred _) univ

def step {V : Type} (F : Finset (Clause V)) (S : Set (Literal V)) : Set (Literal V) :=
  S ∪ {l | ∃ D ∈ F, l ∈ D ∧ ∀ other ∈ D, other ≠ l → negLit other ∈ S}

def seed {m : ℕ} (P : Finset (Literal (B))) : Set (Literal (B ⊕ Fin m)) :=
  {l | ∃ e ∈ P, l = (Sum.inl e.1, e.2)}

def Enc (R : Finset (B → Bool)) (d m : ℕ) (F : Finset (Clause (B ⊕ Fin m))) : Prop :=
  (∀ D ∈ F, D.card ≤ 3) ∧
  (∀ a : B → Bool, a ∈ R ↔ ∃ aux : Fin m → Bool, Satisfies (Sum.elim a aux) (↑F : Set _)) ∧
  ∀ P : Finset (Literal (B)), (∃ a, fits P a) →
    ((¬∃ a ∈ R, fits P a) ↔ ∃ D ∈ F, ∀ l ∈ D, negLit l ∈ (step F)^[d] (seed P)) ∧
    ((∃ a ∈ R, fits P a) → ∀ v : B, ∀ b : Bool,
      (∀ a ∈ R, fits P a → a v = b) ↔ (Sum.inl v, b) ∈ (step F)^[d] (seed P))

lemma negLit_negLit {V : Type} (l : Literal V) : negLit (negLit l) = l := by simp [negLit]

lemma negLit_true {V : Type} (w : V → Bool) (l : Literal V) :
    w (negLit l).1 = (negLit l).2 ↔ ¬w l.1 = l.2 := by
  obtain ⟨v, b⟩ := l
  cases h : w v <;> cases b <;> simp [negLit, h]

lemma fits_mono {P Q : Finset (Literal (B))} {a : B → Bool} (h : Q ⊆ P)
    (ha : fits P a) : fits Q a := fun l hl => ha l (h hl)

lemma mem_seed {m : ℕ} {P : Finset (Literal (B))} {e : Literal (B)} (he : e ∈ P) :
    ((Sum.inl e.1, e.2) : Literal (B ⊕ Fin m)) ∈ seed P := ⟨e, he, rfl⟩

lemma seed_mono {m : ℕ} {P Q : Finset (Literal (B))} (h : Q ⊆ P) :
    (seed Q : Set (Literal (B ⊕ Fin m))) ⊆ seed P :=
  fun _ ⟨e, he, hl⟩ => ⟨e, h he, hl⟩

section Propagation
variable {V : Type} (F : Finset (Clause V))

lemma subset_step (S : Set (Literal V)) : S ⊆ step F S := Set.subset_union_left

lemma step_mono : Monotone (step F) := fun _ _ h =>
  Set.union_subset_union h fun _ ⟨D, hD, hl, ho⟩ => ⟨D, hD, hl, fun o hoD hne => h (ho o hoD hne)⟩

lemma iterate_subset (S : Set (Literal V)) {i j : ℕ} (h : i ≤ j) :
    (step F)^[i] S ⊆ (step F)^[j] S :=
  Function.monotone_iterate_of_id_le (fun S => subset_step F S) h S

lemma iterate_mono (k : ℕ) {S S' : Set (Literal V)} (h : S ⊆ S') :
    (step F)^[k] S ⊆ (step F)^[k] S' :=
  (step_mono F).iterate k h

lemma mem_iterate_of_pred {d : ℕ} (hd : 0 < d) {S : Set (Literal V)} {l : Literal V}
    (h : l ∈ step F ((step F)^[d - 1] S)) : l ∈ (step F)^[d] S := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hd.ne'
  simpa [Function.iterate_succ_apply'] using h

lemma sound {w : V → Bool} (hw : Satisfies w (↑F : Set (Clause V))) {S : Set (Literal V)}
    (hS : ∀ l ∈ S, w l.1 = l.2) (k : ℕ) : ∀ l ∈ (step F)^[k] S, w l.1 = l.2 := by
  induction k with
  | zero => exact hS
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rintro l (hl | ⟨D, hD, hlD, ho⟩)
    · exact ih l hl
    obtain ⟨l', hl'D, hl'⟩ := hw D (mem_coe.2 hD)
    by_cases h : l' = l
    · exact h ▸ hl'
    · exact absurd hl' ((negLit_true w l').1 (ih _ (ho l' hl'D h)))

lemma not_all_neg {w : V → Bool} (hw : Satisfies w (↑F : Set (Clause V))) {S : Set (Literal V)}
    (hS : ∀ l ∈ S, w l.1 = l.2) (k : ℕ) {D : Clause V} (hD : D ∈ F)
    (hall : ∀ l ∈ D, negLit l ∈ (step F)^[k] S) : False := by
  obtain ⟨l, hl, hlw⟩ := hw D (mem_coe.2 hD)
  exact (negLit_true w l).1 (sound F hw hS k _ (hall l hl)) hlw

end Propagation

lemma mem_coresOf {R : Finset (B → Bool)} {Q : Finset (Literal (B))} :
    Q ∈ coresOf R ↔ IsCore R Q := by
  simp [coresOf]

lemma support {m : ℕ} {F : Finset (Clause (B ⊕ Fin m))} (hF : ∀ D ∈ F, D.card ≤ 3)
    (P : Finset (Literal (B))) (k : ℕ) :
    ∀ l ∈ (step F)^[k] (seed P), ∃ Q ⊆ P, Q.card ≤ 2 ^ k ∧ l ∈ (step F)^[k] (seed Q) := by
  induction k with
  | zero =>
    rintro l ⟨e, he, rfl⟩
    exact ⟨{e}, singleton_subset_iff.2 he, by simp, mem_seed (mem_singleton_self e)⟩
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    rintro l (hl | ⟨D, hD, hlD, ho⟩)
    · obtain ⟨Q, hQP, hQ, hlQ⟩ := ih l hl
      exact ⟨Q, hQP, hQ.trans (Nat.pow_le_pow_right two_pos k.le_succ), subset_step F _ hlQ⟩
    have h' : ∀ o ∈ D.erase l, ∃ Q ⊆ P, Q.card ≤ 2 ^ k ∧ negLit o ∈ (step F)^[k] (seed Q) :=
      fun o ho' => ih _ (ho o (mem_of_mem_erase ho') (ne_of_mem_erase ho'))
    choose Q hQP hQ hoQ using h'
    have h2 : (D.erase l).card ≤ 2 := by rw [card_erase_of_mem hlD]; have := hF D hD; omega
    refine ⟨(D.erase l).attach.biUnion fun o => Q o.1 o.2,
      biUnion_subset.2 fun o _ => hQP o.1 o.2, ?_, Or.inr ⟨D, hD, hlD, fun o hoD hne => ?_⟩⟩
    · calc _ ≤ ∑ o ∈ (D.erase l).attach, (Q o.1 o.2).card := card_biUnion_le
        _ ≤ ∑ _o ∈ (D.erase l).attach, 2 ^ k := sum_le_sum fun o _ => hQ o.1 o.2
        _ = (D.erase l).card * 2 ^ k := by rw [sum_const, card_attach, smul_eq_mul]
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_right _ h2
        _ = 2 ^ (k + 1) := by ring
    · have ho' : o ∈ D.erase l := mem_erase.2 ⟨hne, hoD⟩
      have hsub : Q o ho' ⊆ (D.erase l).attach.biUnion fun o => Q o.1 o.2 :=
        subset_biUnion_of_mem (fun o => Q o.1 o.2) (mem_attach _ ⟨o, ho'⟩)
      exact iterate_mono F k (seed_mono hsub) (hoQ o ho')

lemma card_le_of_enc {R : Finset (B → Bool)} {d m : ℕ} {F : Finset (Clause (B ⊕ Fin m))}
    (hE : Enc R d m F) {P : Finset (Literal (B))} (hP : IsCore R P) :
    P.card ≤ 2 ^ d + 1 := by
  obtain ⟨hF, -, hprop⟩ := hE
  obtain ⟨-, hbad, hmin⟩ := hP
  rcases P.eq_empty_or_nonempty with rfl | ⟨e, he⟩
  · simp
  obtain ⟨a₀, ha₀R, ha₀⟩ := hmin e he

  have hforced : ∀ a ∈ R, fits (P.erase e) a → a e.1 = !e.2 := by
    intro a haR haP
    by_contra h
    refine hbad ⟨a, haR, fun l hl => ?_⟩
    by_cases hle : l = e
    · subst hle; cases h' : a l.1 <;> cases hl2 : l.2 <;> simp_all
    · exact haP l (mem_erase.2 ⟨hle, hl⟩)
  have hmem := ((hprop _ ⟨a₀, ha₀⟩).2 ⟨a₀, ha₀R, ha₀⟩ e.1 (!e.2)).1 hforced
  obtain ⟨Q, hQP, hQ, hlQ⟩ := support hF _ d _ hmem
  have hQforced := ((hprop Q ⟨a₀, fits_mono hQP ha₀⟩).2
    ⟨a₀, ha₀R, fits_mono hQP ha₀⟩ e.1 (!e.2)).2 hlQ

  have hsub : P.erase e ⊆ Q := by
    intro f hf
    by_contra hfQ
    obtain ⟨a, haR, haf⟩ := hmin f (mem_of_mem_erase hf)
    have h1 := hQforced a haR fun l hl =>
      haf l (mem_erase.2 ⟨fun h => hfQ (h ▸ hl), mem_of_mem_erase (hQP hl)⟩)
    have h2 := haf e (mem_erase.2 ⟨(ne_of_mem_erase hf).symm, he⟩)
    rw [h1] at h2; cases h3 : e.2 <;> simp [h3] at h2
  have := card_le_card hsub
  have := card_erase_add_one he
  omega


end
end PEqualNP.Outside.L_lib_2770_aux



namespace PEqualNP.Outside.L_lib_2770_aux
open Finset PEqualNP.ProofComplexity
noncomputable section

abbrev PairVars (r : ℕ) := (Fin r → Bool) × Bool

def pairRelation (r : ℕ) : Finset (PairVars r → Bool) :=
  univ.filter fun a => ∃ w, a (w, false) = a (w, true)

def opposedPins (r : ℕ) : Finset (Literal (PairVars r)) :=
  univ.image fun v => (v, v.2)

lemma mem_opposed {r : ℕ} {e : Literal (PairVars r)} :
    e ∈ opposedPins r ↔ e.2 = e.1.2 := by
  simp [opposedPins, Prod.ext_iff]

lemma opposed_card (r : ℕ) : (opposedPins r).card = 2^(r+1) := by
  rw [opposedPins, card_image_of_injective]
  · simp [PairVars, Fintype.card_fun, pow_succ]
  · intro a b h
    exact congrArg Prod.fst h

lemma opposed_core (r : ℕ) : IsCore (pairRelation r) (opposedPins r) := by
  classical
  refine ⟨⟨Prod.snd, ?_⟩, ?_, ?_⟩
  · intro e he
    exact (mem_opposed.mp he).symm
  · rintro ⟨a, ha, hfit⟩
    obtain ⟨w, hw⟩ := (mem_filter.mp ha).2
    have h0 := hfit ((w,false), false) (mem_opposed.mpr rfl)
    have h1 := hfit ((w,true), true) (mem_opposed.mpr rfl)
    simp only at h0 h1
    rw [h0, h1] at hw
    contradiction
  · intro e he
    have heq := mem_opposed.mp he
    let a : PairVars r → Bool := Function.update Prod.snd e.1 (!e.1.2)
    refine ⟨a, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · refine ⟨e.1.1, ?_⟩
      rcases e with ⟨⟨w,b⟩,c⟩
      cases b <;> simp [a]
    · intro l hl
      have hle := ne_of_mem_erase hl
      have hls := mem_opposed.mp (mem_of_mem_erase hl)
      have hv : l.1 ≠ e.1 := by
        intro h
        apply hle
        exact Prod.ext h (hls.trans ((congrArg Prod.snd h).trans heq.symm))
      simp only [a, Function.update_of_ne hv]
      exact hls.symm

lemma pair_depth_lower {r d m : ℕ} (hd : 0 < d)
    {F : Finset (Clause (PairVars r ⊕ Fin m))}
    (hF : Enc (pairRelation r) d m F) : r+1 ≤ d := by
  have h := card_le_of_enc hF (opposed_core r)
  rw [opposed_card] at h
  by_contra hn
  have hsmall : d ≤ r := by omega
  have hp : 2^d ≤ 2^r := Nat.pow_le_pow_right (by decide) hsmall
  have hr : 1 ≤ r := by omega
  have ht : 2 ≤ 2^r := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hr)
  rw [pow_succ] at h
  omega

end
end PEqualNP.Outside.L_lib_2770_aux


namespace PEqualNP.Outside.L_lib_2770_aux
open Finset PEqualNP.ProofComplexity
noncomputable section

def blocked {r : ℕ} (P : Finset (Literal (PairVars r))) (w : Fin r → Bool) : Prop :=
  ∃ b, ((w,false),b) ∈ P ∧ ((w,true),!b) ∈ P

lemma fits_update_unpinned {B : Type} [DecidableEq B]
    {P : Finset (Literal B)} {a : B → Bool} (ha : fits P a)
    {v : B} (hv : (v,a v) ∉ P) (b : Bool) :
    fits P (Function.update a v b) := by
  intro l hl
  have hne : l.1 ≠ v := by
    intro h
    apply hv
    have hh : l = (v,a v) := Prod.ext h ((ha l hl).symm.trans (congrArg a h))
    exact hh ▸ hl
  rw [Function.update_of_ne hne]
  exact ha l hl

lemma blocked_prevents_agreement {r : ℕ}
    {P : Finset (Literal (PairVars r))} {a : PairVars r → Bool}
    (ha : fits P a) {w : Fin r → Bool} (hb : blocked P w) :
    a (w,false) ≠ a (w,true) := by
  obtain ⟨b,h0,h1⟩ := hb
  rw [ha _ h0, ha _ h1]
  cases b <;> simp

lemma unblocked_agreement {r : ℕ}
    {P : Finset (Literal (PairVars r))} {a : PairVars r → Bool}
    (ha : fits P a) {w : Fin r → Bool} (hb : ¬blocked P w) :
    ∃ a', fits P a' ∧ a' (w,false) = a' (w,true) := by
  classical
  by_cases heq : a (w,false) = a (w,true)
  · exact ⟨a,ha,heq⟩
  have hop : a (w,true) = !(a (w,false)) := by
    cases h0 : a (w,false) <;> cases h1 : a (w,true) <;> simp_all
  by_cases h0 : ((w,false), a (w,false)) ∈ P
  · have h1 : ((w,true), a (w,true)) ∉ P := by
      intro hh
      apply hb
      exact ⟨a (w,false),h0,hop ▸ hh⟩
    refine ⟨Function.update a (w,true) (a (w,false)), fits_update_unpinned ha h1 _, ?_⟩
    simp
  · refine ⟨Function.update a (w,false) (a (w,true)), fits_update_unpinned ha h0 _, ?_⟩
    simp

lemma extension_iff_unblocked {r : ℕ} {P : Finset (Literal (PairVars r))}
    (hP : ∃ a, fits P a) :
    (∃ a ∈ pairRelation r, fits P a) ↔ ∃ w, ¬blocked P w := by
  constructor
  · rintro ⟨a,ha,hfit⟩
    obtain ⟨w,hw⟩ := (mem_filter.mp ha).2
    exact ⟨w,fun hb => blocked_prevents_agreement hfit hb hw⟩
  · rintro ⟨w,hw⟩
    obtain ⟨a,ha⟩ := hP
    obtain ⟨a',ha',heq⟩ := unblocked_agreement ha hw
    exact ⟨a',mem_filter.mpr ⟨mem_univ _,w,heq⟩,ha'⟩

lemma forced_structure {r : ℕ} {P : Finset (Literal (PairVars r))}
    (hext : ∃ a ∈ pairRelation r, fits P a) {v : PairVars r} {b : Bool}
    (hforce : ∀ a ∈ pairRelation r, fits P a → a v = b) :
    (v,b) ∈ P ∨ (((v.1,!v.2),b) ∈ P ∧ ∀ w, w ≠ v.1 → blocked P w) := by
  classical
  by_cases hv : (v,b) ∈ P
  · exact Or.inl hv
  right
  obtain ⟨a,ha,hfit⟩ := hext
  have hav := hforce a ha hfit
  have hnot : (v,a v) ∉ P := by simpa [hav] using hv
  let Q := insert (v,!b) P
  have hQfit : fits Q (Function.update a v (!b)) := by
    intro l hl
    rcases mem_insert.mp hl with rfl | hl
    · simp
    · exact fits_update_unpinned hfit hnot (!b) l hl
  have hQbad : ¬ ∃ a' ∈ pairRelation r, fits Q a' := by
    rintro ⟨a',ha',hfit'⟩
    have h1 := hforce a' ha' (fun l hl => hfit' l (mem_insert_of_mem hl))
    have h2 := hfit' (v,!b) (mem_insert_self _ _)
    simp only at h2
    rw [h1] at h2
    cases b <;> contradiction
  have hall : ∀ w, blocked Q w := by
    have hh := (extension_iff_unblocked ⟨_,hQfit⟩).not.mp hQbad
    simpa using hh
  have hothers : ∀ w, w ≠ v.1 → blocked P w := by
    intro w hw
    obtain ⟨c,h0,h1⟩ := hall w
    refine ⟨c,?_,?_⟩
    · exact (mem_insert.mp h0).resolve_left (fun h => hw (congrArg (fun x => x.1.1) h))
    · exact (mem_insert.mp h1).resolve_left (fun h => hw (congrArg (fun x => x.1.1) h))
  refine ⟨?_,hothers⟩
  have hunblocked : ¬ blocked P v.1 := by
    obtain ⟨w,hw⟩ := (extension_iff_unblocked ⟨a,hfit⟩).mp ⟨a,ha,hfit⟩
    by_cases he : w = v.1
    · simpa [he] using hw
    · exact False.elim (hw (hothers w he))
  obtain ⟨c,h0,h1⟩ := hall v.1
  rcases mem_insert.mp h0 with h0 | h0
  · have hs := congrArg (fun x => x.1.2) h0
    have hc := congrArg Prod.snd h0
    change false = v.2 at hs
    change c = !b at hc
    have hh := (mem_insert.mp h1).resolve_left (by
      intro h
      have ht := congrArg (fun x => x.1.2) h
      change true = v.2 at ht
      rw [← hs] at ht
      contradiction)
    simpa only [← hs, hc, Bool.not_false, Bool.not_not] using hh
  · rcases mem_insert.mp h1 with h1 | h1
    · have hs := congrArg (fun x => x.1.2) h1
      have hc := congrArg Prod.snd h1
      change true = v.2 at hs
      change (!c) = (!b) at hc
      have hc' : c = b := by simpa using congrArg Bool.not hc
      simpa only [← hs, Bool.not_true, hc'] using h0
    · exact False.elim (hunblocked ⟨c,h0,h1⟩)

end
end PEqualNP.Outside.L_lib_2770_aux


namespace PEqualNP.Outside.L_lib_2770_aux
abbrev Words (r : ℕ) := Fin r → Bool

def Block {r : ℕ} (h : ℕ) (w z : Words r) : Prop :=
  ∀ i, h ≤ i.val → z i = w i

def sibling {r : ℕ} (w : Words r) (h : Fin r) : Words r :=
  Function.update w h (!(w h))

lemma block_zero {r : ℕ} {w z : Words r} : Block 0 w z ↔ z = w := by
  constructor
  · intro h
    exact funext fun i => h i (Nat.zero_le _)
  · rintro rfl i hi
    rfl

lemma block_top {r : ℕ} (w z : Words r) : Block r w z := by
  intro i hi
  omega

lemma block_mono {r : ℕ} {h j : ℕ} (hj : h ≤ j) {w z : Words r}
    (hz : Block h w z) : Block j w z := by
  intro i hi
  exact hz i (hj.trans hi)

lemma sibling_ne {r : ℕ} (w : Words r) (h : Fin r) : sibling w h ≠ w := by
  intro he
  have hh := congrFun he h
  simp only [sibling, Function.update_self] at hh
  cases hb : w h <;> simp [hb] at hh

lemma block_sibling_parent {r : ℕ} {w z : Words r} {h : Fin r}
    (hz : Block h.val (sibling w h) z) : Block (h.val+1) w z := by
  intro i hi
  have hne : i ≠ h := by intro he; subst i; omega
  simpa [sibling, Function.update_of_ne hne] using hz i (by omega)

lemma block_sibling_ne {r : ℕ} {w z : Words r} {h : Fin r}
    (hz : Block h.val (sibling w h) z) : z ≠ w := by
  intro he
  have hh := hz h (le_refl _)
  simp only [he, sibling, Function.update_self] at hh
  cases hb : w h <;> simp [hb] at hh

lemma block_split {r : ℕ} {w z : Words r} (h : Fin r) :
    Block (h.val+1) w z ↔ Block h.val w z ∨ Block h.val (sibling w h) z := by
  constructor
  · intro hz
    by_cases he : z h = w h
    · left
      intro i hi
      by_cases hie : i = h
      · simpa [hie] using he
      · exact hz i (by have : i.val ≠ h.val := fun hh => hie (Fin.ext hh); omega)
    · right
      intro i hi
      by_cases hie : i = h
      · subst i
        simp only [sibling, Function.update_self]
        cases hz' : z h <;> cases hw' : w h <;> simp_all
      · rw [sibling, Function.update_of_ne hie]
        exact hz i (by have : i.val ≠ h.val := fun hh => hie (Fin.ext hh); omega)
  · rintro (hz | hz)
    · exact block_mono (by omega) hz
    · exact block_sibling_parent hz

lemma block_union {r : ℕ} {w : Words r} (h : Fin r) {Q : Words r → Prop}
    (h0 : ∀ z, Block h.val w z → Q z)
    (h1 : ∀ z, Block h.val (sibling w h) z → Q z) :
    ∀ z, Block (h.val+1) w z → Q z := by
  intro z hz
  exact ((block_split h).mp hz).elim (h0 z) (h1 z)

lemma block_union_except {r : ℕ} {w : Words r} (h : Fin r) {Q : Words r → Prop}
    (h0 : ∀ z, Block h.val w z → z ≠ w → Q z)
    (h1 : ∀ z, Block h.val (sibling w h) z → Q z) :
    ∀ z, Block (h.val+1) w z → z ≠ w → Q z := by
  intro z hz hne
  exact ((block_split h).mp hz).elim (fun hh => h0 z hh hne) (h1 z)

end PEqualNP.Outside.L_lib_2770_aux




namespace PEqualNP.Outside.L_lib_2770_aux
open Finset PEqualNP.ProofComplexity PEqualNP.Search
open scoped Classical
noncomputable section

abbrev TreeAux (r : ℕ) := (Fin r × Words r) ⊕ (Fin r × PairVars r × Bool)
abbrev TreeVar (r : ℕ) := PairVars r ⊕ Fin (Fintype.card (TreeAux r))

def visible {r : ℕ} (v : PairVars r) (b : Bool) : Literal (TreeVar r) :=
  (Sum.inl v,b)

def mismatch {r : ℕ} (h : Fin r) (w : Words r) : Literal (TreeVar r) :=
  (Sum.inr ((Fintype.equivFin (TreeAux r)) (Sum.inl (h,w))),true)

def chainLit {r : ℕ} (h : Fin r) (v : PairVars r) (b : Bool) : Literal (TreeVar r) :=
  (Sum.inr ((Fintype.equivFin (TreeAux r)) (Sum.inr (h,v,b))),true)

def chainIn {r : ℕ} (h : Fin r) (v : PairVars r) (b : Bool) : Literal (TreeVar r) :=
  if h.val = 0 then visible (v.1,!v.2) b else
    chainLit ⟨h.val-1,by omega⟩ v b

def chainOut {r : ℕ} (h : Fin r) (v : PairVars r) (b : Bool) : Literal (TreeVar r) :=
  if h.val+1 = r then visible v b else chainLit h v b

def leafClause {r : ℕ} (hr : 0 < r) (w : Words r) (b : Bool) : Clause (TreeVar r) :=
  {negLit (visible (w,false) b), negLit (visible (w,true) (!b)), mismatch ⟨0,hr⟩ w}

def nodeClause {r : ℕ} (h : Fin (r-1)) (w : Words r) : Clause (TreeVar r) :=
  let i : Fin r := ⟨h.val,by omega⟩
  {negLit (mismatch i w), negLit (mismatch i (sibling w i)),
    mismatch ⟨h.val+1,by omega⟩ w}

def forceClause {r : ℕ} (h : Fin r) (v : PairVars r) (b : Bool) : Clause (TreeVar r) :=
  {negLit (chainIn h v b), negLit (mismatch h (sibling v.1 h)), chainOut h v b}

def rootClause {r : ℕ} (hr : 0 < r) (w : Words r) : Clause (TreeVar r) :=
  let h : Fin r := ⟨r-1,by omega⟩
  {negLit (mismatch h w), negLit (mismatch h (sibling w h))}

def treeFormula {r : ℕ} (hr : 0 < r) : Finset (Clause (TreeVar r)) :=
  (univ.image fun wb : Words r × Bool => leafClause hr wb.1 wb.2) ∪
  (univ.image fun hw : Fin (r-1) × Words r => nodeClause hw.1 hw.2) ∪
  (univ.image fun hvb : Fin r × PairVars r × Bool => forceClause hvb.1 hvb.2.1 hvb.2.2) ∪
  (univ.image fun w : Words r => rootClause hr w)

def allMismatch {r : ℕ} (a : PairVars r → Bool) (h : ℕ) (w : Words r) : Prop :=
  ∀ z, Block h w z → a (z,false) ≠ a (z,true)

def chainMeaning {r : ℕ} (a : PairVars r → Bool) (h : ℕ) (v : PairVars r) (b : Bool) : Prop :=
  a (v.1,!v.2) = b ∧ ∀ z, Block h v.1 z → z ≠ v.1 → a (z,false) ≠ a (z,true)

def auxValue {r : ℕ} (a : PairVars r → Bool) : TreeAux r → Bool :=
  fun q => match q with
    | Sum.inl (h,w) => decide (allMismatch a h.val w)
    | Sum.inr (h,v,b) => decide (chainMeaning a (h.val+1) v b)

def treeAssignment {r : ℕ} (a : PairVars r → Bool) : TreeVar r → Bool :=
  Sum.elim a (fun j => auxValue a ((Fintype.equivFin (TreeAux r)).symm j))

def TrueLit {B : Type} (a : B → Bool) (l : Literal B) : Prop := a l.1 = l.2

lemma true_visible {r : ℕ} (a : PairVars r → Bool) (v : PairVars r) (b : Bool) :
    TrueLit (treeAssignment a) (visible v b) ↔ a v = b := by rfl

lemma true_mismatch {r : ℕ} (a : PairVars r → Bool) (h : Fin r) (w : Words r) :
    TrueLit (treeAssignment a) (mismatch h w) ↔ allMismatch a h.val w := by
  simp [TrueLit,treeAssignment,mismatch,auxValue]

lemma true_chain {r : ℕ} (a : PairVars r → Bool) (h : Fin r) (v : PairVars r) (b : Bool) :
    TrueLit (treeAssignment a) (chainLit h v b) ↔ chainMeaning a (h.val+1) v b := by
  simp [TrueLit,treeAssignment,chainLit,auxValue]

lemma true_chainIn {r : ℕ} (a : PairVars r → Bool) (h : Fin r) (v : PairVars r) (b : Bool) :
    TrueLit (treeAssignment a) (chainIn h v b) ↔ chainMeaning a h.val v b := by
  by_cases hh : h.val = 0
  · simp [chainIn,hh,true_visible,chainMeaning,block_zero]
  · have hp : h.val-1+1 = h.val := by omega
    simp [chainIn,hh,true_chain,hp]

lemma chainMeaning_step {r : ℕ} {a : PairVars r → Bool} {h : Fin r} {v : PairVars r} {b : Bool}
    (hc : chainMeaning a h.val v b) (hm : allMismatch a h.val (sibling v.1 h)) :
    chainMeaning a (h.val+1) v b :=
  ⟨hc.1,block_union_except h hc.2 hm⟩

lemma chainMeaning_top {r : ℕ} {a : PairVars r → Bool} (ha : a ∈ pairRelation r)
    {v : PairVars r} {b : Bool} (hc : chainMeaning a r v b) : a v = b := by
  obtain ⟨w,hw⟩ := (mem_filter.mp ha).2
  have he : w = v.1 := by
    by_contra hn
    exact hc.2 w (block_top _ _) hn hw
  have heq : a (v.1,false) = a (v.1,true) := he ▸ hw
  have hm := hc.1
  rcases v with ⟨w,side⟩
  cases side <;> simp only [Bool.not_false,Bool.not_true] at hm ⊢ <;> simp_all

lemma clause_imp_sat {B : Type} [DecidableEq B] (a : B → Bool)
    (l0 l1 out : Literal B)
    (h : TrueLit a l0 → TrueLit a l1 → TrueLit a out) :
    ClauseSat a {negLit l0,negLit l1,out} := by
  classical
  by_cases h0 : TrueLit a l0
  · by_cases h1 : TrueLit a l1
    · exact ⟨out,by simp,h h0 h1⟩
    · exact ⟨negLit l1,by simp,(negLit_true a l1).mpr h1⟩
  · exact ⟨negLit l0,by simp,(negLit_true a l0).mpr h0⟩

lemma leaf_sat {r : ℕ} (hr : 0 < r) (a : PairVars r → Bool) (w : Words r) (b : Bool) :
    ClauseSat (treeAssignment a) (leafClause hr w b) := by
  apply clause_imp_sat
  intro h0 h1
  apply (true_mismatch _ _ _).mpr
  intro z hz
  have he : z = w := block_zero.mp hz
  subst z
  have hh0 := (true_visible _ _ _).mp h0
  have hh1 := (true_visible _ _ _).mp h1
  rw [hh0,hh1]
  cases b <;> decide

lemma node_sat {r : ℕ} (a : PairVars r → Bool) (h : Fin (r-1)) (w : Words r) :
    ClauseSat (treeAssignment a) (nodeClause h w) := by
  apply clause_imp_sat
  intro h0 h1
  exact (true_mismatch _ _ _).mpr (block_union _ ((true_mismatch _ _ _).mp h0)
    ((true_mismatch _ _ _).mp h1))

lemma force_sat {r : ℕ} (a : PairVars r → Bool) (ha : a ∈ pairRelation r)
    (h : Fin r) (v : PairVars r) (b : Bool) :
    ClauseSat (treeAssignment a) (forceClause h v b) := by
  apply clause_imp_sat
  intro h0 h1
  have hc := chainMeaning_step ((true_chainIn _ _ _ _).mp h0) ((true_mismatch _ _ _).mp h1)
  by_cases hh : h.val+1 = r
  · simp only [chainOut,hh,if_true,true_visible]
    apply chainMeaning_top ha
    simpa only [hh] using hc
  · simpa only [chainOut,hh,if_false,true_chain] using hc

lemma root_sat {r : ℕ} (hr : 0 < r) (a : PairVars r → Bool) (ha : a ∈ pairRelation r)
    (w : Words r) : ClauseSat (treeAssignment a) (rootClause hr w) := by
  classical
  let h : Fin r := ⟨r-1,by omega⟩
  by_cases h0 : TrueLit (treeAssignment a) (mismatch h w)
  · have h1 : ¬TrueLit (treeAssignment a) (mismatch h (sibling w h)) := by
      intro hh
      have hall := block_union h ((true_mismatch _ _ _).mp h0) ((true_mismatch _ _ _).mp hh)
      obtain ⟨z,hz⟩ := (mem_filter.mp ha).2
      apply hall z _ hz
      have he : h.val+1 = r := by simp only [h]; omega
      rw [he]
      exact block_top _ _
    exact ⟨negLit (mismatch h (sibling w h)),by simp [rootClause,h],
      (negLit_true _ _).mpr h1⟩
  · exact ⟨negLit (mismatch h w),by simp [rootClause,h],(negLit_true _ _).mpr h0⟩

lemma tree_sat {r : ℕ} (hr : 0 < r) (a : PairVars r → Bool) (ha : a ∈ pairRelation r) :
    Satisfies (treeAssignment a) (↑(treeFormula hr) : Set _) := by
  intro D hD
  simp only [mem_coe,treeFormula,mem_union,mem_image,mem_univ,true_and] at hD
  rcases hD with (((⟨wb,rfl⟩ | ⟨hw,rfl⟩) | ⟨hvb,rfl⟩) | ⟨w,rfl⟩)
  · exact leaf_sat hr a wb.1 wb.2
  · exact node_sat a hw.1 hw.2
  · exact force_sat a ha hvb.1 hvb.2.1 hvb.2.2
  · exact root_sat hr a ha w

lemma tree_width {r : ℕ} (hr : 0 < r) : ∀ D ∈ treeFormula hr, D.card ≤ 3 := by
  intro D hD
  simp only [treeFormula,mem_union,mem_image,mem_univ,true_and] at hD
  rcases hD with (((⟨wb,rfl⟩ | ⟨hw,rfl⟩) | ⟨hvb,rfl⟩) | ⟨w,rfl⟩)
  · exact card_le_three
  · exact card_le_three
  · exact card_le_three
  · exact card_le_two.trans (by decide)

lemma tree_card {r : ℕ} (hr : 0 < r) :
    (treeFormula hr).card ≤ (5*r+3)*2^r := by
  have h0 := card_image_le (s := (univ : Finset (Words r × Bool)))
    (f := fun wb => leafClause hr wb.1 wb.2)
  have h1 := card_image_le (s := (univ : Finset (Fin (r-1) × Words r)))
    (f := fun hw => nodeClause hw.1 hw.2)
  have h2 := card_image_le (s := (univ : Finset (Fin r × PairVars r × Bool)))
    (f := fun hvb => forceClause hvb.1 hvb.2.1 hvb.2.2)
  have h3 := card_image_le (s := (univ : Finset (Words r)))
    (f := fun w => rootClause hr w)
  have hu0 := card_union_le
    (univ.image fun wb : Words r × Bool => leafClause hr wb.1 wb.2)
    (univ.image fun hw : Fin (r-1) × Words r => nodeClause hw.1 hw.2)
  have hu1 := card_union_le
    ((univ.image fun wb : Words r × Bool => leafClause hr wb.1 wb.2) ∪
     (univ.image fun hw : Fin (r-1) × Words r => nodeClause hw.1 hw.2))
    (univ.image fun hvb : Fin r × PairVars r × Bool => forceClause hvb.1 hvb.2.1 hvb.2.2)
  have hu2 := card_union_le
    (((univ.image fun wb : Words r × Bool => leafClause hr wb.1 wb.2) ∪
      (univ.image fun hw : Fin (r-1) × Words r => nodeClause hw.1 hw.2)) ∪
      (univ.image fun hvb : Fin r × PairVars r × Bool => forceClause hvb.1 hvb.2.1 hvb.2.2))
    (univ.image fun w : Words r => rootClause hr w)
  simp only [card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    Words,PairVars] at h0 h1 h2 h3
  have hm : (r-1)*2^r ≤ r*2^r := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  unfold treeFormula
  nlinarith

lemma aux_card (r : ℕ) : Fintype.card (TreeAux r) = 5*r*2^r := by
  simp only [TreeAux,Words,PairVars,Fintype.card_sum,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin]
  ring

lemma tree_cost {r : ℕ} (hr : 0 < r) :
    Fintype.card (TreeAux r) + (∑ D ∈ treeFormula hr, D.card) ≤ 32*(r+1)*2^r := by
  have hs : (∑ D ∈ treeFormula hr, D.card) ≤ (treeFormula hr).card * 3 := by
    calc
      _ ≤ ∑ _D ∈ treeFormula hr, 3 := sum_le_sum (tree_width hr)
      _ = _ := by simp
  have hc := tree_card hr
  rw [aux_card]
  nlinarith

end
end PEqualNP.Outside.L_lib_2770_aux


namespace PEqualNP.Outside.L_lib_2770_aux
open Finset PEqualNP.ProofComplexity PEqualNP.Search
noncomputable section

lemma imp_step {B : Type} [DecidableEq B] {F : Finset (Clause B)}
    {S : Set (Literal B)} {l0 l1 out : Literal B}
    (hD : {negLit l0,negLit l1,out} ∈ F) (h0 : l0 ∈ S) (h1 : l1 ∈ S) :
    out ∈ step F S := by
  refine Or.inr ⟨_,hD,by simp,?_⟩
  intro l hl hne
  simp only [mem_insert,mem_singleton] at hl
  rcases hl with rfl | rfl | he
  · simpa only [negLit_negLit] using h0
  · simpa only [negLit_negLit] using h1
  · exact False.elim (hne he)

lemma imp_round {B : Type} [DecidableEq B] {F : Finset (Clause B)}
    {S : Set (Literal B)} {l0 l1 out : Literal B} (k : ℕ)
    (hD : {negLit l0,negLit l1,out} ∈ F)
    (h0 : l0 ∈ (step F)^[k] S) (h1 : l1 ∈ (step F)^[k] S) :
    out ∈ (step F)^[k+1] S := by
  rw [Function.iterate_succ_apply']
  exact imp_step hD h0 h1

lemma leaf_mem {r : ℕ} (hr : 0 < r) (w : Words r) (b : Bool) :
    leafClause hr w b ∈ treeFormula hr := by
  unfold treeFormula
  apply mem_union_left
  apply mem_union_left
  apply mem_union_left
  exact mem_image.mpr ⟨(w,b),mem_univ _,rfl⟩

lemma node_mem {r : ℕ} (hr : 0 < r) (h : Fin (r-1)) (w : Words r) :
    nodeClause h w ∈ treeFormula hr := by
  unfold treeFormula
  apply mem_union_left
  apply mem_union_left
  apply mem_union_right
  exact mem_image.mpr ⟨(h,w),mem_univ _,rfl⟩

lemma force_mem {r : ℕ} (hr : 0 < r) (h : Fin r) (v : PairVars r) (b : Bool) :
    forceClause h v b ∈ treeFormula hr := by
  unfold treeFormula
  apply mem_union_left
  apply mem_union_right
  exact mem_image.mpr ⟨(h,v,b),mem_univ _,rfl⟩

lemma root_mem {r : ℕ} (hr : 0 < r) (w : Words r) : rootClause hr w ∈ treeFormula hr := by
  unfold treeFormula
  apply mem_union_right
  exact mem_image.mpr ⟨w,mem_univ _,rfl⟩

lemma mismatch_derived {r : ℕ} (hr : 0 < r) (P : Finset (Literal (PairVars r))) :
    ∀ (h : ℕ) (hh : h < r) (w : Words r),
      (∀ z, Block h w z → blocked P z) →
      mismatch ⟨h,hh⟩ w ∈ (step (treeFormula hr))^[h+1] (seed P) := by
  intro h
  induction h with
  | zero =>
    intro hh w hblocked
    obtain ⟨b,h0,h1⟩ := hblocked w (block_zero.mpr rfl)
    exact imp_round 0 (leaf_mem hr w b) (mem_seed h0) (mem_seed h1)
  | succ h ih =>
    intro hh w hblocked
    have hh0 : h < r := by omega
    let i : Fin r := ⟨h,hh0⟩
    have h0 := ih hh0 w (fun z hz => hblocked z (block_mono (by omega) hz))
    have h1 := ih hh0 (sibling w i) (fun z hz => hblocked z (block_sibling_parent (h := i) hz))
    exact imp_round (h+1) (node_mem hr ⟨h,by omega⟩ w) h0 h1

lemma conflict_derived {r : ℕ} (hr : 0 < r) (P : Finset (Literal (PairVars r)))
    (hblocked : ∀ w, blocked P w) :
    ∃ D ∈ treeFormula hr, ∀ l ∈ D,
      negLit l ∈ (step (treeFormula hr))^[r+1] (seed P) := by
  let w : Words r := fun _ => false
  let h : Fin r := ⟨r-1,by omega⟩
  have h0 := mismatch_derived hr P (r-1) h.isLt w (fun z _ => hblocked z)
  have h1 := mismatch_derived hr P (r-1) h.isLt (sibling w h) (fun z _ => hblocked z)
  have hround : r-1+1 ≤ r+1 := by omega
  refine ⟨rootClause hr w,root_mem hr w,?_⟩
  intro l hl
  simp only [rootClause,mem_insert,mem_singleton] at hl
  rcases hl with rfl | rfl
  · simpa only [h,negLit_negLit] using iterate_subset (treeFormula hr) (seed P) hround h0
  · simpa only [h,negLit_negLit] using iterate_subset (treeFormula hr) (seed P) hround h1

lemma chain_input_derived {r : ℕ} (hr : 0 < r) (P : Finset (Literal (PairVars r)))
    (v : PairVars r) (b : Bool) (hmate : ((v.1,!v.2),b) ∈ P) :
    ∀ (h : ℕ) (hh : h < r),
      (∀ z, Block h v.1 z → z ≠ v.1 → blocked P z) →
      chainIn ⟨h,hh⟩ v b ∈ (step (treeFormula hr))^[h+1] (seed P) := by
  intro h
  induction h with
  | zero =>
    intro hh _
    simp only [chainIn,if_pos rfl]
    exact iterate_subset (treeFormula hr) (seed P) (by omega : 0 ≤ 0+1) (mem_seed hmate)
  | succ h ih =>
    intro hh hb
    have hh0 : h < r := by omega
    let i : Fin r := ⟨h,hh0⟩
    have hc := ih hh0 (fun z hz hn => hb z (block_mono (by omega) hz) hn)
    have hm := mismatch_derived hr P h hh0 (sibling v.1 i)
      (fun z hz => hb z (block_sibling_parent (h := i) hz) (block_sibling_ne (h := i) hz))
    have hout := imp_round (h+1) (force_mem hr i v b) hc hm
    have hlast : h+1 ≠ r := by omega
    simpa [chainIn,chainOut,i,hlast] using hout

lemma forced_derived {r : ℕ} (hr : 0 < r) (P : Finset (Literal (PairVars r)))
    (hext : ∃ a ∈ pairRelation r, fits P a) (v : PairVars r) (b : Bool)
    (hforce : ∀ a ∈ pairRelation r, fits P a → a v = b) :
    visible v b ∈ (step (treeFormula hr))^[r+1] (seed P) := by
  rcases forced_structure hext hforce with hpin | ⟨hmate,hother⟩
  · exact iterate_subset (treeFormula hr) (seed P) (Nat.zero_le _) (mem_seed hpin)
  let h : Fin r := ⟨r-1,by omega⟩
  have hc := chain_input_derived hr P v b hmate (r-1) h.isLt (fun z _ hn => hother z hn)
  have hm := mismatch_derived hr P (r-1) h.isLt (sibling v.1 h)
    (fun z hz => hother z (block_sibling_ne (h := h) hz))
  have hout := imp_round (r-1+1) (force_mem hr h v b) hc hm
  have he : r-1+1 = r := by omega
  simpa [chainOut,h,he] using hout

end
end PEqualNP.Outside.L_lib_2770_aux


namespace PEqualNP.Outside.L_lib_2770_aux
open Finset PEqualNP.ProofComplexity PEqualNP.Search
noncomputable section

lemma enc_of_rules {B : Type} [Fintype B] [DecidableEq B]
    {R : Finset (B → Bool)} {d m : ℕ} {F : Finset (Clause (B ⊕ Fin m))}
    (hw : ∀ D ∈ F, D.card ≤ 3)
    (hs : ∀ a ∈ R, ∃ aux : Fin m → Bool, Satisfies (Sum.elim a aux) (↑F : Set _))
    (hc : ∀ P, (∃ a, fits P a) → (¬∃ a ∈ R, fits P a) →
      ∃ D ∈ F, ∀ l ∈ D, negLit l ∈ (step F)^[d] (seed P))
    (hf : ∀ P, (∃ a ∈ R, fits P a) → ∀ v b,
      (∀ a ∈ R, fits P a → a v = b) → (Sum.inl v,b) ∈ (step F)^[d] (seed P)) :
    Enc R d m F := by
  classical
  have hseed : ∀ {P a} (aux : Fin m → Bool), fits P a →
      ∀ l ∈ (seed P : Set (Literal (B ⊕ Fin m))), Sum.elim a aux l.1 = l.2 := by
    rintro P a aux ha l ⟨e,he,rfl⟩
    exact ha e he
  refine ⟨hw,fun a => ⟨hs a,?_⟩,?_⟩
  · rintro ⟨aux,ha⟩
    by_contra hn
    let P : Finset (Literal B) := univ.image fun v => (v,a v)
    have hfit : fits P a := by
      intro l hl
      obtain ⟨v,_,rfl⟩ := mem_image.mp hl
      rfl
    have hbad : ¬∃ a' ∈ R, fits P a' := by
      rintro ⟨a',ha',hfit'⟩
      have he : a' = a := funext fun v => hfit' (v,a v) (mem_image_of_mem _ (mem_univ v))
      exact hn (he ▸ ha')
    obtain ⟨D,hD,hall⟩ := hc P ⟨a,hfit⟩ hbad
    exact not_all_neg F ha (hseed aux hfit) d hD hall
  · intro P hP
    refine ⟨⟨hc P hP,?_⟩,fun hext v b => ⟨hf P hext v b,?_⟩⟩
    · rintro ⟨D,hD,hall⟩ ⟨a,ha,hfit⟩
      obtain ⟨aux,haux⟩ := hs a ha
      exact not_all_neg F haux (hseed aux hfit) d hD hall
    · intro hl a ha hfit
      obtain ⟨aux,haux⟩ := hs a ha
      exact sound F haux (hseed aux hfit) d _ hl

lemma tree_enc {r : ℕ} (hr : 0 < r) :
    Enc (pairRelation r) (r+1) (Fintype.card (TreeAux r)) (treeFormula hr) := by
  apply enc_of_rules (tree_width hr)
  · intro a ha
    exact ⟨_,tree_sat hr a ha⟩
  · intro P hP hbad
    apply conflict_derived hr P
    have hh := (extension_iff_unblocked hP).not.mp hbad
    simpa using hh
  · intro P hext v b hforce
    exact forced_derived hr P hext v b hforce

lemma enc_mono {B : Type} [Fintype B] [DecidableEq B]
    {R : Finset (B → Bool)} {d e m : ℕ} {F : Finset (Clause (B ⊕ Fin m))}
    (h : Enc R d m F) (hde : d ≤ e) : Enc R e m F := by
  apply enc_of_rules h.1 (fun a ha => (h.2.1 a).mp ha)
  · intro P hP hbad
    obtain ⟨D,hD,hall⟩ := (h.2.2 P hP).1.mp hbad
    exact ⟨D,hD,fun l hl => iterate_subset F (seed P) hde (hall l hl)⟩
  · intro P hext v b hf
    obtain ⟨a,ha,hfit⟩ := hext
    exact iterate_subset F (seed P) hde (((h.2.2 P ⟨a,hfit⟩).2 ⟨a,ha,hfit⟩ v b).mp hf)

end
end PEqualNP.Outside.L_lib_2770_aux


namespace PEqualNP.Outside.L_lib_2770_aux
open Finset PEqualNP.ProofComplexity PEqualNP.Search
noncomputable section

def baseLift (v : PairVars 0) (b : Bool) : Literal (PairVars 0 ⊕ Fin 0) := (Sum.inl v,b)
def baseClause (v : PairVars 0) (b : Bool) : Clause (PairVars 0 ⊕ Fin 0) :=
  {negLit (baseLift (v.1,!v.2) b),baseLift v b}
def baseFormula : Finset (Clause (PairVars 0 ⊕ Fin 0)) :=
  univ.image fun vb : PairVars 0 × Bool => baseClause vb.1 vb.2

lemma base_mem (v : PairVars 0) (b : Bool) : baseClause v b ∈ baseFormula :=
  mem_image_of_mem _ (mem_univ (v,b))

lemma base_width : ∀ D ∈ baseFormula, D.card ≤ 2 := by
  intro D hD
  obtain ⟨vb,_,rfl⟩ := mem_image.mp hD
  exact card_le_two

lemma base_sat (a : PairVars 0 → Bool) (ha : a ∈ pairRelation 0) :
    ∃ aux : Fin 0 → Bool, Satisfies (Sum.elim a aux) (↑baseFormula : Set _) := by
  refine ⟨Fin.elim0,?_⟩
  intro D hD
  obtain ⟨⟨v,b⟩,_,rfl⟩ := mem_image.mp hD
  have heq : a (v.1,!v.2) = a v := by
    obtain ⟨w,hw⟩ := (mem_filter.mp ha).2
    have he : w = v.1 := Subsingleton.elim _ _
    rw [he] at hw
    rcases v with ⟨w,side⟩
    cases side <;> simp only [Bool.not_false,Bool.not_true] <;> simp_all
  by_cases hm : a (v.1,!v.2) = b
  · refine ⟨baseLift v b,by simp [baseClause],?_⟩
    change a v = b
    exact heq.symm.trans hm
  · exact ⟨negLit (baseLift (v.1,!v.2) b),by simp [baseClause],(negLit_true _ _).mpr hm⟩

lemma base_conflict (P : Finset (Literal (PairVars 0)))
    (hall : ∀ w, blocked P w) :
    ∃ D ∈ baseFormula, ∀ l ∈ D, negLit l ∈ (step baseFormula)^[1] (seed P) := by
  let w : Words 0 := Fin.elim0
  obtain ⟨b,h0,h1⟩ := hall w
  refine ⟨baseClause (w,true) b,base_mem _ _,?_⟩
  intro l hl
  simp only [baseClause,mem_insert,mem_singleton] at hl
  rcases hl with rfl | rfl
  · simpa [baseLift,negLit] using
      iterate_subset baseFormula (seed P) (by decide : 0 ≤ 1) (mem_seed (m := 0) h0)
  · simpa [baseLift,negLit] using
      iterate_subset baseFormula (seed P) (by decide : 0 ≤ 1) (mem_seed (m := 0) h1)

lemma base_forced (P : Finset (Literal (PairVars 0)))
    (hext : ∃ a ∈ pairRelation 0, fits P a) (v : PairVars 0) (b : Bool)
    (hf : ∀ a ∈ pairRelation 0, fits P a → a v = b) :
    baseLift v b ∈ (step baseFormula)^[1] (seed P) := by
  rcases forced_structure hext hf with hpin | ⟨hmate,_⟩
  · exact iterate_subset baseFormula (seed P) (by decide : 0 ≤ 1) (mem_seed hpin)
  have hD : {negLit (baseLift (v.1,!v.2) b),negLit (baseLift (v.1,!v.2) b),baseLift v b}
      ∈ baseFormula := by simpa [baseClause] using base_mem v b
  exact imp_round 0 hD (mem_seed hmate) (mem_seed hmate)

lemma base_enc : Enc (pairRelation 0) 1 0 baseFormula := by
  apply enc_of_rules (fun D hD => (base_width D hD).trans (by decide)) base_sat
  · intro P hP hbad
    apply base_conflict P
    have hh := (extension_iff_unblocked hP).not.mp hbad
    simpa using hh
  · intro P hext v b hf
    exact base_forced P hext v b hf

lemma base_cost : 0 + (∑ D ∈ baseFormula, D.card) ≤ 32*(0+1)*2^0 := by
  have hcard : baseFormula.card ≤ 4 := by
    have hh := card_image_le (s := (univ : Finset (PairVars 0 × Bool)))
      (f := fun vb => baseClause vb.1 vb.2)
    simpa [baseFormula,PairVars] using hh
  have hs : (∑ D ∈ baseFormula, D.card) ≤ baseFormula.card*2 := by
    calc
      _ ≤ ∑ _D ∈ baseFormula, 2 := sum_le_sum base_width
      _ = _ := by simp
  norm_num
  omega

lemma full_result (r : ℕ) :
    (∃ m F, Enc (pairRelation r) (r+1) m F ∧
      m + (∑ D ∈ F, D.card) ≤ 32*(r+1)*2^r) ∧
    ∀ d : ℕ, 0 < d → ((∃ m F, Enc (pairRelation r) d m F) ↔ r+1 ≤ d) := by
  have hex : ∃ m F, Enc (pairRelation r) (r+1) m F ∧
      m + (∑ D ∈ F, D.card) ≤ 32*(r+1)*2^r := by
    cases r with
    | zero => exact ⟨0,baseFormula,base_enc,base_cost⟩
    | succ r => exact ⟨_,treeFormula (by omega),tree_enc (by omega),tree_cost (by omega)⟩
  refine ⟨hex,fun d hd => ⟨?_,?_⟩⟩
  · rintro ⟨m,F,hF⟩
    exact pair_depth_lower hd hF
  · intro hrd
    obtain ⟨m,F,hF,_⟩ := hex
    exact ⟨m,F,enc_mono hF hrd⟩

end
end PEqualNP.Outside.L_lib_2770_aux


open PEqualNP.Outside.L_lib_2770_aux

theorem PEqualNP.Outside.L_lib_2770 : (∀ r : ℕ, let W := Fin r → Bool
  let V := W × Bool
  let R := fun (x : V → Bool) => ∃ w, x (w,false) = x (w,true)
  let Pin := PEqualNP.ProofComplexity.Literal V
  let fits := fun (pins : Finset Pin) (a : V → Bool) =>
    ∀ l ∈ pins, a l.1 = l.2
  let enc := fun (d m : ℕ)
      (F : Finset (PEqualNP.ProofComplexity.Clause (Sum V (Fin m)))) =>
    let step := fun S : Set (PEqualNP.ProofComplexity.Literal (Sum V (Fin m))) =>
      S ∪ {l | ∃ D ∈ F, l ∈ D ∧ ∀ other ∈ D, other ≠ l →
        PEqualNP.Search.negLit other ∈ S}
    (∀ D ∈ F, D.card ≤ 3) ∧
    (∀ a : V → Bool, R a ↔ ∃ aux : Fin m → Bool,
      PEqualNP.ProofComplexity.Satisfies (Sum.elim a aux) (↑F : Set _)) ∧
    ∀ P : Finset Pin, (∃ a, fits P a) →
      let seed : Set (PEqualNP.ProofComplexity.Literal (Sum V (Fin m))) :=
        {l | ∃ e ∈ P, l = (Sum.inl e.1, e.2)}
      let known := (step^[d]) seed
      ((¬ ∃ a, R a ∧ fits P a) ↔
        ∃ D ∈ F, ∀ l ∈ D, PEqualNP.Search.negLit l ∈ known) ∧
      ((∃ a, R a ∧ fits P a) → ∀ v : V, ∀ b : Bool,
        (∀ a, R a → fits P a → a v = b) ↔ (Sum.inl v, b) ∈ known)
  (∃ m F, enc (r+1) m F ∧
    m + (∑ D ∈ F, D.card) ≤ 32*(r+1)*2^r) ∧
    ∀ d : ℕ, 0 < d → ((∃ m F, enc d m F) ↔ r+1 ≤ d)) := by
  classical
  intro r
  convert full_result r using 1 <;>
    simp only [Enc, pairRelation, Finset.mem_filter, Finset.mem_univ, true_and, fits, seed] <;>
    congr! (config := .unfoldSameFun) 40
