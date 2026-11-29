import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2944_aux

open Finset
open scoped Classical

abbrev B (t : Nat) := Fin t ⊕ Bool
abbrev V (t s : Nat) := B t × Fin s
abbrev E (t s : Nat) := (Fin t → Fin s) × (Fin s × Fin s)

variable {t s : Nat}

def value (e : E t s) : B t → Fin s
  | .inl i => e.1 i
  | .inr false => e.2.1
  | .inr true => e.2.2

noncomputable def block (e : E t s) : Finset (V t s) :=
  univ.image fun b => (b, value e b)

lemma mem_block (e : E t s) (x : V t s) : x ∈ block e ↔ x.2 = value e x.1 := by
  rcases x with ⟨b,j⟩
  simp [block, eq_comm]

lemma block_card (e : E t s) : (block e).card = t+2 := by
  rw [block, card_image_of_injective _ (fun a b h => congrArg Prod.fst h)]
  simp [B]

lemma proj_inj (e : E t s) : Set.InjOn Prod.fst (block e : Set (V t s)) := by
  intro x hx y hy he
  exact Prod.ext he (by rw [(mem_block e x).mp hx, (mem_block e y).mp hy, he])

def Stars (D : Finset (E t s)) := ∀ e ∈ D,
  (∀ h, (e.1, (e.2.1, h)) ∈ D → h = e.2.2) ∨
  (∀ j, (e.1, (j, e.2.2)) ∈ D → j = e.2.1)

def Miss {α β : Type*} (f : α → β) (N : Finset α) :=
  ∃ d : β, ∀ x ∈ N, f x ≠ d

def Pass (H : Finset (Finset (V t s))) (Q : Finset (V t s)) :=
  ∃ f : V t s → Fin (t+2), Set.InjOn f (Q : Set _) ∧ ∀ N ∈ H, Miss f N

lemma miss_small {α β : Type*} [Fintype β] (f : α → β) (N : Finset α)
    (hc : N.card < Fintype.card β) : Miss f N := by
  classical
  have hne : N.image f ≠ univ := by
    intro he
    have := card_image_le (s := N) (f := f)
    rw [he, card_univ] at this
    omega
  obtain ⟨d, hd⟩ := not_forall.mp (fun h => hne (eq_univ_of_forall h))
  exact ⟨d, fun x hx he => hd (he ▸ mem_image_of_mem f hx)⟩

lemma no_pass {H : Finset (Finset (V t s))} {Q N : Finset (V t s)}
    (hc : Q.card = t+2) (hsub : Q ⊆ N) (hn : N ∈ H) : ¬ Pass H Q := by
  rintro ⟨f, hi, hm⟩
  obtain ⟨d,hd⟩ := hm N hn
  have hs := surjOn_of_injOn_of_card_le (t := (univ : Finset (Fin (t+2)))) f
    (fun _ _ => mem_univ _) hi (by simp [hc])
  obtain ⟨x,hx,he⟩ := hs (mem_univ d)
  exact hd x (hsub hx) he

lemma pass_small (H : Finset (Finset (V t s))) (Q : Finset (V t s))
    (hc : Q.card < t+2) : Pass H Q := by
  let f : V t s → Fin (t+2) := fun x =>
    if hx : x ∈ Q then ⟨(Q.equivFin ⟨x,hx⟩).val, by have := (Q.equivFin ⟨x,hx⟩).isLt; omega⟩
    else 0
  refine ⟨f, ?_, ?_⟩
  · intro x hx y hy he
    have hval := congrArg Fin.val he
    change x ∈ Q at hx
    change y ∈ Q at hy
    simp only [f, dite_eq_left hx, dite_eq_left hy] at hval
    exact congrArg Subtype.val (Q.equivFin.injective (Fin.ext hval))
  · intro N _
    refine ⟨⟨t+1, by omega⟩, ?_⟩
    intro x _ he
    have hv := congrArg Fin.val he
    by_cases hx : x ∈ Q
    · have := (Q.equivFin ⟨x,hx⟩).isLt
      simp [f,hx] at hv
      omega
    · simp [f,hx] at hv

lemma colour_edge (D : Finset (E t s)) (star : Stars D) (a : Fin t → Fin s)
    (j h : Fin s) (hn : (a,j,h) ∉ D) :
    ∃ l r : Fin s → Bool, l j = false ∧ r h = true ∧
      ∀ u v, (a,u,v) ∈ D → l u = r v := by
  let left (u : Fin s) := u = j ∨ ∃ w, (a,j,w) ∈ D ∧ (a,u,w) ∈ D
  let l (u : Fin s) : Bool := if left u then false else true
  let r (v : Fin s) : Bool := if (a,j,v) ∈ D then false else true
  refine ⟨l, r, by simp [l,left], by simp [r,hn], ?_⟩
  intro u v huv
  have he : left u ↔ (a,j,v) ∈ D := by
    constructor
    · rintro (rfl | ⟨w,hjw,huw⟩)
      · exact huv
      · rcases star (a,u,w) huw with hrow | hcol
        · simpa [hrow v huv] using hjw
        · simpa [hcol j hjw] using huv
    · exact fun hv => Or.inr ⟨v,hv,huv⟩
  simp [l,r,he]

lemma on_block {e : E t s} {P : V t s → Prop}
    (h : ∀ b, P (b, value e b)) : ∀ x ∈ block e, P x := by
  intro x hx
  rcases x with ⟨b,k⟩
  have hh : k = value e b := (mem_block e (b,k)).mp hx
  subst k
  exact h b

lemma paint_block (D : Finset (E t s)) (hs : Stars D) (e : E t s) (hn : e ∉ D) :
    ∃ f : V t s → B t, Set.InjOn f (block e : Set _) ∧ ∀ w ∈ D, Miss f (block w) := by
  obtain ⟨l,r,hl,hr,hedge⟩ := colour_edge D hs e.1 e.2.1 e.2.2 hn
  let paint : B t → Fin s → B t
    | .inl i, k => if k = e.1 i then .inl i else .inr false
    | .inr false, k => .inr (l k)
    | .inr true, k => .inr (r k)
  let f (x : V t s) := paint x.1 x.2
  have fix : ∀ x ∈ block e, f x = x.1 := by
    apply on_block
    intro b
    rcases b with i | b
    · simp [f,paint,value]
    · cases b <;> simp [f,paint,value,hl,hr]
  refine ⟨f, fun x hx y hy he => proj_inj e hx hy ((fix x hx).symm.trans (he.trans (fix y hy))), ?_⟩
  intro w hw
  by_cases ha : w.1 = e.1
  · have he := hedge w.2.1 w.2.2 (by simpa only [← ha] using hw)
    refine ⟨.inr (!(l w.2.1)), on_block ?_⟩
    intro b
    rcases b with i | b
    · simp [f,paint,value,ha]
    · cases b <;> simp [f,paint,value,← he]
  · obtain ⟨i,hi⟩ : ∃ i, w.1 i ≠ e.1 i := Function.ne_iff.mp ha
    refine ⟨.inl i, on_block ?_⟩
    intro b
    rcases b with k | b
    · by_cases hk : k = i
      · subst k
        simp [f,paint,value,hi]
      · simp only [f,paint,value]
        split <;> simp_all
    · cases b <;> simp [f,paint]

lemma as_block {Q : Finset (V t s)} (hc : Q.card = t+2)
    (hi : Set.InjOn Prod.fst (Q : Set (V t s))) : ∃ e : E t s, Q = block e := by
  have hs := surjOn_of_injOn_of_card_le (t := (univ : Finset (B t))) Prod.fst
    (fun _ _ => mem_univ _) hi (by simp [B,hc])
  have hall (b : B t) : ∃ k, (b,k) ∈ Q := by
    obtain ⟨⟨c,k⟩,hx,hb⟩ := hs (mem_univ b)
    change c = b at hb
    exact hb ▸ ⟨k,hx⟩
  choose v hv using hall
  let e : E t s := (fun i => v (.inl i), v (.inr false), v (.inr true))
  have ev (b : B t) : value e b = v b := by
    rcases b with i | b
    · rfl
    · cases b <;> rfl
  refine ⟨e, ?_⟩
  ext ⟨b,k⟩
  rw [mem_block, ev]
  constructor
  · exact fun h => congrArg Prod.snd (hi h (hv b) rfl)
  · intro hh
    change k = v b at hh
    exact hh ▸ hv b

lemma paint_repeat {Q : Finset (V t s)} (hc : Q.card = t+2) (ht : 1 ≤ t)
    (hi : ¬ Set.InjOn Prod.fst (Q : Set (V t s))) :
    ∃ f : V t s → Fin (t+2), Set.InjOn f (Q : Set _) ∧ ∀ e : E t s, Miss f (block e) := by
  obtain ⟨x,hx,y,hy,hb,hne⟩ : ∃ x ∈ Q, ∃ y ∈ Q, x.1 = y.1 ∧ x ≠ y := by
    by_contra! h
    exact hi (fun x hx y hy hb => h x hx y hy hb)
  let g := Q.equivFinOfCardEq hc
  let u := g ⟨x,hx⟩
  let v := g ⟨y,hy⟩
  have hpair : ({u,v} : Finset (Fin (t+2))).card < Fintype.card (Fin (t+2)) := by
    have := card_insert_le u ({v} : Finset (Fin (t+2)))
    simp only [card_singleton, Fintype.card_fin] at *
    omega
  obtain ⟨d,hd⟩ := miss_small id {u,v} hpair
  have hdu : d ≠ u := (hd u (by simp)).symm
  have hdv : d ≠ v := (hd v (by simp)).symm
  let f (z : V t s) := if hz : z ∈ Q then g ⟨z,hz⟩ else d
  have unique (z : V t s) (hz : z ∈ Q) (hdz : d ≠ g ⟨z,hz⟩) :
      ∀ w, f w = g ⟨z,hz⟩ → w = z := by
    intro w hw
    by_cases hwq : w ∈ Q
    · simpa [f,hwq] using hw
    · exact (hdz (by simpa [f,hwq] using hw)).elim
  refine ⟨f, ?_, ?_⟩
  · intro w hw z hz he
    change w ∈ Q at hw
    change z ∈ Q at hz
    simpa [f,hw,hz] using he
  · intro e
    by_cases he : x ∈ block e
    · have hey : y ∉ block e := fun h => hne (proj_inj e he h hb)
      exact ⟨v, fun w hw hf => hey (unique y hy hdv w hf ▸ hw)⟩
    · exact ⟨u, fun w hw hf => he (unique x hx hdu w hf ▸ hw)⟩

lemma build_pass {D : Finset (E t s)} {H : Finset (Finset (V t s))}
    {Q : Finset (V t s)} (ht : 1 ≤ t) (hs : Stars D) (hq : Q.card ≤ t+2)
    (cover : ∀ N ∈ H, t+2 ≤ N.card → N ∈ D.image block)
    (hn : Q ∉ D.image block) : Pass H Q := by
  by_cases hc : Q.card = t+2
  · have paint : ∃ f : V t s → Fin (t+2), Set.InjOn f (Q : Set _) ∧
        ∀ e ∈ D, Miss f (block e) := by
      by_cases hi : Set.InjOn Prod.fst (Q : Set (V t s))
      · obtain ⟨e,rfl⟩ := as_block hc hi
        have hne : e ∉ D := fun he => hn (mem_image_of_mem block he)
        obtain ⟨g,gi,gm⟩ := paint_block D hs e hne
        let k : B t ≃ Fin (t+2) := Fintype.equivFinOfCardEq (by simp [B])
        refine ⟨fun x => k (g x), fun x hx y hy he => gi hx hy (k.injective he), ?_⟩
        intro w hw
        obtain ⟨d,hd⟩ := gm w hw
        exact ⟨k d, fun x hx he => hd x hx (k.injective he)⟩
      · obtain ⟨f,fi,fm⟩ := paint_repeat hc ht hi
        exact ⟨f,fi,fun e _ => fm e⟩
    obtain ⟨f,hi,hm⟩ := paint
    refine ⟨f,hi,?_⟩
    intro N hN
    by_cases hcN : t+2 ≤ N.card
    · obtain ⟨e,he,rfl⟩ := mem_image.mp (cover N hN hcN)
      exact hm e he
    · exact miss_small f N (by simpa using Nat.lt_of_not_ge hcN)
  · exact pass_small H Q (by omega)

lemma all_effective {D : Finset (E t s)} {H : Finset (Finset (V t s))}
    (decision : ∀ Q : Finset (V t s), Q.card ≤ t+2 → (Pass H Q ↔ Q ∉ D.image block)) :
    ∀ N ∈ H, t+2 ≤ N.card → N ∈ D.image block := by
  intro N hN hc
  have marked (Q : Finset (V t s)) (hsub : Q ⊆ N) (hq : Q.card = t+2) :
      Q ∈ D.image block := by
    by_contra h
    exact no_pass hq hsub hN ((decision Q hq.le).mpr h)
  by_cases he : N.card = t+2
  · exact marked N (by rfl) he
  · have hlt : (univ : Finset (B t)).card < N.card := by
      simp [B]
      omega
    obtain ⟨x,hx,y,hy,hne,hb⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (f := Prod.fst) hlt (fun _ _ => mem_univ _)
    have hpair : ({x,y} : Finset (V t s)) ⊆ N := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hsize : ({x,y} : Finset (V t s)).card ≤ t+2 := by
      have := card_insert_le x ({y} : Finset (V t s))
      simp only [card_singleton] at this
      omega
    obtain ⟨Q,hsmall,hbig,hq⟩ := exists_subsuperset_card_eq hpair hsize hc
    obtain ⟨e,_,heq⟩ := mem_image.mp (marked Q hbig hq)
    rw [← heq] at hsmall
    exact (hne (proj_inj e (hsmall (by simp)) (hsmall (by simp)) hb)).elim

lemma classify (ht : 1 ≤ t) (D : Finset (E t s)) (hs : Stars D)
    (H : Finset (Finset (V t s))) :
    (∀ Q : Finset (V t s), Q.card ≤ t+2 → (Pass H Q ↔ Q ∉ D.image block)) ↔
      H.filter (fun N => t+2 ≤ N.card) = D.image block := by
  constructor
  · intro dec
    have cov := all_effective dec
    apply Subset.antisymm
    · intro N hn
      obtain ⟨hH,hc⟩ := mem_filter.mp hn
      exact cov N hH hc
    · intro Q hq
      by_contra habs
      obtain ⟨e,he,heq⟩ := mem_image.mp hq
      have hcard : Q.card = t+2 := heq ▸ block_card e
      let D' := D.filter (fun w => block w ≠ Q)
      have hs' : Stars D' := by
        intro w hw
        rcases hs w (mem_filter.mp hw).1 with hr | hl
        · exact Or.inl (fun v hv => hr v (mem_filter.mp hv).1)
        · exact Or.inr (fun j hj => hl j (mem_filter.mp hj).1)
      have cov' : ∀ N ∈ H, t+2 ≤ N.card → N ∈ D'.image block := by
        intro N hN hc
        obtain ⟨w,hw,hwN⟩ := mem_image.mp (cov N hN hc)
        have hneq : N ≠ Q := fun heq => habs (heq ▸ mem_filter.mpr ⟨hN,hc⟩)
        exact mem_image.mpr ⟨w,mem_filter.mpr ⟨hw,hwN ▸ hneq⟩,hwN⟩
      have miss : Q ∉ D'.image block := by
        rintro hm
        obtain ⟨w,hw,hwQ⟩ := mem_image.mp hm
        exact (mem_filter.mp hw).2 hwQ
      exact (dec Q hcard.le).mp (build_pass ht hs' hcard.le cov' miss) hq
  · intro hEq Q hc
    constructor
    · intro hp hm
      obtain ⟨w,_,hw⟩ := mem_image.mp hm
      have hH := mem_filter.mp (hEq ▸ hm)
      exact no_pass (hw ▸ block_card w) (by rfl) hH.1 hp
    · apply build_pass ht hs hc
      intro N hN hcN
      rw [← hEq]
      exact mem_filter.mpr ⟨hN,hcN⟩

lemma block_formula (e : E t s) : block e =
    insert ((Sum.inr false : B t), e.2.1)
      (insert ((Sum.inr true : B t), e.2.2)
        ((univ : Finset (Fin t)).image (fun i => ((Sum.inl i : B t), e.1 i)))) := by
  ext ⟨b,k⟩
  rw [mem_block]
  rcases b with i | b
  · simp [value,eq_comm]
  · cases b <;> simp [value,eq_comm]

end PEqualNP.Outside.L_lib_2944_aux

open PEqualNP.Outside.L_lib_2944_aux

theorem PEqualNP.Outside.L_lib_2944 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ t s : Nat, 1 ≤ t →
  let q := t+2
  let T := (Fin t ⊕ Bool) × Fin s
  let A := Fin t → Fin s
  let cell := fun (choice : A) (j h : Fin s) =>
    insert ((Sum.inr false : Fin t ⊕ Bool), j)
      (insert ((Sum.inr true : Fin t ⊕ Bool), h)
        ((Finset.univ : Finset (Fin t)).image (fun i => ((Sum.inl i : Fin t ⊕ Bool), choice i))))
  ∀ D : Finset (A × (Fin s × Fin s)),
    (∀ e ∈ D,
      (∀ h, (e.1, (e.2.1, h)) ∈ D → h = e.2.2) ∨
      (∀ j, (e.1, (j, e.2.2)) ∈ D → j = e.2.1)) →
    let forbidden := D.image (fun e => cell e.1 e.2.1 e.2.2)
    ∀ H : Finset (Finset T),
      (∀ Q : Finset T, Q.card ≤ q →
        ((∃ f : T → Fin q, Set.InjOn f (Q : Set T) ∧
           ∀ N ∈ H, ∃ d : Fin q, ∀ x ∈ N, f x ≠ d) ↔ Q ∉ forbidden)) ↔
        H.filter (fun N => q ≤ N.card) = forbidden) := by
  classical
  intro t s ht
  dsimp only
  intro D hs H
  have result := classify ht D hs H
  simp only [Pass, Miss, funext (@block_formula t s)] at result
  convert result using 0
  congr! 20
