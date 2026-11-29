import PEqualNP.Defs


namespace PEqualNP.Outside.L_meta_61202

abbrev Pairing (n : Nat) := {f : Fin n → Fin n // (∀ i, f (f i) = i ∧ f i ≠ i) ∧ ∀ i j, i < j → j < f i → ¬ f i < f j}
variable {n : Nat}
private def opn (f : Pairing n) (i : Fin n) := decide (i < f.val i)
private def comp (g : Fin n → Bool) (f : Pairing n) := ∀ i, g i ≠ g (f.val i)
private theorem selfComp (f : Pairing n) : comp (opn f) f := by
  intro i
  simp only [opn, (f.property.1 i).1, ne_eq, decide_eq_decide]
  have := (f.property.1 i).2
  omega

private theorem closeEq (f t : Pairing n) (ho : ∀ i, i < f.val i ↔ i < t.val i)
    (x : Fin n) (h : f.val x < x) (prev : ∀ j < x, f.val j < j → f.val j = t.val j) : f.val x = t.val x := by
  have invf := fun i => (f.property.1 i).1
  have invt := fun i => (t.property.1 i).1
  have ht : t.val x < x := by have := ho x; have := (t.property.1 x).2; omega
  have one (a b : Pairing n) (hh : ∀ i, i < a.val i ↔ i < b.val i)
      (p : ∀ j < x, a.val j < j → a.val j = b.val j) (hb : b.val x < x) : ¬ a.val x < b.val x := by
    intro hab
    let j := b.val x
    have hj : j < a.val j := (hh j).2 (by simpa [j, (b.property.1 x).1] using hb)
    have no := a.property.2 (a.val x) j hab (by simpa [(a.property.1 x).1] using hb)
    rw [(a.property.1 x).1] at no
    have hn : a.val j ≠ x := by
      intro eq
      have := (a.property.1 j).1
      rw [eq] at this
      exact (ne_of_lt hab) this
    have hjx : a.val j < x := lt_of_le_of_ne (le_of_not_gt no) hn
    have he := p (a.val j) hjx (by simpa [(a.property.1 j).1] using hj)
    rw [(a.property.1 j).1] at he
    exact (ne_of_lt hjx) (calc
      a.val j = b.val (b.val (a.val j)) := (b.property.1 _).1.symm
      _ = b.val j := congrArg b.val he.symm
      _ = x := (b.property.1 x).1)
  apply le_antisymm
  · apply le_of_not_gt
    apply one t f (fun i => (ho i).symm) _ h
    intro j hj hjt
    exact (prev j hj (by have := ho j; have := (f.property.1 j).2; omega)).symm
  · exact le_of_not_gt (one f t ho prev ht)

private theorem opening_inj (f t : Pairing n) (he : opn f = opn t) : f = t := by
  have ho : ∀ i, i < f.val i ↔ i < t.val i := by
    intro i
    simpa [opn] using congrFun he i
  have c : ∀ j : Fin n, f.val j < j → f.val j = t.val j := by
    intro j
    induction j using Fin.strong_induction_on with
    | h j ih => exact fun hj => closeEq f t ho j hj ih
  apply Subtype.ext
  funext i
  by_cases hi : f.val i < i
  · exact c i hi
  · have hlt : i < f.val i := lt_of_le_of_ne (le_of_not_gt hi) (f.property.1 i).2.symm
    have hh := c (f.val i) (by simpa [(f.property.1 i).1] using hlt)
    rw [(f.property.1 i).1] at hh
    have eq := congrArg t.val hh
    rw [(t.property.1 _).1] at eq
    exact eq.symm

private def cost (g : Fin n → Bool) := ∑ i, if g i then i.val else 0
private def pick (f : Pairing n) (g : Fin n → Bool) (i : Fin n) : Nat := if g i then i.val else (f.val i).val
private theorem totalPick (f : Pairing n) (g : Fin n → Bool) (hc : comp g f) :
    ∑ i, pick f g i = cost g + cost g := by
  let e : Fin n ≃ Fin n := ⟨f.val,f.val,fun i => (f.property.1 i).1,fun i => (f.property.1 i).1⟩
  let w := fun i : Fin n => if g i then i.val else 0
  have hh (i : Fin n) : pick f g i = w i + w (e i) := by
    change (if g i then i.val else (f.val i).val) = (if g i then i.val else 0) + (if g (f.val i) then (f.val i).val else 0)
    have := hc i
    cases h₁ : g i <;> cases h₂ : g (f.val i) <;> simp_all
  simp_rw [hh, Finset.sum_add_distrib, e.sum_comp w]
  rfl

private theorem triangular (t f : Pairing n) (hc : comp (opn t) f) (hn : f ≠ t) : cost (opn f) < cost (opn t) := by
  have le (i : Fin n) : pick f (opn f) i ≤ pick f (opn t) i := by
    simp only [pick, opn, decide_eq_true_eq]; split <;> split <;> omega
  have strict : ∃ i ∈ (Finset.univ : Finset (Fin n)), pick f (opn f) i < pick f (opn t) i := by
    by_contra! h
    apply hn
    apply opening_inj
    funext i
    have hl := le i
    have hu := h i (Finset.mem_univ i)
    have hn' := (f.property.1 i).2
    simp only [pick, opn, decide_eq_true_eq] at hu hl ⊢
    split at hu <;> split at hu <;> simp_all <;> omega
  have hs := Finset.sum_lt_sum (fun i _ => le i) strict
  rw [totalPick f _ (selfComp f), totalPick f _ hc] at hs
  omega

open Classical in
private theorem recover (Z W : Pairing n → Int)
    (rows : ∀ t, (∑ f, if comp (opn t) f then Z f else 0) = ∑ f, if comp (opn t) f then W f else 0) : ∀ t, Z t = W t := by
  classical
  intro t
  induction h : cost (opn t) using Nat.strong_induction_on generalizing t with
  | ind k ih =>
    let S := (Finset.univ : Finset (Pairing n)).erase t
    have he : (∑ f ∈ S, if comp (opn t) f then Z f else 0) = ∑ f ∈ S, if comp (opn t) f then W f else 0 := by
      apply Finset.sum_congr rfl
      intro f hf
      by_cases hc : comp (opn t) f
      · have lt := triangular t f hc (Finset.mem_erase.mp hf).1
        rw [h] at lt
        simp [hc, ih _ lt f rfl]
      · simp [hc]
    have hr := rows t
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ t), ← Finset.sum_erase_add _ (fun f => if comp (opn t) f then W f else 0) (Finset.mem_univ t)] at hr
    simp only [if_pos (selfComp t)] at hr
    change (∑ f ∈ S, if comp (opn t) f then Z f else 0) + Z t = (∑ f ∈ S, if comp (opn t) f then W f else 0) + W t at hr
    rw [he] at hr
    exact add_left_cancel hr

end PEqualNP.Outside.L_meta_61202


namespace PEqualNP.Outside.L_meta_61202
open Function Relation Finset
open Classical
variable {V P : Type*} [Fintype V] [Fintype P]
private def arrow (a b : V → P) (i j : P) := ∃ v, a v = i ∧ b v = j
private abbrev wired (a b : V → P) := EqvGen (arrow a b)
private def EndPt (a b : V → P) (p : P) := (p ∈ Set.range a ∧ p ∉ Set.range b) ∨ (p ∈ Set.range b ∧ p ∉ Set.range a)
private lemma source_path (a b : V → P) (ha : Injective a) (hb : Injective b) (p : P) (hpa : p ∈ Set.range a) (hpb : p ∉ Set.range b) :
  ∃ q, q ∈ Set.range b ∧ q ∉ Set.range a ∧ wired a b p q ∧ ∀ z, wired a b p z → EndPt a b z → z = p ∨ z = q := by
  classical
  let R : Finset P := univ.filter (ReflTransGen (arrow a b) p)
  have memR (i : P) : i ∈ R ↔ ReflTransGen (arrow a b) p i := by simp [R]
  have hp : p ∈ R := (memR p).2 .refl
  have rev (v : V) (h : b v ∈ R) : a v ∈ R := by
    rcases (memR _).1 h |>.cases_tail with eq | ⟨j,hj,w,eqj,eqb⟩
    · exact (hpb ⟨v, by grind⟩).elim
    · have eq := hb eqb
      subst w; exact (memR _).2 (eqj.symm ▸ hj)
  have fw (v : V) (h : a v ∈ R) : b v ∈ R := (memR _).2 (((memR _).1 h).tail ⟨v,rfl,rfl⟩)
  have inside {i j : P} (h : wired a b i j) : i ∈ R ↔ j ∈ R := by
    induction h with
    | rel i j h => obtain ⟨v,rfl,rfl⟩ := h; exact ⟨fw v,rev v⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ik => exact ih.trans ik
  have conn {i : P} (h : i ∈ R) : wired a b p i := by
    have hr := (memR _).1 h
    clear h
    induction hr with
    | refl => exact .refl _
    | tail _ hj ih => exact .trans _ _ _ ih (.rel _ _ hj)
  let S := univ.filter (fun v => a v ∈ R)
  have bs : S.image b = R.erase p := by
    ext i
    constructor
    · rintro hi
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
      exact mem_erase.mpr ⟨fun e => hpb ⟨v,e⟩,fw v (by simpa [S] using hv)⟩
    · intro hi
      obtain ⟨ne,hr⟩ := mem_erase.mp hi
      rcases (memR _).1 hr |>.cases_tail with eq | ⟨j,hj,v,rfl,rfl⟩
      · grind
      · exact mem_image.mpr ⟨v, by simpa [S,memR] using hj,rfl⟩
  have asub : S.image a ⊆ R := by
    intro i hi; obtain ⟨v,hv,rfl⟩ := mem_image.mp hi; simpa [S] using hv
  have ac : (S.image a).card = (R.erase p).card := by rw [← bs, card_image_of_injective _ ha, card_image_of_injective _ hb]
  have rest : (R \ S.image a).card = 1 := by
    rw [card_sdiff_of_subset asub, ac,card_erase_of_mem hp]; have := card_pos.mpr ⟨p,hp⟩; omega
  obtain ⟨q,hq⟩ := card_eq_one.mp rest
  have missing (z : P) : z = q ↔ z ∈ R ∧ z ∉ Set.range a := by
    have eq : z = q ↔ z ∈ R \ S.image a := by simp [hq]
    rw [eq,mem_sdiff]; constructor
    · rintro ⟨hz,hn⟩; refine ⟨hz,?_⟩; rintro ⟨v,rfl⟩; exact hn (mem_image.mpr ⟨v, by simpa [S] using hz,rfl⟩)
    · rintro ⟨hz,hn⟩; refine ⟨hz,?_⟩; intro hi; obtain ⟨v,_,rfl⟩ := mem_image.mp hi; exact hn ⟨v,rfl⟩
  have ⟨hqR,hqa⟩ := (missing q).1 rfl
  have rb {z : P} (hz : z ∈ R) (hne : z ≠ p) : z ∈ Set.range b := by
    have hi : z ∈ S.image b := bs ▸ mem_erase.mpr ⟨hne,hz⟩
    obtain ⟨v,_,rfl⟩ := mem_image.mp hi; exact ⟨v,rfl⟩
  refine ⟨q,rb hqR (fun e => hqa (e ▸ hpa)),hqa,conn hqR,?_⟩
  intro z hw he
  have hz := (inside hw).1 hp
  rcases he with ⟨_,hn⟩ | ⟨_,hn⟩
  · exact Or.inl (by by_contra ne; exact hn (rb hz ne))
  · exact Or.inr ((missing _).2 ⟨hz,hn⟩)

end PEqualNP.Outside.L_meta_61202

namespace PEqualNP.Outside.L_meta_61202
open Function Relation Finset Classical

private structure Net (q n c m : Nat) where
  view : Fin m → Finset (Fin c)
  port : Fin n → Fin c
  site : Fin n → Fin m
  shore : Fin m → Bool
  portInj : Injective port
  size : ∀ v, (view v).card = q
  portAt : ∀ i v, port i ∈ view v ↔ v = site i
  interior : ∀ p, (∀ i, port i ≠ p) → ∃ v w, shore v ≠ shore w ∧ ∀ t, p ∈ view t ↔ t = v ∨ t = w
  a : Fin q
  b : Fin q
  ab : a ≠ b

variable {q n c m : Nat} (D : Net q n c m)
private abbrev Legal (h : Fin c → Fin q) := ∀ v, Set.InjOn h (↑(D.view v) : Set (Fin c))
private def col (v : Fin m) (d : Bool) := if d = D.shore v then D.a else D.b
private def fits (h : Fin c → Fin q) (g : Fin n → Bool) := Legal D h ∧ ∀ i, h (D.port i) = col D (D.site i) (g i)
private def active (h : Fin c → Fin q) (p : Fin c) := h p = D.a ∨ h p = D.b
private lemma col_inj (v : Fin m) : Injective (col D v) := by
  intro i j; cases i <;> cases j <;> cases hs : D.shore v <;> simp [col,hs,D.ab,Ne.symm D.ab]
private lemma col_opp (v w : Fin m) (hv : D.shore v ≠ D.shore w) (i : Bool) : col D v i = col D w (!i) := by
  cases i <;> cases h : D.shore v <;> cases j : D.shore w <;> simp_all [col]
private lemma col_ex (h : Fin c → Fin q) (p) (hp : active D h p) (v) : ∃ d, h p = col D v d := by
  rcases hp with he|he
  · exact ⟨D.shore v,by simp [col,he]⟩
  · exact ⟨!(D.shore v),by cases hs : D.shore v <;> simp [col,he,hs]⟩
private lemma realized {h} (hl : Legal D h) (v) (x : Fin q) : ∃ p ∈ D.view v, h p = x := by
  have eq : (D.view v).image h = univ := eq_univ_of_card _ (by rw [card_image_of_injOn (hl v),D.size,Fintype.card_fin])
  exact mem_image.mp (eq ▸ mem_univ x)
private noncomputable def pin {h} (hl : Legal D h) (d : Bool) (v) := (realized D hl v (col D v d)).choose
private lemma pin_mem {h} (hl : Legal D h) (d v) : pin D hl d v ∈ D.view v := (realized D hl v (col D v d)).choose_spec.1
private lemma pin_val {h} (hl : Legal D h) (d v) : h (pin D hl d v) = col D v d := (realized D hl v (col D v d)).choose_spec.2
private lemma eq_pin {h} (hl : Legal D h) {p d v} (hm : p ∈ D.view v) (hc : h p = col D v d) : p = pin D hl d v := hl v hm (pin_mem D hl d v) (hc.trans (pin_val D hl d v).symm)
private lemma pin_inj {h} (hl : Legal D h) (d) : Injective (pin D hl d) := by
  intro v w eq
  let p := pin D hl d v
  have hv : p ∈ D.view v := pin_mem D hl d v
  have hw : p ∈ D.view w := by change pin D hl d v ∈ D.view w; rw [eq]; exact pin_mem D hl d w
  by_cases he : ∃ i, D.port i = p
  · obtain ⟨i,hi⟩ := he; rw [←hi,D.portAt] at hv hw; exact hv.trans hw.symm
  · obtain ⟨s,t,hs,hh⟩ := D.interior p (by simpa using he)
    have heq : col D v d = col D w d := (pin_val D hl d v).symm.trans ((congrArg h eq).trans (pin_val D hl d w))
    by_contra hn
    have hne : D.shore v ≠ D.shore w := by rcases (hh v).1 hv with h|h <;> rcases (hh w).1 hw with j|j <;> grind
    have := (col_inj D w) (heq.symm.trans (col_opp D v w hne d))
    cases d <;> contradiction
private lemma port_role {h g} (hf : fits D h g) (i d) : D.port i ∈ Set.range (pin D hf.1 d) ↔ d = g i := by
  constructor
  · rintro ⟨v,hv⟩
    have hm := pin_mem D hf.1 d v
    rw [hv,D.portAt] at hm
    subst v
    exact col_inj D _ ((pin_val D hf.1 d _).symm.trans ((congrArg h hv).trans (hf.2 i)))
  · rintro rfl; exact ⟨D.site i,(eq_pin D hf.1 ((D.portAt i _).2 rfl) (hf.2 i)).symm⟩
private lemma ends_port {h} (hl : Legal D h) {p} (he : EndPt (pin D hl true) (pin D hl false) p) : ∃ i, D.port i = p := by
  by_contra! hn
  obtain ⟨s,t,hst,hh⟩ := D.interior p hn
  have both (d : Bool) (hmem : p ∈ Set.range (pin D hl d)) : p ∈ Set.range (pin D hl (!d)) := by
    obtain ⟨v,hv⟩ := hmem
    have hm := pin_mem D hl d v; rw [hv] at hm
    have hc := pin_val D hl d v; rw [hv] at hc
    rcases (hh v).1 hm with hh'|hh' <;> subst v
    · exact ⟨t,(eq_pin D hl ((hh t).2 (Or.inr rfl)) (hc.trans (col_opp D s t hst d))).symm⟩
    · exact ⟨s,(eq_pin D hl ((hh s).2 (Or.inl rfl)) (hc.trans (col_opp D t s hst.symm d))).symm⟩
  rcases he with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact hb (both true ha)
  · exact hb (both false ha)

end PEqualNP.Outside.L_meta_61202

namespace PEqualNP.Outside.L_meta_61202
open Function Relation Finset Classical
variable {q n c m : Nat} (D : Net q n c m)
private def link (h : Fin c → Fin q) (x y : Fin c) := ∃ v, x ∈ D.view v ∧ y ∈ D.view v ∧ active D h x ∧ active D h y
private abbrev same (h : Fin c → Fin q) := EqvGen (link D h)
private lemma pin_active {h} (hl : Legal D h) (d v) : active D h (pin D hl d v) := by
  simp only [active,pin_val,col]; split <;> simp
private lemma same_wired {h} (hl : Legal D h) (d : Bool) {x y} : same D h x y ↔ wired (pin D hl d) (pin D hl (!d)) x y := by
  constructor
  · intro hw
    induction hw with
    | rel x y hlk =>
      obtain ⟨v,hx,hy,ax,ay⟩ := hlk
      obtain ⟨dx,hx'⟩ := col_ex D h x ax v
      obtain ⟨dy,hy'⟩ := col_ex D h y ay v
      rw [eq_pin D hl hx hx',eq_pin D hl hy hy']
      have hxy : wired (pin D hl d) (pin D hl (!d)) (pin D hl d v) (pin D hl (!d) v) := .rel _ _ ⟨v,rfl,rfl⟩
      cases d <;> cases dx <;> cases dy <;> first | exact .refl _ | exact hxy | exact .symm _ _ hxy
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ik => exact .trans _ _ _ ih ik
  · intro hw
    induction hw with
    | rel x y hlk => obtain ⟨v,rfl,rfl⟩ := hlk; exact .rel _ _ ⟨v,pin_mem D hl _ _,pin_mem D hl _ _,pin_active D hl _ _,pin_active D hl _ _⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ik => exact .trans _ _ _ ih ik
private lemma mate_spec {h g} (hf : fits D h g) (i : Fin n) :
  ∃ j, same D h (D.port i) (D.port j) ∧ g i ≠ g j ∧ ∀ l, same D h (D.port i) (D.port l) → l = i ∨ l = j := by
  let d := g i
  have ⟨p,hb,ha,hw,all⟩ := source_path (pin D hf.1 d) (pin D hf.1 (!d)) (pin_inj D hf.1 _) (pin_inj D hf.1 _) (D.port i) ((port_role D hf i d).2 rfl) (by rw [port_role D hf]; cases h : g i <;> simp [d,h])
  have he : EndPt (pin D hf.1 true) (pin D hf.1 false) p := by cases hd : d <;> rw [hd] at ha hb <;> first | exact .inl ⟨hb,ha⟩ | exact .inr ⟨hb,ha⟩
  obtain ⟨j,rfl⟩ := ends_port D hf.1 he
  refine ⟨j,(same_wired D hf.1 d).2 hw,fun eq => ha ((port_role D hf j d).2 eq),?_⟩
  intro l hl
  have he' : EndPt (pin D hf.1 d) (pin D hf.1 (!d)) (D.port l) := by
    simp only [EndPt,port_role D hf]; cases d <;> cases g l <;> decide
  exact (all _ ((same_wired D hf.1 d).1 hl) he').imp (fun e => D.portInj e) (fun e => D.portInj e)
private noncomputable def mate {h g} (hf : fits D h g) (i : Fin n) := (mate_spec D hf i).choose
private lemma mate_props {h g} (hf : fits D h g) (i : Fin n) :
    same D h (D.port i) (D.port (mate D hf i)) ∧ g i ≠ g (mate D hf i) ∧ ∀ l, same D h (D.port i) (D.port l) → l = i ∨ l = mate D hf i := (mate_spec D hf i).choose_spec
private lemma mate_ne {h g} (hf : fits D h g) (i : Fin n) : mate D hf i ≠ i := fun e => (mate_props D hf i).2.1 (congrArg g e.symm)
private lemma mate_inv {h g} (hf : fits D h g) (i : Fin n) : mate D hf (mate D hf i) = i := by
  have hh := (mate_props D hf (mate D hf i)).2.2 i (.symm _ _ (mate_props D hf i).1)
  exact (hh.resolve_left (mate_ne D hf i).symm).symm
end PEqualNP.Outside.L_meta_61202

namespace PEqualNP.Outside.L_meta_61202
open Function Relation Finset Classical
variable {q n c m : Nat} (D : Net q n c m)
private def touching (v w : Fin m) := ∃ p, p ∈ D.view v ∧ p ∈ D.view w
private def connected (X : Finset (Fin m)) := ∀ A : Finset (Fin m), A ⊆ X → A.Nonempty → (X \ A).Nonempty → ∃ v ∈ A, ∃ w ∈ X \ A, touching D v w
private def planar := ∀ i j k l : Fin n, i < j → j < k → k < l → ∀ X Y, connected D X → connected D Y → D.site i ∈ X → D.site k ∈ X → D.site j ∈ Y → D.site l ∈ Y → ¬ Disjoint X Y
private noncomputable def sites (h : Fin c → Fin q) (p : Fin c) := univ.filter (fun v => ∃ x ∈ D.view v, active D h x ∧ same D h p x)
private lemma sites_mem {h p v} : v ∈ sites D h p ↔ ∃ x ∈ D.view v, active D h x ∧ same D h p x := by simp [sites]
private lemma at_site {h p v x} (hv : v ∈ sites D h p) (hx : x ∈ D.view v) (ha : active D h x) : same D h p x := by
  obtain ⟨y,hy,ay,he⟩ := (sites_mem D).1 hv
  exact .trans _ _ _ he (.rel _ _ ⟨v,hy,hx,ay,ha⟩)
private lemma site_conn (h : Fin c → Fin q) (p : Fin c) : connected D (sites D h p) := by
  intro A hsub hn hc
  by_contra no
  let marked := fun x => ∃ u ∈ A, x ∈ D.view u ∧ active D h x
  have move {x y} (hl : link D h x y) (hx : marked x) : marked y := by
    obtain ⟨v,hm,hy,ax,ay⟩ := hl
    obtain ⟨u,hu,hum,_⟩ := hx
    have hv := (sites_mem D).2 ⟨x,hm,ax,at_site D (hsub hu) hum ax⟩
    have va : v ∈ A := by by_contra ha; exact no ⟨u,hu,v,mem_sdiff.mpr ⟨hv,ha⟩,x,hum,hm⟩
    exact ⟨v,va,hy,ay⟩
  have keep {x y} (hl : same D h x y) : marked x ↔ marked y := by
    induction hl with
    | rel x y hl => obtain ⟨v,hx,hy,ax,ay⟩ := hl; exact ⟨move ⟨v,hx,hy,ax,ay⟩,move ⟨v,hy,hx,ay,ax⟩⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ik => exact ih.trans ik
  obtain ⟨u,hu⟩ := hn
  obtain ⟨v,hv⟩ := hc
  obtain ⟨x,hx,ax,px⟩ := (sites_mem D).1 (hsub hu)
  obtain ⟨y,hy,ay,py⟩ := (sites_mem D).1 (mem_sdiff.mp hv).1
  obtain ⟨w,hw,hy',_⟩ := (keep py).1 ((keep px).2 ⟨u,hu,hx,ax⟩)
  exact no ⟨w,hw,v,hv,y,hy',hy⟩
private lemma port_active {h g} (hf : fits D h g) (i) : active D h (D.port i) := by
  simp only [active,hf.2,col]; split <;> simp
private lemma mate_nc {h g} (hf : fits D h g) (hp : planar D) {i j : Fin n} (hij : i < j) (hj : j < mate D hf i) : ¬ mate D hf i < mate D hf j := by
  intro hcross
  let X := sites D h (D.port i)
  let Y := sites D h (D.port j)
  have memSite (s t : Fin n) (hw : same D h (D.port s) (D.port t)) : D.site t ∈ sites D h (D.port s) :=
    (sites_mem D).2 ⟨D.port t,(D.portAt t _).2 rfl,port_active D hf t,hw⟩
  have hd := hp i j _ _ hij hj hcross X Y (site_conn D _ _) (site_conn D _ _) (memSite i i (.refl _)) (memSite i _ (mate_props D hf i).1) (memSite j j (.refl _)) (memSite j _ (mate_props D hf j).1)
  apply hd
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨x,hx,ax,px⟩ := (sites_mem D).1 hv
  have eq := (mate_props D hf i).2.2 j (.trans _ _ _ px (.symm _ _ (at_site D hw hx ax)))
  rcases eq with e|e <;> omega
private noncomputable def matching (hp : planar D) {h g} (hf : fits D h g) : Pairing n :=
  ⟨mate D hf,fun i => ⟨mate_inv D hf i,mate_ne D hf i⟩,fun _ _ => mate_nc D hf hp⟩
private lemma compatible (hp : planar D) {h g} (hf : fits D h g) : comp g (matching D hp hf) := fun i => (mate_props D hf i).2.1
end PEqualNP.Outside.L_meta_61202

namespace PEqualNP.Outside.L_meta_61202
open Function Relation Finset Classical
variable {q n c m : Nat} (D : Net q n c m)
private def flag (h : Fin c → Fin q) (g g' : Fin n → Bool) (x : Fin c) := ∃ i, same D h x (D.port i) ∧ g i ≠ g' i
private noncomputable def twist (h : Fin c → Fin q) (g g' : Fin n → Bool) (x : Fin c) := if flag D h g g' x then Equiv.swap D.a D.b (h x) else h x
private lemma static {h g g' x} (hx : ¬ active D h x) : twist D h g g' x = h x := by
  have ha : h x ≠ D.a := fun e => hx (Or.inl e)
  have hb : h x ≠ D.b := fun e => hx (Or.inr e)
  simp [twist,Equiv.swap_apply_of_ne_of_ne ha hb]
private lemma active_twist (h g g' x) : active D (twist D h g g') x ↔ active D h x := by
  by_cases ha : active D h x
  · refine iff_of_true ?_ ha
    rcases ha with e|e <;> by_cases hf : flag D h g g' x <;> simp [active,twist,e,hf]
  · simpa only [active,static D ha]
private lemma same_twist (h g g') : same D (twist D h g g') = same D h := by
  have hh : link D (twist D h g g') = link D h := by funext x y; simp [link,active_twist]
  rw [same,same,hh]
private lemma flag_eq {h g g' x y} (hw : same D h x y) : flag D h g g' x ↔ flag D h g g' y := by
  constructor
  · rintro ⟨i,hi,he⟩; exact ⟨i,.trans _ _ _ (.symm _ _ hw) hi,he⟩
  · rintro ⟨i,hi,he⟩; exact ⟨i,.trans _ _ _ hw hi,he⟩
private lemma undo (h g g') : twist D (twist D h g g') g' g = h := by
  funext x
  have he : flag D (twist D h g g') g' g x ↔ flag D h g g' x := by simp only [flag,same_twist,ne_comm (a := g' _)]
  simp only [twist,he]; split <;> simp
private lemma legal_twist {h} (hl : Legal D h) (g g') : Legal D (twist D h g g') := by
  intro v x hx y hy he
  by_cases ax : active D h x
  · have ay : active D h y := (active_twist D _ g g' y).1 (by unfold active; rw [←he]; exact (active_twist D _ g g' x).2 ax)
    have hf := flag_eq (g := g) (g' := g') D (EqvGen.rel x y (show link D h x y from ⟨v,hx,hy,ax,ay⟩))
    unfold twist at he; simp only [hf] at he
    split at he
    · exact hl v hx hy ((Equiv.swap D.a D.b).injective he)
    · exact hl v hx hy he
  · have ay : ¬ active D h y := fun ay => ax ((active_twist D _ g g' x).1 (by unfold active; rw [he]; exact (active_twist D _ g g' y).2 ay))
    rw [static D ax,static D ay] at he
    exact hl v hx hy he
private lemma twist_fits (hp : planar D) {h g} (hf : fits D h g) {g'} (hc : comp g' (matching D hp hf)) : fits D (twist D h g g') g' := by
  refine ⟨legal_twist D hf.1 _ _,?_⟩
  intro i
  have he : flag D h g g' (D.port i) ↔ g i ≠ g' i := by
    constructor
    · rintro ⟨j,hw,hn⟩
      rcases (mate_props D hf i).2.2 _ hw with rfl|rfl
      · exact hn
      · have hb := hc i; change g' i ≠ g' (mate D hf i) at hb
        have ha := (mate_props D hf i).2.1
        have small : ∀ a b c e : Bool, a ≠ b → c ≠ e → b ≠ e → a ≠ c := by decide
        exact small _ _ _ _ ha hb hn
    · exact fun hn => ⟨i,.refl _,hn⟩
  simp only [twist,he,hf.2,col]; cases g i <;> cases g' i <;> cases D.shore (D.site i) <;> simp
private lemma twist_matching (hp : planar D) {h g} (hf : fits D h g) {g'} (hc : comp g' (matching D hp hf)) : matching D hp (twist_fits D hp hf hc) = matching D hp hf := by
  apply Subtype.ext; funext i
  let ht := twist_fits D hp hf hc
  have he := (mate_props D ht i).1
  rw [same_twist] at he
  exact ((mate_props D hf i).2.2 _ he).resolve_left (mate_ne D ht i)
private def prodWeight (w : Fin c → Fin q → Nat) (h : Fin c → Fin q) := ∏ x, w x (h x)
private lemma twist_weight (w : Fin c → Fin q → Nat) (hw : ∀ p, w p D.a = w p D.b) (h g g') : prodWeight w (twist D h g g') = prodWeight w h := by
  apply Finset.prod_congr rfl; intro x _
  by_cases ha : active D h x
  · rcases ha with e|e <;> simp only [twist,e] <;> split <;> simp [hw]
  · rw [static D ha]
end PEqualNP.Outside.L_meta_61202

namespace PEqualNP.Outside.L_meta_61202
open Finset Classical
variable {q n c m : Nat} (D : Net q n c m) (hp : planar D)
private def tag (g : Fin n → Bool) (f : Pairing n) (h : Fin c → Fin q) := ∃ hf : fits D h g, matching D hp hf = f
private noncomputable def fiber (g : Fin n → Bool) (f : Pairing n) := univ.filter (tag D hp g f)
private lemma fiber_mem {g f h} : h ∈ fiber D hp g f ↔ tag D hp g f h := by simp [fiber]
private lemma reorient {g g' f h} (hh : h ∈ fiber D hp g f) (hc : comp g' f) : twist D h g g' ∈ fiber D hp g' f := by
  obtain ⟨hf,rfl⟩ := (fiber_mem D hp).1 hh
  exact (fiber_mem D hp).2 ⟨twist_fits D hp hf hc,twist_matching D hp hf hc⟩
private noncomputable def mass (w : Fin c → Fin q → Nat) (g f) := ∑ h ∈ fiber D hp g f, prodWeight w h
private noncomputable def total (w : Fin c → Fin q → Nat) (g) := ∑ h ∈ univ.filter (fun h => fits D h g), prodWeight w h
private lemma mass_row (w : Fin c → Fin q → Nat) (hw : ∀ p, w p D.a = w p D.b) (g f) : mass D hp w g f = if comp g f then mass D hp w (opn f) f else 0 := by
  split
  · rename_i hc
    exact sum_bij' (fun h _ => twist D h g (opn f)) (fun h _ => twist D h (opn f) g)
      (fun _ hh => reorient D hp hh (selfComp f)) (fun _ hh => reorient D hp hh hc)
      (fun _ _ => undo D _ _ _) (fun _ _ => undo D _ _ _) (fun h _ => (twist_weight D w hw h _ _).symm)
  · rename_i hn
    apply sum_eq_zero; intro h hh
    obtain ⟨hf,rfl⟩ := (fiber_mem D hp).1 hh
    exact (hn (compatible D hp hf)).elim
private lemma split_mass (w : Fin c → Fin q → Nat) (g) : total D w g = ∑ f, mass D hp w g f := by
  simp only [total,mass,fiber,sum_filter]; rw [sum_comm]; apply sum_congr rfl
  intro h _
  by_cases hh : fits D h g
  · have eq (f : Pairing n) : tag D hp g f h ↔ matching D hp hh = f := ⟨fun ⟨_,e⟩ => e,fun e => ⟨hh,e⟩⟩
    simp [hh,eq]
  · have no (f : Pairing n) : ¬ tag D hp g f h := fun ⟨hf,_⟩ => hh hf
    simp [hh,no]
include hp in
private theorem finish (w : Fin c → Fin q → Nat) (hw : ∀ p, w p D.a = w p D.b) : ∃ W : Pairing n → Nat,
    (∀ g, total D w g = ∑ f, if comp g f then W f else 0) ∧ ∀ Z : Pairing n → Int,
    (∀ t, (total D w (opn t) : Int) = ∑ f, if comp (opn t) f then Z f else 0) → ∀ f, Z f = (W f : Int) := by
  let W := fun f => mass D hp w (opn f) f
  have rows (g) : total D w g = ∑ f, if comp g f then W f else 0 := (split_mass D hp w g).trans (sum_congr rfl (fun f _ => mass_row D hp w hw g f))
  refine ⟨W,rows,?_⟩
  intro Z hz; apply recover; intro t; rw [←hz,rows]; push_cast; rfl
end PEqualNP.Outside.L_meta_61202


theorem PEqualNP.Outside.L_meta_61202 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ q k c m : Nat, 2 ≤ q →
  let I := Fin (2*k)
  let P := Fin c
  let V := Fin m
  let N := Fin q
  ∀ (view : V → Finset P) (port : I → P) (site : I → V) (shore : V → Bool),
    Function.Injective port → (∀ v, (view v).card = q) →
    (∀ u v, port u ∈ view v ↔ v = site u) →
    (∀ p : P, (∀ u, port u ≠ p) →
      ∃ v w : V, shore v ≠ shore w ∧ ∀ t, p ∈ view t ↔ t = v ∨ t = w) →
    let adj := fun v w : V => ∃ p, p ∈ view v ∧ p ∈ view w
    let conn := fun X : Finset V => ∀ A : Finset V, A ⊆ X → A.Nonempty →
      (X \ A).Nonempty → ∃ v ∈ A, ∃ w ∈ X \ A, adj v w
    (∀ i j h l : I, i < j → j < h → h < l → ∀ X Y : Finset V,
      conn X → conn Y → site i ∈ X → site h ∈ X → site j ∈ Y → site l ∈ Y →
      ¬ Disjoint X Y) →
    ∀ (a b : N) (weight : P → N → Nat), a ≠ b → (∀ p, weight p a = weight p b) →
    let M := {f : I → I // (∀ i, f (f i) = i ∧ f i ≠ i) ∧
      ∀ i j, i < j → j < f i → ¬ f i < f j}
    let ok := fun (g : I → Bool) (f : M) => ∀ i, g i ≠ g (f.val i)
    let opening := fun (f : M) (i : I) => decide (i < f.val i)
    let count := fun g : I → Bool =>
      ∑ h ∈ Finset.univ.filter (fun h : P → N =>
        (∀ v, Set.InjOn h (↑(view v) : Set P)) ∧
        ∀ i, h (port i) = if g i = shore (site i) then a else b),
        ∏ p : P, weight p (h p)
    ∃ W : M → Nat,
      (∀ g, count g = ∑ f : M, if ok g f then W f else 0) ∧
      ∀ Z : M → Int, (∀ t : M, (count (opening t) : Int) =
        ∑ f : M, if ok (opening t) f then Z f else 0) → ∀ f, Z f = (W f : Int)) := by
  classical
  dsimp only
  intro q k c m _ view port site shore hinj hsize hat hinter hplan a b w hab hw
  let D : PEqualNP.Outside.L_meta_61202.Net q (2*k) c m := ⟨view,port,site,shore,hinj,hsize,hat,hinter,a,b,hab⟩
  have hp : PEqualNP.Outside.L_meta_61202.planar D := by
    unfold PEqualNP.Outside.L_meta_61202.planar PEqualNP.Outside.L_meta_61202.connected PEqualNP.Outside.L_meta_61202.touching
    dsimp only [D]
    simpa only [Finset.Nonempty,Finset.mem_sdiff] using hplan
  have ans := PEqualNP.Outside.L_meta_61202.finish D hp w hw
  unfold PEqualNP.Outside.L_meta_61202.total PEqualNP.Outside.L_meta_61202.prodWeight PEqualNP.Outside.L_meta_61202.fits PEqualNP.Outside.L_meta_61202.col PEqualNP.Outside.L_meta_61202.comp PEqualNP.Outside.L_meta_61202.opn at ans
  dsimp only [D] at ans
  convert! ans using 80 <;> first | apply Subsingleton.elim | congr!
