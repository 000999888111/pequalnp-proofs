import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_707_aux

open Finset

abbrev Adj (V : Type) := V→V→Bool
def Edge {V : Type} (E : Adj V) (u v : V) := E u v=true
def Simple {V : Type} (E : Adj V) := (∀ v,E v v=false) ∧ ∀ u v,E u v=E v u
def Colouring {V : Type} (E : Adj V) (P : Finset V) :=
  ∃ c : V→Fin 3,∀ u∈P,∀ v∈P,Edge E u v → c u≠c v

def Independent {V : Type} (E : Adj V) (t : V→Fin 4) :=
  ∀ u v,t u=t v → ¬Edge E u v

structure Shape {V : Type} (E : Adj V) (t : V→Fin 4) : Prop where
  ind : Independent E t
  ab : ∀ u v,t u=0 → t v=1 → Edge E u v
  cd : ∀ u v,t u=2 → t v=3 → Edge E u v
  bmajor : ∀ b d,t b=1 → t d=3 → Edge E b d → ∃ c,t c=2 ∧ Edge E b c
  dmajor : ∀ b d,t b=1 → t d=3 → Edge E b d → ∃ a,t a=0 ∧ Edge E a d
  cmajor : ∀ b c,t b=1 → t c=2 → Edge E b c → ∃ a,t a=0 ∧ Edge E a c
  amajor : ∀ a d,t a=0 → t d=3 → Edge E a d → ∃ c,t c=2 ∧ Edge E a c

def Hit {V : Type} (E : Adj V) (t : V→Fin 4) (P : Finset V) (i : Fin 4) (u : V) :=
  ∃ v∈P,t v=i ∧ Edge E u v

def Path {V : Type} (E : Adj V) (t : V→Fin 4) (P : Finset V) (i j k l : Fin 4) :=
  ∃ u∈P,∃ v∈P,∃ w∈P,∃ z∈P,
    t u=i ∧ t v=j ∧ t w=k ∧ t z=l ∧ Edge E u v ∧ Edge E v w ∧ Edge E w z

theorem edgeSym {V : Type} {E : Adj V} (s : Simple E) {u v : V} (h : Edge E u v) : Edge E v u :=
  (s.2 u v).symm.trans h

theorem four (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by fin_cases i <;> decide

theorem colourNoBD {V : Type} {E : Adj V} (s : Simple E) {t : V→Fin 4} (di : Independent E t)
    {P : Finset V} (no : ∀ u∈P,∀ v∈P,t u=1 → t v=3 → ¬Edge E u v) : Colouring E P := by
  let c (v : V) : Fin 3 := if t v=0 then 1 else if t v=2 then 2 else 0
  refine ⟨c,?_⟩
  intro u hu v hv e he
  rcases four (t u) with a|a|a|a <;> rcases four (t v) with b|b|b|b
  all_goals first
    | exact di u v (a.trans b.symm) e
    | exact no u hu v hv a b e
    | exact no v hv u hu b a (edgeSym s e)
    | simp [c,a,b] at he

set_option maxHeartbeats 1500000 in
theorem colourNoPath {V : Type} {E : Adj V} (s : Simple E) {t : V→Fin 4} (di : Independent E t)
    {P : Finset V} (no : ¬Path E t P 3 1 2 0) : Colouring E P := by
  classical
  let c (v : V) : Fin 3 :=
    if t v=0 then 0 else if t v=3 then 1 else
    if t v=1 then (if Hit E t P 3 v then 2 else 1) else (if Hit E t P 0 v then 2 else 0)
  have c0 {v : V} (h : t v=0) : c v=0 := by simp [c,h]
  have c3 {v : V} (h : t v=3) : c v=1 := by simp [c,h]
  have c1 {v : V} (h : t v=1) : c v=(if Hit E t P 3 v then 2 else 1) := by simp [c,h]
  have c2 {v : V} (h : t v=2) : c v=(if Hit E t P 0 v then 2 else 0) := by simp [c,h]
  refine ⟨c,?_⟩
  intro u hu v hv e
  wlog le : t u≤t v generalizing u v
  · exact (this v hv u hu (edgeSym s e) (le_of_not_ge le)).symm
  intro eq
  rcases four (t u) with a|a|a|a <;> rcases four (t v) with b|b|b|b
  all_goals try exact di u v (a.trans b.symm) e
  all_goals try (exfalso; exact (by rw [a,b]; decide : ¬t u≤t v) le)
  · rw [c0 a,c1 b] at eq
    split at eq <;> simp at eq
  · have h : Hit E t P 0 v := ⟨u,hu,a,edgeSym s e⟩
    simp [c0 a,c2 b,h] at eq
  · simp [c0 a,c3 b] at eq
  · rw [c1 a,c2 b] at eq
    by_cases h : Hit E t P 3 u <;> by_cases k : Hit E t P 0 v
    · obtain ⟨x,hx,xt,ex⟩ := h
      obtain ⟨y,hy,yt,ey⟩ := k
      exact no ⟨x,hx,u,hu,v,hv,y,hy,xt,a,b,yt,edgeSym s ex,e,ey⟩
    all_goals simp [h,k] at eq
  · have h : Hit E t P 3 u := ⟨v,hv,b,e⟩
    simp [c1 a,c3 b,h] at eq
  · rw [c2 a,c3 b] at eq
    split at eq <;> simp at eq

def swapL : Fin 4 ≃ Fin 4 := Equiv.swap 0 1
def swapR : Fin 4 ≃ Fin 4 := Equiv.swap 2 3

theorem relabelColour {V : Type} {E : Adj V} (s : Simple E) {t : V→Fin 4} (di : Independent E t)
    {P : Finset V} (e : Fin 4 ≃ Fin 4) (no : ¬Path E t P (e 3) (e 1) (e 2) (e 0)) :
    Colouring E P := by
  apply colourNoPath s (t := fun v => e.symm (t v))
  · intro u v eq
    exact di u v (e.symm.injective eq)
  · rintro ⟨u,hu,v,hv,w,hw,z,hz,tu,tv,tw,tz,a,b,c⟩
    exact no ⟨u,hu,v,hv,w,hw,z,hz,e.symm_apply_eq.mp tu,e.symm_apply_eq.mp tv,
      e.symm_apply_eq.mp tw,e.symm_apply_eq.mp tz,a,b,c⟩

theorem colourNoLast {V : Type} {E : Adj V} (s : Simple E) {t : V→Fin 4} (di : Independent E t)
    {P : Finset V} (no : ¬Path E t P 3 0 2 1) : Colouring E P :=
  relabelColour s di swapL (by simpa [swapL,Equiv.swap_apply_def] using no)

theorem colourNoOther {V : Type} {E : Adj V} (s : Simple E) {t : V→Fin 4} (di : Independent E t)
    {P : Finset V} (no : ¬Path E t P 2 0 3 1) : Colouring E P :=
  relabelColour s di (swapL.trans swapR) (by simpa [swapL,swapR,Equiv.swap_apply_def] using no)

theorem three {a b c d : Fin 3} (ab : a≠b) (ca : c≠a) (cb : c≠b) (da : d≠a) (db : d≠b) : c=d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all

theorem monoEither {V : Type} {E : Adj V} {P : Finset V} {c : V→Fin 3} {t : V→Fin 4}
    (proper : ∀ u∈P,∀ v∈P,Edge E u v → c u≠c v)
    {i j : Fin 4} (complete : ∀ u v,t u=i → t v=j → Edge E u v) :
    (∀ a∈P,∀ b∈P,t a=i → t b=i → c a=c b) ∨ (∀ a∈P,∀ b∈P,t a=j → t b=j → c a=c b) := by
  classical
  by_cases h : ∀ a∈P,∀ b∈P,t a=i → t b=i → c a=c b
  · exact .inl h
  · push Not at h
    obtain ⟨u,hu,v,hv,ui,vi,d⟩ := h
    exact .inr (fun a ha b hb aj bj => three d
      (proper u hu a ha (complete u a ui aj)).symm (proper v hv a ha (complete v a vi aj)).symm
      (proper u hu b hb (complete u b ui bj)).symm (proper v hv b hb (complete v b vi bj)).symm)

theorem obstruction {V : Type} {E : Adj V} {t : V→Fin 4}
    (ab : ∀ u v,t u=0 → t v=1 → Edge E u v) (cd : ∀ u v,t u=2 → t v=3 → Edge E u v)
    {P : Finset V} {a b c d a' c' : V} (am : a∈P) (bm : b∈P) (cm : c∈P) (dm : d∈P)
    (a'm : a'∈P) (c'm : c'∈P) (ta : t a=0) (tb : t b=1) (tc : t c=2) (td : t d=3)
    (ta' : t a'=0) (tc' : t c'=2) (ac : Edge E a' c) (bc : Edge E b c) (bd : Edge E b d)
    (ad : Edge E a d) (ac' : Edge E a c') (last : Path E t P 3 0 2 1) : ¬Colouring E P := by
  rintro ⟨f,ok⟩
  have neBD := ok b bm d dm bd
  have neAD := ok a am d dm ad
  have neBC := ok b bm c cm bc
  have neAB := ok a am b bm (ab a b ta tb)
  have neCD := ok c cm d dm (cd c d tc td)
  have neAC := ok a' a'm c cm ac
  have neAC' := ok a am c' c'm ac'
  rcases monoEither ok ab with A|B <;> rcases monoEither ok cd with C|D
  · have aa := A a am a' a'm ta ta'
    have ab : f a≠f c := fun he => neAC (aa.symm.trans he)
    exact neBD (three ab neAB.symm neBC neAD.symm neCD.symm)
  · have neAB' : f a'≠f b := ok a' a'm b bm (ab a' b ta' tb)
    have neAD' : f a'≠f d := fun he => neAD ((A a am a' a'm ta ta').trans he)
    have e := three neBD neAB' neAD' neBC.symm neCD
    exact neAC e
  · have neC'A : f c'≠f a := neAC'.symm
    have neC'B : f c'≠f b := fun he => neBC (he.symm.trans (C c' c'm c cm tc' tc))
    have neC'D := ok c' c'm d dm (cd c' d tc' td)
    have vv := three neBD neAB neAD neC'B neC'D
    exact neC'A vv.symm
  · obtain ⟨d₂,hd₂,a₂,ha₂,c₂,hc₂,b₂,hb₂,td₂,ta₂,tc₂,tb₂,da₂,ac₂,cb₂⟩ := last
    have db := D d₂ hd₂ d dm td₂ td
    have bb := B b₂ hb₂ b bm tb₂ tb
    have a1 : f a₂≠f b := ok a₂ ha₂ b bm (ab a₂ b ta₂ tb)
    have a2 : f a₂≠f d := fun h => ok d₂ hd₂ a₂ ha₂ da₂ (db.trans h.symm)
    have c1 : f c₂≠f b := fun h => ok c₂ hc₂ b₂ hb₂ cb₂ (h.trans bb.symm)
    have c2 : f c₂≠f d := ok c₂ hc₂ d dm (cd c₂ d tc₂ td)
    exact ok a₂ ha₂ c₂ hc₂ ac₂ (three neBD a1 a2 c1 c2)

theorem smallTest {V : Type} [Fintype V] {E : Adj V} (s : Simple E) {t : V→Fin 4} (q : Shape E t) :
    (¬Colouring E univ) ↔ ∃ P : Finset V,P.card≤10 ∧ ¬Colouring E P := by
  classical
  constructor
  · intro non
    have withBD : ∃ b d,t b=1 ∧ t d=3 ∧ Edge E b d := by
      by_contra no
      exact non (colourNoBD s q.ind (fun u _ v _ h k e => no ⟨u,v,h,k,e⟩))
    have pa : Path E t univ 3 0 2 1 := by
      by_contra no
      exact non (colourNoLast s q.ind no)
    obtain ⟨b,d,tb,td,bd⟩ := withBD
    obtain ⟨c,tc,bc⟩ := q.bmajor b d tb td bd
    obtain ⟨a,ta,ad⟩ := q.dmajor b d tb td bd
    obtain ⟨a',ta',ac⟩ := q.cmajor b c tb tc bc
    obtain ⟨c',tc',ac'⟩ := q.amajor a d ta td ad
    obtain ⟨d₂,_,a₂,_,c₂,_,b₂,_,td₂,ta₂,tc₂,tb₂,da₂,ac₂,cb₂⟩ := pa
    let L := [a,b,c,d,a',c',d₂,a₂,c₂,b₂]
    let P := L.toFinset
    refine ⟨P,(List.toFinset_card_le L).trans (by rfl),?_⟩
    exact obstruction q.ab q.cd (by simp [P,L]) (by simp [P,L]) (by simp [P,L]) (by simp [P,L])
      (by simp [P,L]) (by simp [P,L]) ta tb tc td ta' tc' ac bc bd ad ac'
      ⟨d₂,by simp [P,L],a₂,by simp [P,L],c₂,by simp [P,L],b₂,by simp [P,L],
        td₂,ta₂,tc₂,tb₂,da₂,ac₂,cb₂⟩
  · rintro ⟨P,_,no⟩ ⟨c,cc⟩
    exact no ⟨c,fun u _ v _ => cc u (mem_univ _) v (mem_univ _)⟩

def cut {V : Type} (f : V→Bool) (v u : V) : Bool := decide (f v≠f u)
def agree {V : Type} (f g : V→Bool) (v : V) : Bool := decide (f v=g v)

def Err {V : Type} [Fintype V] (E : Adj V) (f : V→Bool) (v : V) : Finset V :=
  univ.filter (fun u => E v u≠cut f v u)

def Good {V : Type} [Fintype V] (E : Adj V) (f : V→Bool) :=
  ∀ v,4*(Err E f v).card≤Fintype.card V

def Two {V : Type} [Fintype V] (E : Adj V) :=
  ∃ f g,Good E f ∧ Good E g ∧ (∃ v,f v=g v) ∧ ∃ v,f v≠g v

theorem errMem {V : Type} [Fintype V] (E : Adj V) (f : V→Bool) (v u : V) :
    u∈Err E f v ↔ E v u≠cut f v u := by simp [Err]

theorem cutSame {V : Type} (f g : V→Bool) (v u : V) :
    cut f v u=cut g v u ↔ agree f g v=agree f g u := by
  cases a : f v <;> cases b : g v <;> cases c : f u <;> cases d : g u <;> simp [cut,agree,a,b,c,d]

theorem cutOpp {V : Type} (f g : V→Bool) {v u : V} (h : agree f g v≠agree f g u) :
    cut g v u= !(cut f v u) := by
  have n := fun he => h ((cutSame f g v u).mp he)
  cases a : cut f v u <;> cases b : cut g v u <;> simp_all

theorem boolNotEq {a b c : Bool} (h : a≠c) (k : b≠c) : a=b := by
  cases a <;> cases b <;> cases c <;> simp_all

set_option maxHeartbeats 1600000 in
theorem twoShape {V : Type} [Fintype V] {E : Adj V} (s : Simple E) (two : Two E) :
    ∃ t : V→Fin 4,Shape E t := by
  classical
  obtain ⟨f,g,F,G,⟨a,ha⟩,⟨b,hb⟩⟩ := two
  let d := Fintype.card V/4
  let ag := agree f g
  let H (z : Bool) : Finset V := univ.filter (fun u => ag u=z)
  let T (z z' : Bool) : Finset V := (H z).filter (fun u => f u=z')
  have A : ag a=true := by simp [ag,agree,ha]
  have B : ag b=false := by simp [ag,agree,hb]
  have ef (v : V) : (Err E f v).card≤d := by dsimp [d]; have hh := F v; omega
  have eg (v : V) : (Err E g v).card≤d := by dsimp [d]; have hh := G v; omega
  have hu (z : Bool) : ∀ u,u∈H z ↔ ag u=z := by intro u; simp [H]
  have tu (z z' : Bool) (u : V) : u∈T z z' ↔ ag u=z ∧ f u=z' := by simp [T,hu]
  have opp (v : V) : H (!(ag v))⊆Err E f v∪Err E g v := by
    intro u um
    have e := (hu _ u).mp um
    have h : ag v≠ag u := by rw [e]; cases ag v <;> decide
    rw [mem_union,errMem,errMem]
    by_contra no
    push Not at no
    exact h ((cutSame f g v u).mp (no.1.symm.trans no.2))
  have size (v : V) : (H (!(ag v))).card≤2*d := by
    have h := (card_le_card (opp v)).trans (card_union_le _ _)
    have ff := ef v
    have gg := eg v
    omega
  have hpart : H true ∪ H false=univ := by
    ext u
    simp only [mem_union,hu,mem_univ,iff_true]
    cases ag u <;> simp
  have hdis : Disjoint (H true) (H false) := by
    apply Finset.disjoint_left.mpr
    intro u h k
    exact (by decide : true≠false) (((hu _ u).mp h).symm.trans ((hu _ u).mp k))
  have hs : (H true).card+(H false).card=Fintype.card V := by
    rw [←card_union_of_disjoint hdis,hpart,card_univ]
  have lf : (H true).card≤2*d := by simpa [B] using size b
  have rf : (H false).card≤2*d := by simpa [A] using size a
  have up : 4*d≤Fintype.card V := by dsimp [d]; omega
  have exactH (z : Bool) : (H z).card=2*d := by cases z <;> omega
  have inside (v u : V) (eq : ag v=ag u) : E v u=cut f v u := by
    by_contra h
    have ff : u∈Err E f v := (errMem E f v u).mpr h
    have gg : u∈Err E g v := (errMem E g v u).mpr (fun he => h (he.trans ((cutSame f g v u).mpr eq).symm))
    have inter : u∈Err E f v∩Err E g v := mem_inter.mpr ⟨ff,gg⟩
    have n : 0<(Err E f v∩Err E g v).card := card_pos.mpr ⟨u,inter⟩
    have un := card_le_card (opp v)
    rw [exactH] at un
    have ca := card_union_add_card_inter (Err E f v) (Err E g v)
    have e := ef v
    have g' := eg v
    omega
  have tpart (z : Bool) : T z true∪T z false=H z := by
    ext u
    simp only [mem_union,tu,hu]
    cases h : f u <;> simp
  have tdis (z : Bool) : Disjoint (T z true) (T z false) := by
    apply Finset.disjoint_left.mpr
    intro u h k
    exact (by decide : true≠false) (((tu _ _ u).mp h).2.symm.trans ((tu _ _ u).mp k).2)
  have tsum (z : Bool) : (T z true).card+(T z false).card=2*d := by
    rw [←card_union_of_disjoint (tdis z),tpart,exactH]
  let M (z : Bool) := if (T z false).card≤(T z true).card then true else false
  have maj (z : Bool) : d≤(T z (M z)).card := by
    have he := tsum z
    unfold M
    split <;> omega
  have extension (v w : V) (op : ag v≠ag w) (mw : f w≠M (ag w)) (ee : Edge E v w) :
      ∃ u,ag u=ag w ∧ f u=M (ag w) ∧ Edge E v u := by
    by_contra no
    let R := T (ag w) (M (ag w))
    have wr : w∉R := fun h => mw ((tu _ _ _).mp h).2
    have big := maj (ag w)
    change d≤R.card at big
    have absent (u : V) (um : u∈R) : E v u=false := by
      obtain ⟨iu,fu⟩ := (tu _ _ _).mp um
      have ne : ¬Edge E v u := fun h => no ⟨u,iu,fu,h⟩
      cases h' : E v u
      · rfl
      · exact (ne h').elim
    have many (l : V→Bool) (lc : (Err E l v).card≤d) (cm : ∀ u∈R,cut l v u=true)
        (wm : cut l v w=false) : False := by
      have sub : insert w R⊆Err E l v := by
        intro u um
        apply (errMem E l v u).mpr
        rcases mem_insert.mp um with eq|ur
        · subst u
          rw [wm,show E v w=true from ee]; decide
        · rw [cm u ur,absent u ur]; decide
      have cr := card_le_card sub
      rw [card_insert_of_notMem wr] at cr
      omega
    by_cases vM : f v=M (ag w)
    · apply many g (eg v)
      · intro u uh
        obtain ⟨ag',f'⟩ := (tu _ _ _).mp uh
        have opp' : ag v≠ag u := fun h => op (h.trans ag')
        have z : cut f v u=false := by simp [cut,vM,f']
        simp [cutOpp f g opp',z]
      · have z : cut f v w=true := by simp [cut,vM,mw.symm]
        simp [cutOpp f g op,z]
    · apply many f (ef v)
      · intro u uh
        have fu := ((tu _ _ _).mp uh).2
        simp [cut,fu,vM]
      · have z := boolNotEq vM mw
        simp [cut,z]
  let t (v : V) : Fin 4 := if ag v=true then (if f v=M true then 0 else 1)
    else (if f v=M false then 2 else 3)
  have enc (v : V) : (t v=0 ↔ ag v=true ∧ f v=M true) ∧
      (t v=1 ↔ ag v=true ∧ f v≠M true) ∧ (t v=2 ↔ ag v=false ∧ f v=M false) ∧
      (t v=3 ↔ ag v=false ∧ f v≠M false) := by
    cases hh : ag v
    · by_cases e : f v=M false <;> simp [t,hh,e]
    · by_cases e : f v=M true <;> simp [t,hh,e]
  have t0 (v : V) := (enc v).1
  have t1 (v : V) := (enc v).2.1
  have t2 (v : V) := (enc v).2.2.1
  have t3 (v : V) := (enc v).2.2.2
  refine ⟨t,⟨?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro u v eq h
    have data : ag u=ag v ∧ f u=f v := by
      rcases four (t v) with e|e|e|e
      · obtain ⟨ua,uf⟩ := (t0 u).mp (eq.trans e)
        obtain ⟨va,vf⟩ := (t0 v).mp e
        exact ⟨ua.trans va.symm,uf.trans vf.symm⟩
      · obtain ⟨ua,uf⟩ := (t1 u).mp (eq.trans e)
        obtain ⟨va,vf⟩ := (t1 v).mp e
        exact ⟨ua.trans va.symm,boolNotEq uf vf⟩
      · obtain ⟨ua,uf⟩ := (t2 u).mp (eq.trans e)
        obtain ⟨va,vf⟩ := (t2 v).mp e
        exact ⟨ua.trans va.symm,uf.trans vf.symm⟩
      · obtain ⟨ua,uf⟩ := (t3 u).mp (eq.trans e)
        obtain ⟨va,vf⟩ := (t3 v).mp e
        exact ⟨ua.trans va.symm,boolNotEq uf vf⟩
    have hh := inside u v data.1
    rw [show E u v=true from h] at hh
    simp [cut,data.2] at hh
  · intro u v u0 v1
    obtain ⟨a,p⟩ := (t0 u).mp u0
    obtain ⟨b,q⟩ := (t1 v).mp v1
    change E u v=true
    rw [inside u v (a.trans b.symm)]
    simp [cut,p,q.symm]
  · intro u v u2 v3
    obtain ⟨a,p⟩ := (t2 u).mp u2
    obtain ⟨b,q⟩ := (t3 v).mp v3
    change E u v=true
    rw [inside u v (a.trans b.symm)]
    simp [cut,p,q.symm]
  · intro b d hb hd ed
    obtain ⟨bl,_⟩ := (t1 b).mp hb
    obtain ⟨dr,dm⟩ := (t3 d).mp hd
    obtain ⟨c,ca,cm,ec⟩ := extension b d (by simp [bl,dr]) (by simpa [dr] using dm) ed
    exact ⟨c,(t2 c).mpr ⟨ca.trans dr,by simpa [dr] using cm⟩,ec⟩
  · intro b d hb hd ed
    obtain ⟨bl,bm⟩ := (t1 b).mp hb
    obtain ⟨dr,_⟩ := (t3 d).mp hd
    obtain ⟨a,aa,am,ea⟩ := extension d b (by simp [bl,dr]) (by simpa [bl] using bm) (edgeSym s ed)
    exact ⟨a,(t0 a).mpr ⟨aa.trans bl,by simpa [bl] using am⟩,edgeSym s ea⟩
  · intro b c hb hc ed
    obtain ⟨bl,bm⟩ := (t1 b).mp hb
    obtain ⟨cr,_⟩ := (t2 c).mp hc
    obtain ⟨a,aa,am,ea⟩ := extension c b (by simp [bl,cr]) (by simpa [bl] using bm) (edgeSym s ed)
    exact ⟨a,(t0 a).mpr ⟨aa.trans bl,by simpa [bl] using am⟩,edgeSym s ea⟩
  · intro a d ha hd ed
    obtain ⟨al,_⟩ := (t0 a).mp ha
    obtain ⟨dr,dm⟩ := (t3 d).mp hd
    obtain ⟨c,ca,cm,ec⟩ := extension a d (by simp [al,dr]) (by simpa [dr] using dm) ed
    exact ⟨c,(t2 c).mpr ⟨ca.trans dr,by simpa [dr] using cm⟩,ec⟩

abbrev Base := Fin 32

def tag (v : Base) : Fin 4 :=
  if v.val<9 then 0 else if v.val<16 then 1 else if v.val<25 then 2 else 3

def left (v : Base) : Bool := decide (v.val<16)

def cross (u v : Base) : Bool :=
  decide ((u,v)∈([(0,25),(1,25),(9,25),(9,16),(9,17),(2,16),(3,16),(4,17),(5,17),(0,18),(0,19),(1,20),(1,21)] :
      List (Base × Base)) ∨
    (6≤u.val ∧ u.val≤8 ∧ 22≤v.val ∧ v.val≤24) ∨
    (26≤v.val ∧ u.val=6+(v.val-26)/2) ∨
    (10≤u.val ∧ u.val≤15 ∧ v.val=22+(u.val-10)/2))

def base : Adj Base := fun u v =>
  if left u=left v then decide (tag u≠tag v) else cross u v || cross v u

def firstCut (u : Base) : Bool := decide (tag u=1 ∨ tag u=3)
def nextCut (u : Base) : Bool := decide (tag u=1 ∨ tag u=2)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2000 in
theorem simpleBase : Simple base := by unfold Simple; decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2000 in
theorem baseInd : Independent base tag := by unfold Independent Edge; decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2000 in
theorem baseAB : ∀ u v,tag u=0 → tag v=1 → Edge base u v := by unfold Edge; decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2000 in
theorem baseCD : ∀ u v,tag u=2 → tag v=3 → Edge base u v := by unfold Edge; decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2000 in
theorem goodBase : Good base firstCut ∧ Good base nextCut := by unfold Good; decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2000 in
theorem baseBD : ∀ b d,tag b=1 → tag d=3 → Edge base b d → b=9 ∧ d=25 := by
  unfold Edge
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2000 in
theorem baseTurnA : ∀ c a,tag c=2 → tag a=0 → Edge base 9 c → Edge base c a →
    (16≤c.val ∧ c.val≤17) ∧ (2≤a.val ∧ a.val≤5) := by unfold Edge; decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2000 in
theorem baseTurnC : ∀ c a,tag c=2 → tag a=0 → Edge base c a → Edge base a 25 →
    a.val≤1 ∧ 18≤c.val ∧ c.val≤21 := by unfold Edge; decide +kernel

def coreA (a : Base) := 6≤a.val ∧ a.val≤8
def coreC (c : Base) := 22≤c.val ∧ c.val≤24

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2000 in
theorem baseEntrance : ∀ d a,tag d=3 → tag a=0 → Edge base d a →
    (a=0 ∨ a=1 ∨ coreA a) ∧ (coreA a → 26≤d.val) := by
  unfold Edge coreA
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2000 in
theorem baseExit : ∀ c b,tag c=2 → tag b=1 → Edge base c b →
    (c=16 ∨ c=17 ∨ coreC c) ∧ (coreC c → 10≤b.val ∧ b.val≤15) := by
  unfold Edge coreC
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2000 in
theorem baseInterior : ∀ a c,(a=0 ∨ a=1 ∨ coreA a) → (c=16 ∨ c=17 ∨ coreC c) →
    Edge base a c → coreA a ∧ coreC c := by unfold Edge coreA coreC; decide +kernel

theorem uncolourBase : ¬Colouring base univ := by
  have pa : Path base tag univ 3 0 2 1 := ⟨26,mem_univ _,6,mem_univ _,22,mem_univ _,10,mem_univ _,
    by decide,by decide,by decide,by decide,by unfold Edge; decide,by unfold Edge; decide,by unfold Edge; decide⟩
  exact obstruction (t := tag) baseAB baseCD (a := 0) (b := 9) (c := 16) (d := 25) (a' := 2) (c' := 18)
    (mem_univ _) (mem_univ _) (mem_univ _) (mem_univ _) (mem_univ _) (mem_univ _)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold Edge; decide) (by unfold Edge; decide) (by unfold Edge; decide)
    (by unfold Edge; decide) (by unfold Edge; decide) pa

theorem needTen {P : Finset Base} (pa : Path base tag P 3 1 2 0)
    (pb : Path base tag P 2 0 3 1) (px : Path base tag P 3 0 2 1) : 10≤P.card := by
  obtain ⟨d,hd,b,hb,c,hc,a,ha,td,tb,tc,ta,db,bc,ca⟩ := pa
  obtain ⟨rfl,rfl⟩ := baseBD b d tb td (edgeSym simpleBase db)
  obtain ⟨⟨cl,cu⟩,al,au⟩ := baseTurnA c a tc ta bc ca
  obtain ⟨c',hc',a',ha',d',hd',b',hb',tc',ta',td',tb',c'a',a'd',d'b'⟩ := pb
  obtain ⟨rfl,rfl⟩ := baseBD b' d' tb' td' (edgeSym simpleBase d'b')
  obtain ⟨a'u,c'l,c'u⟩ := baseTurnC c' a' tc' ta' c'a' a'd'
  obtain ⟨d₂,hd₂,a₂,ha₂,c₂,hc₂,b₂,hb₂,td₂,ta₂,tc₂,tb₂,da₂,ac₂,cb₂⟩ := px
  have l := baseEntrance d₂ a₂ td₂ ta₂ da₂
  have r := baseExit c₂ b₂ tc₂ tb₂ cb₂
  obtain ⟨⟨al₂,au₂⟩,⟨cl₂,cu₂⟩⟩ := baseInterior a₂ c₂ l.1 r.1 ac₂
  have dl₂ := l.2 ⟨al₂,au₂⟩
  obtain ⟨bl₂,bu₂⟩ := r.2 ⟨cl₂,cu₂⟩
  let L : List Base := [a',a,a₂,9,b₂,c,c',c₂,25,d₂]
  have nd : L.Nodup := by
    simp only [L,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,not_false_eq_true]
    and_intros <;> first | decide | (intro eq; have ev := congrArg (fun v : Base => v.val) eq; norm_num at ev; omega)
  have sub : L.toFinset⊆P := by
    intro x h
    simp only [L,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have h := card_le_card sub
  rwa [List.toFinset_card_of_nodup nd] at h

theorem baseSmall (P : Finset Base) (cap : P.card≤9) : Colouring base P := by
  classical
  by_cases a : Path base tag P 3 1 2 0
  · by_cases b : Path base tag P 2 0 3 1
    · by_cases c : Path base tag P 3 0 2 1
      · have big := needTen a b c
        omega
      · exact colourNoLast simpleBase baseInd c
    · exact colourNoOther simpleBase baseInd b
  · exact colourNoPath simpleBase baseInd a

set_option maxHeartbeats 1500000 in
theorem sharp (b : ℕ) (bp : 0<b) :
    ∃ E : Adj (Fin (32*b)), Simple E ∧ Two E ∧
      ¬Colouring E univ ∧ ∀ P : Finset (Fin (32*b)),P.card≤9 → Colouring E P := by
  classical
  let e : Fin (32*b) ≃ Base × Fin b := (Fintype.equivFinOfCardEq (by simp [Base])).symm
  let p (v : Fin (32*b)) : Base := (e v).1
  let r (v : Base) : Fin (32*b) := e.symm (v,⟨0,bp⟩)
  let E (v u : Fin (32*b)) := base (p v) (p u)
  have pr (v : Base) : p (r v)=v := congrArg Prod.fst (e.apply_symm_apply _)
  have simple : Simple E := ⟨fun v => simpleBase.1 (p v),fun u v => simpleBase.2 (p u) (p v)⟩
  have lift (f : Base→Bool) (good : Good base f) : Good E (fun v => f (p v)) := by
    intro v
    let R := Err E (fun v => f (p v)) v
    let S := Err base f (p v)
    have mat : R.map e.toEmbedding=S.product (univ : Finset (Fin b)) := by
      ext z
      obtain ⟨u,rfl⟩ := e.surjective z
      have mem : u∈R ↔ p u∈S := (errMem E _ v u).trans (errMem base f (p v) (p u)).symm
      constructor
      · intro h
        obtain ⟨w,wm,he⟩ := mem_map.mp h
        have eq : w=u := e.injective he
        subst w
        exact mem_product.mpr ⟨mem.mp wm,mem_univ _⟩
      · intro h
        exact mem_map.mpr ⟨u,mem.mpr (mem_product.mp h).1,rfl⟩
    have eq := congrArg Finset.card mat
    rw [card_map] at eq
    change R.card=(S ×ˢ (univ : Finset (Fin b))).card at eq
    rw [card_product,card_univ,Fintype.card_fin] at eq
    change 4*R.card≤Fintype.card (Fin (32*b))
    rw [Fintype.card_fin,eq,←Nat.mul_assoc]
    have bb : 4*S.card≤32 := by simpa [Base] using good (p v)
    exact Nat.mul_le_mul_right b bb
  refine ⟨E,simple,⟨fun v => firstCut (p v),fun v => nextCut (p v),lift _ goodBase.1,lift _ goodBase.2,?_,?_⟩,?_,?_⟩
  · exact ⟨r 0,by change firstCut (p (r 0))=nextCut (p (r 0)); rw [pr]; decide⟩
  · exact ⟨r 16,by change firstCut (p (r 16))≠nextCut (p (r 16)); rw [pr]; decide⟩
  · rintro ⟨f,ok⟩
    apply uncolourBase
    refine ⟨fun v => f (r v),fun u _ v _ h => ok (r u) (mem_univ _) (r v) (mem_univ _) ?_⟩
    simpa only [Edge,E,pr] using h
  · intro P cap
    obtain ⟨f,ok⟩ := baseSmall (P.image p) (card_image_le.trans cap)
    exact ⟨fun v => f (p v),fun u hu v hv h =>
      ok (p u) (mem_image_of_mem p hu) (p v) (mem_image_of_mem p hv) h⟩

theorem errAgree {V : Type} [Fintype V] (E : Adj V) (f : V→Bool) (v : V)
    (P : V→Prop) (dP : DecidablePred P) (eq : ∀ j,P j ↔ E v j≠cut f v j) :
    (@Finset.filter V P dP univ).card=(Err E f v).card := by
  apply congrArg Finset.card
  ext j
  have a : j∈@Finset.filter V P dP univ ↔ P j :=
    (@Finset.mem_filter V P dP univ j).trans ⟨And.right,fun h => ⟨mem_univ _,h⟩⟩
  exact a.trans ((eq j).trans (errMem E f v j).symm)

theorem goodBridge {n : ℕ} (E : Adj (Fin n)) (f : Fin n→Bool) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
      ∀ v, 4*((univ : Finset (Fin n)).filter (fun j => E v j≠decide (f v≠f j))).card≤n) ↔ Good E f := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  have er (v : Fin n) : ((univ : Finset (Fin n)).filter
      (fun j => E v j≠decide (f v≠f j))).card=(Err E f v).card := by
    apply errAgree
    intro j
    by_cases h : f v=f j <;> simp [cut,h]
  unfold Good
  rw [Fintype.card_fin]
  apply forall_congr'
  intro v
  rw [er v]

end PEqualNP.Outside.L_pcx_707_aux

open PEqualNP.Outside.L_pcx_707_aux

set_option maxHeartbeats 1500000 in
theorem PEqualNP.Outside.L_pcx_707 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let simple := fun {n : ℕ} (E : Fin n → Fin n → Bool) =>
    (∀ v, E v v = false) ∧ ∀ u v, E u v = E v u
  let good := fun {n : ℕ} (E : Fin n → Fin n → Bool) (f : Fin n → Bool) =>
    ∀ v, 4*((Finset.univ : Finset (Fin n)).filter
      (fun j => E v j ≠ decide (f v ≠ f j))).card ≤ n
  let two := fun {n : ℕ} (E : Fin n → Fin n → Bool) =>
    ∃ f g, good E f ∧ good E g ∧ (∃ v, f v = g v) ∧ ∃ w, f w ≠ g w
  let col := fun {n : ℕ} (E : Fin n → Fin n → Bool) (P : Finset (Fin n)) =>
    ∃ c : Fin n → Fin 3, ∀ u ∈ P, ∀ v ∈ P, E u v = true → c u ≠ c v
  (∀ n : ℕ, ∀ E : Fin n → Fin n → Bool, simple E → two E →
    (¬ col E Finset.univ ↔ ∃ P : Finset (Fin n), P.card ≤ 10 ∧ ¬ col E P)) ∧
  ∀ b : ℕ, 0 < b → ∃ E : Fin (32*b) → Fin (32*b) → Bool, simple E ∧ two E ∧
    ¬ col E Finset.univ ∧ ∀ P : Finset (Fin (32*b)), P.card ≤ 9 → col E P := by
  intro simple good two col
  have bridge {n : ℕ} (E : Adj (Fin n)) : two E ↔ Two E := by
    constructor <;> rintro ⟨f,g,a,b,c,d⟩
    · exact ⟨f,g,(goodBridge E f).mp a,(goodBridge E g).mp b,c,d⟩
    · exact ⟨f,g,(goodBridge E f).mpr a,(goodBridge E g).mpr b,c,d⟩
  constructor
  · intro n E s tw
    obtain ⟨t,q⟩ := twoShape (show Simple E from s) ((bridge E).mp tw)
    exact smallTest s q
  · intro b bp
    obtain ⟨E,s,tw,bad,small⟩ := sharp b bp
    exact ⟨E,s,(bridge E).mpr tw,bad,small⟩
