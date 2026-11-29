import PEqualNP.Defs

open scoped BigOperators

namespace PEqualNP.Outside.L_meta_70825_aux

section Pin

variable {A : Type}

def maj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

def Maj (x y z : A→Bool) : A→Bool := fun a=>maj (x a) (y a) (z a)

def Closed (P : (A→Bool)→Prop) : Prop := ∀ x y z,P x→P y→P z→P (Maj x y z)

def Pins (x : A→Bool) (s : Finset A) : Prop := ∀ a∈s,x a=true

def Sat (x : A→Bool) (s : Finset A) : Prop := ∃ a∈s,x a=true

theorem majTrue₁ (x y z : A→Bool) (i : A) (a : x i=true) (b : y i=true) :
    Maj x y z i=true := by simp [Maj,maj,a,b]

theorem majTrue₂ (x y z : A→Bool) (i : A) (a : x i=true) (b : z i=true) :
    Maj x y z i=true := by simp [Maj,maj,a,b]

theorem majTrue₃ (x y z : A→Bool) (i : A) (a : y i=true) (b : z i=true) :
    Maj x y z i=true := by simp [Maj,maj,a,b]

theorem smallClosed [DecidableEq A] (s : Finset A) (h : s.card≤2) : Closed (fun x=>Sat x s) := by
  intro x y z hx hy hz
  obtain ⟨a,ha,xa⟩ := hx
  obtain ⟨b,hb,yb⟩ := hy
  obtain ⟨c,hc,zc⟩ := hz
  by_cases e : a=b
  · subst b
    exact ⟨a,ha,majTrue₁ _ _ _ a xa yb⟩
  by_cases f : a=c
  · subst c
    exact ⟨a,ha,majTrue₂ _ _ _ a xa zc⟩
  by_cases g : b=c
  · subst c
    exact ⟨b,hb,majTrue₃ _ _ _ b yb zc⟩
  have size : ({a,b,c}:Finset A).card=3 := by
    rw [Finset.card_insert_of_notMem (by simp [e,f]),Finset.card_pair_eq_two_iff.mpr g]
  have sub : ({a,b,c}:Finset A) ⊆ s := by
    intro a' h'
    simp only [Finset.mem_insert,Finset.mem_singleton] at h'
    rcases h' with rfl|rfl|rfl <;> assumption
  have k := Finset.card_le_card sub
  omega

theorem helly [DecidableEq A] (P : (A→Bool)→Prop) (cp : Closed P) (ne : ∃ x,P x) (s : Finset A)
    (pairs : ∀ a∈s,∀ b∈s,∃ x,P x ∧ x a=true ∧ x b=true) :
    ∃ x,P x ∧ Pins x s := by
  classical
  induction n : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    by_cases three : ∃ a∈s,∃ b∈s,∃ c∈s,a≠b ∧ a≠c ∧ b≠c
    · obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := three
      have one (j : A) (hj : j∈s) : ∃ x,P x ∧ Pins x (s.erase j) := by
        have h := Finset.card_erase_add_one hj
        exact ih _ (by omega) _ (fun a ha b hb=>pairs a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2) rfl
      obtain ⟨x,hx,px⟩ := one a ha
      obtain ⟨y,hy,py⟩ := one b hb
      obtain ⟨z,hz,pz⟩ := one c hc
      refine ⟨Maj x y z,cp x y z hx hy hz,fun i hi=>?_⟩
      by_cases ia : i=a
      · subst i
        exact majTrue₃ _ _ _ a (py _ (Finset.mem_erase.mpr ⟨ab,hi⟩)) (pz _ (Finset.mem_erase.mpr ⟨ac,hi⟩))
      by_cases ib : i=b
      · subst i
        exact majTrue₂ _ _ _ b (px _ (Finset.mem_erase.mpr ⟨ia,hi⟩)) (pz _ (Finset.mem_erase.mpr ⟨bc,hi⟩))
      exact majTrue₁ _ _ _ i (px _ (Finset.mem_erase.mpr ⟨ia,hi⟩)) (py _ (Finset.mem_erase.mpr ⟨ib,hi⟩))
    · by_cases s0 : s.Nonempty
      · obtain ⟨a,ha⟩ := s0
        by_cases k : ∃ b∈s,b≠a
        · obtain ⟨b,hb,ba⟩ := k
          obtain ⟨x,hx,xa,xb⟩ := pairs a ha b hb
          refine ⟨x,hx,fun i hi=>?_⟩
          by_cases ia : i=a
          · simpa only [ia] using xa
          by_cases ib : i=b
          · simpa only [ib] using xb
          exact (three ⟨a,ha,b,hb,i,hi,Ne.symm ba,Ne.symm ia,Ne.symm ib⟩).elim
        · obtain ⟨x,hx,xa,_⟩ := pairs a ha a ha
          refine ⟨x,hx,fun i hi=>?_⟩
          have eq : i=a := by by_contra e; exact k ⟨i,hi,e⟩
          simpa only [eq] using xa
      · obtain ⟨x,hx⟩ := ne
        exact ⟨x,hx,fun i hi=>(s0 ⟨i,hi⟩).elim⟩

theorem pinSmall [DecidableEq A] (p : (A→Bool)→Prop) (cp : Closed p)
    (clauses : List (Finset A)) (wide : ∀ s∈clauses,s.card≤3) (input : Finset A)
    (no : ¬∃ x,p x ∧ (∀ s∈clauses,Sat x s) ∧ Pins x input) :
    ∃ used⊆input, used.card≤clauses.length+2 ∧
      ¬∃ x,p x ∧ (∀ s∈clauses,Sat x s) ∧ Pins x used := by
  classical
  induction n : clauses.length using Nat.strong_induction_on generalizing p clauses input with
  | ind n ih =>
    by_cases base : ∃ x,p x ∧ ∀ s∈clauses,Sat x s
    · obtain ⟨x,hp,hx⟩ := base
      by_cases pair : ∃ a∈input,∃ b∈input,¬∃ z,p z ∧ z a=true ∧ z b=true
      · obtain ⟨a,ha,b,hb,hn⟩ := pair
        refine ⟨{a,b},?_ ,Finset.card_le_two.trans (by omega),?_⟩
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl|h
          · exact ha
          · simpa only [Finset.mem_singleton.mp h] using hb
        · rintro ⟨z,hz,_,uz⟩
          exact hn ⟨z,hz,uz _ (by simp),uz _ (by simp)⟩
      have pairs a (ha : a∈input) b (hb : b∈input) : ∃ z,p z ∧ z a=true ∧ z b=true := by
        by_contra e
        exact pair ⟨a,ha,b,hb,e⟩
      let S := clauses.toFinset
      have hm (s : ↥S) : ∃ b∈s.val,x b=true := hx _ (List.mem_toFinset.mp s.property)
      let pick (s : ↥S) := Classical.choose (hm s)
      have pick_mem (s : ↥S) : pick s∈s.val := (Classical.choose_spec (hm s)).1
      have pick_true (s : ↥S) : x (pick s)=true := (Classical.choose_spec (hm s)).2
      by_cases cross : ∃ a∈input,∃ s : ↥S, ¬∃ z,p z ∧ z a=true ∧ z (pick s)=true
      · obtain ⟨a,ha,s,block⟩ := cross
        let R := clauses.erase s.val
        have sm : s.val∈clauses := List.mem_toFinset.mp s.property
        have eq : R.length+1=clauses.length := by simpa [R] using List.length_erase_add_one sm
        let q (z : A→Bool) := p z ∧ z a=true ∧ Sat z (s.val.erase (pick s))
        have csmall : (s.val.erase (pick s)).card≤2 := by
          have e := Finset.card_erase_add_one (pick_mem s)
          have h := wide _ sm
          omega
        have cq : Closed q := by
          intro a' b c ha hb hc
          exact ⟨cp a' b c ha.1 hb.1 hc.1,majTrue₁ _ _ _ _ ha.2.1 hb.2.1,
            smallClosed _ csmall _ _ _ ha.2.2 hb.2.2 hc.2.2⟩
        have wr : ∀ s∈R,s.card≤3 := fun s hs=>wide s (List.mem_of_mem_erase hs)
        have newNo : ¬∃ z,q z ∧ (∀ s∈R,Sat z s) ∧ Pins z input := by
          rintro ⟨z,⟨pz,az,⟨i,hi,zi⟩⟩,rz,iz⟩
          apply no
          refine ⟨z,pz,?_ ,iz⟩
          intro c hc
          by_cases e : c=s.val
          · subst c
            exact ⟨i,(Finset.mem_erase.mp hi).2,zi⟩
          · exact rz c (List.mem_erase_of_ne e |>.mpr hc)
        obtain ⟨used,sub,sz,fail⟩ := ih R.length (by omega) q cq R wr input newNo rfl
        refine ⟨insert a used,Finset.insert_subset_iff.mpr ⟨ha,sub⟩,?_ ,?_⟩
        · have e := Finset.card_insert_le a used
          omega
        · rintro ⟨z,pz,cz,uz⟩
          have az := uz a (Finset.mem_insert_self _ _)
          obtain ⟨b,hb,zb⟩ := cz _ sm
          have bz : b≠pick s := by
            intro e
            exact block ⟨z,pz,az,e ▸ zb⟩
          exact fail ⟨z,⟨pz,az,b,Finset.mem_erase.mpr ⟨bz,hb⟩,zb⟩,
            fun c hc=>cz _ (List.mem_of_mem_erase hc),fun i hi=>uz i (Finset.mem_insert_of_mem hi)⟩
      · let W := S.attach.image pick
        have hW a (ha : a∈W) : x a=true := by
          obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp ha
          exact pick_true s
        have hcross a (ha : a∈input) b (hb : b∈W) : ∃ z,p z ∧ z a=true ∧ z b=true := by
          obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hb
          by_contra h
          exact cross ⟨a,ha,s,h⟩
        have both a (ha : a∈input∪W) b (hb : b∈input∪W) :
            ∃ z,p z ∧ z a=true ∧ z b=true := by
          rcases Finset.mem_union.mp ha with a'|a' <;> rcases Finset.mem_union.mp hb with b'|b'
          · exact pairs a a' b b'
          · exact hcross a a' b b'
          · obtain ⟨z,hz,hb,ha⟩ := hcross b b' a a'
            exact ⟨z,hz,ha,hb⟩
          · exact ⟨x,hp,hW a a',hW b b'⟩
        obtain ⟨z,hz,pz⟩ := helly p cp ⟨x,hp⟩ _ both
        apply (no ⟨z,hz,?_ ,fun a ha=>pz a (Finset.mem_union_left _ ha)⟩).elim
        intro c hc
        let s : ↥S := ⟨c,List.mem_toFinset.mpr hc⟩
        exact ⟨pick s,pick_mem s,pz _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨s,Finset.mem_attach _ _,rfl⟩))⟩
    · exact ⟨∅,Finset.empty_subset _,by simp,fun ⟨x,hx,cx,_⟩=>base ⟨x,hx,cx⟩⟩

end Pin

section GraphLower

abbrev C3 := Fin 3

def frame (h n : Nat) (G : SimpleGraph (Fin n)) : Prop :=
  h+3≤n ∧ ∀ i j : Fin 3,i≠j→∀ u v : Fin n,u.val=h+i.val→v.val=h+j.val→G.Adj u v

def port {h n : Nat} (hn : h ≤ n) (i : Fin h) : Fin n := ⟨i.val, i.isLt.trans_le hn⟩

def palette {h n : Nat} (hn : h+3 ≤ n) (i : C3) : Fin n :=
  ⟨h+i.val,by have b:=i.isLt; omega⟩

def kept {h n : Nat} (s : Finset (Fin h)) (v : Fin n) : Prop :=
  h≤v.val ∨ ∃ i∈s,i.val=v.val

theorem keepPort {h n : Nat} (hn : h≤n) (s : Finset (Fin h)) (i : Fin h) :
    kept s (port hn i) ↔ i∈s := by
  constructor
  · intro p
    rcases p with bound|⟨j,hj,e⟩
    · have a:=i.isLt
      change h ≤ i.val at bound
      omega
    · exact (Fin.ext e) ▸ hj
  · exact fun h=>Or.inr ⟨i,h,rfl⟩

def Good {h n : Nat} (G : SimpleGraph (Fin n)) (s : Finset (Fin h))
    (w : Fin h→C3) (f : Fin n→C3) : Prop :=
  (∀ v,¬kept s v→f v=0) ∧
  (∀ i : C3,∀ v : Fin n,v.val=h+i.val→f v=i) ∧
  (∀ i∈s,∀ v : Fin n,v.val=i.val→f v=w i) ∧
  ∀ u v,kept s u→kept s v→G.Adj u v→f u≠f v

noncomputable def ways {h n : Nat} (G : SimpleGraph (Fin n)) (s : Finset (Fin h))
    (w : Fin h→C3) : Finset (Fin n→C3) := by
  classical
  exact Finset.univ.filter (Good G s w)

theorem waysMem {h n : Nat} (G : SimpleGraph (Fin n)) (s : Finset (Fin h)) (w : Fin h→C3) (f : Fin n→C3) :
    f∈ways G s w ↔ Good G s w f := by simp [ways]

def Counts {h n : Nat} (G : SimpleGraph (Fin n)) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ s : Finset (Fin h), ∀ w : Fin h→C3,
    (ways G s w).card = 3^(h-s.card)-(if ∀ i∈s,w i=0 then 1 else 0)

noncomputable def fullSet (h n : Nat) (G : SimpleGraph (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun u=>h+3≤u.val ∧ ∀ i : Fin 3,∀ v : Fin n,v.val=h+i.val→¬G.Adj u v)

theorem fullMem {h n : Nat} (hn : h+3≤n) (G : SimpleGraph (Fin n)) (u : Fin n) :
    u∈fullSet h n G ↔ h+3≤u.val ∧ ∀ i : C3, ¬G.Adj u (palette hn i) := by
  simp only [fullSet,Finset.mem_filter,Finset.mem_univ,true_and]
  refine and_congr_right (fun _=>?_ )
  constructor
  · intro p i
    exact p i _ rfl
  · intro p i v e
    have hv : v=palette hn i := Fin.ext e
    exact hv.symm ▸ p i

noncomputable def allowed {h n : Nat} (hn : h+3≤n) (G : SimpleGraph (Fin n)) (u : Fin n) :
    Finset C3 := by
  classical
  exact Finset.univ.filter (fun c=>¬G.Adj u (palette hn c))

theorem allowedMem {h n : Nat} (hn : h+3≤n) (G : SimpleGraph (Fin n)) (u : Fin n) (c : C3) :
    c∈allowed hn G u ↔ ¬G.Adj u (palette hn c) := by simp [allowed]

theorem allowedSmall {h n : Nat} (hn : h+3≤n) (G : SimpleGraph (Fin n)) (u : Fin n)
    (hu : h+3≤u.val) (no : u∉fullSet h n G) : (allowed hn G u).card≤2 := by
  classical
  have e : ∃ c : C3,G.Adj u (palette hn c) := by
    by_contra! h
    exact no ((fullMem hn G u).mpr ⟨hu,h⟩)
  obtain ⟨c,e⟩ := e
  have sub : allowed hn G u ⊆ (Finset.univ : Finset C3).erase c := by
    intro d dh
    apply Finset.mem_erase.mpr
    refine ⟨?_,Finset.mem_univ _⟩
    intro eq
    exact ((allowedMem hn G u d).mp dh) (eq.symm ▸ e)
  exact (Finset.card_le_card sub).trans (by simp)

abbrev Atom (n : Nat) := Fin n×C3

def cells {n : Nat} (u : Fin n) (a : Finset C3) : Finset (Atom n) :=
  a.map ⟨fun c=>(u,c),fun _ _ h=>congrArg Prod.snd h⟩

theorem cellsMem {n : Nat} (u : Fin n) (a : Finset C3) (v : Atom n) :
    v∈cells u a ↔ v.1=u ∧ v.2∈a := by
  constructor
  · intro h
    obtain ⟨c,hc,rfl⟩ := Finset.mem_map.mp h
    exact ⟨rfl,hc⟩
  · rintro ⟨h,hc⟩
    exact Finset.mem_map.mpr ⟨v.2,hc,Prod.ext h.symm rfl⟩

def OnePer {n : Nat} (x : Atom n→Bool) : Prop :=
  ∀ u (a b : C3),x (u,a)=true→x (u,b)=true→a=b

def EdgeClean {n : Nat} (G : SimpleGraph (Fin n)) (x : Atom n→Bool) : Prop :=
  ∀ u v (a : C3),G.Adj u v→x (u,a)=true→x (v,a)≠true

def smallRule {h n : Nat} (hn : h+3≤n) (G : SimpleGraph (Fin n)) (x : Atom n→Bool) : Prop :=
  OnePer x ∧ EdgeClean G x ∧ (∀ v c,v.val<h→x (v,c)=true→c=0) ∧
    (∀ i : C3,x (palette hn i,i)=true) ∧
    ∀ u : Fin n,h+3≤u.val→u∉fullSet h n G→Sat x (cells u (allowed hn G u))

theorem noClash : ∀ a b c a' b' c' : Bool,
    (a=true→a'≠true) → (b=true→b'≠true) → (c=true→c'≠true) →
    maj a b c=true → maj a' b' c'≠true := by
  decide +kernel

theorem ruleClosed {h n : Nat} (hn : h+3≤n) (G : SimpleGraph (Fin n)) :
    Closed (smallRule hn G) := by
  intro x y z hx hy hz
  refine ⟨?_ ,?_ ,?_ ,fun i=>majTrue₁ _ _ _ _ (hx.2.2.2.1 i) (hy.2.2.2.1 i),
    fun u hu nu=>?_⟩
  · intro v a b a' b'
    by_contra h
    exact noClash _ _ _ _ _ _ (fun u v=>h (hx.1 _ _ _ u v)) (fun u v=>h (hy.1 _ _ _ u v))
      (fun u v=>h (hz.1 _ _ _ u v)) a' b'
  · intro u v a e l r
    exact noClash _ _ _ _ _ _ (hx.2.1 _ _ _ e) (hy.2.1 _ _ _ e) (hz.2.1 _ _ _ e) l r
  · intro v c h e
    by_contra ne
    have a : x (v,c)=false := Bool.eq_false_iff.mpr (fun z=>ne (hx.2.2.1 _ _ h z))
    have b : y (v,c)=false := Bool.eq_false_iff.mpr (fun z=>ne (hy.2.2.1 _ _ h z))
    simp [Maj,maj,a,b] at e
  · have lc : (cells u (allowed hn G u)).card≤2 := by
      rw [cells,Finset.card_map]
      exact allowedSmall hn G u hu nu
    exact smallClosed _ lc _ _ _ (hx.2.2.2.2 u hu nu) (hy.2.2.2.2 u hu nu) (hz.2.2.2.2 u hu nu)

noncomputable def wideRules (h n : Nat) (G : SimpleGraph (Fin n)) : List (Finset (Atom n)) :=
  (fullSet h n G).toList.map (fun v=>cells v Finset.univ)

def pinAt {h n : Nat} (hn : h≤n) : Fin h↪Atom n :=
  ⟨fun i=>(port hn i,0),fun i j e=>Fin.ext (congrArg (fun p : Atom n=>p.1.val) e)⟩

theorem modelGood {h n : Nat} (hn : h+3≤n) (G : SimpleGraph (Fin n)) (s : Finset (Fin h)) :
    (∃ x,smallRule hn G x ∧ (∀ c∈wideRules h n G,Sat x c) ∧ Pins x (s.map (pinAt (by omega)))) ↔
      ∃ f,Good G s (fun _=>0) f := by
  classical
  have hi : h≤n := by omega
  constructor
  · rintro ⟨x,small,wide,pins⟩
    have each (u : Fin n) (hu : kept s u) : ∃ c : C3,x (u,c)=true := by
      rcases hu with hu|⟨i,si,eq⟩
      · by_cases hk : h+3≤u.val
        · by_cases he : u∈fullSet h n G
          · have c : cells u Finset.univ ∈ wideRules h n G :=
              List.mem_map.mpr ⟨u,Finset.mem_toList.mpr he,rfl⟩
            obtain ⟨a,ha,pa⟩ := wide _ c
            have eq := ((cellsMem _ _ _).mp ha).1
            exact ⟨a.2,by rwa [← eq]⟩
          · obtain ⟨a,ha,pa⟩ := small.2.2.2.2 u hk he
            have eq := ((cellsMem _ _ _).mp ha).1
            exact ⟨a.2,by rwa [← eq]⟩
        · have e : u.val-h<3 := by omega
          let i : C3 := ⟨u.val-h,e⟩
          have p : palette hn i=u := Fin.ext (by dsimp [palette,i]; omega)
          exact ⟨i,p ▸ small.2.2.2.1 i⟩
      · have p : port hi i=u := Fin.ext eq
        have h := pins (pinAt hi i) (Finset.mem_map.mpr ⟨i,si,rfl⟩)
        exact ⟨0,p ▸ h⟩
    let f (u : Fin n) : C3 := if hu : kept s u then Classical.choose (each u hu) else 0
    have sel (u : Fin n) (hu : kept s u) : x (u,f u)=true := by
      simp only [f,dif_pos hu]
      exact Classical.choose_spec (each u hu)
    refine ⟨f,fun u hu=>by simp [f,hu],?_ ,?_ ,?_⟩
    · intro i v e
      have p : palette hn i=v := Fin.ext e.symm
      subst v
      exact small.1 _ _ _ (sel _ (Or.inl (by simp [palette]))) (small.2.2.2.1 i)
    · intro i si v hv
      have p : port hi i=v := Fin.ext hv.symm
      subst v
      exact small.2.2.1 _ _ i.isLt (sel _ ((keepPort hi s i).mpr si))
    · intro u v ku kv e h
      exact small.2.1 _ _ _ e (sel _ ku) (h.symm ▸ sel _ kv)
  · rintro ⟨f,ok⟩
    let x (a : Atom n) := decide (kept s a.1 ∧ f a.1=a.2)
    have spec (u : Fin n) (c : C3) : x (u,c)=true ↔ kept s u ∧ f u=c := by simp [x]
    refine ⟨x,⟨?_ ,?_ ,?_ ,?_ ,?_⟩,?_ ,?_⟩
    · intro v a b ha hb
      exact ((spec _ _).mp ha).2.symm.trans ((spec _ _).mp hb).2
    · intro v u a e h j
      obtain ⟨kv,fv⟩ := (spec _ _).mp h
      obtain ⟨ku,fu⟩ := (spec _ _).mp j
      exact ok.2.2.2 _ _ kv ku e (fv.trans fu.symm)
    · intro v a hv ha
      have p := (spec _ _).mp ha
      rcases p.1 with h|⟨i,si,e⟩
      · omega
      · exact p.2.symm.trans (ok.2.2.1 _ si _ e.symm)
    · intro i
      exact (spec _ _).mpr ⟨Or.inl (by simp [palette]),ok.2.1 i _ rfl⟩
    · intro u hu nu
      have ku : kept s u := Or.inl (by omega)
      refine ⟨(u,f u), (cellsMem _ _ _).mpr ⟨rfl,(allowedMem _ _ _ _).mpr ?_⟩,(spec _ _).mpr ⟨ku,rfl⟩⟩
      intro e
      exact ok.2.2.2 _ _ ku (Or.inl (by simp [palette])) e (ok.2.1 (f u) _ rfl).symm
    · intro c cc
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp cc
      have h := ((fullMem hn G v).mp (Finset.mem_toList.mp hv)).1
      exact ⟨(v,f v),(cellsMem _ _ _).mpr ⟨rfl,Finset.mem_univ _⟩,(spec _ _).mpr ⟨Or.inl (by omega),rfl⟩⟩
    · intro a ha
      obtain ⟨i,si,rfl⟩ := Finset.mem_map.mp ha
      exact (spec _ _).mpr ⟨(keepPort hi s i).mpr si,ok.2.2.1 i si _ rfl⟩

theorem widthLower {h n : Nat} {G : SimpleGraph (Fin n)} (hf : frame h n G)
    (counts : Counts (h:=h) G) : h≤(fullSet h n G).card+2 := by
  classical
  have hi : h≤n := by have a:=hf.1; omega
  have allNo : ¬∃ f,Good G (Finset.univ : Finset (Fin h)) (fun _=>0) f := by
    rintro ⟨f,hf⟩
    have e := counts Finset.univ (fun _=>0)
    simp only [Finset.card_univ,Fintype.card_fin,Nat.sub_self,pow_zero,forall_const,ite_true] at e
    have p := Finset.card_pos.mpr ⟨f,(waysMem _ _ _ _).mpr hf⟩
    have z : (ways G (Finset.univ : Finset (Fin h)) (fun _=>0)).card=0 := by
      rw [counts]
      simp
    rw [z] at p
    exact Nat.not_lt_zero _ p
  have bad : ¬∃ x,smallRule hf.1 G x ∧ (∀ c∈wideRules h n G,Sat x c) ∧
      Pins x (Finset.univ.map (pinAt hi)) := fun e=>allNo ((modelGood hf.1 G _).mp e)
  have wi : ∀ c∈wideRules h n G,c.card≤3 := by
    intro c hc
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hc
    simp [cells]
  obtain ⟨u,use,sz,fail⟩ := pinSmall _ (ruleClosed hf.1 G) (wideRules h n G) wi _ bad
  let S := (Finset.univ : Finset (Fin h)).filter (fun i=>pinAt hi i∈u)
  have eq : S.map (pinAt hi)=u := by
    ext a
    constructor
    · rintro ha
      obtain ⟨i,si,rfl⟩ := Finset.mem_map.mp ha
      exact (Finset.mem_filter.mp si).2
    · intro ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp (use ha)
      exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,rfl⟩
  have hS : ¬∃ f,Good G S (fun _=>0) f := by
    intro e
    apply fail
    rw [← eq]
    exact (modelGood hf.1 G S).mpr e
  have size : h≤S.card := by
    by_contra! lt
    have z := counts S (fun _=>0)
    have pos : 1<(3:Nat)^(h-S.card) := one_lt_pow₀ (by decide) (by omega)
    have t : 0<(ways G S (fun _=>0)).card := by
      rw [counts,if_pos (show ∀ i∈S,(0:C3)=0 from fun _ _=>rfl)]
      omega
    obtain ⟨f,ff⟩ := Finset.card_pos.mp t
    exact hS ⟨f,(waysMem _ _ _ _).mp ff⟩
  have s' : S.card=u.card := (Finset.card_map (f:=pinAt hi)).symm.trans (congrArg Finset.card eq)
  have w : (wideRules h n G).length=(fullSet h n G).card := by simp [wideRules]
  omega

noncomputable def deg {n : Nat} (G : SimpleGraph (Fin n)) (v : Fin n) : Nat := by
  classical
  exact (Finset.univ.filter (G.Adj v)).card

noncomputable def degreeTotal {h n : Nat} (G : SimpleGraph (Fin n)) : Nat := by
  classical
  exact (Finset.univ.filter (fun v : Fin n=>v.val<h)).sum (deg G)

theorem keepErase {h n : Nat} (hn : h≤n) (i : Fin h) (v : Fin n) :
    kept (Finset.univ.erase i) v ↔ v≠port hn i := by
  classical
  constructor
  · intro h
    rintro rfl
    exact Finset.notMem_erase i Finset.univ ((keepPort hn _ _).mp h)
  · intro ne
    by_cases q : h≤v.val
    · exact Or.inl q
    · let j : Fin h := ⟨v.val,Nat.lt_of_not_ge q⟩
      have e : j≠i := fun e=>ne (Fin.ext (congrArg (fun u : Fin h=>u.val) e))
      exact Or.inr ⟨j,Finset.mem_erase.mpr ⟨e,Finset.mem_univ _⟩,rfl⟩

theorem allKept {h n : Nat} (v : Fin n) : kept (Finset.univ : Finset (Fin h)) v := by
  by_cases q : h≤v.val
  · exact Or.inl q
  · exact Or.inr ⟨⟨v.val,Nat.lt_of_not_ge q⟩,Finset.mem_univ _,rfl⟩

theorem twiceChoices (a : C3) : (Finset.univ.filter (fun b : C3=>b≠a)).card=2 := by
  fin_cases a <;> decide +kernel

theorem degreeEach {h n : Nat} {G : SimpleGraph (Fin n)} (hf : frame h n G) (hh : 2≤h)
    (counts : Counts (h:=h) G) (i : Fin h) : 2≤deg G (port (by have a:=hf.1; omega) i) := by
  classical
  have hn : h≤n := by have a:=hf.1; omega
  let a := port hn i
  let S := (Finset.univ : Finset (Fin h)).erase i
  let neigh := (Finset.univ : Finset (Fin n)).filter (G.Adj a)
  by_contra! lower
  have ln : neigh.card≤1 := by exact Nat.le_of_lt_succ lower
  obtain ⟨j,hj⟩ : ∃ j : Fin h,j≠i := by
    by_contra! no
    have e : Subsingleton (Fin h) := ⟨fun a b=>(no a).trans (no b).symm⟩
    have := Fintype.card_le_one_iff_subsingleton.mpr e
    rw [Fintype.card_fin] at this
    omega
  let w (a : Fin h) : C3 := if a=j then 1 else 0
  have jw : j∈S := Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩
  have notzero (v : C3) : ¬∀ a : Fin h,a∈Finset.univ→Function.update w i v a=0 := by
    intro p
    have e := p j (Finset.mem_univ _)
    rw [Function.update_of_ne hj] at e
    simp [w] at e
  have cOne (v : C3) : (ways G Finset.univ (Function.update w i v)).card=1 := by
    rw [counts]
    simp only [Finset.card_univ,Fintype.card_fin,Nat.sub_self,pow_zero,if_neg (notzero v),Nat.sub_zero]
  have cThree : (ways G S w).card=3 := by
    rw [counts]
    have e : S.card+1=h := by simp [S]; omega
    have sub : h-S.card=1 := by omega
    have no : ¬∀ x∈S,w x=0 := by intro e; have h:=e j jw; simp [w] at h
    simp [sub,no]
  let T (f : Fin n→C3) := (Finset.univ : Finset C3).filter (fun b=>∀ v∈neigh,b≠f v)
  have two (f : Fin n→C3) : 2≤(T f).card := by
    by_cases ne : neigh.Nonempty
    · obtain ⟨u,hu⟩ := ne
      have sub : (Finset.univ.filter (fun b : C3=>b≠f u)) ⊆ T f := by
        intro b hb
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun v hv=>?_⟩
        have eq := Finset.card_le_one.mp ln u hu v hv
        rw [← eq]
        exact (Finset.mem_filter.mp hb).2
      exact (twiceChoices (f u)).symm.le.trans (Finset.card_le_card sub)
    · have eq : T f=Finset.univ := by ext b; simp [T,Finset.not_nonempty_iff_eq_empty.mp ne]
      rw [eq,Finset.card_univ,Fintype.card_fin]
      decide
  let F : (Σ f : ↥(ways G S w),↥(T f.val))→
      (Σ b : C3,↥(ways G Finset.univ (Function.update w i b))) := fun p=>⟨p.2.val,
    ⟨Function.update p.1.val a p.2.val,(waysMem _ _ _ _).mpr (by
      have ok := (waysMem _ _ _ _).mp p.1.property
      have permit := (Finset.mem_filter.mp p.2.property).2
      refine ⟨fun x h=>(h (allKept x)).elim,?_ ,?_ ,?_⟩
      · intro j v ve
        have ne : v≠a := by intro e; have hi := i.isLt; subst v; change i.val=h+j.val at ve; omega
        rw [Function.update_of_ne ne]
        exact ok.2.1 j v ve
      · intro j _ v ve
        by_cases ji : j=i
        · subst j
          have va : v=a := Fin.ext ve
          subst v
          simp
        · have ne : v≠a := fun e=>ji (Fin.ext (ve.symm.trans (congrArg Fin.val e)))
          rw [Function.update_of_ne ne,Function.update_of_ne ji]
          exact ok.2.2.1 _ (Finset.mem_erase.mpr ⟨ji,Finset.mem_univ _⟩) _ ve
      · intro u v _ _ adj
        by_cases ua : u=a
        · subst u
          have ne : v≠a := fun e=>G.loopless.irrefl _ (e ▸ adj)
          rw [Function.update_self,Function.update_of_ne ne]
          exact permit v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,adj⟩)
        by_cases va : v=a
        · subst v
          rw [Function.update_self,Function.update_of_ne ua]
          exact (permit u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,G.symm.symm _ _ adj⟩)).symm
        rw [Function.update_of_ne ua,Function.update_of_ne va]
        exact ok.2.2.2 _ _ ((keepErase hn i _).mpr ua) ((keepErase hn i _).mpr va) adj)⟩⟩
  have inj : Function.Injective F := by
    rintro ⟨x,b⟩ ⟨y,c⟩ eq
    have x0 := ((waysMem _ _ _ _).mp x.property).1 a (fun h=>(keepErase hn i a).mp h rfl)
    have y0 := ((waysMem _ _ _ _).mp y.property).1 a (fun h=>(keepErase hn i a).mp h rfl)
    have same : x=y := by
      apply Subtype.ext
      funext j
      by_cases ja : j=a
      · subst j
        exact x0.trans y0.symm
      · have h := congrArg (fun (p : Σ b : C3,↥(ways G Finset.univ (Function.update w i b)))=>p.2.val j) eq
        simpa only [F,Function.update_of_ne ja] using h
    subst y
    have bc : b.val=c.val := congrArg Sigma.fst eq
    have e : b=c := Subtype.ext bc
    rw [e]
  have cv := Fintype.card_le_of_injective F inj
  simp only [Fintype.card_sigma,Fintype.card_coe,cOne,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_one] at cv
  have zz : (∑ f : ↥(ways G S w),2) ≤ ∑ f : ↥(ways G S w),(T f.val).card :=
    Finset.sum_le_sum (fun f _=>two f.val)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,cThree,nsmul_eq_mul,Nat.cast_id] at zz
  have := zz.trans cv
  omega

theorem degreeLower {h n : Nat} {G : SimpleGraph (Fin n)} (hf : frame h n G) (hh : 2≤h)
    (counts : Counts (h:=h) G) : 2*h≤degreeTotal (h:=h) G := by
  classical
  have hn : h≤n := by have a:=hf.1; omega
  let P := (Finset.univ : Finset (Fin n)).filter (fun v=>v.val<h)
  have rep : ∀ v∈P,∃ i : Fin h,port hn i=v := by
    intro v hv
    exact ⟨⟨v.val,(Finset.mem_filter.mp hv).2⟩,rfl⟩
  have pc : P.card=h := by rw [Fin.card_filter_val_lt,min_eq_right hn]
  have lb : (∑ _v∈P, (2:Nat)) ≤ ∑ v∈P,deg G v := by
    apply Finset.sum_le_sum
    intro v hv
    obtain ⟨i,rfl⟩ := rep v hv
    exact degreeEach hf hh counts i
  simpa only [degreeTotal,P,Finset.sum_const,pc,nsmul_eq_mul,Nat.cast_id,mul_comm] using lb

end GraphLower

section LocalGadgets

def leftMark (r : C3) : C3 := if r=0 then 1 else 0
def rightMark (r : C3) : C3 := if r=2 then 1 else 2

theorem markPair : ∀ r l b : C3,
    (l≠2 ∧ b≠0 ∧ l≠b ∧ r≠l ∧ r≠b) ↔ l=leftMark r ∧ b=rightMark r := by
  decide +kernel

theorem thirdSize : ∀ l b : C3,l≠b→(Finset.univ.filter (fun v : C3=>v≠l ∧ v≠b)).card=1 := by
  decide +kernel

theorem markThird (l b : C3) (ne : l≠b) : ∃! v : C3,v≠l ∧ v≠b := by
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp (thirdSize l b ne)
  have f (c : C3) : (c≠l ∧ c≠b) ↔ c=v := by
    rw [← Finset.mem_singleton,← hv]
    simp
  exact ⟨v,(f v).mpr rfl,fun c h=>(f c).mp h⟩

abbrev PV := Bool ⊕ Fin 7

def hp (i : Fin 7) : PV := Sum.inr i
def lx : PV := Sum.inl false
def ly : PV := Sum.inl true

def pairEdges (same : Bool) : List (PV×PV) :=
  [(lx,hp 0),(lx,hp 1),(hp 0,hp 1),(ly,hp 2),(ly,hp 3),(hp 2,hp 3)] ++
  (if same then [(hp 2,hp 4),(hp 4,hp 5),(hp 4,hp 6),(hp 5,hp 6),(hp 0,hp 5)]
    else [(hp 0,hp 2)])

def pairBan (same : Bool) (i : Fin 7) : Finset C3 :=
  if i=0 then {1} else if i=1 then {0}
  else if i=2 then (if same then {1} else {0})
  else if i=3 then (if same then {0} else {1})
  else if same then (if i=4 then {1} else if i=5 then {0} else {2})
  else {1,2}

def pcolor (a b : C3) (z : Fin 7→C3) : PV→C3 := Sum.elim (fun t=>if t then b else a) z

def pairOk (s : Bool) (a b : C3) (z : Fin 7→C3) : Prop :=
  (∀ i,z i∉pairBan s i) ∧
  (pairEdges s).all (fun p=>decide (pcolor a b z p.1≠pcolor a b z p.2))=true

instance pairOkDec (s : Bool) (a b : C3) (z : Fin 7→C3) : Decidable (pairOk s a b z) := by
  unfold pairOk
  infer_instance

def pairChoices (s : Bool) (a b : C3) : Finset (Fin 7→C3) :=
  Finset.univ.filter (pairOk s a b)

def canonB (s : Bool) : C3 := if s then 0 else 1

set_option maxHeartbeats 1500000 in
theorem pairSize (s : Bool) (a b : C3) :
    (pairChoices s a b).card=if a=0 ∧ b=canonB s then 0 else 1 := by
  cases s <;> fin_cases a <;> fin_cases b <;> decide +kernel

theorem pairBanNonempty (s : Bool) (i : Fin 7) : (pairBan s i).Nonempty := by
  cases s <;> fin_cases i <;> decide +kernel

theorem pairNoLoop (s : Bool) (x y : PV) (h : (x,y)∈pairEdges s) : x≠y := by
  cases s <;> simp only [pairEdges,Bool.false_eq_true,ite_true,ite_false,List.cons_append,
    List.nil_append,List.mem_cons,List.mem_nil_iff,or_false] at h
  · rcases h with h|h|h|h|h|h|h <;> cases h <;> decide
  · rcases h with h|h|h|h|h|h|h|h|h|h|h <;> cases h <;> decide

theorem normalize (a b : C3) : ∃ e : Equiv.Perm C3, e 0=a ∧ e (canonB (decide (a=b)))=b := by
  by_cases h : a=b
  · subst b
    exact ⟨Equiv.swap 0 a,Equiv.swap_apply_left _ _,by simp [canonB]⟩
  · let r := Equiv.swap 0 a
    have e : r.symm b≠0 := by
      intro eq
      have t := congrArg r eq
      rw [r.apply_symm_apply] at t
      have q : r 0=a := Equiv.swap_apply_left _ _
      exact h (q.symm ▸ t.symm)
    let p : Equiv.Perm C3 := (Equiv.swap 1 (r.symm b)).trans r
    refine ⟨p,?_ ,?_⟩
    · change r (Equiv.swap 1 (r.symm b) 0)=a
      rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0:C3)≠1) e.symm]
      exact Equiv.swap_apply_left _ _
    · simp [canonB,h,p]

noncomputable def norm (a b : C3) : Equiv.Perm C3 := Classical.choose (normalize a b)

theorem normA (a b : C3) : norm a b 0=a := (Classical.choose_spec (normalize a b)).1
theorem normB (a b : C3) : norm a b (canonB (decide (a=b)))=b :=
  (Classical.choose_spec (normalize a b)).2

theorem localForbid (x y a b : C3) :
    (∃! z : Fin 7→C3, pairOk (decide (a=b)) ((norm a b).symm x) ((norm a b).symm y) z) ↔
      ¬(x=a ∧ y=b) := by
  classical
  let e := norm a b
  let P := pairChoices (decide (a=b)) (e.symm x) (e.symm y)
  have size := pairSize (decide (a=b)) (e.symm x) (e.symm y)
  have i : (e.symm x=0 ∧ e.symm y=canonB (decide (a=b))) ↔ (x=a ∧ y=b) := by
    rw [Equiv.symm_apply_eq,Equiv.symm_apply_eq,normA,normB]
  have me (z : Fin 7→C3) : z∈P ↔ pairOk (decide (a=b)) (e.symm x) (e.symm y) z := by
    simp [P,pairChoices]
  constructor
  · rintro ⟨z,hz,_⟩ forb
    have p : 0<P.card := Finset.card_pos.mpr ⟨z,(me z).mpr hz⟩
    rw [show P.card=0 from size.trans (if_pos (i.mpr forb))] at p
    omega
  · intro no
    have sz : P.card=1 := size.trans (if_neg (fun h=>no (i.mp h)))
    obtain ⟨z,hz⟩ := Finset.card_eq_one.mp sz
    refine ⟨z,(me z).mp (by simp [hz]),?_⟩
    intro w hw
    have e := (me w).mpr hw
    simpa [hz] using e

end LocalGadgets

section BooleanLogic

abbrev Signal (h : Nat) := Fin h⊕Fin (h-3)
abbrev Sel (h : Nat) := Fin (h-2)
abbrev Core (h : Nat) := Signal h ⊕ Sel h

structure Lit (h : Nat) where
  site : Signal h
  want : Bool

def pass {h : Nat} (w : Signal h→Bool) (L : Lit h) : Bool := w L.site == L.want

def chooseCase (a b : Bool) : C3 := if a then 0 else if b then 1 else 2
def bcolor (a : Bool) : C3 := if a then 0 else 1

theorem orT (a b : Bool) : (a||b)=true ↔ a=true ∨ b=true := by cases a <;> cases b <;> decide
theorem testT (a : Bool) : (a == true) = a := by cases a <;> decide
theorem testF (a : Bool) : (a == false) = !a := by cases a <;> decide

theorem bcolor_eq : ∀ a b : Bool,bcolor a=bcolor b ↔ a=b := by decide +kernel
theorem bcolor_range : ∀ a : C3,a≠2→∃ b : Bool,bcolor b=a := by decide +kernel
theorem markBit : ∀ a : C3,leftMark a=bcolor (decide (a≠0)) := by decide +kernel

structure Block (A : Type) where
  a : A
  ca : C3
  b : A
  cb : C3

def Permits {A : Type} (r : Block A) (w : A→C3) : Prop :=
  ¬(w r.a=r.ca ∧ w r.b=r.cb)

def atInput {h : Nat} (i : Nat) (hi : i<h) : Signal h := Sum.inl ⟨i,hi⟩

def prev {h : Nat} (hh : 2≤h) (j : Nat) (hj : j≤h-3) : Signal h :=
  if p : j=0 then atInput 0 (by omega) else Sum.inr ⟨j-1,by omega⟩

def triLit {h : Nat} (hh : 2≤h) (j : Sel h) (i : Fin 3) : Lit h :=
  if i=0 then ⟨prev hh j.val (by have a:=j.isLt; omega),true⟩
  else if i=1 then ⟨atInput (j.val+1) (by have a:=j.isLt; omega),true⟩
  else if p : j.val<h-3 then ⟨Sum.inr ⟨j.val,p⟩,false⟩
    else ⟨atInput (j.val+2) (by have a:=j.isLt; omega),true⟩

def clauseBlock {h : Nat} (j : Sel h) (l : Lit h) (c : C3) (bad : Bool) : Block (Core h) :=
  ⟨Sum.inr j,c,Sum.inl l.site,bcolor (if bad then !l.want else l.want)⟩

def bitsBlock {h : Nat} (a b : Signal h) (badA badB : Bool) : Block (Core h) :=
  ⟨Sum.inl a,bcolor badA,Sum.inl b,bcolor badB⟩

abbrev Rules (h : Nat) := (Sel h×Fin 6) ⊕ ((Fin (h-3)×Bool) ⊕ Unit)

def rule {h : Nat} (hh : 2≤h) : Rules h→Block (Core h)
  | Sum.inl (j,k) =>
    if k=0 then clauseBlock j (triLit hh j 0) 0 true
    else if k=1 then clauseBlock j (triLit hh j 0) 1 false
    else if k=2 then clauseBlock j (triLit hh j 1) 1 true
    else if k=3 then clauseBlock j (triLit hh j 0) 2 false
    else if k=4 then clauseBlock j (triLit hh j 1) 2 false
    else clauseBlock j (triLit hh j 2) 2 true
  | Sum.inr (Sum.inl (j,b)) =>
    bitsBlock (if b then atInput (j.val+1) (by have :=j.isLt; omega)
      else prev hh j.val j.isLt.le) (Sum.inr j) true false
  | Sum.inr (Sum.inr ()) =>
    if h=2 then bitsBlock (atInput 0 (by omega)) (atInput 1 (by omega)) false false
    else bitsBlock (atInput 0 (by omega)) (atInput 0 (by omega)) true false

def encoding {h : Nat} (w : Signal h→Bool) (s : Sel h→C3) : Core h→C3 :=
  Sum.elim (bcolor ∘ w) s

def Formula {h : Nat} (hh : 2≤h) (w : Signal h→Bool) (s : Sel h→C3) : Prop :=
  (∀ j : Sel h, let p (i : Fin 3) := pass w (triLit hh j i)
    (p 0 || p 1 || p 2)=true ∧ s j=chooseCase (p 0) (p 1)) ∧
  (∀ j : Fin (h-3), let a := w (prev hh j.val j.isLt.le)
    let b := w (atInput (j.val+1) (by have :=j.isLt; omega))
    (a=true→w (Sum.inr j)=true) ∧ (b=true→w (Sum.inr j)=true)) ∧
  (h=2→(w (atInput 0 (by omega)) || w (atInput 1 (by omega)))=true)

theorem clauseTest : ∀ (s : C3) (x y z : Bool),
    (¬(s=0 ∧ x=false) ∧ ¬(s=1 ∧ x=true) ∧ ¬(s=1 ∧ y=false) ∧
       ¬(s=2 ∧ x=true) ∧ ¬(s=2 ∧ y=true) ∧ ¬(s=2 ∧ z=false)) ↔
      (x||y||z)=true ∧ s=chooseCase x y := by decide +kernel

theorem clauseRule {h : Nat} (j : Sel h) (l : Lit h) (c : C3) (bad : Bool)
    (w : Signal h→Bool) (s : Sel h→C3) :
    Permits (clauseBlock j l c bad) (encoding w s) ↔
      ¬(s j=c ∧ pass w l=(!bad)) := by
  rcases l with ⟨i,t⟩
  cases bad <;> cases t <;> cases o : w i <;>
    simp [Permits,clauseBlock,encoding,pass,bcolor_eq,o]

theorem bitsRule {h : Nat} (a b : Signal h) (x y : Bool) (w : Signal h→Bool) (s : Sel h→C3) :
    Permits (bitsBlock a b x y) (encoding w s) ↔ ¬(w a=x ∧ w b=y) := by
  exact not_congr (and_congr (bcolor_eq _ _) (bcolor_eq _ _))

theorem formulaRules {h : Nat} (hh : 2≤h) (w : Signal h→Bool) (s : Sel h→C3) :
    (∀ i : Rules h,Permits (rule hh i) (encoding w s)) ↔ Formula hh w s := by
  have cls (j : Sel h) :
      (∀ i : Fin 6,Permits (rule hh (Sum.inl (j,i))) (encoding w s)) ↔
        (pass w (triLit hh j 0)||pass w (triLit hh j 1)||pass w (triLit hh j 2))=true ∧
        s j=chooseCase (pass w (triLit hh j 0)) (pass w (triLit hh j 1)) := by
    rw [← clauseTest]
    constructor
    · intro p
      exact ⟨(clauseRule ..).mp (p 0),(clauseRule ..).mp (p 1),(clauseRule ..).mp (p 2),
        (clauseRule ..).mp (p 3),(clauseRule ..).mp (p 4),(clauseRule ..).mp (p 5)⟩
    · intro p i
      fin_cases i
      · exact (clauseRule ..).mpr p.1
      · exact (clauseRule ..).mpr p.2.1
      · exact (clauseRule ..).mpr p.2.2.1
      · exact (clauseRule ..).mpr p.2.2.2.1
      · exact (clauseRule ..).mpr p.2.2.2.2.1
      · exact (clauseRule ..).mpr p.2.2.2.2.2
  have gates (j : Fin (h-3)) (b : Bool) :
      Permits (rule hh (Sum.inr (Sum.inl (j,b)))) (encoding w s) ↔
        w (if b then atInput (j.val+1) (by have :=j.isLt; omega)
          else prev hh j.val j.isLt.le)=true → w (Sum.inr j)=true := by
    rw [rule,bitsRule]
    generalize h : w (Sum.inr j)=q
    cases q <;> simp
  have last : Permits (rule hh (Sum.inr (Sum.inr ()))) (encoding w s) ↔
      (h=2 → (w (atInput 0 (by omega)) || w (atInput 1 (by omega)))=true) := by
    by_cases h : h=2
    · simp [rule,h,bitsRule]
      cases w (atInput 0 (by omega)) <;> cases w (atInput 1 (by omega)) <;> decide
    · simp [rule,h,bitsRule]
  constructor
  · intro p
    exact ⟨fun j=>(cls j).mp (fun i=>p (Sum.inl (j,i))),
      fun j=>⟨(gates j false).mp (p (Sum.inr (Sum.inl (j,false)))),
        (gates j true).mp (p (Sum.inr (Sum.inl (j,true))))⟩,(last.mp (p _))⟩
  · rintro ⟨c,g,l⟩ (⟨j,k⟩|⟨j,b⟩|e)
    · exact (cls j).mpr (c j) k
    · cases b
      · exact (gates j false).mpr (g j).1
      · exact (gates j true).mpr (g j).2
    · cases e
      exact last.mpr l

def bitAt {h : Nat} (z : Fin h→Bool) (i : Nat) : Bool := if h : i<h then z ⟨i,h⟩ else false

def scan {h : Nat} (z : Fin h→Bool) : Nat→Bool
  | 0 => bitAt z 0
  | j+1 => scan z j || bitAt z (j+1)

theorem scanSpec {h : Nat} (z : Fin h→Bool) (j : Nat) :
    scan z j=true ↔ ∃ i : Fin h,i.val≤j ∧ z i=true := by
  have atSpec (i : Nat) : bitAt z i=true ↔ ∃ a : Fin h,a.val=i ∧ z a=true := by
    unfold bitAt
    by_cases a : i<h
    · rw [dif_pos a]
      exact ⟨fun e=>⟨⟨i,a⟩,rfl,e⟩,fun ⟨j,e,b⟩=>(show j=(⟨i,a⟩:Fin h) from Fin.ext e) ▸ b⟩
    · rw [dif_neg a]
      refine ⟨fun h=>Bool.noConfusion h,fun ⟨j,e,_⟩=>?_⟩
      exact (a (e ▸ j.isLt)).elim
  induction j with
  | zero => simp [scan,atSpec]
  | succ j ih =>
    rw [scan]
    constructor
    · intro e
      rcases (orT _ _).mp e with e|e
      · obtain ⟨a,ha,ta⟩ := ih.mp e
        exact ⟨a,by omega,ta⟩
      · obtain ⟨a,ha,ta⟩ := (atSpec _).mp e
        exact ⟨a,ha.le,ta⟩
    · rintro ⟨a,ha,ta⟩
      apply (orT _ _).mpr
      by_cases h : a.val≤j
      · exact Or.inl (ih.mpr ⟨a,h,ta⟩)
      · exact Or.inr ((atSpec _).mpr ⟨a,by omega,ta⟩)

theorem stepFormula {h : Nat} (hh : 2≤h) (w : Signal h→Bool) (s : Sel h→C3)
    (ok : Formula hh w s) (j : Fin (h-3)) :
    w (Sum.inr j) = (w (prev hh j.val j.isLt.le) || w (atInput (j.val+1) (by have :=j.isLt; omega))) := by
  let j' : Sel h := ⟨j.val,by have :=j.isLt; omega⟩
  have c := (ok.1 j').1
  have v := ok.2.1 j
  have e : j'.val<h-3 := j.isLt
  simp only [triLit,j',pass,if_pos rfl,if_neg (by decide : (1:C3)≠0),
    if_neg (by decide : (2:C3)≠0),if_neg (by decide : (2:C3)≠1),dif_pos e,
    testT,testF] at c
  change ((w (prev hh j.val j.isLt.le) || w (atInput (j.val+1) (by have :=j.isLt; omega))) ||
    !w (Sum.inr j))=true at c
  cases a : w (prev hh j.val j.isLt.le) <;>
    cases b : w (atInput (j.val+1) (by have :=j.isLt; omega)) <;>
    cases z : w (Sum.inr j) <;> simp_all

def baseWord {h : Nat} (w : Signal h→Bool) (j : Fin h) : Bool := w (Sum.inl j)

theorem prefixForm {h : Nat} (hh : 2≤h) (w : Signal h→Bool)
    (step : ∀ j : Fin (h-3),
      w (Sum.inr j) = (w (prev hh j.val j.isLt.le) || w (atInput (j.val+1) (by have :=j.isLt; omega)))) :
    ∀ j (hj : j≤h-3),w (prev hh j hj)=scan (baseWord w) j := by
  intro j
  induction j with
  | zero =>
    intro hj
    simp [prev,scan,bitAt,show 0<h from by omega,baseWord,atInput]
  | succ k ih =>
    intro hj
    have kl : k<h-3 := by omega
    have hu : k+1<h := by omega
    change w (prev hh (k+1) hj) = _
    rw [prev,dif_neg (by omega : k+1≠0)]
    change w (Sum.inr (⟨k,kl⟩ : Fin (h-3))) = _
    rw [step ⟨k,kl⟩,ih kl.le,scan,bitAt,dif_pos hu]
    rfl

theorem finalOR {h : Nat} (hh : 2≤h) (w : Signal h→Bool) (s : Sel h→C3)
    (ok : Formula hh w s) : ∃ i : Fin h, w (Sum.inl i)=true := by
  by_cases h2 : h=2
  · have e := ok.2.2 h2
    exact ((orT _ _).mp e).elim (fun z=>⟨⟨0,by omega⟩,z⟩) (fun z=>⟨⟨1,by omega⟩,z⟩)
  let j : Sel h := ⟨h-3,by omega⟩
  have p := (ok.1 j).1
  simp only [triLit,pass,j,if_pos rfl,if_neg (by decide : (1:C3)≠0),
    if_neg (by decide : (2:C3)≠0),if_neg (by decide : (2:C3)≠1),lt_irrefl,dif_neg,
    testT] at p
  change ((w (prev hh (h-3) le_rfl) || w (atInput (h-3+1) (by omega))) ||
    w (atInput (h-3+2) (by omega)))=true at p
  rw [prefixForm hh _ (stepFormula hh w s ok)] at p
  rcases (orT _ _).mp p with q|q
  · rcases (orT _ _).mp q with q|q
    · obtain ⟨i,_,x⟩ := (scanSpec _ _).mp q
      exact ⟨i,x⟩
    · exact ⟨⟨h-3+1,by omega⟩,q⟩
  · exact ⟨⟨h-3+2,by omega⟩,q⟩

def fillBits {h : Nat} (z : Fin h→Bool) : Signal h→Bool :=
  Sum.elim z (fun j=>scan z (j.val+1))

def fillSel {h : Nat} (hh : 2≤h) (w : Signal h→Bool) (j : Sel h) : C3 :=
  chooseCase (pass w (triLit hh j 0)) (pass w (triLit hh j 1))

theorem filledPrev {h : Nat} (hh : 2≤h) (z : Fin h→Bool) (j : Nat) (hj : j≤h-3) :
    fillBits z (prev hh j hj)=scan z j := by
  cases j
  · simp [prev,fillBits,scan,bitAt,show 0<h from by omega,atInput]
  · simp [prev,fillBits]

theorem fillFormula {h : Nat} (hh : 2≤h) (z : Fin h→Bool) (yes : ∃ i,z i=true) :
    Formula hh (fillBits z) (fillSel hh (fillBits z)) := by
  refine ⟨fun j=>⟨?_ ,rfl⟩,fun j=>?_ ,fun h2=>?_⟩
  · let w := fillBits z
    have j1 : j.val+1<h := by have :=j.isLt; omega
    have j2 : j.val+2<h := by have :=j.isLt; omega
    have a : pass w (triLit hh j 0) = scan z j.val := by simp [pass,triLit,w,filledPrev]
    have b : pass w (triLit hh j 1) = z ⟨j.val+1,j1⟩ := by simp [pass,triLit,w,atInput,fillBits]
    change (pass w _ || pass w _ || pass w _)=true
    rw [a,b]
    by_cases j' : j.val<h-3
    · have e : pass w (triLit hh j 2)= !(scan z (j.val+1)) := by
        simp [pass,triLit,j',w,fillBits]
      rw [e,scan,bitAt,dif_pos j1]
      cases scan z j.val <;> cases z ⟨j.val+1,j1⟩ <;> decide
    · have e : pass w (triLit hh j 2)=z ⟨j.val+2,j2⟩ := by
        simp [pass,triLit,j',w,fillBits,atInput]
      rw [e]
      obtain ⟨i,hi⟩ := yes
      by_cases va : i.val≤j.val
      · have u := (scanSpec _ _).mpr ⟨i,va,hi⟩
        simp [u]
      by_cases vb : i.val=j.val+1
      · have e : i=(⟨j.val+1,j1⟩ : Fin h) := Fin.ext vb
        simp [← e,hi]
      · have vb' : i.val=j.val+2 := by have :=j.isLt; have :=i.isLt; omega
        have e : i=(⟨j.val+2,j2⟩ : Fin h) := Fin.ext vb'
        simp [← e,hi]
  · have jl : j.val+1<h := by have :=j.isLt; omega
    change (fillBits z (prev hh j.val j.isLt.le)=true → scan z (j.val+1)=true) ∧
      (z ⟨j.val+1,jl⟩=true → scan z (j.val+1)=true)
    rw [filledPrev,scan,bitAt,dif_pos jl]
    exact ⟨fun e=>(orT _ _).mpr (Or.inl e),fun e=>(orT _ _).mpr (Or.inr e)⟩
  · obtain ⟨i,hi⟩ := yes
    have a : i.val=0 ∨ i.val=1 := by have :=i.isLt; omega
    rcases a with a|a
    · apply (orT _ _).mpr
      left
      change z ⟨0,by omega⟩=true
      exact (show i=(⟨0,by omega⟩ : Fin h) from Fin.ext a) ▸ hi
    · apply (orT _ _).mpr
      right
      change z ⟨1,by omega⟩=true
      exact (show i=(⟨1,by omega⟩ : Fin h) from Fin.ext a) ▸ hi

theorem exactLogic {h : Nat} (hh : 2≤h) (w : Signal h→Bool) (s : Sel h→C3) (ok : Formula hh w s) :
    (∃ i, baseWord w i=true) ∧ w=fillBits (baseWord w) ∧ s=fillSel hh w := by
  refine ⟨finalOR hh w s ok,?_ ,funext fun j=>(ok.1 j).2⟩
  funext x
  cases x with
  | inl i => rfl
  | inr j =>
    have r := prefixForm hh w (stepFormula hh w s ok) (j.val+1) (by have :=j.isLt; omega)
    simpa [prev,fillBits] using r

end BooleanLogic

section Build

abbrev Inside (h : Nat) := (Core h⊕Fin h) ⊕ (Rules h×Fin 7)
abbrev V (h : Nat) := Fin h⊕(C3⊕Inside h)

def pal {h : Nat} (a : C3) : V h := Sum.inr (Sum.inl a)
def core {h : Nat} (i : Core h) : V h := Sum.inr (Sum.inr (Sum.inl (Sum.inl i)))
def wire {h : Nat} (i : Signal h) : V h := core (Sum.inl i)
def rhs {h : Nat} (i : Fin h) : V h := Sum.inr (Sum.inr (Sum.inl (Sum.inr i)))
def lhs {h : Nat} (i : Fin h) : V h := wire (Sum.inl i)
def help {h : Nat} (r : Rules h) (i : Fin 7) : V h := Sum.inr (Sum.inr (Sum.inr (r,i)))

def endpoints {h : Nat} (hh : 2≤h) (r : Rules h) : PV→V h
  | Sum.inl false => core (rule hh r).a
  | Sum.inl true => core (rule hh r).b
  | Sum.inr i => help r i

noncomputable def pvNorm {h : Nat} (hh : 2≤h) (r : Rules h) : Equiv.Perm C3 :=
  norm (rule hh r).ca (rule hh r).cb

def ruleSame {h : Nat} (hh : 2≤h) (r : Rules h) : Bool := decide ((rule hh r).ca=(rule hh r).cb)

inductive Arrow {h : Nat} (hh : 2≤h) : V h→V h→Prop
  | palette (a b : C3) (e : a≠b) : Arrow hh (pal a) (pal b)
  | wireBan (i : Signal h) : Arrow hh (wire i) (pal 2)
  | rightBan (i : Fin h) : Arrow hh (rhs i) (pal 0)
  | pair (i : Fin h) : Arrow hh (lhs i) (rhs i)
  | spokeL (i : Fin h) : Arrow hh (Sum.inl i) (lhs i)
  | spokeR (i : Fin h) : Arrow hh (Sum.inl i) (rhs i)
  | blockBan (r : Rules h) (i : Fin 7) (a : C3) (mem : a∈pairBan (ruleSame hh r) i) :
    Arrow hh (help r i) (pal (pvNorm hh r a))
  | blockEdge (r : Rules h) (a b : PV) (mem : (a,b)∈pairEdges (ruleSame hh r)) :
    Arrow hh (endpoints hh r a) (endpoints hh r b)

theorem noExternal {s : Bool} (a b : Bool) : (Sum.inl a,Sum.inl b)∉pairEdges s := by
  cases a <;> cases b <;> cases s <;> decide +kernel

theorem endpointDistinct {h : Nat} (hh : 2≤h) (r : Rules h)
    (a b : PV) (mem : (a,b)∈pairEdges (ruleSame hh r)) : endpoints hh r a≠endpoints hh r b := by
  rcases a with a|i <;> rcases b with b|j
  · exact (noExternal a b mem).elim
  · cases a <;> simp [endpoints,core,help]
  · cases b <;> simp [endpoints,core,help]
  · intro eq
    apply pairNoLoop _ _ _ mem
    simp only [endpoints,help,Sum.inr.injEq,Prod.mk.injEq,true_and] at eq
    rw [eq]

theorem arrowDistinct {h : Nat} {hh : 2≤h} {u v : V h} (e : Arrow hh u v) : u≠v := by
  cases e with
  | blockEdge r a b e => exact endpointDistinct hh r a b e
  | palette c d e => simpa [pal] using e
  | wireBan => simp [wire,core,pal]
  | rightBan => simp [rhs,pal]
  | pair => simp [lhs,wire,core,rhs]
  | spokeL => simp [lhs,wire,core]
  | spokeR => simp [rhs]
  | blockBan => simp [help,pal]

def shape {h : Nat} (hh : 2≤h) : SimpleGraph (V h) where
  Adj u v := Arrow hh u v ∨ Arrow hh v u
  symm := ⟨fun _ _ h=>h.symm⟩
  loopless := ⟨fun _ h=>h.elim (fun h=>arrowDistinct h rfl) (fun h=>arrowDistinct h rfl)⟩

theorem markLinks {h : Nat} (hh : 2≤h) (i : Fin h) (u : V h) :
    (shape hh).Adj (Sum.inl i) u ↔ u=lhs i ∨ u=rhs i := by
  have eps (r : Rules h) (v : PV) : endpoints hh r v≠Sum.inl i := by
    rcases v with v|v
    · cases v <;> simp [endpoints,core]
    · simp [endpoints,help]
  have go {a b : V h} (e : Arrow hh a b) : a=Sum.inl i → b=lhs i ∨ b=rhs i := by
    cases e with
    | spokeL j =>
      intro e
      obtain rfl := Sum.inl.inj e
      exact Or.inl rfl
    | spokeR j =>
      intro e
      obtain rfl := Sum.inl.inj e
      exact Or.inr rfl
    | blockEdge r a b e => exact fun e=>(eps r a e).elim
    | _ => simp [pal,wire,core,rhs,lhs,help]
  have back {a b : V h} (e : Arrow hh a b) : b≠Sum.inl i := by
    cases e with
    | blockEdge r a b e => exact eps r b
    | _ => simp [pal,wire,core,rhs,lhs,help]
  constructor
  · intro h
    rcases h with p|p
    · exact go p rfl
    · exact (back p rfl).elim
  · rintro (rfl|rfl)
    · exact Or.inl (Arrow.spokeL i)
    · exact Or.inl (Arrow.spokeR i)

def proper {h : Nat} (hh : 2≤h) (f : V h→C3) : Prop :=
  ∀ a b,(shape hh).Adj a b→f a≠f b

def fullColor {h : Nat} (hh : 2≤h) (f : V h→C3) : Prop :=
  (∀ a,f (pal a)=a) ∧ proper hh f

def wordOf {h : Nat} (f : V h→C3) : Fin h→C3 := f ∘ Sum.inl

noncomputable def pairRead {h : Nat} (hh : 2≤h) (f : V h→C3) (r : Rules h) : Fin 7→C3 :=
  fun i=>(pvNorm hh r).symm (f (help r i))

theorem readAt {h : Nat} (hh : 2≤h) (f : V h→C3) (r : Rules h) (v : PV) :
    (pvNorm hh r).symm (f (endpoints hh r v)) =
      pcolor ((pvNorm hh r).symm (f (core (rule hh r).a)))
        ((pvNorm hh r).symm (f (core (rule hh r).b))) (pairRead hh f r) v := by
  rcases v with v|v
  · cases v <;> rfl
  · rfl

theorem localGraph {h : Nat} (hh : 2≤h) (f : V h→C3) (r : Rules h)
    (p : ∀ a,f (pal a)=a) :
    pairOk (ruleSame hh r) ((pvNorm hh r).symm (f (core (rule hh r).a)))
      ((pvNorm hh r).symm (f (core (rule hh r).b))) (pairRead hh f r) ↔
      (∀ i a,a∈pairBan (ruleSame hh r) i → f (help r i)≠f (pal (pvNorm hh r a))) ∧
      (∀ a b,(a,b)∈pairEdges (ruleSame hh r)→f (endpoints hh r a)≠f (endpoints hh r b)) := by
  unfold pairOk
  rw [List.all_eq_true]
  constructor
  · rintro ⟨u,v⟩
    refine ⟨fun i a ma eq=>?_ ,fun a b mb eq=>?_⟩
    · have e := congrArg (pvNorm hh r).symm (eq.trans (p _))
      rw [Equiv.symm_apply_apply] at e
      change pairRead hh f r i=a at e
      exact u i (e.symm ▸ ma)
    · have e := of_decide_eq_true (v (a,b) mb)
      exact e ((readAt _ _ _ _).symm.trans ((congrArg (pvNorm hh r).symm eq).trans (readAt _ _ _ _)))
  · rintro ⟨i,e⟩
    refine ⟨fun j hj=>i j _ hj ?_ ,fun pair hp=>?_⟩
    · rw [p]
      exact ((pvNorm hh r).apply_symm_apply _).symm
    · rcases pair with ⟨a,b⟩
      apply decide_eq_true
      rw [← readAt,← readAt]
      exact fun he=>e a b hp ((pvNorm hh r).symm.injective he)

theorem forbidsNo {s : Bool} {a b : C3} {z : Fin 7→C3} (ok : pairOk s a b z) :
    ¬(a=0 ∧ b=canonB s) := by
  intro no
  have pos : 0<(pairChoices s a b).card := Finset.card_pos.mpr
    ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok⟩⟩
  rw [pairSize,if_pos no] at pos
  omega

theorem knownRules {h : Nat} (hh : 2≤h) (f : V h→C3) (ok : fullColor hh f) :
    ∀ r : Rules h,Permits (rule hh r) (f ∘ core) := by
  intro r
  have prop := (localGraph hh f r ok.1).mpr
    ⟨fun i a h=>ok.2 _ _ (Or.inl (Arrow.blockBan r i a h)),
      fun a b h=>ok.2 _ _ (Or.inl (Arrow.blockEdge r a b h))⟩
  rintro ⟨a,b⟩
  apply forbidsNo prop
  change f (core (rule hh r).a)=(rule hh r).ca at a
  change f (core (rule hh r).b)=(rule hh r).cb at b
  simp only [a,b,pvNorm,ruleSame]
  exact ⟨(Equiv.symm_apply_eq _).mpr (normA ..).symm,(Equiv.symm_apply_eq _).mpr (normB ..).symm⟩

theorem colorWires {h : Nat} (hh : 2≤h) (f : V h→C3) (ok : fullColor hh f) :
    ∃ w : Signal h→Bool, (∀ i,f (wire i)=bcolor (w i)) ∧
      Formula hh w (fun j=>f (core (Sum.inr j))) := by
  have legal (i : Signal h) : f (wire i)≠2 := by
    have x := ok.2 _ _ (Or.inl (Arrow.wireBan i))
    rwa [ok.1 2] at x
  choose w hw using fun i=>bcolor_range _ (legal i)
  refine ⟨w,fun i=>(hw i).symm,(formulaRules hh _ _).mp ?_⟩
  have eq : f ∘ core=encoding w (fun j=>f (core (Sum.inr j))) := by
    funext j
    cases j
    · exact (hw _).symm
    · rfl
  rw [← eq]
  exact knownRules hh f ok

theorem colorMarks {h : Nat} (hh : 2≤h) (f : V h→C3) (ok : fullColor hh f) :
    ∀ i,(f (lhs i)=leftMark (wordOf f i)) ∧ f (rhs i)=rightMark (wordOf f i) := by
  intro i
  apply (markPair _ _ _).mp
  refine ⟨?_,?_,ok.2 _ _ (Or.inl (Arrow.pair i)),
    ok.2 _ _ (Or.inl (Arrow.spokeL i)),ok.2 _ _ (Or.inl (Arrow.spokeR i))⟩
  · have x := ok.2 _ _ (Or.inl (Arrow.wireBan (Sum.inl i)))
    rwa [ok.1 2] at x
  · have x := ok.2 _ _ (Or.inl (Arrow.rightBan i))
    rwa [ok.1 0] at x

def dat {h : Nat} (x : Fin h→C3) : Fin h→Bool := fun i=>decide (x i≠0)

theorem knownCore {h : Nat} (hh : 2≤h) (f : V h→C3) (ok : fullColor hh f) :
    (∃ i,wordOf f i≠0) ∧ f ∘ core=encoding (fillBits (dat (wordOf f))) (fillSel hh (fillBits (dat (wordOf f)))) := by
  obtain ⟨w,hw,hf⟩ := colorWires hh f ok
  obtain ⟨pos,eq,sel⟩ := exactLogic hh _ _ hf
  have e : baseWord w = dat (wordOf f) := by
    funext j
    apply (bcolor_eq _ _).mp
    exact (hw (Sum.inl j)).symm.trans ((colorMarks hh f ok j).1.trans (markBit _))
  rw [e] at pos eq
  refine ⟨?_,?_⟩
  · obtain ⟨i,hi⟩ := pos
    exact ⟨i,of_decide_eq_true hi⟩
  · funext i
    cases i with
    | inl i => exact (hw i).trans (by rw [eq];rfl)
    | inr j =>
      have h := congrFun sel j
      rw [eq] at h
      exact h

theorem fullUnique {h : Nat} (hh : 2≤h) (f g : V h→C3) (hf : fullColor hh f) (hg : fullColor hh g)
    (eq : wordOf f=wordOf g) : f=g := by
  have ec : f ∘ core=g ∘ core := (knownCore hh f hf).2.trans (eq.symm ▸ (knownCore hh g hg).2.symm)
  have p (r : Rules h) : pairRead hh f r=pairRead hh g r := by
    have a := (localGraph hh f r hf.1).mpr ⟨fun i a h=>hf.2 _ _ (Or.inl (Arrow.blockBan r i a h)),
      fun a b h=>hf.2 _ _ (Or.inl (Arrow.blockEdge r a b h))⟩
    have b := (localGraph hh g r hg.1).mpr ⟨fun i a h=>hg.2 _ _ (Or.inl (Arrow.blockBan r i a h)),
      fun a b h=>hg.2 _ _ (Or.inl (Arrow.blockEdge r a b h))⟩
    have el : f (core (rule hh r).a)=g (core (rule hh r).a) := congrFun ec _
    have er : f (core (rule hh r).b)=g (core (rule hh r).b) := congrFun ec _
    rw [← el,← er] at b
    obtain ⟨z,hz,uniq⟩ := (localForbid _ _ _ _).mpr (knownRules hh f hf r)
    exact (uniq _ a).trans (uniq _ b).symm
  funext u
  rcases u with j|j|((i|j)|⟨r,j⟩)
  · exact congrFun eq j
  · exact (hf.1 j).trans (hg.1 j).symm
  · exact congrFun ec i
  · exact ((colorMarks hh f hf j).2).trans (by rw [eq]; exact (colorMarks hh g hg j).2.symm)
  · exact (pvNorm hh r).symm.injective (congrFun (p r) j)

theorem fullExists {h : Nat} (hh : 2≤h) (x : Fin h→C3) (yes : ∃ i,x i≠0) :
    ∃ f : V h→C3, fullColor hh f ∧ wordOf f=x := by
  classical
  let w := fillBits (dat x)
  let seq := fillSel hh w
  let e := encoding w seq
  have yes' : ∃ i,dat x i=true := by obtain ⟨i,hi⟩ := yes; exact ⟨i,decide_eq_true hi⟩
  have c := (formulaRules hh w seq).mpr (fillFormula hh (dat x) yes')
  have ex (r : Rules h) : ∃ z, pairOk (ruleSame hh r) ((pvNorm hh r).symm (e (rule hh r).a))
      ((pvNorm hh r).symm (e (rule hh r).b)) z := ((localForbid _ _ _ _).mpr (c r)).exists
  choose z hz using ex
  let f : V h→C3 := Sum.elim x (Sum.elim id
    (Sum.elim (Sum.elim e (fun j=>rightMark (x j))) (fun p=>pvNorm hh p.1 (z p.1 p.2))))
  have palF (a : C3) : f (pal a)=a := rfl
  have leftF (i : Fin h) : f (lhs i)=leftMark (x i) := (markBit _).symm
  have pairF (i : Fin h) := (markPair (x i) (f (lhs i)) (f (rhs i))).mpr ⟨leftF i,rfl⟩
  have localF (r : Rules h) :
      (∀ i a,a∈pairBan (ruleSame hh r) i → f (help r i)≠f (pal (pvNorm hh r a))) ∧
      (∀ a b,(a,b)∈pairEdges (ruleSame hh r)→f (endpoints hh r a)≠f (endpoints hh r b)) := by
    apply (localGraph hh f r palF).mp
    have pair : pairRead hh f r=z r := by
      funext i
      exact (pvNorm hh r).symm_apply_apply _
    rw [pair]
    exact hz r
  have safe (u v : V h) (l : Arrow hh u v) : f u≠f v := by
    cases l with
    | palette _ _ e=>exact e
    | wireBan i=>change bcolor (w i)≠2; cases w i <;> decide
    | rightBan i=>exact (pairF i).2.1
    | pair i=>exact (pairF i).2.2.1
    | spokeL i=>exact (pairF i).2.2.2.1
    | spokeR i=>exact (pairF i).2.2.2.2
    | blockBan r i a h=>exact (localF r).1 i a h
    | blockEdge r a b h=>exact (localF r).2 a b h
  exact ⟨f,⟨palF,fun a b h=>h.elim (safe a b) (fun h=>(safe b a h).symm)⟩,rfl⟩

end Build

section Counting

def keepA {h : Nat} (S : Finset (Fin h)) : V h→Prop
  | Sum.inl i => i∈S
  | Sum.inr _ => True

def Part {h : Nat} (hh : 2≤h) (S : Finset (Fin h)) (w : Fin h→C3) (f : V h→C3) : Prop :=
  (∀ a,¬keepA S a→f a=0) ∧ (∀ i,f (pal i)=i) ∧
  (∀ i∈S,wordOf f i=w i) ∧ ∀ a b,keepA S a→keepA S b→(shape hh).Adj a b→f a≠f b

def Fpart {h : Nat} (hh : 2≤h) (S : Finset (Fin h)) (w : Fin h→C3) (f : V h→C3) : Prop :=
  fullColor hh f ∧ ∀ i∈S,wordOf f i=w i

theorem partExtend {h : Nat} (hh : 2≤h) (S : Finset (Fin h)) (w : Fin h→C3) :
    Nonempty ({f // Part hh S w f} ≃ {f // Fpart hh S w f}) := by
  classical
  let third (f : {f // Part hh S w f}) (i : Fin h) :=
    Classical.choose (markThird (f.val (lhs i)) (f.val (rhs i))
      (f.property.2.2.2 (lhs i) (rhs i) trivial trivial (Or.inl (Arrow.pair i))))
  have third_spec (f : {f // Part hh S w f}) (i : Fin h) :
      (third f i≠f.val (lhs i) ∧ third f i≠f.val (rhs i)) ∧
      ∀ a : C3,a≠f.val (lhs i) ∧ a≠f.val (rhs i) → a=third f i :=
    Classical.choose_spec (markThird _ _
      (f.property.2.2.2 (lhs i) (rhs i) trivial trivial (Or.inl (Arrow.pair i))))
  let fill (f : {f // Part hh S w f}) (a : V h) : C3 :=
    a.elim (fun i=>if i∈S then f.val (Sum.inl i) else third f i) (fun u=>f.val (Sum.inr u))
  have same (f : {f // Part hh S w f}) (a : V h) (ka : keepA S a) : fill f a=f.val a := by
    rcases a with a|a
    · exact if_pos ka
    · rfl
  have fill_ok (f : {f // Part hh S w f}) : Fpart hh S w (fill f) := by
    refine ⟨⟨f.property.2.1,?_⟩,fun i hi=>(same f (Sum.inl i) hi).trans (f.property.2.2.1 i hi)⟩
    have a (i : Fin h) : fill f (Sum.inl i)≠fill f (lhs i) ∧ fill f (Sum.inl i)≠fill f (rhs i) := by
      by_cases ki : i∈S
      · rw [same f (Sum.inl i) ki]
        exact ⟨f.property.2.2.2 (Sum.inl i) (lhs i) ki trivial (Or.inl (Arrow.spokeL i)),
          f.property.2.2.2 (Sum.inl i) (rhs i) ki trivial (Or.inl (Arrow.spokeR i))⟩
      · change (if i∈S then f.val (Sum.inl i) else third f i)≠f.val (lhs i) ∧
          (if i∈S then f.val (Sum.inl i) else third f i)≠f.val (rhs i)
        rw [if_neg ki]
        exact (third_spec f i).1
    have both (u v : V h) (ku : keepA S u) (kv : keepA S v) (e : Arrow hh u v) :
        fill f u≠fill f v := by
      rw [same f _ ku,same f _ kv]
      exact f.property.2.2.2 _ _ ku kv (Or.inl e)
    have safe (u v : V h) (e : Arrow hh u v) : fill f u≠fill f v := by
      cases e with
      | spokeL i => exact (a i).1
      | spokeR i => exact (a i).2
      | blockEdge r u v e =>
        have ke (u : PV) : keepA S (endpoints hh r u) := by
          rcases u with u|u
          · cases u <;> trivial
          · trivial
        exact both _ _ (ke u) (ke v) (Arrow.blockEdge r u v e)
      | palette a b e => exact both (pal a) (pal b) trivial trivial (Arrow.palette a b e)
      | wireBan i => exact both (wire i) (pal 2) trivial trivial (Arrow.wireBan i)
      | rightBan i => exact both (rhs i) (pal 0) trivial trivial (Arrow.rightBan i)
      | pair i => exact both (lhs i) (rhs i) trivial trivial (Arrow.pair i)
      | blockBan r i a e => exact both (help r i) (pal _) trivial trivial (Arrow.blockBan r i a e)
    intro u v e
    exact e.elim (safe u v) (fun e=>(safe v u e).symm)
  let cut (f : {f // Fpart hh S w f}) (a : V h) : C3 := if keepA S a then f.val a else 0
  have cut_ok (f : {f // Fpart hh S w f}) : Part hh S w (cut f) := by
    refine ⟨fun _ h=>if_neg h,fun i=>by simpa [cut,keepA,pal] using f.property.1.1 i,?_ ,?_⟩
    · intro i hi
      have e : keepA S (Sum.inl i) := hi
      simpa only [wordOf,Function.comp_apply,cut,if_pos e] using f.property.2 i hi
    · intro a b ka kb adj
      simp only [cut,if_pos ka,if_pos kb]
      exact f.property.1.2 a b adj
  refine ⟨{
    toFun := fun f=>⟨fill f,fill_ok f⟩
    invFun := fun f=>⟨cut f,cut_ok f⟩
    left_inv := ?_
    right_inv := ?_ }⟩
  · intro f
    apply Subtype.ext
    funext a
    change (if keepA S a then fill f a else 0)=f.val a
    by_cases ka : keepA S a
    · rw [if_pos ka,same f _ ka]
    · rw [if_neg ka,f.property.1 _ ka]
  · intro f
    apply Subtype.ext
    funext a
    change fill ⟨cut f,cut_ok f⟩ a=f.val a
    by_cases k : keepA S a
    · rw [same _ _ k]
      exact if_pos k
    · rcases a with i|i
      · change i∉S at k
        change (if i∈S then cut f (Sum.inl i) else third ⟨cut f,cut_ok f⟩ i)=_
        rw [if_neg k]
        symm
        apply (third_spec _ i).2
        change f.val (Sum.inl i)≠cut f (lhs i) ∧ f.val (Sum.inl i)≠cut f (rhs i)
        have a : cut f (lhs i)=f.val (lhs i) := if_pos trivial
        have b : cut f (rhs i)=f.val (rhs i) := if_pos trivial
        rw [a,b]
        exact ⟨f.property.1.2 _ _ (Or.inl (Arrow.spokeL i)),f.property.1.2 _ _ (Or.inl (Arrow.spokeR i))⟩
      · exact (k trivial).elim

theorem colourWords {h : Nat} (hh : 2≤h) (S : Finset (Fin h)) (w : Fin h→C3) :
    Nonempty ({f // Fpart hh S w f} ≃
      {x : Fin h→C3 // (∃ i,x i≠0) ∧ ∀ i∈S,x i=w i}) := by
  let F : {f // Fpart hh S w f} → {x : Fin h→C3 // (∃ i,x i≠0) ∧ ∀ i∈S,x i=w i} :=
    fun f=>⟨wordOf f.val,(knownCore hh f.val f.property.1).1,f.property.2⟩
  have i : Function.Injective F := by
    intro a b e
    exact Subtype.ext (fullUnique hh a.val b.val a.property.1 b.property.1 (congrArg Subtype.val e))
  have s : Function.Surjective F := by
    rintro ⟨x,yes,pin⟩
    obtain ⟨f,hf,eq⟩ := fullExists hh x yes
    exact ⟨⟨f,hf,fun i hi=> (congrFun eq i).trans (pin i hi)⟩,Subtype.ext eq⟩
  exact ⟨Equiv.ofBijective F ⟨i,s⟩⟩

theorem pinsCount {h : Nat} (S : Finset (Fin h)) (w : Fin h→C3) :
    Nat.card {x : Fin h→C3 // ∀ i∈S,x i=w i}=3^(h-S.card) := by
  classical
  let A := {i : Fin h // i∉S}
  let D (x : A→C3) (i : Fin h) := if hi : i∈S then w i else x ⟨i,hi⟩
  let e : (A→C3) ≃ {x : Fin h→C3 // ∀ i∈S,x i=w i} :=
    { toFun := fun x=>⟨D x,fun i h=>dif_pos h⟩
      invFun := fun x i=>x.val i.val
      left_inv := fun f=>by funext i; exact dif_neg i.property
      right_inv := fun f=>by
        apply Subtype.ext
        funext i
        by_cases hi : i∈S
        · exact (dif_pos hi).trans (f.property _ hi).symm
        · exact dif_neg hi }
  rw [← Nat.card_congr e,Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (fun i : Fin h=>i∈S),Fintype.card_fin,Fintype.card_coe]

theorem countNonzero {h : Nat} (S : Finset (Fin h)) (w : Fin h→C3) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    Nat.card {x : Fin h→C3 // (∃ i,x i≠0) ∧ ∀ i∈S,x i=w i}
      = 3^(h-S.card)-(if ∀ i∈S,w i=0 then 1 else 0) := by
  classical
  let U := (Finset.univ : Finset (Fin h→C3)).filter (fun x=>∀ i∈S,x i=w i)
  let z : Fin h→C3 := fun _=>0
  have mem (x : Fin h→C3) : x∈U ↔ ∀ i∈S,x i=w i := by simp [U]
  have zero : z∈U ↔ ∀ i∈S,w i=0 := by
    rw [mem]
    exact ⟨fun h i hi=>(h i hi).symm,fun h i hi=>(h i hi).symm⟩
  have dif (x : Fin h→C3) : x≠z ↔ ∃ i,x i≠0 := by
    constructor
    · by_contra! h
      exact h.1 (funext h.2)
    · rintro ⟨i,hi⟩ e
      exact hi (congrFun e i)
  have eu : Nat.card ↥U=3^(h-S.card) := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight mem),pinsCount]
  let e : {x : Fin h→C3 // (∃ i,x i≠0) ∧ ∀ i∈S,x i=w i} ≃ ↥(U.erase z) :=
    Equiv.subtypeEquivRight (fun x=>by rw [Finset.mem_erase,dif,mem])
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_erase_eq_ite]
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at eu
  rw [eu]
  by_cases z' : z∈U
  · rw [if_pos z',if_pos (zero.mp z')]
  · rw [if_neg z',if_neg (fun p=>z' (zero.mpr p)),Nat.sub_zero]

def num (h : Nat) : Nat := h+(3+Fintype.card (Inside h))

noncomputable def numbering (h : Nat) : Fin (num h) ≃ V h :=
  (finSumFinEquiv : Fin h⊕Fin (3+Fintype.card (Inside h))≃_).symm.trans
    (Equiv.sumCongr (Equiv.refl _) ((finSumFinEquiv : Fin 3⊕Fin (Fintype.card (Inside h))≃_).symm.trans
      (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin _).symm)))

theorem markIndex {h : Nat} (i : Fin h) : ((numbering h).symm (Sum.inl i)).val=i.val := rfl
theorem palIndex {h : Nat} (i : C3) : ((numbering h).symm (pal i)).val=h+i.val := rfl
theorem bodyIndex {h : Nat} (i : Inside h) : h+3≤((numbering h).symm (Sum.inr (Sum.inr i))).val := by
  change h+3≤h+(3+(Fintype.equivFin _ i).val)
  omega

def indexed {h : Nat} (hh : 2≤h) : SimpleGraph (Fin (num h)) where
  Adj a b := (shape hh).Adj (numbering h a) (numbering h b)
  symm := ⟨fun _ _ h=>h.symm⟩
  loopless := ⟨fun a h=>(shape hh).loopless.irrefl _ h⟩

theorem idxFrame {h : Nat} (hh : 2≤h) : frame h (num h) (indexed hh) := by
  refine ⟨by unfold num; omega,fun i j ne a b ha hb=>?_⟩
  have e : (numbering h).symm (pal i)=a := Fin.ext ((palIndex i).trans ha.symm)
  have f : (numbering h).symm (pal j)=b := Fin.ext ((palIndex j).trans hb.symm)
  rw [← e,← f]
  change (shape hh).Adj (numbering h ((numbering h).symm (pal i))) (numbering h ((numbering h).symm (pal j)))
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact Or.inl (Arrow.palette i j ne)

theorem renKeep {h : Nat} (S : Finset (Fin h)) (j : V h) :
    kept S ((numbering h).symm j) ↔ keepA S j := by
  rcases j with i|i|i
  · have hi : h≤num h := by unfold num; omega
    have e : (numbering h).symm (Sum.inl i) = port hi i := Fin.ext (markIndex i)
    rw [e]
    exact keepPort hi S i
  · exact iff_true_intro (Or.inl (by change h≤((numbering h).symm (pal i)).val; rw [palIndex]; omega))
  · exact iff_true_intro (Or.inl ((by omega : h≤h+3).trans (bodyIndex i)))

theorem renGood {h : Nat} (hh : 2≤h) (S : Finset (Fin h)) (w : Fin h→C3)
    (f : Fin (num h)→C3) :
    Good (indexed hh) S w f ↔ Part hh S w (f ∘ (numbering h).symm) := by
  let e := numbering h
  constructor
  · intro p
    refine ⟨fun a ka=>p.1 _ (fun h=>ka ((renKeep _ _).mp h)),
      fun i=>p.2.1 i _ (palIndex i),fun i hi=>p.2.2.1 i hi _ (markIndex i),?_⟩
    intro a b ka kb ed
    have k : (indexed hh).Adj (e.symm a) (e.symm b) := by
      change (shape hh).Adj (e (e.symm a)) (e (e.symm b))
      simpa only [e.apply_symm_apply] using ed
    exact p.2.2.2 _ _ ((renKeep _ _).mpr ka) ((renKeep _ _).mpr kb) k
  · intro p
    refine ⟨?_ ,?_ ,?_ ,?_⟩
    · intro a na
      obtain ⟨a,rfl⟩ := e.symm.surjective a
      exact p.1 a (fun h=>na ((renKeep _ _).mpr h))
    · intro i a eq
      have a' : e.symm (pal i)=a := Fin.ext ((palIndex i).trans eq.symm)
      exact a' ▸ p.2.1 i
    · intro i hi a eq
      have a' : e.symm (Sum.inl i)=a := Fin.ext ((markIndex i).trans eq.symm)
      exact a' ▸ p.2.2.1 i hi
    · intro a b ka kb ed
      obtain ⟨a,rfl⟩ := e.symm.surjective a
      obtain ⟨b,rfl⟩ := e.symm.surjective b
      apply p.2.2.2 a b ((renKeep _ _).mp ka) ((renKeep _ _).mp kb)
      change (shape hh).Adj (e (e.symm a)) (e (e.symm b)) at ed
      simpa only [e.apply_symm_apply] using ed

theorem idxCounts {h : Nat} (hh : 2≤h) : Counts (h:=h) (indexed hh) := by
  classical
  intro S w
  let e := Equiv.arrowCongr (numbering h) (Equiv.refl C3)
  let z : ↥(ways (indexed hh) S w) ≃ {f // Part hh S w f} :=
    Equiv.subtypeEquiv e (fun x=>(waysMem _ _ _ _).trans (renGood hh S w x))
  obtain ⟨f⟩ := partExtend hh S w
  obtain ⟨g⟩ := colourWords hh S w
  rw [← Fintype.card_coe,← Nat.card_eq_fintype_card,Nat.card_congr ((z.trans f).trans g)]
  exact countNonzero S w

theorem idxFull {h : Nat} (hh : 2≤h) :
    (fullSet h (num h) (indexed hh)).card≤h-2 := by
  classical
  let e := numbering h
  let m (j : Sel h) := e.symm (core (Sum.inr j))
  let b : Sel h↪Fin (num h) := ⟨m,fun i j ne=>by
    have u := e.symm.injective ne
    simpa [core] using u⟩
  have sub : fullSet h (num h) (indexed hh) ⊆ Finset.univ.map b := by
    intro u hu
    obtain ⟨v,rfl⟩ := e.symm.surjective u
    have z := (fullMem (idxFrame hh).1 (indexed hh) _).mp hu
    rcases v with i|i|((i|i)|⟨r,j⟩)
    · rw [markIndex] at z
      have := i.isLt
      omega
    · change h+3≤(e.symm (pal i)).val ∧ _ at z
      rw [palIndex] at z
      have := i.isLt
      omega
    · cases i with
      | inr j => exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
      | inl j =>
        apply (z.2 2 ?_).elim
        have pa : palette (idxFrame hh).1 2=e.symm (pal 2) := Fin.ext (palIndex (2:C3)).symm
        rw [pa]
        change (shape hh).Adj (e (e.symm (wire j))) (e (e.symm (pal 2)))
        rw [e.apply_symm_apply,e.apply_symm_apply]
        exact Or.inl (Arrow.wireBan j)
    · apply (z.2 0 ?_).elim
      have pa : palette (idxFrame hh).1 0=e.symm (pal 0) := Fin.ext (palIndex (0:C3)).symm
      rw [pa]
      change (shape hh).Adj (e (e.symm (rhs i))) (e (e.symm (pal 0)))
      rw [e.apply_symm_apply,e.apply_symm_apply]
      exact Or.inl (Arrow.rightBan i)
    · obtain ⟨a,ha⟩ := pairBanNonempty (ruleSame hh r) j
      apply (z.2 (pvNorm hh r a) ?_).elim
      have pa : palette (idxFrame hh).1 (pvNorm hh r a)=e.symm (pal (pvNorm hh r a)) :=
        Fin.ext (palIndex _).symm
      rw [pa]
      change (shape hh).Adj (e (e.symm (help r j))) (e (e.symm (pal (pvNorm hh r a))))
      rw [e.apply_symm_apply,e.apply_symm_apply]
      exact Or.inl (Arrow.blockBan r j a ha)
  exact (Finset.card_le_card sub).trans_eq (by rw [Finset.card_map,Finset.card_univ,Fintype.card_fin])

theorem idxDegree {h : Nat} (hh : 2≤h) : degreeTotal (h:=h) (indexed hh)≤2*h := by
  classical
  let e := numbering h
  let P := (Finset.univ : Finset (Fin (num h))).filter (fun v=>v.val<h)
  have le : h≤num h := by unfold num; omega
  have degBound (a : Fin (num h)) (ha : a∈P) : deg (indexed hh) a≤2 := by
    let i : Fin h := ⟨a.val,(Finset.mem_filter.mp ha).2⟩
    have eq : a=e.symm (Sum.inl i) := Fin.ext (markIndex i).symm
    unfold deg
    have sub : Finset.univ.filter ((indexed hh).Adj a) ⊆ {e.symm (lhs i),e.symm (rhs i)} := by
      intro b hb
      have ad := (Finset.mem_filter.mp hb).2
      rw [eq] at ad
      change (shape hh).Adj (e (e.symm (Sum.inl i))) (e b) at ad
      rw [e.apply_symm_apply] at ad
      rcases (markLinks hh i _).mp ad with z|z
      · exact Finset.mem_insert.mpr (Or.inl ((e.symm_apply_apply b).symm.trans (congrArg e.symm z)))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
          ((e.symm_apply_apply b).symm.trans (congrArg e.symm z))))
    exact (Finset.card_le_card sub).trans Finset.card_le_two
  have pc : P.card=h := by rw [Fin.card_filter_val_lt,min_eq_right le]
  calc
    _ ≤ ∑ a∈P,(2:Nat) := Finset.sum_le_sum degBound
    _ = _ := by simp [pc,nsmul_eq_mul,Nat.mul_comm]

theorem solution (h k d : Nat) (hh : 2≤h) :
    (∃ (n : Nat) (G : SimpleGraph (Fin n)),frame h n G ∧ (fullSet h n G).card≤k ∧
      degreeTotal (h:=h) G≤d ∧ Counts (h:=h) G) ↔ h≤k+2 ∧ 2*h≤d := by
  constructor
  · rintro ⟨n,G,fr,fl,de,co⟩
    exact ⟨(widthLower fr co).trans (by omega),(degreeLower fr hh co).trans de⟩
  · rintro ⟨hk,hd⟩
    exact ⟨num h,indexed hh,idxFrame hh,(idxFull hh).trans (by omega),(idxDegree hh).trans hd,idxCounts hh⟩

end Counting

end PEqualNP.Outside.L_meta_70825_aux

open PEqualNP.Outside.L_meta_70825_aux in
set_option maxHeartbeats 450000 in
theorem PEqualNP.Outside.L_meta_70825 :
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let frame := fun (h n : Nat) (G : SimpleGraph (Fin n)) =>
    h+3 ≤ n ∧ ∀ i j : Fin 3, i ≠ j → ∀ u v : Fin n,
      u.val = h+i.val → v.val = h+j.val → G.Adj u v
  let full := fun (h n : Nat) (G : SimpleGraph (Fin n)) =>
    ((Finset.univ : Finset (Fin n)).filter (fun u => h+3 ≤ u.val ∧
      ∀ i : Fin 3, ∀ v : Fin n, v.val = h+i.val → ¬G.Adj u v)).card
  ∀ h k d : Nat, 2 ≤ h →
    ((∃ (n : Nat) (G : SimpleGraph (Fin n)), frame h n G ∧ full h n G ≤ k ∧
      ((Finset.univ : Finset (Fin n)).filter (fun v => v.val < h)).sum
        (fun v => ((Finset.univ : Finset (Fin n)).filter (fun u => G.Adj v u)).card) ≤ d ∧
      ∀ (S : Finset (Fin h)) (w : Fin h → Fin 3),
        let kept := fun v : Fin n => h ≤ v.val ∨ ∃ i ∈ S, i.val = v.val
        ((Finset.univ : Finset (Fin n → Fin 3)).filter (fun f =>
          (∀ v, ¬kept v → f v = 0) ∧
          (∀ i : Fin 3, ∀ v : Fin n, v.val = h+i.val → f v = i) ∧
          (∀ i ∈ S, ∀ v : Fin n, v.val = i.val → f v = w i) ∧
          ∀ u v : Fin n, kept u → kept v → G.Adj u v → f u ≠ f v)).card =
            3^(h-S.card) - (if ∀ i ∈ S, w i = 0 then 1 else 0)) ↔
      h ≤ k+2 ∧ 2*h ≤ d) := by
  intro frameS fullS h k d hh
  have ff (n : Nat) (G : SimpleGraph (Fin n)) : fullS h n G=(fullSet h n G).card := by
    unfold fullS fullSet
    apply congrArg Finset.card
    ext u
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  have e (n : Nat) (G : SimpleGraph (Fin n)) :
      letI : ∀ P : Prop, Decidable P := Classical.propDecidable
      ((Finset.univ : Finset (Fin n)).filter (fun v => v.val < h)).sum
        (fun v => ((Finset.univ : Finset (Fin n)).filter (fun u => G.Adj v u)).card) =
        degreeTotal (h:=h) G := by
    unfold degreeTotal
    apply Finset.sum_congr
    · ext v
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    · intro v _
      unfold deg
      apply congrArg Finset.card
      ext u
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  have cc (n : Nat) (G : SimpleGraph (Fin n)) (S : Finset (Fin h)) (w : Fin h→Fin 3) :
      letI : ∀ P : Prop, Decidable P := Classical.propDecidable
      let kept := fun v : Fin n => h ≤ v.val ∨ ∃ i ∈ S, i.val = v.val
      ((Finset.univ : Finset (Fin n → Fin 3)).filter (fun f =>
        (∀ v, ¬kept v → f v = 0) ∧
        (∀ i : Fin 3, ∀ v : Fin n, v.val = h+i.val → f v = i) ∧
        (∀ i ∈ S, ∀ v : Fin n, v.val = i.val → f v = w i) ∧
        ∀ u v : Fin n, kept u → kept v → G.Adj u v → f u ≠ f v)).card=(ways G S w).card := by
    dsimp only
    unfold ways
    apply congrArg Finset.card
    ext f
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  constructor
  · rintro ⟨n,G,a,b,c,f⟩
    have co : Counts (h:=h) G := by
      intro S w
      exact (cc n G S w).symm.trans (f S w)
    exact (solution h k d hh).mp ⟨n,G,a,ff n G ▸ b,(e n G).symm ▸ c,co⟩
  · intro z
    obtain ⟨n,G,a,b,c,f⟩ := (solution h k d hh).mpr z
    exact ⟨n,G,a,(ff n G).symm ▸ b,(e n G) ▸ c,fun S w=>(cc n G S w).trans (f S w)⟩
