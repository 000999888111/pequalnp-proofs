import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2789_aux

abbrev V (k : ℕ) := Fin 4 × Fin (k+2)
def bottom (k : ℕ) : Fin (k+2) := ⟨0,by omega⟩
def first (k : ℕ) : Fin (k+2) := ⟨1,by omega⟩

abbrev east {k : ℕ} (i j : V k) := j.1.val=i.1.val+1 ∧ j.2=i.2
abbrev north {k : ℕ} (i j : V k) := j.2.val=i.2.val+1 ∧ j.1=i.1
def adj {k : ℕ} (i j : V k) := east i j ∨ north i j
abbrev rise {k : ℕ} (i : V k) := i.1.val=2 ∧ i.2.val=0

def negative {k : ℕ} (i j : V k) : Bool := decide (east i j ∧ 0 < i.2.val)
def positive {k : ℕ} (i j : V k) : Bool :=
  decide ((east i j ∧ (0 < i.2.val ∨ i.1.val=2)) ∨ (north i j ∧ rise i))
def neutral {k : ℕ} (i j : V k) : Bool :=
  decide (north i j ∨ (east i j ∧ (0 < i.2.val ∨ i.1.val<2)))

def named {k : ℕ} (kind : Fin k → Fin 3) (i j : V k) : Option (Fin k) :=
  if h : east i j ∧ 0 < i.2.val ∧ i.2.val≤k then
    let l : Fin k := ⟨i.2.val-1,by omega⟩
    if (kind l).val=i.1.val then some l else none
  else none

def group {k : ℕ} (i : V k) : Bool := decide (i.1.val=2 ∧ 0 < i.2.val)

def allow {k : ℕ} (kind : Fin k → Fin 3) (X : Finset (Fin k)) (i j : V k) (d : ℤ) :=
  (d = -1 ∧ negative i j=true) ∨ (d=1 ∧ positive i j=true) ∨
  (d=0 ∧ (named kind i j).elim (neutral i j=true) (fun l => l∈X))

def pure {k : ℕ} (kind : Fin k → Fin 3) (i j : V k) := adj i j ∧
  ∀ d t : ℤ, allow kind Finset.univ i j d → allow kind Finset.univ i j t → d%2=t%2

def joined {k : ℕ} (kind : Fin k → Fin 3) :=
  Relation.ReflTransGen (fun i j : V k => pure kind i j ∨ pure kind j i)

theorem tagSpec {k : ℕ} (kind : Fin k → Fin 3) (i j : V k) (l : Fin k) :
    named kind i j=some l ↔ east i j ∧ i.2.val=l.val+1 ∧ i.1.val=(kind l).val := by
  unfold named
  split <;> rename_i h
  · dsimp only
    split <;> rename_i hc
    · constructor
      · intro hh
        injection hh with e
        subst l
        exact ⟨h.1,by have := h.2.1; simp; omega,hc.symm⟩
      · rintro ⟨_,hr,_⟩
        congr
        change i.2.val-1=l.val
        omega
    · constructor
      · simp
      · rintro ⟨_,hr,hcol⟩
        exfalso
        apply hc
        have he : (⟨i.2.val-1,by omega⟩ : Fin k)=l := by
          apply Fin.ext
          change i.2.val-1=l.val
          omega
        rw [he,hcol]
  · constructor
    · simp
    · rintro ⟨he,hr,_⟩
      exact (h ⟨he,by omega,by have := l.isLt; omega⟩).elim

theorem tagOne {k : ℕ} (kind : Fin k → Fin 3) (l : Fin k) :
    ∃! ij : V k × V k, named kind ij.1 ij.2=some l := by
  let r : Fin (k+2) := ⟨l.val+1,by have := l.isLt; omega⟩
  let a : Fin 4 := ⟨(kind l).val,by have := (kind l).isLt; omega⟩
  let b : Fin 4 := ⟨(kind l).val+1,by have := (kind l).isLt; omega⟩
  refine ⟨((a,r),(b,r)),(tagSpec kind _ _ l).mpr ⟨⟨rfl,rfl⟩,rfl,rfl⟩,?_⟩
  rintro ⟨i,j⟩ h
  obtain ⟨⟨ex,ey⟩,hr,hc⟩ := (tagSpec kind i j l).mp h
  exact Prod.ext (Prod.ext (Fin.ext hc) (Fin.ext hr))
    (Prod.ext (Fin.ext (by change j.1.val=(kind l).val+1; omega)) (ey.trans (Fin.ext hr)))

theorem eastNotNorth {k : ℕ} {i j : V k} (h : east i j) : ¬ north i j := by
  intro hn
  have hx := congrArg Fin.val hn.2
  have := h.1
  omega

theorem northAllow {k : ℕ} {kind : Fin k → Fin 3} {X : Finset (Fin k)}
    {i j : V k} (hn : north i j) (d : ℤ) :
    allow kind X i j d ↔ d=0 ∨ d=1 ∧ rise i := by
  have he : ¬ east i j := fun h => eastNotNorth h hn
  simp [allow,negative,positive,neutral,named,rise,he,hn,or_comm]

theorem baseAllow {k : ℕ} {kind : Fin k → Fin 3} {X : Finset (Fin k)}
    {i j : V k} (he : east i j) (hr : i.2.val=0) (d : ℤ) :
    allow kind X i j d ↔ d=(if i.1.val=2 then 1 else 0) := by
  have hn := eastNotNorth he
  have hcol : i.1.val<3 := by have := j.1.isLt; have := he.1; omega
  by_cases col : i.1.val=2
  · simp [allow,negative,positive,neutral,named,he,hn,hr,col]
  · simp [allow,negative,positive,neutral,named,he,hn,hr,col,show i.1.val<2 by omega]

theorem taggedAllow {k : ℕ} {kind : Fin k → Fin 3} {X : Finset (Fin k)}
    {i j : V k} {l : Fin k} (hg : named kind i j=some l) :
    allow kind X i j 0 ↔ l∈X := by simp [allow,hg]

theorem aboveOne {k : ℕ} {kind : Fin k → Fin 3} {X : Finset (Fin k)}
    {i j : V k} (he : east i j) (hr : 0 < i.2.val) : allow kind X i j 1 :=
  Or.inr (Or.inl ⟨rfl,by simp [positive,he,hr]⟩)

theorem aboveZero {k : ℕ} {kind : Fin k → Fin 3} {X : Finset (Fin k)}
    {i j : V k} (he : east i j) (hr : 0 < i.2.val)
    (perm : ∀ l, named kind i j=some l → l∈X) : allow kind X i j 0 := by
  refine Or.inr (Or.inr ⟨rfl,?_⟩)
  rcases h : named kind i j with _|l
  · simp [neutral,he,hr]
  · exact perm l h

theorem pureBase {k : ℕ} {kind : Fin k → Fin 3} {i j : V k} (he : east i j)
    (hr : i.2.val=0) : pure kind i j := by
  refine ⟨Or.inl he,fun d t hd ht => ?_⟩
  rw [(baseAllow he hr d).mp hd,(baseAllow he hr t).mp ht]

theorem pureNorth {k : ℕ} {kind : Fin k → Fin 3} {i j : V k} (hn : north i j)
    (hr : ¬ rise i) : pure kind i j := by
  refine ⟨Or.inr hn,fun d t hd ht => ?_⟩
  have h (u : ℤ) (hu : allow kind Finset.univ i j u) : u=0 :=
    ((northAllow hn u).mp hu).elim id (fun e => (hr e.2).elim)
  rw [h d hd,h t ht]

theorem pureGroup {k : ℕ} {kind : Fin k → Fin 3} {i j : V k} (h : pure kind i j) :
    group i=group j := by
  rcases h.1 with he|hn
  · by_cases hr : 0 < i.2.val
    · have a : allow kind Finset.univ i j 0 := aboveZero he hr (fun l _ => Finset.mem_univ l)
      have b : allow kind Finset.univ i j 1 := aboveOne he hr
      have := h.2 0 1 a b
      omega
    · have hz : i.2.val=0 := by omega
      simp [group,he.2,hz]
  · by_cases hr : rise i
    · have a : allow kind Finset.univ i j 0 := (northAllow hn 0).mpr (Or.inl rfl)
      have b : allow kind Finset.univ i j 1 := (northAllow hn 1).mpr (Or.inr ⟨rfl,hr⟩)
      have := h.2 0 1 a b
      omega
    · have ex := congrArg Fin.val hn.2
      have ey := hn.1
      have e : (i.1.val=2 ∧ 0 < i.2.val) ↔ (j.1.val=2 ∧ 0 < j.2.val) := by
        unfold rise at hr
        omega
      by_cases hi : i.1.val=2 ∧ 0 < i.2.val
      · exact (decide_eq_true hi).trans (decide_eq_true (e.mp hi)).symm
      · exact (decide_eq_false hi).trans (decide_eq_false (fun hj => hi (e.mpr hj))).symm

theorem walk {A : Type*} {n : ℕ} (f : Fin n → A) (rel : A → A → Prop)
    (a b : Fin n) (hle : a.val≤b.val)
    (step : ∀ x y : Fin n, a.val≤x.val → y.val≤b.val → y.val=x.val+1 → rel (f x) (f y)) :
    Relation.ReflTransGen rel (f a) (f b) := by
  generalize hd : b.val-a.val=d
  induction d generalizing b with
  | zero =>
    have eq : a=b := Fin.ext (by omega)
    subst b
    exact .refl
  | succ d ih =>
    let c : Fin n := ⟨b.val-1,by have := b.isLt; omega⟩
    have hcb : c.val≤b.val := Nat.sub_le _ _
    have hac : a.val≤c.val := by change a.val≤b.val-1; omega
    have hcd : c.val-a.val=d := by change b.val-1-a.val=d; omega
    have pre := ih c hac (fun x y hx hy => step x y hx (hy.trans hcb)) hcd
    exact pre.tail (step c b hac le_rfl (by change b.val=b.val-1+1; omega))

theorem joinedSymm {k : ℕ} {kind : Fin k → Fin 3} {i j : V k}
    (h : joined kind i j) : joined kind j i := by
  induction h with
  | refl => exact .refl
  | tail _ link ih =>
    have rev : joined kind _ _ := .single (link.elim Or.inr Or.inl)
    exact rev.trans ih

theorem baseWalk {k : ℕ} (kind : Fin k → Fin 3) (c : Fin 4) :
    joined kind ((0:Fin 4),bottom k) (c,bottom k) := by
  apply walk (fun d => (d,bottom k)) _ (0:Fin 4) c (Nat.zero_le _)
  intro x y _ _ hh
  exact Or.inl (pureBase (kind := kind) ⟨hh,rfl⟩ rfl)

theorem upWalk {k : ℕ} (kind : Fin k → Fin 3) (c : Fin 4)
    (r s : Fin (k+2)) (h : r.val≤s.val)
    (avoid : c.val=2 → 0 < s.val → 0 < r.val) : joined kind (c,r) (c,s) := by
  apply walk (fun y => (c,y)) _ r s h
  intro x y hx hy he
  refine Or.inl (pureNorth (kind := kind) ⟨he,rfl⟩ ?_)
  rintro ⟨c2,x0⟩
  change c.val=2 at c2
  change x.val=0 at x0
  have := avoid c2 (by omega)
  omega

theorem joinedRoot {k : ℕ} (kind : Fin k → Fin 3) (i : V k) :
    joined kind (if group i then ((2:Fin 4),first k) else ((0:Fin 4),bottom k)) i := by
  rcases i with ⟨c,r⟩
  by_cases hc : c.val=2 ∧ 0 < r.val
  · have eq : c=(2:Fin 4) := Fin.ext hc.1
    have h : (first k).val≤r.val := hc.2
    have w := upWalk kind c (first k) r h (fun _ _ => Nat.zero_lt_succ 0)
    subst c
    simpa [group,hc.2] using w
  · have w := upWalk kind c (bottom k) r (Nat.zero_le _) (fun h₁ h₂ => (hc ⟨h₁,h₂⟩).elim)
    have g0 : group (c,r)=false := decide_eq_false hc
    rw [g0]
    exact (baseWalk kind c).trans w

theorem components {k : ℕ} (kind : Fin k → Fin 3) (i j : V k) :
    joined kind i j ↔ group i=group j := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ link ih => exact ih.trans (link.elim pureGroup (fun h => (pureGroup h).symm))
  · intro h
    have a := joinedSymm (joinedRoot kind i)
    have b := joinedRoot kind j
    rw [h] at a
    exact a.trans b

theorem groupOnto {k : ℕ} : Function.Surjective (group (k := k)) := by
  rintro (_|_)
  · exact ⟨((0:Fin 4),bottom k),rfl⟩
  · exact ⟨((2:Fin 4),first k),rfl⟩

def feasible {k : ℕ} (kind : Fin k → Fin 3) (X : Finset (Fin k)) :=
  ∃ h : V k → ℤ, ∀ i j, adj i j → allow kind X i j (h j-h i)

def requires {k : ℕ} (kind : Fin k → Fin 3) (X : Finset (Fin k)) (v : Fin 3) :=
  ∀ l, kind l=v → l∈X

theorem eqWalk {A : Type*} {a b : A} (h : Relation.ReflTransGen Eq a b) : a=b := by
  induction h with
  | refl => rfl
  | tail _ e ih => exact ih.trans e

theorem feasibleNec {k : ℕ} {kind : Fin k → Fin 3} {X : Finset (Fin k)}
    (h : feasible kind X) : requires kind X 0 ∧ (requires kind X 1 ∨ requires kind X 2) := by
  obtain ⟨f,ok⟩ := h
  let B := f ((0:Fin 4),bottom k)
  have h01 : f ((1:Fin 4),bottom k)=B := by
    have he : east ((0:Fin 4),bottom k) ((1:Fin 4),bottom k) := ⟨rfl,rfl⟩
    have h := (baseAllow he rfl _).mp (ok _ _ (.inl he))
    change f ((1:Fin 4),bottom k)-B=0 at h
    omega
  have h02 : f ((2:Fin 4),bottom k)=B := by
    have he : east ((1:Fin 4),bottom k) ((2:Fin 4),bottom k) := ⟨rfl,rfl⟩
    have h := (baseAllow he rfl _).mp (ok _ _ (.inl he))
    change f ((2:Fin 4),bottom k)-f ((1:Fin 4),bottom k)=0 at h
    omega
  have h03 : f ((3:Fin 4),bottom k)=B+1 := by
    have he : east ((2:Fin 4),bottom k) ((3:Fin 4),bottom k) := ⟨rfl,rfl⟩
    have h := (baseAllow he rfl _).mp (ok _ _ (.inl he))
    change f ((3:Fin 4),bottom k)-f ((2:Fin 4),bottom k)=1 at h
    omega
  let b := f ((2:Fin 4),first k)-B
  have hb : b=0 ∨ b=1 := by
    have hn : north ((2:Fin 4),bottom k) ((2:Fin 4),first k) := ⟨rfl,rfl⟩
    have h := (northAllow hn _).mp (ok _ _ (.inr hn))
    rw [h02] at h
    exact h.elim Or.inl (fun h => Or.inr h.1)
  have copy (c : Fin 4) (r s : Fin (k+2)) (hs : r.val≤s.val)
      (avoid : c.val=2 → 0 < s.val → 0 < r.val) : f (c,r)=f (c,s) := by
    apply eqWalk
    apply walk (fun y => f (c,y)) Eq r s hs
    intro x y hx hy e
    have hn : north (c,x) (c,y) := ⟨e,rfl⟩
    have ha := (northAllow hn _).mp (ok _ _ (.inr hn))
    rcases ha with h|⟨_,hr⟩
    · omega
    · obtain ⟨h1,h2⟩ := hr
      change c.val=2 at h1
      change x.val=0 at h2
      have := avoid h1 (by omega)
      omega
  have atZero (r : Fin (k+2)) : f ((0:Fin 4),r)=B :=
    (copy 0 (bottom k) r (Nat.zero_le _) (fun h _ => by change 0=2 at h; omega)).symm
  have atOne (r : Fin (k+2)) : f ((1:Fin 4),r)=B :=
    (copy 1 (bottom k) r (Nat.zero_le _) (fun h _ => by change 1=2 at h; omega)).symm.trans h01
  have atTwo (r : Fin (k+2)) (hr : 0 < r.val) : f ((2:Fin 4),r)=B+b := by
    have e := copy 2 (first k) r hr (fun _ _ => Nat.zero_lt_succ 0)
    dsimp only [b]
    omega
  have atThree (r : Fin (k+2)) : f ((3:Fin 4),r)=B+1 :=
    (copy 3 (bottom k) r (Nat.zero_le _) (fun h _ => by change 3=2 at h; omega)).symm.trans h03
  have test (l : Fin k) (v : Fin 3) (hc : kind l=v) (d : ℤ)
      (eq : ∀ r : Fin (k+2), 0 < r.val →
        f (⟨v.val+1,by have := v.isLt; omega⟩,r) -
        f (⟨v.val,by have := v.isLt; omega⟩,r)=d) (z : d=0) : l∈X := by
    let r : Fin (k+2) := ⟨l.val+1,by have := l.isLt; omega⟩
    let i : V k := (⟨v.val,by have := v.isLt; omega⟩,r)
    let j : V k := (⟨v.val+1,by have := v.isLt; omega⟩,r)
    have hx : east i j := ⟨rfl,rfl⟩
    have hh := ok i j (.inl hx)
    have hd : f j-f i=0 := (eq r (Nat.zero_lt_succ _)).trans z
    rw [hd] at hh
    exact (taggedAllow ((tagSpec kind i j l).mpr ⟨hx,rfl,by simp [i,hc]⟩)).mp hh
  refine ⟨fun l hl => test l 0 hl 0 (fun r _ => by
    change f ((1:Fin 4),r)-f ((0:Fin 4),r)=0
    rw [atZero r,atOne r,sub_self]) rfl,?_⟩
  rcases hb with h|h
  · exact Or.inl (fun l hl => test l 1 hl b (fun r hr => by
      change f ((2:Fin 4),r)-f ((1:Fin 4),r)=b
      rw [atOne r,atTwo r hr]; omega) h)
  · exact Or.inr (fun l hl => test l 2 hl (1-b) (fun r hr => by
      change f ((3:Fin 4),r)-f ((2:Fin 4),r)=1-b
      rw [atTwo r hr,atThree r]; omega) (by omega))

def painted {k : ℕ} (b : ℤ) (i : V k) : ℤ :=
  if i.1.val=3 then 1 else if i.1.val=2 ∧ 0 < i.2.val then b else 0

theorem feasibleSuff {k : ℕ} {kind : Fin k → Fin 3} {X : Finset (Fin k)}
    (shared : requires kind X 0) (h : requires kind X 1 ∨ requires kind X 2) :
    feasible kind X := by
  obtain ⟨b,bits,one,two⟩ : ∃ b : ℤ, (b=0 ∨ b=1) ∧
      (b=0 → requires kind X 1) ∧ (b=1 → requires kind X 2) := by
    rcases h with h|h
    · exact ⟨0,.inl rfl,fun _ => h,fun hc => by omega⟩
    · exact ⟨1,.inr rfl,fun hc => by omega,fun _ => h⟩
  refine ⟨painted b,fun i j hadj => ?_⟩
  rcases hadj with he|hn
  · have hx := he.1
    have hy := congrArg Fin.val he.2
    have hi := i.1.isLt
    have hj := j.1.isLt
    by_cases hr : 0 < i.2.val
    · have hjr : 0 < j.2.val := by omega
      have colors : painted b j-painted b i=0 ∨ painted b j-painted b i=1 := by
        simp only [painted,hr,hjr,and_true]
        split <;> (try split) <;> (try split) <;> (try split) <;> omega
      rcases colors with h0|h1
      · rw [h0]
        apply aboveZero he hr
        intro l ht
        have hcol := ((tagSpec kind i j l).mp ht).2.2
        have kl := (kind l).isLt
        have cl : (kind l).val=0 ∨ (kind l).val=1 ∨ (kind l).val=2 := by omega
        rcases cl with h|h|h
        · exact shared l (Fin.ext h)
        · apply one _ l (Fin.ext h)
          have e₁ : i.1.val=1 := by omega
          have e₂ : j.1.val=2 := by omega
          simpa [painted,e₁,e₂,hjr] using h0
        · apply two _ l (Fin.ext h)
          have e₁ : i.1.val=2 := by omega
          have e₂ : j.1.val=3 := by omega
          have hh : 1-b=0 := by simpa [painted,e₁,e₂,hr] using h0
          omega
      · rw [h1]
        exact aboveOne he hr
    · have h0 : i.2.val=0 := by omega
      have h1 : j.2.val=0 := by omega
      apply (baseAllow he h0 _).mpr
      simp only [painted,h0,h1,Nat.lt_irrefl,false_and,and_false,ite_false]
      split <;> (try split) <;> (try split) <;> omega
  · have hx := congrArg Fin.val hn.2
    have hy := hn.1
    apply (northAllow hn _).mpr
    by_cases rr : rise i
    · have e₁ := rr.1
      have h0 := rr.2
      have e₂ : j.1.val=2 := by omega
      have hp : 0 < j.2.val := by omega
      have hd : painted b j-painted b i=b := by
        simp only [painted,e₁,e₂,h0,hp,true_and,Nat.lt_irrefl,ite_false,ite_true,and_false]
        norm_num
      rw [hd]
      exact bits.imp id (fun e => ⟨e,rr⟩)
    · left
      have compatible : (j.1.val=2 ∧ 0 < j.2.val) ↔ (i.1.val=2 ∧ 0 < i.2.val) := by
        unfold rise at rr
        omega
      simp only [painted,compatible]
      rw [hx,sub_self]

theorem main (k : ℕ) (kind : Fin k → Fin 3) :
    (∀ i j l, named kind i j=some l → adj i j ∧ negative i j=true ∧ positive i j=true) ∧
    (∀ l, ∃! ij : V k × V k, named kind ij.1 ij.2=some l) ∧ Function.Surjective (group (k := k)) ∧
    (∀ i j, joined kind i j ↔ group i=group j) ∧
    ∀ X, feasible kind X ↔ requires kind X 0 ∧ (requires kind X 1 ∨ requires kind X 2) := by
  refine ⟨?_,tagOne kind,groupOnto,components kind,?_⟩
  · intro i j l hh
    have ⟨he,hr,_⟩ := (tagSpec kind i j l).mp hh
    have hp : 0 < i.2.val := by omega
    refine ⟨Or.inl he,by simp [negative,he,hp],by simp [positive,he,hp]⟩
  · intro X
    exact ⟨feasibleNec,fun h => feasibleSuff h.1 h.2⟩

end PEqualNP.Outside.L_lib_2789_aux

open PEqualNP.Outside.L_lib_2789_aux in
theorem PEqualNP.Outside.L_lib_2789 : ∀ k : ℕ, ∀ kind : Fin k → Fin 3,
  let V := Fin 4 × Fin (k+2)
  let adj := fun i j : V =>
    (j.1.val = i.1.val+1 ∧ j.2 = i.2) ∨ (j.2.val = i.2.val+1 ∧ j.1 = i.1)
  ∃ (neg zero pos : V → V → Bool) (tag : V → V → Option (Fin k)) (g : V → Bool),
    (∀ i j l, tag i j = some l → adj i j ∧ neg i j = true ∧ pos i j = true) ∧
    (∀ l, ∃! ij : V × V, tag ij.1 ij.2 = some l) ∧ Function.Surjective g ∧
    let allow := fun (X : Finset (Fin k)) (i j : V) (d : ℤ) =>
      (d = -1 ∧ neg i j = true) ∨ (d = 1 ∧ pos i j = true) ∨
      (d = 0 ∧ (tag i j).elim (zero i j = true) (fun l => l ∈ X))
    let pure := fun (i j : V) => adj i j ∧
      ∀ d t : ℤ, allow Finset.univ i j d → allow Finset.univ i j t → d % 2 = t % 2
    (∀ i j, Relation.ReflTransGen (fun a b => pure a b ∨ pure b a) i j ↔ g i = g j) ∧
      ∀ X, (∃ h : V → ℤ, ∀ i j, adj i j → allow X i j (h j-h i)) ↔
        (∀ l, kind l = 0 → l ∈ X) ∧ ((∀ l, kind l = 1 → l ∈ X) ∨ (∀ l, kind l = 2 → l ∈ X)) := by
  intro k kind
  exact ⟨negative,neutral,positive,named kind,group,main k kind⟩
