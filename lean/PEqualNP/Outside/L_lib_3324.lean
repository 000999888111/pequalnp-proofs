import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3324_aux

open BigOperators

abbrev C := Fin 3
abbrev P := Equiv.Perm C
abbrev W (n : Nat) := Fin n → C

noncomputable def fil {A : Type} (s : Finset A) (p : A → Prop) : Finset A :=
  @Finset.filter A p (fun _ => Classical.propDecidable _) s

theorem mem_fil {A : Type} {s : Finset A} {p : A→Prop} {a : A} :
    a ∈ fil s p ↔ a∈s ∧ p a := @Finset.mem_filter A p (fun _ => Classical.propDecidable _) s a

noncomputable def yes (p : Prop) : Bool := @decide p (Classical.propDecidable _)

theorem yes_true (p : Prop) : yes p=true ↔ p := by
  let _ : Decidable p := Classical.propDecidable _
  exact ⟨of_decide_eq_true,fun h => decide_eq_true h⟩

theorem yes_congr {p q : Prop} (h : p↔q) : yes p=yes q := congrArg yes (propext h)

theorem iff_of_yes {p q : Prop} (h : yes p=yes q) : p↔q := (yes_true p).symm.trans (h ▸ yes_true q)

def act {A : Type} (p : P) (x : A → C) := fun i => p (x i)

theorem act_comp {A : Type} (p q : P) (x : A → C) :
    act (p.trans q) x = act q (act p x) := rfl

theorem act_back {A : Type} (p : P) (x : A → C) :
    act p.symm (act p x) = x := funext (fun i => p.symm_apply_apply (x i))

theorem act_front {A : Type} (p : P) (x : A → C) :
    act p (act p.symm x)=x := funext (fun i => p.apply_symm_apply (x i))

theorem two_left : ∀ a b c d : C, a ≠ b → c ≠ a → c ≠ b → d ≠ a → d ≠ b → c=d := by
  decide +kernel

theorem third : ∀ a b : C, ∃ d : C, d ≠ a ∧ d ≠ b := by decide +kernel

theorem shift_diff : ∀ a : C, a ≠ a+1 ∧ a ≠ a+2 ∧ a+1 ≠ a+2 := by decide +kernel

theorem perm_two {p q : P} {a b : C} (ne : a ≠ b) (ha : p a=q a) (hb : p b=q b) : p=q := by
  apply Equiv.ext
  intro d
  by_cases da : d=a
  · simpa [da] using ha
  by_cases db : d=b
  · simpa [db] using hb
  exact two_left (p a) (p b) (p d) (q d) (p.injective.ne ne)
    (p.injective.ne da) (p.injective.ne db)
    (ha ▸ q.injective.ne da) (hb ▸ q.injective.ne db)

def apart {I : Type} (a b : I → C) := ∀ i, a i ≠ b i

theorem product_coloring (n : Nat) (f : W (n+1) → C)
    (proper : ∀ a b, apart a b → f a ≠ f b) :
    ∃ (i : Fin (n+1)) (p : P), ∀ x, f x=p (x i) := by
  classical
  induction n with
  | zero =>
    let k (a : C) := f (fun _ => a)
    have ki : Function.Injective k := fun a b eq => by
      by_contra ne
      exact proper _ _ (fun _ => ne) eq
    refine ⟨0,Equiv.ofBijective k ⟨ki,Finite.injective_iff_surjective.mp ki⟩,fun x => ?_⟩
    have eq : x = fun _ => x 0 := funext (fun i => by fin_cases i; rfl)
    exact congrArg f eq
  | succ n ih =>
    let row (p : W (n+1)) (a : C) := f (Fin.cons a p)
    have cross (p q : W (n+1)) (hp : apart p q) (a b : C) (ne : a≠b) :
        row p a ≠ row q b := proper _ _ (Fin.cases ne (fun i => hp i))
    have single (p : W (n+1)) : Function.Injective (row p) ∨ ∀ a, row p a = row p 0 := by
      by_cases inj : Function.Injective (row p)
      · exact Or.inl inj
      right
      unfold Function.Injective at inj
      push Not at inj
      obtain ⟨a,b,eq,ne⟩ := inj
      have all (d : C) : row p d = row p a := by
        by_contra diff
        let q (i : Fin (n+1)) := p i+1
        let r (i : Fin (n+1)) := p i+2
        have pq : apart p q := fun i => (shift_diff (p i)).1
        have pr : apart p r := fun i => (shift_diff (p i)).2.1
        have qr : apart q r := fun i => (shift_diff (p i)).2.2
        have na : d≠a := fun h => diff (congrArg (row p) h)
        have nb : d≠b := fun h => diff ((congrArg (row p) h).trans eq.symm)
        have qa : row q a ≠ row p a := fun e => cross p q pq b a ne.symm (eq.symm.trans e.symm)
        have qb : row q a ≠ row p d := (cross p q pq d a na).symm
        have ra : row r b ≠ row p a := (cross p r pr a b ne).symm
        have rb : row r b ≠ row p d := (cross p r pr d b nb).symm
        exact cross q r qr a b ne (two_left _ _ _ _ (fun h => diff h.symm) qa qb ra rb)
      exact fun d => (all d).trans (all 0).symm
    have propagates (p q : W (n+1)) (hp : apart p q) (inj : Function.Injective (row p)) :
        row p = row q := by
      funext a
      have onto := Finite.injective_iff_surjective.mp inj
      obtain ⟨b,hb⟩ := onto (row q a)
      have eq : b=a := by
        by_contra ne
        exact cross p q hp b a ne hb
      exact eq ▸ hb
    by_cases h : ∃ p, Function.Injective (row p)
    · obtain ⟨p,hp⟩ := h
      let a := Equiv.ofBijective (row p) ⟨hp,Finite.injective_iff_surjective.mp hp⟩
      refine ⟨0,a,fun x => ?_⟩
      let q := Fin.tail x
      choose r r1 r2 using fun i : Fin (n+1) => third (p i) (q i)
      have eq1 : row p = row r := propagates p r (fun i => (r1 i).symm) hp
      have eq2 : row r = row q := propagates r q r2 (eq1 ▸ hp)
      have eq : row q (x 0) = row p (x 0) := congrFun (eq1.trans eq2).symm _
      change f (Fin.cons (x 0) (Fin.tail x)) = a (x 0) at eq
      rwa [Fin.cons_self_tail] at eq
    · have const (p : W (n+1)) : ∀ a, row p a = row p 0 :=
        (single p).resolve_left (fun e => h ⟨p,e⟩)
      obtain ⟨i,p,hp⟩ := ih (fun x => row x 0) (fun u v he => by
        rw [← const v 1]
        exact cross u v he 0 1 (by decide))
      refine ⟨i.succ,p,fun x => ?_⟩
      calc
        f x = row (Fin.tail x) (x 0) := by simp [row,Fin.cons_self_tail]
        _ = row (Fin.tail x) 0 := const _ _
        _ = _ := hp _

def Proper {A : Type} (G : SimpleGraph A) (f : A → C) : Prop :=
  ∀ v w, G.Adj v w → f v ≠ f w

def edge {A : Type} (a b u v : A) := (u=a ∧ v=b) ∨ (u=b ∧ v=a)

theorem edge_symm {A : Type} {a b u v : A} (h : edge a b u v) : edge a b v u := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩

theorem edge_color {A : Type} {a b u v : A} {f : A → C} (h : edge a b u v) (ne : f a ≠ f b) :
    f u ≠ f v := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ne
  · exact ne.symm

section Realize

variable {A : Type} {k : Nat}

abbrev Inner (k : Nat) := W (k+1) ⊕ Unit
abbrev Site (A : Type) (k : Nat) := A ⊕ Inner k

def core (a : W (k+1)) : Site A k := .inr (.inl a)
def marker : Site A k := .inr (.inr ())
def pin (a : A ⊕ Unit) : Site A k := a.elim Sum.inl (fun _ => marker)

def raise (a : W (k+1)) (s : C) : W (k+1) := fun i => a i+s

def board (word : (A ⊕ Unit) → W (k+1)) : SimpleGraph (Site A k) where
  Adj u v := u ≠ v ∧
    ((∃ a b : W (k+1), apart a b ∧ edge (core a) (core b) u v) ∨
      (∃ a : A ⊕ Unit, edge (pin a) (core (raise (word a) 1)) u v ∨
      edge (pin a) (core (raise (word a) 2)) u v) ∨
        edge marker (core (fun _ => 0)) u v)
  symm := by
    constructor
    intro u v h
    refine ⟨h.1.symm,?_⟩
    rcases h.2 with ⟨a,b,ab,e⟩|⟨a,e|e⟩|e
    · exact Or.inl ⟨a,b,ab,edge_symm e⟩
    · exact Or.inr (Or.inl ⟨a,Or.inl (edge_symm e)⟩)
    · exact Or.inr (Or.inl ⟨a,Or.inr (edge_symm e)⟩)
    · exact Or.inr (Or.inr (edge_symm e))
  loopless := by constructor; intro u h; exact h.1 rfl

def pattern (word : (A ⊕ Unit) → W (k+1)) (i : Fin (k+1)) (p : P) : Inner k → C :=
  Sum.elim (fun x => p (x i)) (fun _ => p (word (.inr ()) i))

theorem pin_ne (a : A ⊕ Unit) (b : W (k+1)) : pin a ≠ core b := by
  cases a <;> simp [pin,core,marker]

theorem make_proper (word : (A ⊕ Unit) → W (k+1)) (x : A → C) (i : Fin (k+1)) (p : P)
    (hs : word (.inr ()) i ≠ 0) (hx : ∀ a, p (word (.inl a) i)=x a) :
    Proper (board word) (Sum.elim x (pattern word i p)) := by
  intro u v ha
  let col := Sum.elim x (pattern word i p)
  change col u ≠ col v
  have pcol (a : A ⊕ Unit) : col (pin a) = p (word a i) := by
    cases a with
    | inl a => exact (hx a).symm
    | inr a => cases a; rfl
  have ccol (w : W (k+1)) : col (core w) = p (w i) := rfl
  rcases ha.2 with ⟨a,b,e,h⟩|⟨a,h|h⟩|h
  · exact edge_color h (p.injective.ne (e i))
  · apply edge_color h
    rw [pcol,ccol]
    exact p.injective.ne (shift_diff _).1
  · apply edge_color h
    rw [pcol,ccol]
    exact p.injective.ne (shift_diff _).2.1
  · exact edge_color h (p.injective.ne hs)

theorem decode_proper (word : (A ⊕ Unit) → W (k+1)) (x : A → C) (y : Inner k → C)
    (h : Proper (board word) (Sum.elim x y)) :
    ∃ (i : Fin (k+1)) (p : P), word (.inr ()) i ≠ 0 ∧
      ∀ a, p (word (.inl a) i)=x a := by
  let col := Sum.elim x y
  let f (z : W (k+1)) := col (core z)
  have proper (a z : W (k+1)) (d : apart a z) : f a ≠ f z := by
    have ne : (core a : Site A k) ≠ core z := fun e => d 0 (congrFun (Sum.inl.inj (Sum.inr.inj e)) 0)
    exact h _ _ ⟨ne,Or.inl ⟨a,z,d,Or.inl ⟨rfl,rfl⟩⟩⟩
  obtain ⟨i,p,hp⟩ := product_coloring k f proper
  have pcol (a : A ⊕ Unit) : col (pin a) = p (word a i) := by
    have e1 : col (pin a) ≠ f (raise (word a) 1) :=
      h _ _ ⟨pin_ne _ _,Or.inr (Or.inl ⟨a,Or.inl (Or.inl ⟨rfl,rfl⟩)⟩)⟩
    have e2 : col (pin a) ≠ f (raise (word a) 2) :=
      h _ _ ⟨pin_ne _ _,Or.inr (Or.inl ⟨a,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩)⟩
    rw [hp] at e1 e2
    have sb := shift_diff (word a i)
    exact two_left _ _ _ _ (p.injective.ne sb.2.2) e1 e2 (p.injective.ne sb.1) (p.injective.ne sb.2.1)
  have ne : col (pin (.inr ())) ≠ f (fun _ => 0) :=
    h _ _ ⟨pin_ne (.inr ()) _,Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩
  rw [pcol,hp] at ne
  exact ⟨i,p,fun eq => ne (congrArg p eq),fun a => (pcol (.inl a)).symm⟩

theorem realize {A : Type} [Fintype A] [DecidableEq A] (R : Finset (A → C))
    (closed : ∀ x∈R, ∀ p : P, act p x ∈ R) :
    ∃ (n : Nat) (G : SimpleGraph (A ⊕ Fin n)),
      ∀ x, x∈R ↔ ∃ y : Fin n→C, Proper G (Sum.elim x y) := by
  classical
  let h := R.card
  let idx : Fin (h+1) ≃ Unit ⊕ (R : Type) := Fintype.equivOfCardEq (by simp [h,Nat.add_comm])
  let names (t : Unit ⊕ (R : Type)) (a : A ⊕ Unit) : C := match t,a with
    | .inl _, _ => 0
    | .inr x, .inl a => x.val a
    | .inr _, .inr _ => 1
  let words (a : A ⊕ Unit) (i : Fin (h+1)) := names (idx i) a
  let B := board words
  let e := Fintype.equivFin (Inner h)
  let E := Equiv.sumCongr (Equiv.refl A) e
  let G := SimpleGraph.comap E.symm B
  refine ⟨_,G,fun x => ?_⟩
  have eq (y : Inner h→C) :
      Proper B (Sum.elim x y) ↔ Proper G (Sum.elim x ((Equiv.arrowCongr e (Equiv.refl C)) y)) := by
    let c0 := Sum.elim x y
    let c1 := Sum.elim x ((Equiv.arrowCongr e (Equiv.refl C)) y)
    have same (u : Site A h) : c1 (E u)=c0 u := by cases u <;> simp [E,c0,c1,Equiv.arrowCongr]
    change Proper B c0 ↔ Proper G c1
    constructor
    · intro h u v a
      obtain ⟨i,rfl⟩ := E.surjective u
      obtain ⟨j,rfl⟩ := E.surjective v
      rw [same,same]
      apply h i j
      simpa [G] using a
    · intro h u v a
      rw [← same,← same]
      apply h (E u) (E v)
      simpa [G] using a
  constructor
  · intro hx
    obtain ⟨i,he⟩ := idx.surjective (Sum.inr ⟨x,hx⟩)
    let p : P := Equiv.refl C
    refine ⟨_,(eq _).mp (make_proper words x i p ?_ ?_)⟩
    · change names (idx i) (.inr ())≠0
      rw [he]
      exact (by decide : (1:C)≠0)
    · intro a
      change names (idx i) (.inl a)=x a
      rw [he]
  · rintro ⟨y,hy⟩
    obtain ⟨y,rfl⟩ := (Equiv.arrowCongr e (Equiv.refl C)).surjective y
    obtain ⟨i,p,ne,he⟩ := decode_proper words x y ((eq y).mpr hy)
    cases et : idx i with
    | inl t =>
      exact (ne (show names (idx i) (.inr ())=0 by rw [et])).elim
    | inr a =>
      have eq : act p a.val=x := funext (fun j => by
        have e := he j
        change p (names (idx i) (.inl j))=x j at e
        rwa [et] at e)
      rw [← eq]
      exact closed _ a.property _

end Realize

def turn {k m : Nat} (p : P) (w : W k × W m) := (act p w.1,act p w.2)

def Closed {k m : Nat} (R : Finset (W k × W m)) : Prop := ∀ w∈R, ∀ p : P, turn p w∈R

noncomputable def rels (k m : Nat) : Finset (Finset (W k × W m)) :=
  fil Finset.univ Closed

noncomputable def trace {k m n : Nat} (G : SimpleGraph ((Fin k ⊕ Fin m) ⊕ Fin n)) :
    Finset (W k × W m) :=
  fil Finset.univ (fun w => ∃ c : (Fin k ⊕ Fin m) ⊕ Fin n → C,
    Proper G c ∧ (∀ i, c (.inl (.inl i))=w.1 i) ∧ (∀ j, c (.inl (.inr j))=w.2 j))

theorem trace_all {k m : Nat} (R : Finset (W k × W m)) :
    R∈rels k m ↔ ∃ (n : Nat) (G : SimpleGraph ((Fin k ⊕ Fin m) ⊕ Fin n)), trace G=R := by
  classical
  constructor
  · intro h
    let Cset := fil Finset.univ (fun x : (Fin k ⊕ Fin m)→C =>
      ((fun i => x (.inl i)),(fun j => x (.inr j)))∈R)
    have closed : ∀ x∈Cset, ∀ p : P, act p x∈Cset := by
      intro x hx p
      exact mem_fil.mpr ⟨Finset.mem_univ _,(mem_fil.mp h).2 _ (mem_fil.mp hx).2 p⟩
    obtain ⟨n,G,hg⟩ := realize Cset closed
    refine ⟨n,G,?_⟩
    ext w
    constructor
    · intro hw
      obtain ⟨c,hc,hl,hr⟩ := (mem_fil.mp hw).2
      have eq : c = Sum.elim (Sum.elim w.1 w.2) (fun i => c (.inr i)) := by
        funext q
        rcases q with (i|i)|i
        · exact hl i
        · exact hr i
        · rfl
      rw [eq] at hc
      exact (mem_fil.mp ((hg (Sum.elim w.1 w.2)).mpr ⟨_,hc⟩)).2
    · intro hw
      obtain ⟨y,hy⟩ := (hg (Sum.elim w.1 w.2)).mp (mem_fil.mpr ⟨Finset.mem_univ _,hw⟩)
      exact mem_fil.mpr ⟨Finset.mem_univ _,Sum.elim (Sum.elim w.1 w.2) y,hy,fun _ => rfl,fun _ => rfl⟩
  · rintro ⟨n,G,rfl⟩
    refine mem_fil.mpr ⟨Finset.mem_univ _,fun w hw p => ?_⟩
    obtain ⟨c,hc,hx,hz⟩ := (mem_fil.mp hw).2
    exact mem_fil.mpr ⟨Finset.mem_univ _,act p c,fun a b e => p.injective.ne (hc a b e),
      fun i => congrArg p (hx i),fun j => congrArg p (hz j)⟩

def orbit {h : Nat} (z : W h) : Finset (W h) := (Finset.univ : Finset P).image (fun p => act p z)

theorem mem_orbit {h : Nat} {z z' : W h} : z' ∈ orbit z ↔ ∃ p : P, act p z=z' := by
  simp [orbit,Finset.mem_image]

theorem self_orbit {h : Nat} (z : W h) : z ∈ orbit z := mem_orbit.mpr ⟨Equiv.refl _,rfl⟩

theorem same_orbit {h : Nat} {x y : W h} (h : y ∈ orbit x) : orbit x=orbit y := by
  obtain ⟨p,rfl⟩ := mem_orbit.mp h
  ext z
  constructor
  · intro h
    obtain ⟨q,rfl⟩ := mem_orbit.mp h
    exact mem_orbit.mpr ⟨p.symm.trans q,by rw [act_comp,act_back]⟩
  · intro h
    obtain ⟨q,rfl⟩ := mem_orbit.mp h
    exact mem_orbit.mpr ⟨p.trans q,rfl⟩

def zeroWord (h : Nat) : W h := fun _ => 0

def active (h : Nat) : Finset (W h) := Finset.univ \ orbit (zeroWord h)

def names (h : Nat) : Finset (Finset (W h)) := (active h).image orbit

noncomputable def rep {h : Nat} (x : names h) : W h :=
  (Finset.mem_image.mp x.property).choose

theorem rep_prop {h : Nat} (x : names h) : rep x ∈ active h ∧ orbit (rep x)=x.val :=
  (Finset.mem_image.mp x.property).choose_spec

theorem constOrbit {h : Nat} {x : W h} : x ∈ orbit (zeroWord h) ↔ ∃ a : C, x=fun _ => a := by
  constructor
  · intro hx
    obtain ⟨p,rfl⟩ := mem_orbit.mp hx
    exact ⟨p 0,rfl⟩
  · rintro ⟨a,rfl⟩
    exact mem_orbit.mpr ⟨Equiv.swap 0 a,funext (fun _ => Equiv.swap_apply_left _ _)⟩

theorem free_act {h : Nat} {x : W h} (hx : x∈active h) :
    Function.Injective (fun p : P => act p x) := by
  classical
  have pair : ∃ i j : Fin h, x i ≠ x j := by
    by_contra no
    push Not at no
    apply (Finset.mem_sdiff.mp hx).2
    apply constOrbit.mpr
    by_cases hn : h=0
    · subst h
      exact ⟨0,funext (fun i => Fin.elim0 i)⟩
    · let i : Fin h := ⟨0,Nat.pos_of_ne_zero hn⟩
      exact ⟨x i,funext (fun j => no j i)⟩
  intro p q eq
  obtain ⟨i,j,hij⟩ := pair
  exact perm_two hij (congrFun eq i) (congrFun eq j)

theorem nonconst_card {h : Nat} {x : W h} (hx : x∈active h) : (orbit x).card=6 := by
  rw [orbit,Finset.card_image_of_injective _ (free_act hx),Finset.card_univ]
  simp [P,Fintype.card_perm,Nat.factorial]

theorem constant_card {h : Nat} (hn : 0<h) : (orbit (zeroWord h)).card=3 := by
  have eq : orbit (zeroWord h) = (Finset.univ : Finset C).image (fun a => (fun _ => a : W h)) := by
    ext z
    rw [constOrbit]
    constructor
    · rintro ⟨a,rfl⟩
      exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
    · intro h
      obtain ⟨a,_,e⟩ := Finset.mem_image.mp h
      exact ⟨a,e.symm⟩
  have inj : Function.Injective (fun a : C => (fun _ => a : W h)) := fun a b eq =>
    congrFun eq ⟨0,hn⟩
  simp [eq,Finset.card_image_of_injective _ inj]

theorem closed {h : Nat} {x : W h} (hx : x∈active h) : orbit x ⊆ active h := by
  intro z hz
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro hc
  have eq := (same_orbit hz).trans (same_orbit hc).symm
  exact (Finset.mem_sdiff.mp hx).2 (eq ▸ self_orbit x)

theorem names_card {h : Nat} (hp : 0<h) : (names h).card+1=(3^h+3)/6 := by
  classical
  have ac : (active h).card = 3^h-3 := by
    unfold active
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,constant_card hp]
    simp [W,C]
  have cover : (names h).biUnion id=active h := by
    ext z
    constructor
    · intro hc
      obtain ⟨a,ha,hz⟩ := Finset.mem_biUnion.mp hc
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      exact closed hx hz
    · intro hc
      exact Finset.mem_biUnion.mpr ⟨orbit z,Finset.mem_image.mpr ⟨z,hc,rfl⟩,self_orbit z⟩
  have dis : (↑(names h) : Set (Finset (W h))).PairwiseDisjoint id := by
    intro X hx Y hy ne
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hy
    refine Finset.disjoint_left.mpr (fun z hz h' => ne ?_)
    exact (same_orbit hz).trans (same_orbit h').symm
  have cc : (active h).card = (names h).card*6 := by
    rw [← cover,Finset.card_biUnion dis]
    exact Finset.sum_const_nat (fun X h => by
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      exact nonconst_card hz)
  have th : 3≤3^h := by
    conv_lhs => rw [← pow_one 3]
    exact Nat.pow_le_pow_right (by decide) hp
  omega

abbrev Label (h : Nat) := Option (names h : Type)

noncomputable def repr (h : Nat) : Label h → W h
  | none => zeroWord h
  | some i => rep i

theorem label_exists {h : Nat} (x : W h) : ∃ j, x ∈ orbit (repr h j) := by
  classical
  by_cases ho : x∈orbit (zeroWord h)
  · exact ⟨none,ho⟩
  · let a : names h := ⟨orbit x,Finset.mem_image.mpr ⟨x,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,ho⟩,rfl⟩⟩
    refine ⟨some a,?_⟩
    change x∈orbit (rep a)
    rw [(rep_prop a).2]
    exact self_orbit x

theorem label_unique {h : Nat} {x : W h} {i j : Label h}
    (a : x ∈ orbit (repr h i)) (b : x∈orbit (repr h j)) : i=j := by
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j => exact ((Finset.mem_sdiff.mp (closed (rep_prop j).1 b)).2 a).elim
  | some i =>
    cases j with
    | none => exact ((Finset.mem_sdiff.mp (closed (rep_prop i).1 a)).2 b).elim
    | some j =>
      apply congrArg some
      apply Subtype.ext
      exact (rep_prop i).2.symm.trans ((same_orbit a).trans ((same_orbit b).symm.trans (rep_prop j).2))

theorem transport {k m : Nat} (S : Label m → Finset (W k))
    (stable : ∀ j (p : P), act p (repr m j)=repr m j → ∀ x, act p x∈S j ↔ x∈S j) :
    ∃ R : Finset (W k × W m), Closed R ∧ ∀ j x, (x,repr m j)∈R ↔ x∈S j := by
  classical
  choose j hj using fun z : W m => label_exists z
  choose p hp using fun z : W m => mem_orbit.mp (hj z)
  let R := fil Finset.univ (fun w : W k × W m => act (p w.2).symm w.1 ∈ S (j w.2))
  have values (a : Label m) (t : P) (x : W k) : (act t x,act t (repr m a))∈R ↔ x∈S a := by
    let z := act t (repr m a)
    have same : j z=a := label_unique (hj z) (mem_orbit.mpr ⟨t,rfl⟩)
    have hit : act (p z) (repr m a)=z := by rw [← same]; exact hp z
    have fix : act (t.trans (p z).symm) (repr m a)=repr m a := by
      rw [act_comp]
      change act (p z).symm z=repr m a
      exact (congrArg (act (p z).symm) hit.symm).trans (act_back _ _)
    refine mem_fil.trans ((and_iff_right (Finset.mem_univ _)).trans ?_)
    change act (p z).symm (act t x) ∈ S (j z) ↔ x∈S a
    rw [same,← act_comp]
    exact stable a _ fix x
  refine ⟨R,?_,fun a x => values a (Equiv.refl _) x⟩
  intro w hw s
  have h := hp w.2
  have eq₁ := values (j w.2) (p w.2) (act (p w.2).symm w.1)
  rw [act_front,h] at eq₁
  have eq₂ := values (j w.2) ((p w.2).trans s) (act (p w.2).symm w.1)
  rw [act_comp, act_front, act_comp, h] at eq₂
  exact eq₂.mpr (eq₁.mp hw)

def SectionOK {k : Nat} (fix : Bool) (S : Finset (W k)) : Prop :=
  fix=false ∨ ∀ x∈S, ∀ p : P, p 0=0 → act p x∈S

noncomputable def query {k : Nat} (S : Finset (W k)) (x : W k) : Bool :=
  yes (∃ w∈S, apart w x)

noncomputable def table (k : Nat) (fix : Bool) : Finset (W k→Bool) := by
  classical
  exact (fil Finset.univ (SectionOK fix)).image query

noncomputable def slice {k m : Nat} (R : Finset (W k × W m)) (z : W m) : Finset (W k) :=
  fil Finset.univ (fun x => (x,z)∈R)

theorem in_slice {k m : Nat} {R : Finset (W k × W m)} {x : W k} {z : W m} :
    x∈slice R z ↔ (x,z)∈R := mem_fil.trans (and_iff_right (Finset.mem_univ _))

noncomputable def ans {k m : Nat} (R : Finset (W k × W m)) (t : W k × W m × W m) : Bool :=
  yes (∃ w∈R, apart w.1 t.1 ∧ ∀ j, w.2 j≠t.2.1 j ∧ w.2 j≠t.2.2 j)

noncomputable def all_ans (k m : Nat) : Finset (W k × W m × W m → Bool) := by
  classical
  exact (rels k m).image ans

def ask {k m : Nat} (x : W k) (z : W m) : W k × W m × W m :=
  (x,fun j => z j+1,fun j => z j+2)

theorem ans_slice {k m : Nat} (R : Finset (W k × W m)) (x : W k) (z : W m) :
    ans R (ask x z)=query (slice R z) x := by
  apply yes_congr
  constructor
  · rintro ⟨⟨a,b⟩,hm,hx,hz⟩
    have eq : b=z := funext fun j => two_left _ _ _ _ (shift_diff (z j)).2.2
      (hz j).1 (hz j).2 (shift_diff _).1 (shift_diff _).2.1
    subst b
    exact ⟨a,in_slice.mpr hm,hx⟩
  · rintro ⟨a,ma,ha⟩
    exact ⟨(a,z),in_slice.mp ma,ha,fun j => ⟨(shift_diff _).1,(shift_diff _).2.1⟩⟩

theorem ans_by_slice {k m : Nat} (R : Finset (W k × W m)) (x : W k) (a b : W m) :
    ans R (x,a,b) = yes (∃ z : W m, (∀ j, z j≠a j ∧ z j≠b j) ∧ query (slice R z) x=true) := by
  apply yes_congr
  constructor
  · rintro ⟨⟨w,z⟩,hm,hw,hz⟩
    exact ⟨z,hz,(yes_true _).mpr ⟨w,in_slice.mpr hm,hw⟩⟩
  · rintro ⟨z,hz,hw⟩
    obtain ⟨a,ha,he⟩ := (yes_true _).mp hw
    exact ⟨(a,z),in_slice.mp ha,he,hz⟩

theorem section_act {k m : Nat} {R : Finset (W k × W m)} (h : Closed R)
    (p : P) (x : W k) (z : W m) :
    query (slice R (act p z)) (act p x)=query (slice R z) x := by
  apply yes_congr
  constructor
  · rintro ⟨a,ma,ha⟩
    have hz := h _ (in_slice.mp ma) p.symm
    change (act p.symm a,act p.symm (act p z))∈R at hz
    rw [act_back] at hz
    refine ⟨act p.symm a,in_slice.mpr hz,fun i eq => ?_⟩
    exact ha i ((p.apply_symm_apply _).symm.trans (congrArg p eq))
  · rintro ⟨a,ma,he⟩
    exact ⟨act p a,in_slice.mpr (h _ (in_slice.mp ma) p),fun i => p.injective.ne (he i)⟩

theorem table_card {k m : Nat} (mp : 0 < m) : (all_ans k m).card =
    (table k true).card * (table k false).card ^ (names m).card := by
  classical
  let S := all_ans k m
  let T0 := table k true
  let T1 := table k false
  let N := names m
  let D := Prod (↥T0) (↥N → ↥T1)
  let R (a : S) := (Finset.mem_image.mp a.property).choose
  have hr (a : S) : R a∈rels k m ∧ ans (R a)=a.val :=
    (Finset.mem_image.mp a.property).choose_spec
  have closed (a : S) : Closed (R a) := (mem_fil.mp (hr a).1).2
  let view (a : S) (z : W m) (x : W k) := a.val (ask x z)
  have query_view (a : S) (z : W m) : view a z = query (slice (R a) z) := by
    funext x
    exact (congrFun (hr a).2 (ask x z)).symm.trans (ans_slice (R a) x z)
  have zero_mem (a : S) : view a (zeroWord m) ∈ table k true := by
    apply Finset.mem_image.mpr
    refine ⟨slice (R a) (zeroWord m),mem_fil.mpr ⟨Finset.mem_univ _,Or.inr ?_⟩,(query_view a _).symm⟩
    intro x hx p hp
    have he := closed a _ (in_slice.mp hx) p
    have e : act p (zeroWord m)=zeroWord m := funext (fun _ => hp)
    change (act p x,act p (zeroWord m))∈R a at he
    rw [e] at he
    exact in_slice.mpr he
  have other_mem (a : S) (j : names m) : view a (rep j) ∈ table k false := by
    exact Finset.mem_image.mpr ⟨slice (R a) (rep j),mem_fil.mpr ⟨Finset.mem_univ _,Or.inl rfl⟩,
      (query_view a _).symm⟩
  let code (a : S) : D := (⟨view a (zeroWord m),zero_mem a⟩,fun j => ⟨view a (rep j),other_mem a j⟩)
  have ci : Function.Injective code := by
    intro a b eq
    apply Subtype.ext
    have same (j : Label m) : query (slice (R a) (repr m j)) = query (slice (R b) (repr m j)) := by
      rw [← query_view,← query_view]
      cases j with
      | none => exact congrArg (fun w : D => w.1.val) eq
      | some j => exact congrArg (fun w : D => (w.2 j).val) eq
    have eq' (z : W m) (x : W k) : query (slice (R a) z) x=query (slice (R b) z) x := by
      obtain ⟨j,hj⟩ := label_exists z
      obtain ⟨p,rfl⟩ := mem_orbit.mp hj
      let y := act p.symm x
      have e : act p y=x := act_front p x
      rw [← e, section_act (closed a),section_act (closed b),same j]
    funext t
    rcases t with ⟨x,u,v⟩
    rw [← (hr a).2,← (hr b).2,ans_by_slice,ans_by_slice]
    simp only [eq']
  have cs : Function.Surjective code := by
    rintro ⟨a,b⟩
    obtain ⟨U,hu,hua⟩ := Finset.mem_image.mp a.property
    choose T ht htb using fun j : names m => Finset.mem_image.mp (b j).property
    let group : Label m → Finset (W k) := fun j => j.elim U T
    have stable (j : Label m) (p : P) (hp : act p (repr m j)=repr m j) (x : W k) :
        act p x∈group j ↔ x∈group j := by
      cases j with
      | none =>
        have zero : p 0=0 := congrFun hp ⟨0,mp⟩
        have rule := ((mem_fil.mp hu).2).resolve_left (by decide)
        have inv : p.symm 0=0 := p.injective (by rw [p.apply_symm_apply,zero])
        exact ⟨fun h => (act_back p x) ▸ rule _ h p.symm inv,fun h => rule x h p zero⟩
      | some j =>
        have e : p=Equiv.refl C := free_act (rep_prop j).1 hp
        subst p
        rfl
    obtain ⟨R,hr,hsec⟩ := transport group stable
    let z : S := ⟨ans R,Finset.mem_image.mpr ⟨R,mem_fil.mpr ⟨Finset.mem_univ _,hr⟩,rfl⟩⟩
    have de (j : Label m) : slice R (repr m j)=group j := by
      ext x
      exact in_slice.trans (hsec j x)
    refine ⟨z,Prod.ext ?_ ?_⟩
    · apply Subtype.ext
      change (fun x => ans R (ask x (zeroWord m)))=a.val
      funext x
      exact (ans_slice R x _).trans (by rw [show zeroWord m=repr m none from rfl,de none]; exact congrFun hua x)
    · funext j
      apply Subtype.ext
      change (fun x => ans R (ask x (rep j)))=(b j).val
      funext x
      exact (ans_slice R x _).trans (by rw [show rep j=repr m (some j) from rfl,de (some j)]; exact congrFun (htb j) x)
  have eq := Fintype.card_congr (Equiv.ofBijective code ⟨ci,cs⟩)
  simpa only [S,D,T0,T1,N,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe] using eq

theorem table_zero (b : Bool) : (table 0 b).card=2 := by
  classical
  let S := table 0 b
  let w : W 0 := fun _ => 0
  let view (a : S) := a.val w
  have inj : Function.Injective view := by
    intro a b eq
    apply Subtype.ext
    funext x
    have same : x=w := funext (fun i => Fin.elim0 i)
    rw [same]
    exact eq
  have sur : Function.Surjective view := by
    intro y
    cases y
    · refine ⟨⟨query ∅,Finset.mem_image.mpr ⟨∅,mem_fil.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩⟩,?_⟩
      · exact Or.inr (fun x hx => False.elim (Finset.notMem_empty _ hx))
      · change query ∅ w = false
        apply Bool.eq_iff_iff.mpr
        rw [query,yes_true]
        exact ⟨fun ⟨a,ma,_⟩ => (Finset.notMem_empty a ma).elim,fun h => by cases h⟩
    · refine ⟨⟨query {w},Finset.mem_image.mpr ⟨{w},mem_fil.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩⟩,?_⟩
      · exact Or.inr fun x hx p hp => Finset.mem_singleton.mpr (funext fun i => Fin.elim0 i)
      · exact (yes_true _).mpr ⟨w,Finset.mem_singleton_self _,fun i => Fin.elim0 i⟩
  simpa only [S,Fintype.card_coe,Fintype.card_bool] using Fintype.card_congr (Equiv.ofBijective view ⟨inj,sur⟩)

def smallOK (b : Bool) (S : Finset C) : Prop :=
  b=false ∨ ∀ a : C, a∈S → ∀ p : P, p 0=0 → p a∈S

instance (b : Bool) (S : Finset C) : Decidable (smallOK b S) :=
  inferInstanceAs (Decidable (b=false ∨ ∀ a : C, a∈S → ∀ p : P, p 0=0 → p a∈S))

def smallQuery (S : Finset C) (a : C) : Bool := decide (∃ x : C, x∈S ∧ x≠a)

def smallTable (b : Bool) : Finset (C→Bool) := (Finset.univ.filter (smallOK b)).image smallQuery

theorem small_card : ∀ b : Bool, (smallTable b).card = if b then 3 else 5 := by decide +kernel

theorem table_one (b : Bool) : (table 1 b).card = if b then 3 else 5 := by
  classical
  let e : W 1 ≃ C :=
    ⟨fun x => x 0,fun c _ => c,fun x => funext (fun i => by fin_cases i; rfl),fun _ => rfl⟩
  let A := table 1 b
  let B := smallTable b
  let view (a : W 1→Bool) : C→Bool := fun c => a (e.symm c)
  have same (S : Finset (W 1)) : view (query S) = smallQuery (S.image e) := by
    funext a
    apply Bool.eq_iff_iff.mpr
    change (yes (∃ x∈S, apart x (e.symm a))=true) ↔ decide (∃ c:C,c∈S.image e ∧ c≠a)=true
    rw [yes_true,decide_eq_true_eq]
    constructor
    · rintro ⟨x,hx,he⟩
      exact ⟨e x,Finset.mem_image.mpr ⟨x,hx,rfl⟩,he 0⟩
    · rintro ⟨c,hc,he⟩
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hc
      exact ⟨x,hx,fun i => by fin_cases i; exact he⟩
  have legal (S : Finset (W 1)) : SectionOK b S ↔ smallOK b (S.image e) := by
    constructor
    · rintro (f|hs)
      · exact Or.inl f
      · right
        intro x hx p hp
        obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_image.mpr ⟨act p w,hs _ hw p hp,rfl⟩
    · rintro (f|hs)
      · exact Or.inl f
      · right
        intro w hw p hp
        have h := hs (e w) (Finset.mem_image.mpr ⟨w,hw,rfl⟩) p hp
        obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp h
        have same : a=act p w := e.injective eq
        exact same ▸ ha
  let F (a : A) : B := by
    refine ⟨view a.val,?_⟩
    obtain ⟨S,hs,h⟩ := Finset.mem_image.mp a.property
    refine Finset.mem_image.mpr ⟨S.image e,?_ ,?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(legal S).mp (mem_fil.mp hs).2⟩
    · exact (same S).symm.trans (congrArg view h)
  have fi : Function.Injective F := by
    intro a b eq
    apply Subtype.ext
    funext x
    have h := congrFun (congrArg (fun q : B => q.val) eq) (e x)
    exact (by simpa only [F,view,Equiv.symm_apply_apply] using h)
  have fs : Function.Surjective F := by
    intro v
    obtain ⟨T,ht,tv⟩ := Finset.mem_image.mp v.property
    let S := T.image e.symm
    have eq : S.image e=T := by simp [S,Finset.image_image,Function.comp_def]
    have hs : SectionOK b S := (legal S).mpr (eq ▸ (Finset.mem_filter.mp ht).2)
    let a : A := ⟨query S,Finset.mem_image.mpr ⟨S,mem_fil.mpr ⟨Finset.mem_univ _,hs⟩,rfl⟩⟩
    refine ⟨a,Subtype.ext ?_⟩
    change view (query S)=v.val
    rw [same,eq,tv]
  have eq := Fintype.card_congr (Equiv.ofBijective F ⟨fi,fs⟩)
  simpa only [A,B,Fintype.card_coe,small_card b] using eq

theorem counts {k m : Nat} (mp : 0 < m) :
    (all_ans k m).card = (table k true).card * (table k false).card^((3^m+3)/6-1) ∧
      (k=0 → (all_ans k m).card=2^((3^m+3)/6)) ∧
      (k=1 → (all_ans k m).card=3*5^((3^m+3)/6-1)) := by
  have nm := names_card mp
  have le : (names m).card=((3^m+3)/6)-1 := by omega
  have eq := table_card (k:=k) mp
  refine ⟨eq.trans (by rw [le]),?_ ,?_⟩
  · intro h
    subst k
    rw [eq,table_zero,table_zero,← nm,pow_succ,Nat.mul_comm]
  · intro h
    subst k
    rw [eq,table_one,table_one]
    simp [le]

theorem fil_univ_eq {A : Type} (I J : Fintype A) (p : A → Prop) :
    fil (@Finset.univ A I) p = fil (@Finset.univ A J) p := by
  ext a
  exact mem_fil.trans ((and_iff_right (@Finset.mem_univ A I a)).trans
    ((and_iff_right (@Finset.mem_univ A J a)).symm.trans mem_fil.symm))

theorem card_image_fil_univ {A B : Type} (I J : Fintype A) (d e : DecidableEq B)
    (p : A → Prop) (f : A → B) :
    (@Finset.image A B d f (fil (@Finset.univ A I) p)).card =
      (@Finset.image A B e f (fil (@Finset.univ A J) p)).card := by
  rw [fil_univ_eq I J p,Subsingleton.elim d e]

theorem desk_trace_iff {k m : Nat} (R : Finset (W k × W m))
    (I : Fintype (Finset (W k × W m))) (J : Fintype (W k × W m)) :
    R ∈ fil (@Finset.univ _ I) Closed ↔ ∃ (n : Nat) (G : SimpleGraph ((Fin k ⊕ Fin m) ⊕ Fin n)),
      fil (@Finset.univ _ J) (fun w => ∃ c : (Fin k ⊕ Fin m) ⊕ Fin n → C,
        Proper G c ∧ (∀ i, c (.inl (.inl i))=w.1 i) ∧ (∀ j, c (.inl (.inr j))=w.2 j)) = R := by
  have hr : fil (@Finset.univ _ I) Closed = rels k m := by
    unfold rels
    exact fil_univ_eq I _ _
  have ht (n : Nat) (G : SimpleGraph ((Fin k ⊕ Fin m) ⊕ Fin n)) :
      fil (@Finset.univ _ J) (fun w => ∃ c : (Fin k ⊕ Fin m) ⊕ Fin n → C,
        Proper G c ∧ (∀ i, c (.inl (.inl i))=w.1 i) ∧ (∀ j, c (.inl (.inr j))=w.2 j)) =
        trace G := by
    unfold trace
    exact fil_univ_eq J _ _
  simpa only [hr,ht] using trace_all R

theorem desk_ans_card {k m : Nat} (I : Fintype (Finset (W k × W m)))
    (d : DecidableEq (W k × W m × W m → Bool)) :
    (@Finset.image _ _ d (@ans k m) (fil (@Finset.univ _ I) Closed)).card =
      (all_ans k m).card := by
  unfold all_ans rels
  exact card_image_fil_univ I _ d _ _ _

theorem desk_table_card {k : Nat} (b : Bool) (I : Fintype (Finset (W k)))
    (d : DecidableEq (W k → Bool)) :
    (@Finset.image _ _ d (@query k) (fil (@Finset.univ _ I) (SectionOK b))).card =
      (table k b).card := by
  unfold table
  exact card_image_fil_univ I _ d _ _ _

end PEqualNP.Outside.L_lib_3324_aux

open PEqualNP.Outside.L_lib_3324_aux in
theorem PEqualNP.Outside.L_lib_3324 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k m : Nat,
  let X := Fin k → Fin 3
  let Z := Fin m → Fin 3
  let W := X × Z
  let rels := (Finset.univ : Finset (Finset W)).filter (fun R =>
    ∀ w ∈ R, ∀ p : Equiv.Perm (Fin 3),
      ((fun i => p (w.1 i)), (fun j => p (w.2 j))) ∈ R)
  let trace := fun (n : Nat) (G : SimpleGraph ((Fin k ⊕ Fin m) ⊕ Fin n)) =>
    (Finset.univ : Finset W).filter (fun w => ∃ c : ((Fin k ⊕ Fin m) ⊕ Fin n) → Fin 3,
      (∀ a b, G.Adj a b → c a ≠ c b) ∧
      (∀ i, c (Sum.inl (Sum.inl i)) = w.1 i) ∧
      (∀ j, c (Sum.inl (Sum.inr j)) = w.2 j))
  let ans := fun (R : Finset W) (t : X × Z × Z) =>
    decide (∃ w ∈ R, (∀ i, w.1 i ≠ t.1 i) ∧
      ∀ j, w.2 j ≠ t.2.1 j ∧ w.2 j ≠ t.2.2 j)
  let sectionCount := fun (fixZero : Bool) =>
    (((Finset.univ : Finset (Finset X)).filter (fun S => fixZero = false ∨
      ∀ x ∈ S, ∀ p : Equiv.Perm (Fin 3), p 0 = 0 → (fun i => p (x i)) ∈ S)).image
        (fun S (a : X) => decide (∃ x ∈ S, ∀ i, x i ≠ a i))).card
  let count := (rels.image ans).card
  let O := (3^m+3)/6
  (∀ R : Finset W, R ∈ rels ↔ ∃ n G, trace n G = R) ∧
    (0 < m → count = sectionCount true * (sectionCount false)^(O-1) ∧
      (k = 0 → count = 2^O) ∧ (k = 1 → count = 3*5^(O-1))) := by
  intro k m
  refine ⟨fun R => desk_trace_iff R _ _,fun mp => ?_⟩
  have h := counts (k:=k) mp
  refine ⟨(desk_ans_card _ _).trans (h.1.trans ?_),fun e => (desk_ans_card _ _).trans (h.2.1 e),
    fun e => (desk_ans_card _ _).trans (h.2.2 e)⟩
  exact congrArg₂ Nat.mul (desk_table_card true _ _).symm
    (congrArg (fun a : Nat => a^((3^m+3)/6-1)) (desk_table_card false _ _).symm)
