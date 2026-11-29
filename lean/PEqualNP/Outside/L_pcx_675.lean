import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_675_aux

open BigOperators

abbrev C := Fin 3
abbrev P := Equiv.Perm C

def rename {A : Type} (p : P) (x : A → C) := fun i => p (x i)

theorem rename_trans {A : Type} (a b : P) (x : A → C) :
    rename (a.trans b) x = rename b (rename a x) := rfl

theorem rename_symm {A : Type} (p : P) (x : A → C) :
    rename p.symm (rename p x) = x := funext (fun i => p.symm_apply_apply (x i))

def recolor (A : Type) (p : P) : (A → C) ≃ (A → C) :=
  ⟨rename p,rename p.symm,rename_symm p,fun x => rename_symm p.symm x⟩

noncomputable def solutions {A : Type} [Fintype A] (p : A → Prop) : Finset A := by
  classical
  exact Finset.univ.filter p

noncomputable def count {A : Type} [Fintype A] (p : A → Prop) := (solutions p).card

theorem mem_sol {A : Type} [Fintype A] (p : A → Prop) (x : A) : x ∈ solutions p ↔ p x := by
  classical
  simp [solutions]

theorem count_congr {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B)
    {p : A → Prop} {q : B → Prop} (h : ∀ a, p a ↔ q (e a)) : count p = count q := by
  let f : (solutions p : Type) ≃ (solutions q : Type) :=
    { toFun := fun a => ⟨e a.val, (mem_sol _ _).mpr ((h a.val).mp ((mem_sol _ _).mp a.property))⟩
      invFun := fun b => ⟨e.symm b.val, (mem_sol _ _).mpr ((h _).mpr (by
        simpa only [Equiv.apply_symm_apply] using (mem_sol _ _).mp b.property))⟩
      left_inv := fun _ => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun _ => Subtype.ext (e.apply_symm_apply _) }
  simpa only [count, Fintype.card_coe] using Fintype.card_congr f

theorem count_map {A B : Type} [Fintype A] [Fintype B] {p : A → Prop} {q : B → Prop}
    (f : A → B) (ok : ∀ a, p a → q (f a))
    (inj : ∀ a b, p a → p b → f a = f b → a=b)
    (surj : ∀ b, q b → ∃ a, p a ∧ f a=b) :
    count p = count q := by
  let e (a : solutions p) : solutions q := ⟨f a.val,(mem_sol _ _).mpr (ok _ ((mem_sol _ _).mp a.property))⟩
  have ei : Function.Injective e := fun a b eq => Subtype.ext
    (inj _ _ ((mem_sol _ _).mp a.property) ((mem_sol _ _).mp b.property) (congrArg Subtype.val eq))
  have es : Function.Surjective e := by
    intro b
    obtain ⟨a,ha,eq⟩ := surj b.val ((mem_sol _ _).mp b.property)
    exact ⟨⟨a,(mem_sol _ _).mpr ha⟩,Subtype.ext eq⟩
  simpa only [count,Fintype.card_coe] using Fintype.card_congr (Equiv.ofBijective e ⟨ei,es⟩)

theorem forget_instances {A : Type} [Fintype A] (p : A → Prop)
    (K : Fintype A) (D : DecidablePred p) :
    count p = (@Finset.filter A p D (@Finset.univ A K)).card := by
  unfold count
  congr 1
  ext a
  exact (mem_sol p a).trans
    ⟨fun h => (@Finset.mem_filter A p D _ a).mpr ⟨@Finset.mem_univ _ K _,h⟩,
      fun h => ((@Finset.mem_filter A p D _ a).mp h).2⟩

def GroupSet (K : Finset P) : Prop :=
  Equiv.refl C ∈ K ∧ (∀ p ∈ K, p.symm ∈ K) ∧ ∀ p ∈ K, ∀ q ∈ K, p.trans q ∈ K

def orbit {A : Type} [Fintype A] [DecidableEq A] (K : Finset P) (x : A → C) : Finset (A → C) :=
  K.image (fun p => rename p x)

theorem in_orbit {A : Type} [Fintype A] [DecidableEq A] {K : Finset P} {x y : A → C} :
    y ∈ orbit K x ↔ ∃ p ∈ K, rename p x = y := Finset.mem_image

theorem self_orbit {A : Type} [Fintype A] [DecidableEq A] {K : Finset P}
    (cl : GroupSet K) (x : A → C) : x ∈ orbit K x :=
  in_orbit.mpr ⟨Equiv.refl _, cl.1, rfl⟩

theorem same_orbit {A : Type} [Fintype A] [DecidableEq A] {K : Finset P}
    (cl : GroupSet K) {x y : A → C} (h : y ∈ orbit K x) : orbit K x = orbit K y := by
  obtain ⟨p,hp,rfl⟩ := in_orbit.mp h
  ext z
  constructor
  · intro h
    obtain ⟨q,hq,rfl⟩ := in_orbit.mp h
    exact in_orbit.mpr ⟨p.symm.trans q,cl.2.2 _ (cl.2.1 _ hp) _ hq, by
      rw [rename_trans,rename_symm]⟩
  · intro h
    obtain ⟨q,hq,rfl⟩ := in_orbit.mp h
    exact in_orbit.mpr ⟨p.trans q,cl.2.2 _ hp _ hq,rfl⟩

theorem orbit_partition {A : Type} [Fintype A] [DecidableEq A] {K : Finset P}
    (cl : GroupSet K) (S : Finset (A → C))
    (closed : ∀ x ∈ S, orbit K x ⊆ S) :
    (S.image (orbit K)).biUnion id = S ∧
      ((↑(S.image (orbit K))) : Set (Finset (A → C))).PairwiseDisjoint id := by
  constructor
  · ext x
    constructor
    · intro h
      obtain ⟨o,ho,hx⟩ := Finset.mem_biUnion.mp h
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp ho
      exact closed r hr hx
    · intro h
      exact Finset.mem_biUnion.mpr ⟨orbit K x,Finset.mem_image.mpr ⟨x,h,rfl⟩,self_orbit cl x⟩
  · intro X hX Y hY ne
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hY
    refine Finset.disjoint_left.mpr (fun z hz h' => ne ?_)
    exact (same_orbit cl hz).trans (same_orbit cl h').symm

def allP : Finset P := Finset.univ

theorem all_group : GroupSet allP := ⟨Finset.mem_univ _,fun _ _ => Finset.mem_univ _, fun _ _ _ _ => Finset.mem_univ _⟩

theorem allP_card : Fintype.card P = 6 := by simp [Fintype.card_perm,Nat.factorial]

def stab {A : Type} [Fintype A] [DecidableEq A] (x : A → C) :=
  (Finset.univ : Finset P).filter (fun p => rename p x=x)

theorem mem_stab {A : Type} [Fintype A] [DecidableEq A] {x : A → C} {p : P} :
    p ∈ stab x ↔ rename p x=x := by simp [stab]

theorem stab_group {A : Type} [Fintype A] [DecidableEq A] (x : A → C) : GroupSet (stab x) := by
  refine ⟨mem_stab.mpr rfl, ?_, ?_⟩
  · intro p h
    apply mem_stab.mpr
    have eq := congrArg (rename p.symm) (mem_stab.mp h)
    rw [rename_symm] at eq
    exact eq.symm
  · intro p hp q hq
    apply mem_stab.mpr
    rw [rename_trans,mem_stab.mp hp,mem_stab.mp hq]

theorem stab_pos {A : Type} [Fintype A] [DecidableEq A] (x : A → C) : 0 < (stab x).card :=
  Finset.card_pos.mpr ⟨_,(stab_group x).1⟩

theorem fiber_eq {A : Type} [Fintype A] [DecidableEq A] {x y : A → C}
    (h : y ∈ orbit allP x) : count (fun p : P => rename p x=y) = (stab x).card := by
  obtain ⟨p,hp,eq⟩ := in_orbit.mp h
  let e : P ≃ P :=
    ⟨fun q => q.trans p.symm, fun q => q.trans p, fun q => by ext a; simp,
      fun q => by ext a; simp⟩
  have ce : count (fun p : P => rename p x=y) = count (fun p : P => rename p x=x) := by
    apply count_congr e
    intro q
    change (rename q x=y) ↔ rename p.symm (rename q x)=x
    rw [← rename_symm p x, eq]
    exact (recolor A p.symm).injective.eq_iff.symm
  exact ce.trans (forget_instances (fun q : P => rename q x=x) _ _)

theorem sigma_equal {A B : Type} {p : A → B → Prop}
    {x y : Σ a : A, {b : B // p a b}} (a : x.1=y.1) (b : x.2.val=y.2.val) : x=y := by
  rcases x with ⟨i,u,hu⟩
  rcases y with ⟨j,v,hv⟩
  dsimp only at a b
  subst j
  subst v
  rfl

theorem orbit_size {A : Type} [Fintype A] [DecidableEq A] (x : A → C) :
    (orbit allP x).card * (stab x).card = 6 := by
  classical
  let O := orbit allP x
  let test (y : O) := solutions (fun p : P => rename p x=y.val)
  let e : P ≃ (Σ y : O, (test y : Type)) :=
    { toFun := fun p => ⟨⟨rename p x,in_orbit.mpr ⟨p,Finset.mem_univ _,rfl⟩⟩,p,(mem_sol _ _).mpr rfl⟩
      invFun := fun a => a.2.val
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨y,p,hp⟩
        have he : rename p x=y.val := (mem_sol (fun p : P => rename p x=y.val) p).mp hp
        have eq : (⟨rename p x,in_orbit.mpr ⟨p,Finset.mem_univ _,rfl⟩⟩ : O) = y := Subtype.ext he
        exact sigma_equal (p := fun y : O => fun p => p∈test y) eq rfl }
  have he := Fintype.card_congr e
  have ff (y : O) : (test y).card = (stab x).card := fiber_eq y.property
  have size : Fintype.card (Σ y : O, (test y : Type)) = O.card*(stab x).card := by
    rw [Fintype.card_sigma]
    calc
      _ = ∑ _y : O, (stab x).card := Finset.sum_congr rfl fun y _ => (Fintype.card_coe _).trans (ff y)
      _ = _ := by simp
  rw [allP_card,size] at he
  exact he.symm

def admissible {A : Type} [Fintype A] [DecidableEq A] (f : (A → C) → Nat) : Prop :=
  (∀ p x, f (rename p x)=f x) ∧ ∀ x, (stab x).card ∣ f x

noncomputable def orbits (A : Type) [Fintype A] [DecidableEq A] :=
  (Finset.univ : Finset (A → C)).image (orbit allP)

noncomputable def rep {A : Type} [Fintype A] [DecidableEq A] (s : orbits A) : A → C :=
  (Finset.mem_image.mp s.property).choose

theorem rep_eq {A : Type} [Fintype A] [DecidableEq A] (s : orbits A) :
    orbit allP (rep s) = s.val := (Finset.mem_image.mp s.property).choose_spec.2

theorem orbit_unique {A : Type} [Fintype A] [DecidableEq A] (x : A → C) :
    ∃! s : orbits A, x ∈ orbit allP (rep s) := by
  let s : orbits A := ⟨orbit allP x,Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩
  refine ⟨s,by change x ∈ orbit allP (rep s); rw [rep_eq]; exact self_orbit all_group x,?_⟩
  intro t h
  exact Subtype.ext ((rep_eq t).symm.trans (same_orbit all_group h))

noncomputable def copies {A : Type} [Fintype A] [DecidableEq A] (f : (A → C) → Nat) (s : orbits A) :=
  f (rep s) / (stab (rep s)).card

theorem copies_spec {A : Type} [Fintype A] [DecidableEq A] {f : (A → C) → Nat}
    (hf : admissible f) (s : orbits A) :
    copies f s * (stab (rep s)).card = f (rep s) :=
  Nat.div_mul_cancel (hf.2 (rep s))

theorem total_copies {A : Type} [Fintype A] [DecidableEq A] {f : (A → C) → Nat}
    (hf : admissible f) : (∑ x, f x) = 6 * ∑ s : orbits A, copies f s := by
  classical
  have hp := orbit_partition all_group (Finset.univ : Finset (A → C)) (fun _ _ => Finset.subset_univ _)
  have each (s : orbits A) : (∑ x ∈ s.val, f x) = 6 * copies f s := by
    have hh (x : A → C) (hx : x∈s.val) : f x = f (rep s) := by
      rw [← rep_eq] at hx
      obtain ⟨p,_,rfl⟩ := in_orbit.mp hx
      exact hf.1 _ _
    calc
      _ = ∑ _x ∈ s.val, f (rep s) := Finset.sum_congr rfl hh
      _ = s.val.card * f (rep s) := by simp
      _ = _ := by
        rw [← copies_spec hf s]
        have h := orbit_size (rep s)
        rw [rep_eq] at h
        rw [← h]
        ac_rfl
  calc
    _ = ∑ x ∈ (orbits A).biUnion id, f x := by rw [show (orbits A).biUnion id=Finset.univ from hp.1]
    _ = ∑ s ∈ orbits A, ∑ x ∈ s, f x := Finset.sum_biUnion hp.2
    _ = ∑ s : orbits A, ∑ x ∈ s.val, f x := (Finset.sum_coe_sort (orbits A) _).symm
    _ = _ := by simp only [each,Finset.mul_sum]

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

theorem product_coloring (n : Nat) (f : (Fin (n+1) → C) → C)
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
    let row (p : Fin (n+1) → C) (a : C) := f (Fin.cons a p)
    have cross (p q : Fin (n+1) → C) (hp : apart p q) (a b : C) (ne : a≠b) :
        row p a ≠ row q b := proper _ _ (Fin.cases ne (fun i => hp i))
    have single (p : Fin (n+1) → C) : Function.Injective (row p) ∨ ∀ a, row p a = row p 0 := by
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
    have propagates (p q : Fin (n+1) → C) (hp : apart p q) (inj : Function.Injective (row p)) :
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
    · have const (p : Fin (n+1) → C) : ∀ a, row p a = row p 0 :=
        (single p).resolve_left (fun e => h ⟨p,e⟩)
      obtain ⟨i,p,hp⟩ := ih (fun x => row x 0) (fun u v he => by
        rw [← const v 1]
        exact cross u v he 0 1 (by decide))
      refine ⟨i.succ,p,fun x => ?_⟩
      calc
        f x = row (Fin.tail x) (x 0) := by simp [row,Fin.cons_self_tail]
        _ = row (Fin.tail x) 0 := const _ _
        _ = _ := hp _

theorem coord_unique {I : Type} [DecidableEq I] {i j : I} {p q : P}
    (h : ∀ x : I → C, p (x i) = q (x j)) : i=j ∧ p=q := by
  have pq : p=q := Equiv.ext (fun a => h (fun _ => a))
  refine ⟨?_,pq⟩
  subst q
  by_contra ne
  have e := p.injective (h (fun k => if k=i then 1 else 0))
  simp [show j≠i from fun h => ne h.symm] at e

def Proper {A : Type} (G : SimpleGraph A) (f : A → C) : Prop :=
  ∀ v w, G.Adj v w → f v ≠ f w

theorem proper_rename {A : Type} (G : SimpleGraph A) (f : A → C) (p : P) :
    Proper G f ↔ Proper G (rename p f) :=
  ⟨fun h a b e => p.injective.ne (h a b e),fun h a b e eq => h a b e (congrArg p eq)⟩

def hasEdge {A : Type} (G : SimpleGraph A) := ∃ u v, G.Adj u v

noncomputable def cnt {A B : Type} [Fintype B] [DecidableEq B]
    (G : SimpleGraph (A ⊕ B)) (x : A → C) := count (fun y : B → C => Proper G (Sum.elim x y))

theorem cnt_admissible {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (G : SimpleGraph (A ⊕ B)) (edge : hasEdge G) : admissible (cnt G) := by
  constructor
  · intro p x
    symm
    apply count_congr (recolor B p)
    intro y
    have eq : Sum.elim (rename p x) (rename p y) = rename p (Sum.elim x y) :=
      funext (fun z => by cases z <;> rfl)
    change Proper G (Sum.elim x y) ↔ Proper G (Sum.elim (rename p x) (rename p y))
    rw [eq]
    exact proper_rename G _ p
  · intro x
    classical
    let K := stab x
    let S := solutions (fun y : B → C => Proper G (Sum.elim x y))
    have closed (y : B → C) (hy : y ∈ S) : orbit K y ⊆ S := by
      intro z hz
      obtain ⟨p,hp,rfl⟩ := in_orbit.mp hz
      apply (mem_sol _ _).mpr
      have h := (proper_rename G (Sum.elim x y) p).mp
        ((mem_sol (fun y : B → C => Proper G (Sum.elim x y)) y).mp hy)
      have eq : rename p (Sum.elim x y) = Sum.elim x (rename p y) := by
        funext z
        cases z with
        | inl a => exact congrFun (mem_stab.mp hp) a
        | inr b => rfl
      rwa [eq] at h
    have oc (y : B → C) (hy : y∈S) : (orbit K y).card=K.card := by
      unfold orbit
      apply Finset.card_image_of_injOn
      intro p hp q hq eq
      have same (z : A ⊕ B) : p (Sum.elim x y z) = q (Sum.elim x y z) := by
        cases z with
        | inl a => exact (congrFun (mem_stab.mp hp) a).trans (congrFun (mem_stab.mp hq) a).symm
        | inr b => exact congrFun eq b
      obtain ⟨u,v,adj⟩ := edge
      have col := (mem_sol (fun y : B → C => Proper G (Sum.elim x y)) y).mp hy
      exact perm_two (col u v adj) (same u) (same v)
    obtain ⟨cov,dis⟩ := orbit_partition (stab_group x) S closed
    change K.card ∣ S.card
    rw [← cov, Finset.card_biUnion dis]
    apply Finset.dvd_sum
    intro O ho
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ho
    exact (oc y hy).symm ▸ dvd_rfl

def edge {A : Type} (a b u v : A) := (u=a ∧ v=b) ∨ (u=b ∧ v=a)

theorem edge_symm {A : Type} {a b u v : A} (h : edge a b u v) : edge a b v u := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩

theorem edge_ne {A : Type} {a b u v : A} (h : edge a b u v) (ne : a≠b) : u≠v := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ne
  · exact ne.symm

theorem edge_color {A : Type} {a b u v : A} {f : A → C} (h : edge a b u v) (ne : f a ≠ f b) :
    f u ≠ f v := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ne
  · exact ne.symm

abbrev Core (k : Nat) := Fin (k+1) → C
abbrev Inner (k : Nat) := Core k ⊕ Fin 4
abbrev Site (t k : Nat) := Fin t ⊕ Inner k
abbrev Pin (t : Nat) := Fin t ⊕ Fin 4

def core {t k : Nat} (a : Core k) : Site t k := .inr (.inl a)
def marker {t k : Nat} (a : Fin 4) : Site t k := .inr (.inr a)
def pin {t k : Nat} (a : Pin t) : Site t k := a.elim Sum.inl marker

def mark {k : Nat} (sel : Fin (k+1) → Bool → Bool) (a : Fin 4) (i : Fin (k+1)) : C :=
  if a=1 then (if sel i false then 1 else 0) else
    if a=3 then (if sel i true then 1 else 0) else 0

def specWord {t k : Nat} (name : Fin (k+1) → Fin t → C)
    (sel : Fin (k+1) → Bool → Bool) (a : Pin t) : Core k :=
  a.elim (fun a i => name i a) (mark sel)

def raise {k : Nat} (a : Core k) (s : C) : Core k := fun i => a i+s

def commonEdge {t k : Nat} (word : Pin t → Core k) (u v : Site t k) : Prop :=
  (∃ a b : Core k, apart a b ∧ edge (core a) (core b) u v) ∨
  (∃ a : Pin t, edge (pin a) (core (raise (word a) 1)) u v ∨
    edge (pin a) (core (raise (word a) 2)) u v)

def extraEdge {t k : Nat} (b : Bool) : Site t k → Site t k → Prop :=
  if b then edge (marker 2) (marker 3) else edge (marker 0) (marker 1)

def graph {t k : Nat} (word : Pin t → Core k) (b : Bool) : SimpleGraph (Site t k) where
  Adj u v := u ≠ v ∧ (commonEdge word u v ∨ extraEdge b u v)
  symm := by
    constructor
    intro u v h
    refine ⟨h.1.symm,?_⟩
    rcases h.2 with h|h
    · rcases h with ⟨a,z,h,hs⟩|⟨a,h|h⟩
      · exact Or.inl (Or.inl ⟨a,z,h,edge_symm hs⟩)
      · exact Or.inl (Or.inr ⟨a,Or.inl (edge_symm h)⟩)
      · exact Or.inl (Or.inr ⟨a,Or.inr (edge_symm h)⟩)
    · exact Or.inr (by cases b <;> exact edge_symm h)
  loopless := by constructor; intro u h; exact h.1 rfl

theorem not_core_marker {t k : Nat} (a : Fin 4) (b : Core k) : (marker a : Site t k) ≠ core b := by
  simp [marker,core]

theorem pin_ne {t k : Nat} (a : Pin t) (b : Core k) : pin a ≠ core b := by
  cases a <;> simp [pin,core,marker]

theorem extra_swap {t k : Nat} (word : Pin t → Core k) (b : Bool) (u v : Site t k) :
    ((graph word b).Adj u v ∧ ¬ (graph word (!b)).Adj u v) ↔ extraEdge b u v := by
  have nc (a d : Fin 4) (h : edge (marker a) (marker d) u v) : ¬commonEdge word u v := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rintro (⟨x,y,h,h'⟩|⟨x,h'|h'⟩) <;>
      rcases h' with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
        first | exact not_core_marker _ _ h1 | exact not_core_marker _ _ h2
  constructor
  · rintro ⟨⟨h,hc|he⟩,hp⟩
    · exact (hp ⟨h,Or.inl hc⟩).elim
    · exact he
  · intro h
    cases b
    · change edge (marker 0) (marker 1) u v at h
      refine ⟨⟨edge_ne h (by simp [marker]),Or.inr h⟩,?_⟩
      rintro ⟨_,hc|he⟩
      · exact nc 0 1 h hc
      · change edge (marker 2) (marker 3) u v at he
        rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [edge,marker] at he
    · change edge (marker 2) (marker 3) u v at h
      refine ⟨⟨edge_ne h (by simp [marker]),Or.inr h⟩,?_⟩
      rintro ⟨_,hc|he⟩
      · exact nc 2 3 h hc
      · change edge (marker 0) (marker 1) u v at he
        rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [edge,marker] at he

def pattern {k : Nat} (sel : Fin (k+1) → Bool → Bool) (i : Fin (k+1)) (p : P) : Inner k → C :=
  Sum.elim (fun x => p (x i)) (fun a => p (mark sel a i))

theorem select_flag {k : Nat} (sel : Fin (k+1) → Bool → Bool) (b : Bool) (i : Fin (k+1)) :
    (if b then mark sel 2 i ≠ mark sel 3 i else mark sel 0 i ≠ mark sel 1 i) ↔ sel i b = true := by
  cases b <;> simp [mark, show (0:C) ≠ 1 by decide]

theorem make_proper {t k : Nat} (name : Fin (k+1) → Fin t → C)
    (sel : Fin (k+1) → Bool → Bool) (b : Bool) (x : Fin t → C) (i : Fin (k+1)) (p : P)
    (h : sel i b = true ∧ rename p (name i)=x) :
    Proper (graph (specWord name sel) b) (Sum.elim x (pattern sel i p)) := by
  intro u v ha
  let col := Sum.elim x (pattern sel i p)
  change col u ≠ col v
  have pcol (a : Pin t) : col (pin a) = p (specWord name sel a i) := by
    cases a with
    | inl a => exact (congrFun h.2 a).symm
    | inr a => rfl
  have ccol (w : Core k) : col (core w) = p (w i) := rfl
  rcases ha.2 with a|a
  · rcases a with ⟨a,b,e,h⟩|⟨a,h|h⟩
    · exact edge_color h (p.injective.ne (e i))
    · apply edge_color h
      rw [pcol,ccol]
      exact p.injective.ne (shift_diff _).1
    · apply edge_color h
      rw [pcol,ccol]
      exact p.injective.ne (shift_diff _).2.1
  · have hh := (select_flag sel b i).mpr h.1
    cases b <;> exact edge_color a (p.injective.ne hh)

theorem decode_proper {t k : Nat} (name : Fin (k+1) → Fin t → C)
    (sel : Fin (k+1) → Bool → Bool) (b : Bool) (x : Fin t → C) (y : Inner k → C)
    (h : Proper (graph (specWord name sel) b) (Sum.elim x y)) :
    ∃ (i : Fin (k+1)) (p : P), (sel i b = true ∧ rename p (name i)=x) ∧ pattern sel i p = y := by
  let col := Sum.elim x y
  let f (z : Core k) := col (core z)
  have proper (a z : Core k) (d : apart a z) : f a ≠ f z := by
    have ne : (core a : Site t k) ≠ core z := fun e => d 0 (congrFun (Sum.inl.inj (Sum.inr.inj e)) 0)
    exact h _ _ ⟨ne,Or.inl (Or.inl ⟨a,z,d,Or.inl ⟨rfl,rfl⟩⟩)⟩
  obtain ⟨i,p,hp⟩ := product_coloring k f proper
  have pcol (a : Pin t) : col (pin a) = p (specWord name sel a i) := by
    have e1 : col (pin a) ≠ col (core (raise (specWord name sel a) 1)) :=
      h _ _ ⟨pin_ne _ _,Or.inl (Or.inr ⟨a,Or.inl (Or.inl ⟨rfl,rfl⟩)⟩)⟩
    have e2 : col (pin a) ≠ col (core (raise (specWord name sel a) 2)) :=
      h _ _ ⟨pin_ne _ _,Or.inl (Or.inr ⟨a,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩)⟩
    change col (pin a) ≠ f _ at e1 e2
    rw [hp] at e1 e2
    have sb := shift_diff (specWord name sel a i)
    exact two_left _ _ _ _ (p.injective.ne sb.2.2) e1 e2 (p.injective.ne sb.1) (p.injective.ne sb.2.1)
  have hh (a d : Fin 4) (ne : (marker a : Site t k) ≠ marker d)
      (ex : extraEdge b (marker a : Site t k) (marker d)) : mark sel a i ≠ mark sel d i := by
    have h' := h _ _ ⟨ne,Or.inr ex⟩
    change col (pin (.inr a)) ≠ col (pin (.inr d)) at h'
    rw [pcol,pcol] at h'
    exact fun eq => h' (congrArg p eq)
  refine ⟨i,p,⟨?_,funext (fun a => (pcol (.inl a)).symm)⟩,?_⟩
  · apply (select_flag sel b i).mp
    cases b
    · exact hh 0 1 (by simp [marker]) (Or.inl ⟨rfl,rfl⟩)
    · exact hh 2 3 (by simp [marker]) (Or.inl ⟨rfl,rfl⟩)
  · funext a
    cases a with
    | inl x => exact (hp x).symm
    | inr a => exact (pcol (.inr a)).symm

theorem graph_count {t k : Nat} (name : Fin (k+1) → Fin t → C)
    (sel : Fin (k+1) → Bool → Bool) (b : Bool) (x : Fin t → C) :
    cnt (graph (specWord name sel) b) x =
      count (fun z : Fin (k+1) × P => sel z.1 b = true ∧ rename z.2 (name z.1)=x) := by
  symm
  exact count_map (fun z : Fin (k+1) × P => pattern sel z.1 z.2)
    (fun z h => make_proper name sel b x z.1 z.2 h)
    (by
      rintro ⟨i,p⟩ ⟨j,q⟩ _ _ e
      have hh := coord_unique (fun z => congrFun e (Sum.inl z))
      exact Prod.ext hh.1 hh.2)
    (fun y h => by
      obtain ⟨i,p,hh,e⟩ := decode_proper name sel b x y h
      exact ⟨(i,p),hh,e⟩)

theorem count_split {A B : Type} [Fintype A] [Fintype B] (p : A → B → Prop) :
    count (fun x : A × B => p x.1 x.2) = ∑ a : A, count (p a) := by
  classical
  let e : (solutions (fun x : A × B => p x.1 x.2) : Type) ≃
      Σ a : A, (solutions (p a) : Type) :=
    { toFun := fun x =>
        have h := (mem_sol (fun x : A × B => p x.1 x.2) x.val).mp x.property
        ⟨x.val.1,x.val.2,(mem_sol (p x.val.1) x.val.2).mpr h⟩
      invFun := fun x =>
        ⟨(x.1,x.2.val),(mem_sol (fun x : A × B => p x.1 x.2) (x.1,x.2.val)).mpr
          ((mem_sol (p x.1) x.2.val).mp x.2.property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [count, Fintype.card_coe, Fintype.card_sigma] using Fintype.card_congr e

abbrev Seats {t : Nat} (f : (Fin t → C) → Nat) := Σ s : orbits (Fin t), Fin (copies f s)

theorem seat_card {t : Nat} (f : (Fin t → C) → Nat) :
    Fintype.card (Seats f) = ∑ s : orbits (Fin t), copies f s := by
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro s _
  exact Fintype.card_fin _

theorem seat_counts {t : Nat} {f : (Fin t → C) → Nat} (hf : admissible f) (x : Fin t → C) :
    count (fun z : Seats f × P => rename z.2 (rep z.1.1) = x) = f x := by
  classical
  have split : count (fun z : Seats f × P => rename z.2 (rep z.1.1)=x) =
      ∑ z : Seats f, count (fun p : P => rename p (rep z.1)=x) :=
    count_split (fun z : Seats f => fun p : P => rename p (rep z.1)=x)
  rw [split, Fintype.sum_sigma]
  obtain ⟨s,hs,only⟩ := orbit_unique x
  rw [Finset.sum_eq_single s]
  · have card := fiber_eq hs
    have same := copies_spec hf s
    have value : f (rep s)=f x := by
      obtain ⟨p,_,h⟩ := in_orbit.mp hs
      rw [← h,hf.1]
    have ss : (∑ _i : Fin (copies f s), count (fun p : P => rename p (rep s)=x)) =
        copies f s * (stab (rep s)).card := by simp [card]
    exact ss.trans (same.trans value)
  · intro j _ jn
    have hj : count (fun p : P => rename p (rep j)=x) = 0 := by
      unfold count
      rw [Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact jn (only j (in_orbit.mpr ⟨p,Finset.mem_univ _,
        (mem_sol (fun p : P => rename p (rep j)=x) p).mp hp⟩))
    have sp : (∑ _i : Fin (copies f j), count (fun p : P => rename p (rep j)=x)) = 0 := by simp [hj]
    exact sp
  · simp

abbrev Slots {t : Nat} (f g : (Fin t → C) → Nat) := Unit ⊕ (Seats f ⊕ Seats g)

noncomputable def named {t : Nat} {f g : (Fin t → C) → Nat} : Slots f g → Fin t → C
  | .inl _ => fun _ => 0
  | .inr (.inl s) => rep s.1
  | .inr (.inr s) => rep s.1

def flag {t : Nat} {f g : (Fin t → C) → Nat} : Slots f g → Bool → Bool
  | .inl _, _ => false
  | .inr (.inl _), b => !b
  | .inr (.inr _), b => b

theorem slot_count {t : Nat} {f g : (Fin t → C) → Nat} (hf : admissible f) (hg : admissible g)
    (x : Fin t → C) :
    ∀ b : Bool, count (fun z : Slots f g × P => flag z.1 b = true ∧ rename z.2 (named z.1)=x) =
      if b then g x else f x := by
  intro b
  cases b
  · have h : count (fun z : Seats f × P => rename z.2 (rep z.1.1)=x) =
        count (fun z : Slots f g × P => flag z.1 false = true ∧ rename z.2 (named z.1)=x) := by
      apply count_map (fun z : Seats f × P => ((Sum.inr (Sum.inl z.1) : Slots f g),z.2))
      · exact fun z h => ⟨rfl,h⟩
      · intro a b _ _ h
        have e := Prod.mk.inj h
        exact Prod.ext (Sum.inl.inj (Sum.inr.inj e.1)) e.2
      · rintro ⟨a,p⟩ ⟨sel,h⟩
        rcases a with a|(a|a)
        · cases sel
        · exact ⟨(a,p),h,rfl⟩
        · cases sel
    exact h.symm.trans (seat_counts hf x)
  · have h : count (fun z : Seats g × P => rename z.2 (rep z.1.1)=x) =
        count (fun z : Slots f g × P => flag z.1 true = true ∧ rename z.2 (named z.1)=x) := by
      apply count_map (fun z : Seats g × P => ((Sum.inr (Sum.inr z.1) : Slots f g),z.2))
      · exact fun z h => ⟨rfl,h⟩
      · intro a b _ _ h
        have e := Prod.mk.inj h
        exact Prod.ext (Sum.inr.inj (Sum.inr.inj e.1)) e.2
      · rintro ⟨a,p⟩ ⟨sel,h⟩
        rcases a with a|(a|a)
        · cases sel
        · cases sel
        · exact ⟨(a,p),h,rfl⟩
    exact h.symm.trans (seat_counts hg x)

def Swap {A B : Type} (G H : SimpleGraph (A ⊕ B)) : Prop :=
  ∃ p : Fin 4 ↪ B, ∀ v w,
    ((G.Adj v w ∧ ¬ H.Adj v w) ↔ edge (Sum.inr (p 0)) (Sum.inr (p 1)) v w) ∧
    ((H.Adj v w ∧ ¬ G.Adj v w) ↔ edge (Sum.inr (p 2)) (Sum.inr (p 3)) v w)

theorem swap_exists {A B : Type} {G H : SimpleGraph (A ⊕ B)} (h : Swap G H) : hasEdge G ∧ hasEdge H := by
  obtain ⟨p,hp⟩ := h
  exact ⟨⟨_,_,((hp _ _).1.mpr (Or.inl ⟨rfl,rfl⟩)).1⟩,
    ⟨_,_,((hp _ _).2.mpr (Or.inl ⟨rfl,rfl⟩)).1⟩⟩

theorem realized {t k h : Nat} (f g : (Fin t → C) → Nat) (hf : admissible f) (hg : admissible g)
    (hk : k = (Finset.univ.sum (fun x : Fin t → C => f x + g x))/6) (hh : h=3^(k+1)+4) :
    ∃ G H : SimpleGraph (Fin t ⊕ Fin h), Swap G H ∧ cnt G=f ∧ cnt H=g := by
  classical
  have totals : (Finset.univ.sum (fun x : Fin t → C => f x+g x)) =
      6 * (Fintype.card (Seats f)+Fintype.card (Seats g)) := by
    rw [Finset.sum_add_distrib, total_copies hf,total_copies hg,seat_card,seat_card,Nat.mul_add]
  have card : Fintype.card (Slots f g)=k+1 := by
    rw [hk,totals]
    simp [Slots,Fintype.card_sum,Nat.add_comm]
  let idx : Fin (k+1) ≃ Slots f g := Fintype.equivOfCardEq ((Fintype.card_fin _).trans card.symm)
  let name (i : Fin (k+1)) := named (idx i)
  let sel (i : Fin (k+1)) (b : Bool) := flag (idx i) b
  let G (b : Bool) := graph (specWord name sel) b
  have M (b : Bool) (x : Fin t → C) : cnt (G b) x = if b then g x else f x := by
    exact (graph_count name sel b x).trans
      ((count_congr (Equiv.prodCongr idx (Equiv.refl P)) (fun _ => Iff.rfl)).trans (slot_count hf hg x b))
  have nc : Fintype.card (Inner k)=h := by
    rw [hh]
    simp [Inner,Core,C]
  let e : Inner k ≃ Fin h := Fintype.equivOfCardEq (nc.trans (Fintype.card_fin _).symm)
  let E := Equiv.sumCongr (Equiv.refl (Fin t)) e
  let H (b : Bool) := SimpleGraph.comap E.symm (G b)
  let p : Fin 4 ↪ Fin h := ⟨fun a => e (.inr a),fun _ _ h => Sum.inr.inj (e.injective h)⟩
  have sw (b : Bool) (v w : Fin t ⊕ Fin h) :
      ((H b).Adj v w ∧ ¬ (H (!b)).Adj v w) ↔ extraEdge b (E.symm v) (E.symm w) :=
    extra_swap _ _ _ _
  have extra (a b : Fin 4) (v w : Fin t ⊕ Fin h) :
      edge (marker a) (marker b) (E.symm v) (E.symm w) ↔ edge (.inr (p a)) (.inr (p b)) v w := by
    simp only [edge,Equiv.symm_apply_eq]
    rfl
  have cnt_eq (b : Bool) (x : Fin t → C) : cnt (H b) x = cnt (G b) x := by
    symm
    apply count_congr (Equiv.arrowCongr e (Equiv.refl C))
    intro y
    let c0 := Sum.elim x y
    let c1 := Sum.elim x (Equiv.arrowCongr e (Equiv.refl C) y)
    have col (u : Site t k) : c1 (E u) = c0 u := by
      cases u <;> simp [E,c0,c1,Equiv.arrowCongr]
    change Proper (G b) c0 ↔ Proper (H b) c1
    constructor
    · intro h u v a
      obtain ⟨i,rfl⟩ := E.surjective u
      obtain ⟨j,rfl⟩ := E.surjective v
      rw [col,col]
      apply h i j
      simpa [H] using a
    · intro h u v a
      rw [← col,← col]
      apply h (E u) (E v)
      simpa [H] using a
  refine ⟨H false,H true,⟨p,fun v w => ?_⟩,?_ ,?_⟩
  · exact ⟨(sw false v w).trans (extra 0 1 v w),(sw true v w).trans (extra 2 3 v w)⟩
  · exact funext (fun x => (cnt_eq false x).trans (M false x))
  · exact funext (fun x => (cnt_eq true x).trans (M true x))

theorem characterized {t k h : Nat} (f g : (Fin t → C) → Nat)
    (hk : k = (Finset.univ.sum (fun x : Fin t → C => f x + g x))/6) (hh : h=3^(k+1)+4) :
    (∃ G H : SimpleGraph (Fin t ⊕ Fin h), Swap G H ∧ cnt G=f ∧ cnt H=g) ↔ admissible f ∧ admissible g := by
  constructor
  · rintro ⟨G,H,hs,rfl,rfl⟩
    exact ⟨cnt_admissible G (swap_exists hs).1,cnt_admissible H (swap_exists hs).2⟩
  · rintro ⟨hf,hg⟩
    exact realized f g hf hg hk hh

noncomputable abbrev wordsF (j : Nat) : Fintype (Fin j → Fin 3) :=
  @Pi.instFintype (Fin j) (fun _ => Fin 3) (fun a b => Classical.propDecidable (a=b))
    (Fin.fintype j) (fun _ => Fin.fintype 3)

theorem word_univ (j : Nat) : @Finset.univ (Fin j → Fin 3) (wordsF j) = Finset.univ := by
  ext x
  exact ⟨fun _ => Finset.mem_univ _,fun _ => @Finset.mem_univ _ (wordsF j) _⟩

theorem desk_count {t h : Nat} (G : SimpleGraph (Fin t ⊕ Fin h)) (x : Fin t → C) :
    let c0 := cnt G x
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    (Finset.univ.filter (fun y : Fin h → Fin 3 =>
      let c : Fin t ⊕ Fin h → Fin 3 := Sum.elim x y
      ∀ v w, G.Adj v w → c v ≠ c w)).card = c0 := by
  let K := @Pi.instFintype (Fin h) (fun _ => Fin 3) (instDecidableEqFin h)
    (Fin.fintype h) (fun _ => Fin.fintype 3)
  intro c0
  let p := fun y : Fin h → C => Proper G (Sum.elim x y)
  have hr : c0 = (@solutions (Fin h → C) K p).card := rfl
  rw [hr]
  apply congrArg Finset.card
  ext y
  refine (@Finset.mem_filter (Fin h → C) p (fun _ => Classical.propDecidable _) _ y).trans ?_
  exact ⟨fun hy => (@mem_sol (Fin h → C) K p y).mpr hy.2,
    fun hy => ⟨@Finset.mem_univ _ (wordsF _) _,(@mem_sol (Fin h → C) K p y).mp hy⟩⟩

theorem desk_ad {t : Nat} (f : (Fin t → C) → Nat) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    ((∀ σ x, f (rename σ x)=f x) ∧
      (∀ x, (Finset.univ.filter (fun σ => rename σ x=x)).card ∣ f x)) ↔ admissible f := by
  let Dec (x : Fin t → C) : P → Prop := fun σ => rename σ x=x
  have same (x : Fin t → C) (K : Fintype P) :
      (@Finset.filter P (Dec x) (fun _ => Classical.propDecidable _) (@Finset.univ P K)) = stab x := by
    ext p
    refine (@Finset.mem_filter P (Dec x) (fun _ => Classical.propDecidable _) _ p).trans ?_
    exact ⟨fun h => mem_stab.mpr h.2,fun h => ⟨@Finset.mem_univ _ K _,mem_stab.mp h⟩⟩
  constructor
  · rintro ⟨inv,h⟩
    refine ⟨inv,fun x => ?_⟩
    have hx := h x
    rw [same] at hx
    exact hx
  · rintro ⟨inv,h⟩
    refine ⟨inv,fun x => ?_⟩
    rw [same]
    exact h x

end PEqualNP.Outside.L_pcx_675_aux

open PEqualNP.Outside.L_pcx_675_aux in
theorem PEqualNP.Outside.L_pcx_675 : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ t : ℕ,
  let V := Fin t
  let Word := V → Fin 3
  let rename := fun (σ : Equiv.Perm (Fin 3)) (x : Word) (v : V) => σ (x v)
  let cnt := fun (h : ℕ) (G : SimpleGraph (V ⊕ Fin h)) (x : Word) =>
    (Finset.univ.filter (fun y : Fin h → Fin 3 =>
      let c : V ⊕ Fin h → Fin 3 := Sum.elim x y
      ∀ v w, G.Adj v w → c v ≠ c w)).card
  let swap := fun (h : ℕ) (G H : SimpleGraph (V ⊕ Fin h)) =>
    ∃ p : Fin 4 ↪ Fin h,
      let edge := fun (i j : Fin 4) (v w : V ⊕ Fin h) =>
        (v = Sum.inr (p i) ∧ w = Sum.inr (p j)) ∨
        (v = Sum.inr (p j) ∧ w = Sum.inr (p i))
      ∀ v w, ((G.Adj v w ∧ ¬ H.Adj v w) ↔ edge 0 1 v w) ∧
        ((H.Adj v w ∧ ¬ G.Adj v w) ↔ edge 2 3 v w)
  let admissible := fun (f : Word → ℕ) =>
    (∀ σ x, f (rename σ x) = f x) ∧
    (∀ x, (Finset.univ.filter (fun σ => rename σ x = x)).card ∣ f x)
  ∀ f g : Word → ℕ,
    let n := (Finset.univ.sum (fun x => f x + g x)) / 6
    let h := 3 ^ (n + 1) + 4
    (∃ G H : SimpleGraph (V ⊕ Fin h),
      swap h G H ∧ cnt h G = f ∧ cnt h H = g) ↔
      admissible f ∧ admissible g := by
  intro t V Word deskRename deskCnt deskSwap deskAd f g n h
  have nn : n = (Finset.univ.sum (fun x : Fin t → C => f x+g x))/6 := by
    change ((@Finset.univ _ (wordsF t)).sum (fun x => f x+g x))/6 = _
    rw [word_univ]
  have cnt_eq (G : SimpleGraph (V ⊕ Fin h)) : deskCnt h G = cnt G := by
    exact funext (desk_count G)
  have ad (f : Word → Nat) : deskAd f ↔ admissible f := desk_ad f
  have left : (∃ G H : SimpleGraph (V ⊕ Fin h), deskSwap h G H ∧ deskCnt h G=f ∧ deskCnt h H=g) ↔
      (∃ G H : SimpleGraph (V ⊕ Fin h), Swap G H ∧ cnt G=f ∧ cnt H=g) := by
    constructor
    · rintro ⟨G,H,hs,hf,hg⟩
      exact ⟨G,H,hs,(cnt_eq G).symm.trans hf,(cnt_eq H).symm.trans hg⟩
    · rintro ⟨G,H,hs,hf,hg⟩
      exact ⟨G,H,hs,(cnt_eq G).trans hf,(cnt_eq H).trans hg⟩
  exact left.trans ((characterized f g nn rfl).trans (and_congr (ad f).symm (ad g).symm))
