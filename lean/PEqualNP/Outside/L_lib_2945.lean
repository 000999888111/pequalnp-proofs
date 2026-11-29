import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2945_aux

def otherTwo {a b c d : Fin 3} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ad : a ≠ d) (bd : b ≠ d) : c = d := by
  have va := a.isLt
  have vb := b.isLt
  have vc := c.isLt
  have vd := d.isLt
  have h {x y : Fin 3} (ne : x ≠ y) : x.val ≠ y.val := fun e => ne (Fin.ext e)
  have h₀ := h ab
  have h₁ := h ac
  have h₂ := h bc
  have h₃ := h ad
  have h₄ := h bd
  apply Fin.ext
  omega

def Adj {n : ℕ} (x y : Fin n) :=
  (y.val = (x.val+1)%n ∨ y.val = (x.val+2)%n) ∨
    (x.val = (y.val+1)%n ∨ x.val = (y.val+2)%n)

def residue {n : ℕ} (x : Fin n) : Fin 3 := ⟨x.val % 3,Nat.mod_lt _ (by decide)⟩

theorem edgeWithin {n a b : Nat} (ha : a<n) (hb : b<n)
    (h : b=a+1 ∨ b=a+2) : Adj (⟨a,ha⟩ : Fin n) ⟨b,hb⟩ := by
  apply Or.inl
  dsimp only
  rcases h with rfl|rfl
  · exact Or.inl (Nat.mod_eq_of_lt hb).symm
  · exact Or.inr (Nat.mod_eq_of_lt hb).symm

theorem cyclePeriod {n : Nat} (c : Fin n → Fin 3)
    (proper : ∀ a b, Adj a b → c a ≠ c b) {i : Nat} (hi : i+3<n) :
    c ⟨i+3,hi⟩ = c ⟨i,by omega⟩ := by
  let a : Fin n := ⟨i,by omega⟩
  let b : Fin n := ⟨i+1,by omega⟩
  let d : Fin n := ⟨i+2,by omega⟩
  let e : Fin n := ⟨i+3,hi⟩
  have bd := proper b d (edgeWithin b.isLt d.isLt (Or.inl rfl))
  have ab := proper a b (edgeWithin a.isLt b.isLt (Or.inl rfl))
  have ad := proper a d (edgeWithin a.isLt d.isLt (Or.inr rfl))
  have be := proper b e (edgeWithin b.isLt e.isLt (Or.inr rfl))
  have de := proper d e (edgeWithin d.isLt e.isLt (Or.inl rfl))
  exact otherTwo bd be de ab.symm ad.symm

theorem cycleUnique {n : Nat} (hn : 3≤n) (c : Fin n → Fin 3)
    (proper : ∀ a b, Adj a b → c a ≠ c b) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ v, c v = σ (residue v) := by
  let first (i : Fin 3) : Fin n := ⟨i.val,by have w := i.isLt; omega⟩
  let f (i : Fin 3) := c (first i)
  have fi : Function.Injective f := by
    intro a b eq
    have x := a.isLt
    have y := b.isLt
    by_contra ht
    have h : a.val ≠ b.val := fun h => ht (Fin.ext h)
    have p : Adj (first a) (first b) := by
      by_cases order : a.val<b.val
      · exact edgeWithin (first a).isLt (first b).isLt (by dsimp [first]; omega)
      · have d : Adj (first b) (first a) :=
          edgeWithin (first b).isLt (first a).isLt (by dsimp [first]; omega)
        unfold Adj at *
        tauto
    exact proper (first a) (first b) p eq
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective f ⟨fi,Finite.injective_iff_surjective.mp fi⟩
  refine ⟨σ,?_⟩
  have each (k : ℕ) (hk : k<n) : c ⟨k,hk⟩ = f ⟨k%3,Nat.mod_lt _ (by decide)⟩ := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases h : k<3
      · unfold f first
        congr
        exact (Nat.mod_eq_of_lt h).symm
      · have d : k-3+3=k := by omega
        have p := cyclePeriod c proper (i:=k-3) (by omega)
        have t := ih (k-3) (by omega) (by omega)
        have a : (⟨k-3+3,by omega⟩ : Fin n) = ⟨k,hk⟩ := Fin.ext d
        rw [a,t] at p
        have z : ((k-3)%3) = k%3 := by omega
        exact p.trans (congrArg f (Fin.ext z))
  rintro ⟨k,hk⟩
  exact each k hk

theorem residueClass {m : Nat} (i : Fin 3) :
    ((Finset.univ : Finset (Fin (3*m))).filter (fun v => residue v=i)).card=m := by
  let a (j : Fin m) : Fin (3*m) := ⟨3*j.val+i.val,by
    have x := j.isLt
    have y := i.isLt
    omega⟩
  let e : Fin m ↪ Fin (3*m) := ⟨a,fun x y eq => by
    have h := congrArg Fin.val eq
    change 3*x.val+i.val=3*y.val+i.val at h
    exact Fin.ext (by omega)⟩
  have es : ((Finset.univ : Finset (Fin m)).map e) =
      (Finset.univ : Finset (Fin (3*m))).filter (fun v => residue v=i) := by
    ext v
    simp only [Finset.mem_map,Finset.mem_univ,true_and,Finset.mem_filter]
    constructor
    · rintro ⟨j,rfl⟩
      apply Fin.ext
      have h := i.isLt
      change (3*j.val+i.val)%3=i.val
      omega
    · intro h
      have p := v.isLt
      have t := congrArg Fin.val h
      change v.val % 3=i.val at t
      exact ⟨⟨v.val/3,by omega⟩,Fin.ext (by change 3*(v.val/3)+i.val=v.val; omega)⟩
  rw [← es,Finset.card_map,Finset.card_univ,Fintype.card_fin]

def balanced {m : Nat} (w : Fin (3*m) → Fin 3) :=
  ∀ c : Fin 3, ((Finset.univ : Finset (Fin (3*m))).filter (fun v => w v=c)).card=m

theorem balancedPerm {m : Nat} (s : Equiv.Perm (Fin (3*m))) :
    balanced (fun v => residue (s v)) := by
  intro i
  let K := ((Finset.univ : Finset (Fin (3*m))).filter (fun v => residue v=i))
  have hh : K.map s.symm.toEmbedding =
      (Finset.univ : Finset (Fin (3*m))).filter (fun v => residue (s v)=i) := by
    ext v
    simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨u,h,rfl⟩
      simpa [K] using h
    · intro h
      exact ⟨s v,by simpa [K] using h,s.symm_apply_apply v⟩
  rw [← hh,Finset.card_map]
  exact residueClass i

theorem colorRelabel {m : Nat} (hn : 3≤3*m) {s : Equiv.Perm (Fin (3*m))}
    (c : Fin (3*m) → Fin 3) (proper : ∀ x y, Adj (s x) (s y) → c x ≠ c y) :
    ∃ τ : Equiv.Perm (Fin 3), ∀ v, c v=τ (residue (s v)) := by
  obtain ⟨τ,h⟩ := cycleUnique hn (fun v => c (s.symm v))
    (fun a b e => proper (s.symm a) (s.symm b) (by simpa using e))
  exact ⟨τ,fun v => by simpa using h (s v)⟩

theorem fibersCard {α β : Type} [Fintype α] [DecidableEq β] (f : α → β) (c : β) :
    Fintype.card {v : α // f v=c} = ((Finset.univ : Finset α).filter (fun v => f v=c)).card := by
  have e : {v : α // f v=c} ≃ ↑((Finset.univ : Finset α).filter (fun v => f v=c)) :=
    Equiv.subtypeEquivRight (fun v => by simp)
  rw [Fintype.card_congr e,Fintype.card_coe]

def residueOf {m : Nat} (s : Equiv.Perm (Fin (3*m))) (v : Fin (3*m)) : Fin 3 := residue (s v)

def fiber {m : Nat} (w : Fin (3*m) → Fin 3) : Finset (Equiv.Perm (Fin (3*m))) :=
  Finset.univ.filter (fun s => residueOf s = w)

theorem fiberCard {m : Nat} {w : Fin (3*m) → Fin 3} (hw : balanced w) :
    (fiber w).card ≤ (m.factorial)^3 := by
  classical
  let D (j : Fin 3) := {v : Fin (3*m) // w v=j}
  let R (j : Fin 3) := {v : Fin (3*m) // residue v=j}
  let d (j : Fin 3) : Fin m ≃ D j := Fintype.equivOfCardEq (by rw [Fintype.card_fin,fibersCard,hw])
  let r (j : Fin 3) : Fin m ≃ R j := Fintype.equivOfCardEq (by rw [Fintype.card_fin,fibersCard,residueClass])
  let restrict (s : Equiv.Perm (Fin (3*m))) (hs : residueOf s=w) (j : Fin 3) : D j ≃ R j :=
    { toFun := fun v => ⟨s v,by have a := congrFun hs v.val; exact a.trans v.2⟩
      invFun := fun v => ⟨s.symm v,by
        have a := congrFun hs (s.symm v.val)
        simpa [residueOf,v.2] using a.symm⟩
      left_inv := fun v => Subtype.ext (s.symm_apply_apply v)
      right_inv := fun v => Subtype.ext (s.apply_symm_apply v) }
  let g (s : Equiv.Perm (Fin (3*m))) (j : Fin 3) : Equiv.Perm (Fin m) :=
    if h : residueOf s=w then (d j).trans ((restrict s h j).trans (r j).symm) else Equiv.refl _
  have inj : Set.InjOn g ↑(fiber w) := by
    intro s hs t ht eq
    have sW : residueOf s=w := (Finset.mem_filter.mp hs).2
    have tW : residueOf t=w := (Finset.mem_filter.mp ht).2
    ext v
    let j := w v
    let a : Fin m := (d j).symm ⟨v,rfl⟩
    have e := congrArg (fun u : Fin 3 → Equiv.Perm (Fin m) => r j (u j a)) eq
    dsimp only [g] at e
    rw [dif_pos sW,dif_pos tW] at e
    simpa [a,restrict] using congrArg (fun x : R j => x.val.val) e
  have b := Finset.card_le_card_of_injOn g (fun x _ => Finset.mem_univ (g x)) inj
  simpa only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_perm] using b

theorem wordFactorials (m : Nat) :
    ((3*m).choose m * (2*m).choose m)*m.factorial^3=(3*m).factorial := by
  have a := Nat.choose_mul_factorial_mul_factorial (show m ≤ 3*m by omega)
  have b := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2*m by omega)
  rw [show 3*m-m=2*m by omega] at a
  rw [show 2*m-m=m by omega] at b
  calc
    _ = (3*m).choose m*m.factorial*((2*m).choose m*m.factorial*m.factorial) := by ring
    _ = _ := by rw [b,a]

theorem swapMember {α β : Type} [DecidableEq α] (c : α → β) (a b : α) (h : c a=c b) :
    ∀ x, c (Equiv.swap a b x)=c x := by
  intro x
  by_cases a' : x=a
  · subst x
    simpa using h.symm
  · by_cases b' : x=b
    · subst x
      simpa using h
    · rw [Equiv.swap_apply_of_ne_of_ne a' b']

noncomputable def candidates {α : Type} [DecidableEq α] [Fintype α]
    (U : Finset α) (K : Finset α) (s : Equiv.Perm α) := U \ K.image s

theorem candidatesCard {α : Type} [DecidableEq α] [Fintype α]
    (U K : Finset α) (s : Equiv.Perm α) :
    U.card-K.card ≤ (candidates U K s).card := by
  have h := Finset.card_sdiff_add_card_inter U (K.image s)
  have q : (U ∩ K.image s).card ≤ K.card := by
    apply (Finset.card_le_card Finset.inter_subset_right).trans
    exact Finset.card_image_le
  unfold candidates
  omega

set_option maxHeartbeats 1500000 in
theorem swapBound {α : Type} [DecidableEq α] [Fintype α]
    (F : Finset (Equiv.Perm α)) (U K : Finset α) (v : α) (vK : v ∉ K) (target : Equiv.Perm α → α)
    (stable : ∀ s ∈ F, s v=target s → ∀ y ∈ candidates U K s,
      let u := s.trans (Equiv.swap (s v) y)
      u ∈ F ∧ target u=target s) :
    (F.filter (fun s => s v=target s)).card*(U.card-K.card) ≤ F.card := by
  classical
  let C := F.filter (fun s => s v=target s)
  let P := C.sigma (candidates U K)
  let f (p : Sigma (fun _ : Equiv.Perm α => α)) := p.1.trans (Equiv.swap (p.1 v) p.2)
  have fStable {p : Sigma (fun _ : Equiv.Perm α => α)} (h : p ∈ P) :
      f p ∈ F ∧ target (f p)=target p.1 := by
    have ⟨s,y⟩ := Finset.mem_sigma.mp h
    exact stable _ (Finset.mem_filter.mp s).1 (Finset.mem_filter.mp s).2 _ y
  have fInj : Set.InjOn f ↑P := by
    rintro ⟨s,y⟩ hs ⟨t,z⟩ ht eq
    have yEq : y=z := by
      have h := congrArg (fun π : Equiv.Perm α => π v) eq
      simpa [f] using h
    subst z
    have sy := (fStable hs).2
    have ty := (fStable ht).2
    have st : target s=target t := sy.symm.trans (eq ▸ ty)
    have sh := (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).1).2
    have th := (Finset.mem_filter.mp (Finset.mem_sigma.mp ht).1).2
    have sv : s v=t v := sh.trans (st.trans th.symm)
    have e : s=t := by
      ext x
      have h := congrArg (fun π : Equiv.Perm α => π x) eq
      change Equiv.swap (s v) y (s x)=Equiv.swap (t v) y (t x) at h
      rw [sv] at h
      exact (Equiv.swap (t v) y).injective h
    subst t
    rfl
  calc
    _ = ∑ _s ∈ C, (U.card-K.card) := by simp [C]
    _ ≤ ∑ s ∈ C, (candidates U K s).card :=
      Finset.sum_le_sum (s:=C) (fun s _ => candidatesCard U K s)
    _ = P.card := (Finset.card_sigma _ _).symm
    _ ≤ _ := Finset.card_le_card_of_injOn f (fun p h => (fStable h).1) fInj

theorem swapFixed {α : Type} [DecidableEq α] [Fintype α] {U K : Finset α}
    {s : Equiv.Perm α} {v y : α} (vn : v ∉ K) (hy : y ∈ candidates U K s) (x : α) (hx : x∈K) :
    s.trans (Equiv.swap (s v) y) x=s x := by
  have a : s x ≠ s v := fun h => vn (s.injective h ▸ hx)
  have b : s x ≠ y := by
    intro e
    exact (Finset.mem_sdiff.mp hy).2 (e ▸ Finset.mem_image_of_mem s hx)
  exact Equiv.swap_apply_of_ne_of_ne a b

def colors {α β : Type} [DecidableEq α] [Fintype α] [DecidableEq β]
    (color want : α → β) : Finset (Equiv.Perm α) :=
  Finset.univ.filter (fun s => ∀ v, color (s v)=want v)

def equations {α : Type} [DecidableEq α] [Fintype α]
    (rep : α → α) (move : α → α → α) (L : Finset α) (s : Equiv.Perm α) :=
  ∀ v ∈ L, s v=move v (s (rep v))

def constrained {α β : Type} [DecidableEq α] [Fintype α] [DecidableEq β]
    (color want : α → β) (rep : α → α) (move : α → α → α) (L : Finset α) :
    Finset (Equiv.Perm α) :=
  (colors color want).filter (fun s => ∀ v ∈ L, s v=move v (s (rep v)))

theorem memConstrained {α β : Type} [DecidableEq α] [Fintype α] [DecidableEq β]
    {color want : α → β} {rep move L s} :
    s ∈ constrained color want rep move L ↔ (∀ v, color (s v)=want v) ∧ equations rep move L s := by
  simp [constrained,colors,equations]

set_option maxHeartbeats 1500000 in
theorem constrainedBound {α β : Type} [DecidableEq α] [Fintype α] [DecidableEq β]
    (color want : α → β) (rep : α → α) (move : α → α → α)
    (idem : ∀ v, rep (rep v)=rep v) (R S : Finset α) (c : Nat)
    (supported : ∀ v ∈ R, v ∈ S ∧ rep v ∈ S ∧ v ≠ rep v)
    (large : ∀ v : α, S.card+c ≤ ((Finset.univ : Finset α).filter (fun y => color y=want v)).card) :
    (constrained color want rep move R).card*c^R.card ≤ (colors color want).card := by
  let roots := R.image rep
  have rootS : roots ⊆ S := by
    intro a ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
    exact (supported v hv).2.1
  have aux (L : Finset α) (hL : L ⊆ R) :
      (constrained color want rep move L).card*c^L.card ≤ (colors color want).card := by
    induction L using Finset.induction_on with
    | empty => simp [constrained,equations]
    | @insert v L nv ih =>
      have hR : v ∈ R := hL (Finset.mem_insert_self _ _)
      have hsub : L ⊆ R := fun x hx => hL (Finset.mem_insert_of_mem hx)
      let F := constrained color want rep move L
      let U := (Finset.univ : Finset α).filter (fun y => color y=want v)
      let K := roots ∪ L
      have ks : K ⊆ S := Finset.union_subset rootS (fun x hx => (supported x (hsub hx)).1)
      have vc : v ∉ K := by
        intro h
        rcases Finset.mem_union.mp h with a|a
        · obtain ⟨w,_,eq⟩ := Finset.mem_image.mp a
          have h := idem w
          rw [eq] at h
          exact (supported v hR).2.2 h.symm
        · exact nv a
      let target (s : Equiv.Perm α) := move v (s (rep v))
      have stable : ∀ s ∈ F, s v=target s → ∀ y ∈ candidates U K s,
          let u := s.trans (Equiv.swap (s v) y)
          u ∈ F ∧ target u=target s := by
        intro s hs hsy y hy
        let u := s.trans (Equiv.swap (s v) y)
        change u ∈ F ∧ target u=target s
        have sP := memConstrained.mp hs
        have yP : color y=want v := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2
        have stable (x : α) (hx : x∈K) : u x=s x := swapFixed vc hy x hx
        have wR (x : α) (hx : x∈R) : rep x ∈ K :=
          Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem rep hx))
        refine ⟨memConstrained.mpr ⟨?_,?_⟩,?_⟩
        · intro x
          change color (Equiv.swap (s v) y (s x))=want x
          rw [swapMember color (s v) y ((sP.1 v).trans yP.symm) (s x)]
          exact sP.1 x
        · intro x hx
          rw [stable x (Finset.mem_union.mpr (Or.inr hx)),stable _ (wR x (hsub hx))]
          exact sP.2 x hx
        · unfold target
          rw [stable _ (wR v hR)]
      have h := swapBound F U K v vc target stable
      have Kc := Finset.card_le_card ks
      have hc : c ≤ U.card-K.card := by have a := large v; change S.card+c ≤ U.card at a; omega
      have eq : (constrained color want rep move (insert v L)) =
          F.filter (fun s => s v=target s) := by
        ext s
        rw [Finset.mem_filter,memConstrained,show s∈F ↔ (∀ x, color (s x)=want x) ∧ equations rep move L s from memConstrained]
        simp only [equations,target,Finset.mem_insert]
        constructor
        · rintro ⟨a,b⟩
          exact ⟨⟨a,fun x hx => b x (Or.inr hx)⟩,b v (Or.inl rfl)⟩
        · rintro ⟨⟨a,b⟩,d⟩
          refine ⟨a,?_⟩
          intro x hx
          rcases hx with rfl|hx
          · exact d
          · exact b x hx
      rw [← eq] at h
      have h' := (Nat.mul_le_mul_left ((constrained color want rep move (insert v L)).card) hc).trans h
      rw [Finset.card_insert_of_notMem nv,pow_succ',← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right (c^L.card) h').trans (ih hsub)
  exact aux R (fun _ hx => hx)

abbrev UFT (V G : Type) := (V → V) × (V → G) × Finset V

def reps {V G : Type} (u : UFT V G) := u.1
def offset {V G : Type} (u : UFT V G) := u.2.1
def touched {V G : Type} (u : UFT V G) := u.2.2

def initial {V G : Type} [Zero G] : UFT V G := (id,fun _=>0,∅)

def fuse {V G : Type} [DecidableEq V] [AddCommGroup G]
    (u : UFT V G) (a b : V) (d : G) : UFT V G :=
  let p := reps u a
  let q := reps u b
  let e := offset u a+d-offset u b
  (fun x => if reps u x=q then p else reps u x,
    fun x => if reps u x=q then offset u x+e else offset u x,
    insert a (insert b (touched u)))

def rootsOk {V G : Type} (u : UFT V G) := ∀ v, reps u (reps u v)=reps u v

def invariant {V G : Type} [AddCommGroup G] (u : UFT V G) (s : V → G) :=
  ∀ v, s v=s (reps u v)+offset u v

def supported {V G : Type} (u : UFT V G) :=
  ∀ v, v ≠ reps u v → v ∈ touched u ∧ reps u v ∈ touched u

def deps {V G : Type} [Fintype V] [DecidableEq V] (u : UFT V G) : Finset V :=
  Finset.univ.filter (fun v => v ≠ reps u v)

theorem memDeps {V G : Type} [Fintype V] [DecidableEq V] {u : UFT V G} {x : V} :
    x ∈ deps u ↔ x ≠ reps u x := by simp [deps]

theorem fuseRoots {V G : Type} [DecidableEq V] [AddCommGroup G] {u : UFT V G} (h : rootsOk u)
    (a b : V) (d : G) (ab : reps u a ≠ reps u b) : rootsOk (fuse u a b d) := by
  intro v
  let r (x : V) := if reps u x=reps u b then reps u a else reps u x
  change r (r v)=r v
  by_cases e : reps u v=reps u b
  · have rx : r v=reps u a := if_pos e
    rw [rx]
    unfold r
    rw [h a,ite_eq_right ab]
  · have rx : r v=reps u v := if_neg e
    rw [rx]
    unfold r
    rw [h v,ite_eq_right e]

theorem fuseInvariant {V G : Type} [DecidableEq V] [AddCommGroup G] {u : UFT V G} {s : V→G}
    (inv : invariant u s) (a b : V) (d : G) (e : s b-s a=d) : invariant (fuse u a b d) s := by
  intro v
  change s v = s (if reps u v=reps u b then reps u a else reps u v)+
    (if reps u v=reps u b then offset u v+(offset u a+d-offset u b) else offset u v)
  split_ifs with h
  · have x := inv v
    rw [h] at x
    have eb : s (reps u b)=s b-offset u b := by nth_rw 1 [inv b]; abel
    have e' : s b=s a+d := by rw [← e]; abel
    rw [x,eb,e',inv a]
    abel
  · exact inv v

theorem fuseSupported {V G : Type} [DecidableEq V] [AddCommGroup G] {u : UFT V G}
    (h : supported u) (a b : V) (d : G) : supported (fuse u a b d) := by
  intro x hx
  change x ≠ (if reps u x=reps u b then reps u a else reps u x) at hx
  change x ∈ insert a (insert b (touched u)) ∧
    (if reps u x=reps u b then reps u a else reps u x) ∈ insert a (insert b (touched u))
  split_ifs at hx ⊢ with e
  · have qa : reps u a ∈ insert a (insert b (touched u)) := by
      by_cases m : a=reps u a
      · exact m ▸ Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (h a m).2)
    refine ⟨?_,qa⟩
    by_cases q : x=reps u x
    · have r : x=reps u b := q.trans e
      by_cases t : b=reps u b
      · exact Finset.mem_insert_of_mem (by rw [r,← t]; exact Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by rw [r]; exact (h b t).2))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (h x q).1)
  · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (h x hx).1),
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (h x hx).2)⟩

theorem fuseDeps {V G : Type} [Fintype V] [DecidableEq V] [AddCommGroup G] {u : UFT V G}
    (roots : rootsOk u) (a b : V) (d : G) (h : reps u a ≠ reps u b) :
    deps (fuse u a b d) = insert (reps u b) (deps u) := by
  ext x
  rw [memDeps,Finset.mem_insert,memDeps]
  change (x ≠ if reps u x=reps u b then reps u a else reps u x) ↔ _
  by_cases e : reps u x=reps u b
  · rw [ite_eq_left e]
    have xx : x ≠ reps u a := by
      intro r
      rw [r,roots a] at e
      exact h e
    refine ⟨fun _ => ?_,fun _ => xx⟩
    by_cases xq : x=reps u b
    · exact Or.inl xq
    · exact Or.inr (fun q => xq (q.trans e))
  · rw [ite_eq_right e]
    have xq : x ≠ reps u b := fun q => e (q ▸ roots b)
    simp [xq]

theorem fuseDepsCard {V G : Type} [Fintype V] [DecidableEq V] [AddCommGroup G] {u : UFT V G}
    (roots : rootsOk u) (a b : V) (d : G) (h : reps u a ≠ reps u b) :
    (deps (fuse u a b d)).card=(deps u).card+1 := by
  rw [fuseDeps roots a b d h,Finset.card_insert_of_notMem (fun t => (memDeps.mp t) (roots b).symm)]

theorem fuseTouch {V G : Type} [DecidableEq V] [AddCommGroup G] {u : UFT V G}
    (a b : V) (d : G) : (touched (fuse u a b d)).card ≤ (touched u).card+2 := by
  change (insert a (insert b (touched u))).card ≤ _
  have p := Finset.card_insert_le a (insert b (touched u))
  have q := Finset.card_insert_le b (touched u)
  omega

theorem internalDelta {V G : Type} [AddCommGroup G] {u : UFT V G} {s : V→G}
    (h : invariant u s) {a b : V} (ab : reps u a=reps u b) :
    s b-s a=offset u b-offset u a := by
  rw [h b,h a,ab]
  abel

abbrev Answer (q : Nat) := Fin q → Bool
abbrev Marks (q : Nat) (k : Type) := Fin q → Option k
abbrev Query (q : Nat) (V : Type) := Fin q → Answer q → V × V
abbrev Tape (q : Nat) (V G κ : Type) := Answer q × Marks q κ × UFT V G
abbrev Read (q : Nat) (V G κ : Type) := Fin q → Answer q → UFT V G → Bool × Option κ

def answer {q V G κ} (s : Tape q V G κ) := s.1
def marks {q V G κ} (s : Tape q V G κ) := s.2.1
def unions {q V G κ} (s : Tape q V G κ) := s.2.2

def emptyTape {q V G κ} [Zero G] : Tape q V G κ := (fun _=>false,fun _=>none,initial)

def advance {q V G κ} [DecidableEq V] [AddCommGroup G] (ask : Query q V)
    (tag : κ→G) (read : Read q V G κ) (i : Fin q) (s : Tape q V G κ) : Tape q V G κ :=
  let e := ask i (answer s)
  let r := read i (answer s) (unions s)
  (Function.update (answer s) i r.1,Function.update (marks s) i r.2,
    r.2.elim (unions s) (fun d => fuse (unions s) e.1 e.2 (tag d)))

def run {q V G κ} [DecidableEq V] [AddCommGroup G] (ask : Query q V)
    (tag : κ→G) (read : Read q V G κ) : Nat → Tape q V G κ
  | 0 => emptyTape
  | k+1 => if h : k<q then advance ask tag read ⟨k,h⟩ (run ask tag read k) else run ask tag read k

def known {q V G κ} (s : Tape q V G κ) := (Finset.univ : Finset (Fin q)).filter (fun i => (marks s i).isSome)

theorem memKnown {q V G κ} {s : Tape q V G κ} {i : Fin q} :
    i ∈ known s ↔ (marks s i).isSome=true := by simp [known]

theorem fresh {q V G κ} [DecidableEq V] [AddCommGroup G] {ask : Query q V} {tag : κ→G}
    (read : Read q V G κ) (k : Nat) (i : Fin q) (hi : k ≤ i.val) : marks (run ask tag read k) i=none := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have lt : k<q := by have x := i.isLt; omega
    rw [run,dif_pos lt]
    change Function.update (marks (run ask tag read k)) ⟨k,lt⟩ _ i = none
    have ne : i ≠ (⟨k,lt⟩ : Fin q) := fun e => by
      have h := congrArg Fin.val e
      change i.val=k at h
      omega
    rw [Function.update_of_ne ne]
    exact ih (by omega)

theorem knownNext {q V G κ} [DecidableEq V] [AddCommGroup G] {ask : Query q V} {tag : κ→G}
    (read : Read q V G κ) {i : Fin q} {s : Tape q V G κ} (h : marks s i=none) :
    (known (advance ask tag read i s)).card =
      (known s).card + if (read i (answer s) (unions s)).2.isSome then 1 else 0 := by
  cases r : (read i (answer s) (unions s)).2 with
  | none =>
    have eq : known (advance ask tag read i s) = known s := by
      ext j
      rw [memKnown,memKnown]
      change ((Function.update (marks s) i (read i (answer s) (unions s)).2 j).isSome=true) ↔ _
      rw [r]
      by_cases ji : j = i
      · subst j
        simp [h]
      · rw [Function.update_of_ne ji]
    simp [eq]
  | some d =>
    have eq : known (advance ask tag read i s) = insert i (known s) := by
      ext j
      rw [memKnown,Finset.mem_insert,memKnown]
      change ((Function.update (marks s) i (read i (answer s) (unions s)).2 j).isSome=true) ↔ _
      rw [r]
      by_cases ji : j = i
      · subst j
        simp
      · simp [Function.update_of_ne ji,ji]
    have no : i ∉ known s := by simp [memKnown,h]
    simp [eq,Finset.card_insert_of_notMem no]

def memberTag {G κ : Type} (tag : κ→G) (d : G) := ∃ i, tag i=d

noncomputable def certifiedRead {q V G κ} [Fintype V] [DecidableEq V] [AddCommGroup G]
    (ask : Query q V) (tag : κ→G) (loc : V→G) (cap : Nat) : Read q V G κ := by
  classical
  exact fun i a u =>
    let e := ask i a
    if h : reps u e.1=reps u e.2 then (decide (memberTag tag (offset u e.2-offset u e.1)),none)
    else if (deps u).card<cap then
      if z : memberTag tag (loc e.2-loc e.1) then (true,some (Classical.choose z)) else (false,none)
    else (false,none)

noncomputable def decodeRead {q V G κ} [AddCommGroup G]
    (ask : Query q V) (tag : κ→G) (r : Marks q κ) : Read q V G κ := by
  classical
  exact fun i a u =>
    let e := ask i a
    match r i with
    | some m => (true,some m)
    | none => (decide (reps u e.1=reps u e.2 ∧ memberTag tag (offset u e.2-offset u e.1)),none)

theorem readSound {q V G κ} [Fintype V] [DecidableEq V] [AddCommGroup G]
    {ask : Query q V} {tag : κ→G} {loc : V→G} {cap : Nat} {i a u κ' }
    (h : (certifiedRead ask tag loc cap i a u).2 = some κ') :
    reps u (ask i a).1 ≠ reps u (ask i a).2 ∧ (deps u).card<cap ∧
      loc (ask i a).2-loc (ask i a).1=tag κ' := by
  classical
  simp only [certifiedRead] at h
  split_ifs at h with r z t
  all_goals try contradiction
  simp only [Option.some.injEq] at h
  subst κ'
  exact ⟨r,z,(Classical.choose_spec t).symm⟩

theorem decodeCertified {q V G κ} [Fintype V] [DecidableEq V] [AddCommGroup G]
    {ask : Query q V} {tag : κ→G} {loc : V→G} {cap : Nat} {i a u} {r : Marks q κ}
    (hr : r i=(certifiedRead ask tag loc cap i a u).2) :
    decodeRead ask tag r i a u=certifiedRead ask tag loc cap i a u := by
  classical
  by_cases h : reps u (ask i a).1=reps u (ask i a).2
  · simp [certifiedRead,h] at hr
    simp [certifiedRead,decodeRead,hr,h]
  · by_cases limited : (deps u).card<cap <;>
      by_cases yes : memberTag tag (loc (ask i a).2-loc (ask i a).1) <;>
      simp [certifiedRead,h,limited,yes] at hr <;> simp [certifiedRead,decodeRead,hr,h,limited,yes]

theorem actualRead {q V G κ} [Fintype V] [DecidableEq V] [AddCommGroup G]
    {ask : Query q V} {tag : κ→G} {loc : V→G} {cap : Nat} {i a u}
    (below : (deps u).card<cap) (inv : invariant u loc) :
    (certifiedRead ask tag loc cap i a u).1=true ↔
      memberTag tag (loc (ask i a).2-loc (ask i a).1) := by
  classical
  by_cases h : reps u (ask i a).1=reps u (ask i a).2
  · rw [internalDelta inv h]
    simp [certifiedRead,h]
  · by_cases h' : memberTag tag (loc (ask i a).2-loc (ask i a).1) <;>
      simp [certifiedRead,h,h',below]

def tapeOk {q V G κ} [Fintype V] [DecidableEq V] [AddCommGroup G] (loc : V → G) (cap : Nat)
    (s : Tape q V G κ) :=
  let u := unions s
  rootsOk u ∧ supported u ∧ invariant u loc ∧
    (touched u).card ≤ 2*(deps u).card ∧ (known s).card=(deps u).card ∧ (deps u).card ≤ cap

theorem initialOk {q V G κ} [Fintype V] [DecidableEq V] [AddCommGroup G] (loc : V→G) (cap : Nat) :
    tapeOk loc cap (emptyTape : Tape q V G κ) := by
  simp [tapeOk,emptyTape,unions,initial,rootsOk,supported,invariant,reps,offset,touched,deps,known,marks]

theorem tapeAdvance {q V G κ} [Fintype V] [DecidableEq V] [AddCommGroup G]
    {ask : Query q V} {tag : κ→G} {loc : V→G} {cap : Nat}
    {i : Fin q} {s : Tape q V G κ} (hs : tapeOk loc cap s) (fresh : marks s i=none) :
    tapeOk loc cap (advance ask tag (certifiedRead ask tag loc cap) i s) ∧
      (deps (unions s)).card ≤ (deps (unions (advance ask tag (certifiedRead ask tag loc cap) i s))).card := by
  let read := certifiedRead ask tag loc cap
  let u := unions s
  let e := ask i (answer s)
  let s' := advance ask tag read i s
  change tapeOk loc cap s' ∧ (deps u).card ≤ (deps (unions s')).card
  have known' := knownNext (ask:=ask) (tag:=tag) read fresh
  change (known s').card = (known s).card + if (read i (answer s) u).2.isSome then 1 else 0 at known'
  obtain ⟨rt,supp,inv,touch,cnt,max⟩ := hs
  change (touched u).card ≤ 2*(deps u).card at touch
  change (known s).card=(deps u).card at cnt
  change (deps u).card ≤ cap at max
  cases m : (read i (answer s) u).2 with
  | none =>
    have e' : unions s'=u := by
      change (read i (answer s) u).2.elim u _ = _
      rw [m]
      rfl
    simp [m] at known'
    unfold tapeOk
    rw [e',known']
    exact ⟨⟨rt,supp,inv,touch,cnt,max⟩,le_rfl⟩
  | some d =>
    have y := readSound m
    change reps u e.1 ≠ reps u e.2 ∧ (deps u).card<cap ∧ loc e.2-loc e.1=tag d at y
    have e' : unions s'=fuse u e.1 e.2 (tag d) := by
      change (read i (answer s) u).2.elim u _ = _
      rw [m]
      rfl
    have c := fuseDepsCard rt e.1 e.2 (tag d) y.1
    have supp' := fuseTouch (u:=u) e.1 e.2 (tag d)
    simp [m] at known'
    have counted : (known s').card=(deps u).card+1 := known'.trans (congrArg (·+1) cnt)
    refine ⟨?_,?_⟩
    · dsimp only [tapeOk]
      rw [e']
      refine ⟨fuseRoots rt e.1 e.2 (tag d) y.1,fuseSupported supp _ _ _,
        fuseInvariant inv _ _ _ y.2.2,?_,counted.trans c.symm,?_⟩
      · rw [c]
        change (touched (fuse u e.1 e.2 (tag d))).card ≤ 2*((deps u).card+1)
        omega
      · rw [c]
        exact y.2.1
    · rw [e',c]
      exact Nat.le_succ _

theorem tapeRun {q V G κ} [Fintype V] [DecidableEq V] [AddCommGroup G]
    (ask : Query q V) (tag : κ→G) (loc : V→G) (cap k : Nat) :
    tapeOk loc cap (run ask tag (certifiedRead ask tag loc cap) k) := by
  induction k with
  | zero => exact initialOk loc cap
  | succ k ih =>
    rw [run]
    split_ifs with h
    · exact (tapeAdvance ih (fresh _ k ⟨k,h⟩ le_rfl)).1
    · exact ih

theorem tapeCountMono {q V G κ} [Fintype V] [DecidableEq V] [AddCommGroup G]
    (ask : Query q V) (tag : κ→G) (loc : V→G) (cap : Nat) :
    Monotone (fun k => (deps (unions (run ask tag (certifiedRead ask tag loc cap) k))).card) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [run]
  split_ifs with h
  · exact (tapeAdvance (tapeRun ask tag loc cap k) (fresh _ k ⟨k,h⟩ le_rfl)).2
  · exact le_rfl

theorem replayPrefix {q V G κ} [Fintype V] [DecidableEq V] [AddCommGroup G]
    (ask : Query q V) (tag : κ→G) (loc : V→G) (cap k : Nat) (r : Marks q κ)
    (hr : ∀ i : Fin q, i.val<k → r i=marks (run ask tag (certifiedRead ask tag loc cap) k) i) :
    run ask tag (decodeRead ask tag r) k = run ask tag (certifiedRead ask tag loc cap) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run,run]
    by_cases h : k<q
    · rw [dif_pos h,dif_pos h] at *
      let S := run ask tag (certifiedRead ask tag loc cap) k
      have eq := ih (fun i lt => by
        have o := hr i (by omega)
        rw [run,dif_pos h] at o
        change r i = Function.update (marks S) ⟨k,h⟩ _ i at o
        rw [Function.update_of_ne (show i ≠ (⟨k,h⟩ : Fin q) from fun e => by
          have h := congrArg Fin.val e
          change i.val=k at h
          omega)] at o
        exact o)
      rw [eq]
      have rI := hr ⟨k,h⟩ (by simp)
      rw [run,dif_pos h] at rI
      change r ⟨k,h⟩ = Function.update (marks S) ⟨k,h⟩ _ ⟨k,h⟩ at rI
      rw [Function.update_self] at rI
      have d := decodeCertified rI
      unfold advance
      rw [d]
    · rw [dif_neg h,dif_neg h] at *
      exact ih (fun i e => by
        have p := hr i (by omega)
        rwa [run,dif_neg h] at p)

theorem replay {q V G κ} [Fintype V] [DecidableEq V] [AddCommGroup G]
    (ask : Query q V) (tag : κ→G) (loc : V→G) (cap : Nat) :
    let s := run ask tag (certifiedRead ask tag loc cap) q
    run ask tag (decodeRead ask tag (marks s)) q=s :=
  replayPrefix ask tag loc cap q _ (fun _ _ => rfl)

def realAnswers {q V G κ} [AddCommGroup G] (ask : Query q V) (tag : κ→G) (loc : V→G) (a : Answer q) :=
  ∀ i, a i=true ↔ memberTag tag (loc (ask i a).2-loc (ask i a).1)

theorem tapeAnswers {q V G κ} [Fintype V] [DecidableEq V] [AddCommGroup G]
    {ask : Query q V} {tag : κ→G} {loc : V→G} {cap : Nat}
    (adapt : ∀ i a b, (∀ j, j < i → a j=b j) → ask i a=ask i b)
    {a : Answer q} (ra : realAnswers ask tag loc a)
    (below : (deps (unions (run ask tag (certifiedRead ask tag loc cap) q))).card<cap) :
    answer (run ask tag (certifiedRead ask tag loc cap) q)=a := by
  let read := certifiedRead ask tag loc cap
  have aux (k : Nat) (hk : k≤q) : ∀ i : Fin q, i.val<k → answer (run ask tag read k) i=a i := by
    induction k with
    | zero => intro i h; omega
    | succ k ih =>
      have kq : k<q := by omega
      let S := run ask tag read k
      have eq := adapt ⟨k,kq⟩ (answer S) a (fun j lt => ih (by omega) j lt)
      intro i hi
      rw [run,dif_pos kq]
      change Function.update (answer S) ⟨k,kq⟩ (read ⟨k,kq⟩ (answer S) (unions S)).1 i=a i
      by_cases e : i.val=k
      · have ji : i=⟨k,kq⟩ := Fin.ext e
        subst i
        rw [Function.update_self]
        apply Bool.eq_iff_iff.mpr
        have hcap : (deps (unions S)).card<cap :=
          ((tapeCountMono ask tag loc cap) (show k≤q by omega)).trans_lt below
        have inv := (tapeRun ask tag loc cap k).2.2.1
        have m := actualRead (ask:=ask) (tag:=tag) (i:=⟨k,kq⟩) (a:=answer S) hcap inv
        rw [eq] at m
        exact m.trans (ra _).symm
      · rw [Function.update_of_ne (fun h => e (congrArg Fin.val h))]
        exact ih (by omega) i (by omega)
  funext i
  exact aux q le_rfl i i.isLt

def spots {q κ} (r : Marks q κ) :=
  (Finset.univ : Finset (Fin q)).filter (fun i => (r i).isSome)

def records (q : Nat) (κ : Type) [Fintype κ] [DecidableEq κ] (j : Nat) : Finset (Marks q κ) :=
  Finset.univ.filter (fun r => (spots r).card=j)

theorem spotSpec {q κ} {r : Marks q κ} {i : Fin q} :
    i ∈ spots r ↔ (r i).isSome=true := by simp [spots]

theorem recordCount (q : Nat) (κ : Type) [Fintype κ] [DecidableEq κ] (j : Nat) :
    (records q κ j).card ≤ q.choose j * (Fintype.card κ)^j := by
  classical
  let S := (Finset.univ : Finset (Fin q)).powersetCard j
  let e (w : S) : Fin j ≃ ↑w.val := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact (Finset.mem_powersetCard.mp w.2).2.symm)
  let t (r : ↑(records q κ j)) : S :=
    ⟨spots r.val,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(Finset.mem_filter.mp r.2).2⟩⟩
  let f (r : ↑(records q κ j)) : S × (Fin j → κ) :=
    (t r,fun k =>
      let a := e (t r) k
      (r.val a.val).get (spotSpec.mp a.2))
  have inj : Function.Injective f := by
    intro r r' eq
    have same := congrArg Prod.fst eq
    change t r=t r' at same
    apply Subtype.ext
    funext i
    by_cases h : i ∈ spots r.val
    · let j₀ := (e (t r)).symm ⟨i,h⟩
      have v : (e (t r) j₀).val=i := congrArg Subtype.val ((e (t r)).apply_symm_apply ⟨i,h⟩)
      have w : (e (t r') j₀).val=i := by rw [← same]; exact v
      have h' := congrArg (fun x : S × (Fin j → κ) => x.2 j₀) eq
      change (r.val (e (t r) j₀).val).get _ = (r'.val (e (t r') j₀).val).get _ at h'
      have ra : (r.val i).isSome=true := spotSpec.mp h
      have rb : (r'.val i).isSome=true := by
        have k : i ∈ spots r'.val := by
          rw [← show spots r.val=spots r'.val from congrArg Subtype.val same]
          exact h
        exact spotSpec.mp k
      have vl : (r.val (e (t r) j₀).val).get (spotSpec.mp (e (t r) j₀).2) = (r.val i).get ra := by
        congr
        exact congrArg r.val v
      have vr : (r'.val (e (t r') j₀).val).get (spotSpec.mp (e (t r') j₀).2) = (r'.val i).get rb := by
        congr
        exact congrArg r'.val w
      have hh := vl.symm.trans (h'.trans vr)
      simpa only [Option.some_get] using congrArg some hh
    · have h' : i ∉ spots r'.val := by
        rw [← show spots r.val=spots r'.val from congrArg Subtype.val same]
        exact h
      have g {a : Marks q κ} (hx : i ∉ spots a) : a i=none := by
        by_contra ht
        cases e : a i with
        | none => exact ht (by simp [e])
        | some d => exact hx (spotSpec.mpr (by simp [e]))
      exact (g h).trans (g h').symm
  have h := Fintype.card_le_of_injective f inj
  simpa [S,Fintype.card_coe,Finset.card_powersetCard,Fintype.card_fin,Fintype.card_fun] using h

def position {n : Nat} (x : Fin n) : ZMod n := x.val

theorem positionVal {n : Nat} (x : Fin n) : (position x).val=x.val := by
  simp [position,ZMod.val_natCast,Nat.mod_eq_of_lt x.isLt]

theorem positionInjective {n : Nat} : Function.Injective (@position n) := by
  intro x y e
  apply Fin.ext
  simpa only [positionVal] using congrArg ZMod.val e

def inversePosition {n : Nat} [NeZero n] (z : ZMod n) : Fin n := ⟨z.val,ZMod.val_lt z⟩

theorem positionBack {n : Nat} [NeZero n] (x : Fin n) : inversePosition (position x)=x :=
  Fin.ext (positionVal x)

def deltaTag (n : Nat) (k : Fin 4) : ZMod n :=
  if k.val=0 then 1 else if k.val=1 then 2 else if k.val=2 then -1 else -2

theorem positionStep {n : Nat} {a b : Fin n} (d : Nat) :
    b.val=(a.val+d)%n ↔ position b=position a+(d:ZMod n) := by
  constructor
  · intro h
    unfold position
    rw [h,ZMod.natCast_mod,Nat.cast_add]
  · intro h
    have r := congrArg ZMod.val h
    rw [positionVal] at r
    simpa [position,← Nat.cast_add,ZMod.val_natCast] using r

theorem adjTag {n : Nat} {a b : Fin n} :
    Adj a b ↔ memberTag (deltaTag n) (position b-position a) := by
  simp only [Adj,positionStep]
  norm_num
  constructor
  · intro h
    rcases h with (h|h)|(h|h)
    · exact ⟨0,by norm_num [deltaTag]; rw [h]; abel⟩
    · exact ⟨1,by norm_num [deltaTag]; rw [h]; abel⟩
    · exact ⟨2,by norm_num [deltaTag]; rw [h]; abel⟩
    · exact ⟨3,by norm_num [deltaTag]; rw [h]; abel⟩
  · rintro ⟨k,h⟩
    fin_cases k <;> norm_num [deltaTag] at h
    · exact Or.inl (Or.inl (by rw [h]; abel))
    · exact Or.inl (Or.inr (by rw [h]; abel))
    · exact Or.inr (Or.inl (by
        have n : position a-position b=1 := by rw [← neg_sub,← h]; simp
        exact (sub_eq_iff_eq_add.mp n).trans (add_comm _ _)))
    · exact Or.inr (Or.inr (by
        have n : position a-position b=2 := by rw [← neg_sub,← h]; simp
        exact (sub_eq_iff_eq_add.mp n).trans (add_comm _ _)))

abbrev Vid (m : Nat) := Fin (3*m)
abbrev Perm (m : Nat) := Equiv.Perm (Vid m)
abbrev Word (m : Nat) := Vid m → Fin 3

noncomputable def balancedSet (m : Nat) : Finset (Word m) := by
  classical
  exact Finset.univ.filter balanced

noncomputable def avoid {m : Nat} (b : Word m) : Finset (Word m) := by
  classical
  exact (balancedSet m).filter (fun w => ∀ v, w v ≠ b v)

noncomputable def bestMask (m : Nat) : Nat := (Finset.univ : Finset (Word m)).sup (fun b => (avoid b).card)

theorem memAvoid {m : Nat} {b w : Word m} :
    w ∈ avoid b ↔ balanced w ∧ ∀ v, w v ≠ b v := by
  classical
  simp [avoid,balancedSet]

noncomputable def cover {m : Nat} (F : Finset (Word m)) : Finset (Word m) := by
  classical
  exact (Finset.univ : Finset (Equiv.Perm (Fin 3))).biUnion
    (fun s => F.biUnion (fun b => avoid (fun v => s.symm (b v))))

theorem coverCard {m : Nat} (F : Finset (Word m)) :
    (cover F).card ≤ 6*F.card*bestMask m := by
  classical
  let g (s : Equiv.Perm (Fin 3)) := F.biUnion (fun b => avoid (fun v => s.symm (b v)))
  have h (s : Equiv.Perm (Fin 3)) : (g s).card ≤ F.card*bestMask m := calc
    _ ≤ ∑ b ∈ F, (avoid (fun v => s.symm (b v))).card := Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ F, bestMask m := Finset.sum_le_sum
      (fun b _ => Finset.le_sup (f:=fun a => (avoid a).card)
        (Finset.mem_univ (fun v => s.symm (b v))))
    _ = _ := by simp
  calc
    (cover F).card ≤ ∑ s : Equiv.Perm (Fin 3), (g s).card := Finset.card_biUnion_le
    _ ≤ ∑ _s : Equiv.Perm (Fin 3), (F.card*bestMask m) := Finset.sum_le_sum (fun s _ => h s)
    _ = _ := by norm_num [Fintype.card_perm,Nat.factorial]; ring

theorem coverActual {m : Nat} (hn : 3≤3*m) {F : Finset (Word m)} {s : Perm m}
    (h : ∃ c : Word m, (∀ a b, Adj (s a) (s b) → c a ≠ c b) ∧
      ∃ mask ∈ F, ∀ v, c v ≠ mask v) : residueOf s ∈ cover F := by
  classical
  obtain ⟨c,proper,b,bF,hb⟩ := h
  obtain ⟨τ,hτ⟩ := colorRelabel hn c proper
  apply Finset.mem_biUnion.mpr
  refine ⟨τ,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨b,bF,memAvoid.mpr ⟨balancedPerm s,?_⟩⟩⟩
  intro v hv
  exact hb v (by rw [hτ v]; change τ (residueOf s v)=b v; rw [hv,τ.apply_symm_apply])

theorem countFibers {α β : Type} [DecidableEq α] [DecidableEq β]
    (X : Finset α) (Y : Finset β) (f : α→β) (d K : Nat)
    (map : ∀ a ∈ X, f a ∈ Y) (each : ∀ b ∈ Y, (X.filter (fun a => f a=b)).card*d ≤ K) :
    X.card*d ≤ Y.card*K := by
  let p (b : β) := X.filter (fun a => f a=b)
  have eq : X ⊆ Y.biUnion p := fun a h =>
    Finset.mem_biUnion.mpr ⟨f a,map a h,Finset.mem_filter.mpr ⟨h,rfl⟩⟩
  calc
    _ ≤ (Y.biUnion p).card*d := Nat.mul_le_mul_right d (Finset.card_le_card eq)
    _ ≤ (∑ b ∈ Y, (p b).card)*d := Nat.mul_le_mul_right d Finset.card_biUnion_le
    _ = ∑ b ∈ Y, (p b).card*d := by rw [Finset.sum_mul]
    _ ≤ ∑ _b ∈ Y, K := Finset.sum_le_sum each
    _ = _ := by simp

noncomputable def play {m q : Nat} (ask : Query q (Vid m)) (cap : Nat) (s : Perm m) :=
  run ask (deltaTag (3*m)) (certifiedRead ask (deltaTag (3*m)) (fun v => position (s v)) cap) q

noncomputable def restored {m q : Nat} (ask : Query q (Vid m)) (r : Marks q (Fin 4)) :=
  run ask (deltaTag (3*m)) (decodeRead ask (deltaTag (3*m)) r) q

theorem playOk {m q : Nat} (ask : Query q (Vid m)) (cap : Nat) (s : Perm m) :
    tapeOk (fun v => position (s v)) cap (play ask cap s) :=
  tapeRun _ _ _ _ _

theorem playReplay {m q : Nat} (ask : Query q (Vid m)) (cap : Nat) (s : Perm m) :
    restored ask (marks (play ask cap s))=play ask cap s :=
  replay ask _ _ _

theorem restoreEq {m q : Nat} {ask : Query q (Vid m)} {cap : Nat} {s : Perm m}
    {r : Marks q (Fin 4)} (hr : marks (play ask cap s)=r) :
    play ask cap s=restored ask r := by rw [← hr,playReplay]

theorem numDiscoveries {m q : Nat} (ask : Query q (Vid m)) (cap : Nat) (s : Perm m) :
    (spots (marks (play ask cap s))).card ≤ cap := by
  have h := (playOk ask cap s).2.2.2.2
  exact h.1.trans_le h.2

noncomputable def wins {m q : Nat} (ask : Query q (Vid m)) (family : Answer q→Finset (Word m))
    (s : Perm m) : Prop :=
  ∃ a : Answer q, realAnswers ask (deltaTag (3*m)) (fun v => position (s v)) a ∧
    ∃ c : Word m, (∀ x y, Adj (s x) (s y) → c x ≠ c y) ∧
      ∃ mask ∈ family a, ∀ v, c v ≠ mask v

noncomputable def winSet {m q : Nat} (ask : Query q (Vid m)) (family : Answer q→Finset (Word m)) :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  (Finset.univ : Finset (Perm m)).filter (wins ask family)

theorem memWin {m q : Nat} {ask : Query q (Vid m)} {family : Answer q→Finset (Word m)} {s : Perm m} :
    s ∈ winSet ask family ↔ wins ask family s := by simp [winSet]

theorem equationsByLift {m : Nat} [NeZero (3*m)] {s : Perm m} {u : UFT (Vid m) (ZMod (3*m))}
    (hi : invariant u (fun v => position (s v))) {L : Finset (Vid m)} :
    equations (reps u) (fun v p => inversePosition (position p+offset u v)) L s := by
  intro v _
  exact (positionBack _).symm.trans (congrArg inversePosition (hi v))

theorem countPrefix {m : Nat} [NeZero (3*m)] {β : Type} [DecidableEq β] (color want : Vid m→β)
    (C : Finset (Perm m)) (u : UFT (Vid m) (ZMod (3*m))) (cap choice : Nat)
    (idem : rootsOk u) (supp : supported u) (size : (touched u).card ≤ 2*cap)
    (large : ∀ v : Vid m, 2*cap+choice ≤ ((Finset.univ : Finset (Vid m)).filter (fun y => color y=want v)).card)
    (all : ∀ s ∈ C, (∀ v, color (s v)=want v) ∧ invariant u (fun v => position (s v))) :
    C.card*choice^(deps u).card ≤ (colors color want).card := by
  let E := constrained color want (reps u) (fun v p => inversePosition (position p+offset u v)) (deps u)
  have sub : C ⊆ E := fun s hx => memConstrained.mpr ⟨(all s hx).1,equationsByLift (all s hx).2⟩
  apply (Nat.mul_le_mul_right _ (Finset.card_le_card sub)).trans
  refine constrainedBound _ _ _ _ idem (deps u) (touched u) choice ?_ ?_
  · intro v hv
    have h := memDeps.mp hv
    exact ⟨(supp v h).1,(supp v h).2,h⟩
  · intro v
    exact (Nat.add_le_add_right size choice).trans (large v)

noncomputable def recordOf {m q : Nat} (ask : Query q (Vid m)) (cap : Nat) (s : Perm m) :=
  marks (play ask cap s)

noncomputable def slice {m q : Nat} (ask : Query q (Vid m)) (family : Answer q→Finset (Word m))
    (cap j : Nat) : Finset (Perm m) :=
  (winSet ask family).filter (fun s => (spots (recordOf ask cap s)).card=j)

theorem memSlice {m q : Nat} {ask : Query q (Vid m)} {family : Answer q→Finset (Word m)}
    {cap j : Nat} {s : Perm m} :
    s ∈ slice ask family cap j ↔ wins ask family s ∧ (spots (recordOf ask cap s)).card=j := by
  simp [slice,memWin]

theorem restoreCount {m q cap j : Nat} {ask : Query q (Vid m)} {s : Perm m} {r : Marks q (Fin 4)}
    (hr : recordOf ask cap s=r) (hc : (spots r).card=j) :
    let u := unions (restored ask r)
    rootsOk u ∧ supported u ∧ invariant u (fun v => position (s v)) ∧
      (touched u).card ≤ 2*cap ∧ (deps u).card=j := by
  have eq := restoreEq hr
  have hs := playOk ask cap s
  have q : (known (play ask cap s)).card=j := by
    change (spots (recordOf ask cap s)).card=j
    rwa [hr]
  obtain ⟨a,b,c,d,e,g⟩ := hs
  dsimp only
  rw [← eq]
  exact ⟨a,b,c,d.trans (Nat.mul_le_mul_left 2 g),e.symm.trans q⟩

theorem recordRight {m q cap j : Nat} {ask : Query q (Vid m)}
    {family : Answer q → Finset (Word m)} (adapt : ∀ i a b, (∀ k, k < i → a k=b k) → ask i a=ask i b)
    (hn : 3≤3*m) (hj : j<cap) {r : Marks q (Fin 4)} (hc : (spots r).card=j) {s : Perm m}
    (hr : recordOf ask cap s=r) (w : wins ask family s) :
    residueOf s ∈ cover (family (answer (restored ask r))) := by
  obtain ⟨a,actual,success⟩ := w
  have eq := restoreEq hr
  have n := (restoreCount hr hc).2.2.2.2
  rw [← eq] at n
  have aEq : answer (play ask cap s)=a :=
    tapeAnswers adapt actual (by change (deps (unions (play ask cap s))).card<cap; rwa [n])
  rw [← eq,aEq]
  exact coverActual hn success

theorem coverBalanced {m : Nat} {F : Finset (Word m)} {w : Word m} (h : w ∈ cover F) : balanced w := by
  classical
  obtain ⟨u,_,h⟩ := Finset.mem_biUnion.mp h
  obtain ⟨b,_,h⟩ := Finset.mem_biUnion.mp h
  exact (memAvoid.mp h).1

theorem colorsFiber {m : Nat} (w : Word m) :
    colors residue w = fiber w := by
  ext s
  simp [colors,fiber,residueOf,funext_iff]

set_option maxHeartbeats 1500000 in
theorem countGoodSlice {m q r B j : Nat} [NeZero (3*m)]
    (hn : 3≤3*m) (hm : 2*r ≤ m) (hj : j<r)
    (ask : Query q (Vid m)) (family : Answer q→Finset (Word m))
    (adapt : ∀ i a b, (∀ k, k < i → a k=b k) → ask i a=ask i b)
    (cap : ∀ a, (family a).card ≤ B) :
    (slice ask family r j).card*(m-2*r)^j ≤
      (q.choose j * 4^j)*(6*B*bestMask m*m.factorial^3) := by
  classical
  let W := slice ask family r j
  let R := records q (Fin 4) j
  let f := recordOf ask r
  let K := 6*B*bestMask m*m.factorial^3
  let c := m-2*r
  have inSet : ∀ p ∈ W, f p ∈ R := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(memSlice.mp hp).2⟩
  have each (z : Marks q (Fin 4)) (hz : z∈R) : (W.filter (fun p => f p=z)).card*c^j≤K := by
    let C := W.filter (fun p => f p=z)
    let u := unions (restored ask z)
    let covers := cover (family (answer (restored ask z)))
    have hcard : (spots z).card=j := (Finset.mem_filter.mp hz).2
    have data : ∀ p∈C, f p=z ∧ wins ask family p := by
      intro p hp
      have h := Finset.mem_filter.mp hp
      exact ⟨h.2,(memSlice.mp h.1).1⟩
    by_cases ec : C.Nonempty
    · obtain ⟨p,hp⟩ := ec
      obtain ⟨roots,supp,_,tch,nd⟩ := restoreCount (data p hp).1 hcard
      have hc : covers.card ≤ 6*B*bestMask m :=
        (coverCard _).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (cap _)))
      have byWord : C.card*c^j≤covers.card*m.factorial^3 := by
        apply countFibers C covers residueOf
        · intro v hv
          exact recordRight adapt hn hj hcard (data v hv).1 (data v hv).2
        · intro w hw
          let E := C.filter (fun p => residueOf p=w)
          have hB := fiberCard (coverBalanced hw)
          rw [← colorsFiber] at hB
          apply le_trans _ hB
          change E.card*c^j≤_
          rw [← nd]
          refine countPrefix residue w E u r c roots supp tch ?_ ?_
          · intro i
            rw [residueClass]
            unfold c
            omega
          · intro s hs
            have H := Finset.mem_filter.mp hs
            exact ⟨fun v => congrFun H.2 v,(restoreCount (data s H.1).1 hcard).2.2.1⟩
      exact byWord.trans (Nat.mul_le_mul_right _ hc)
    · have h : C=∅ := Finset.not_nonempty_iff_eq_empty.mp ec
      change C.card*c^j≤K
      simp [h]
  have h := countFibers W R f (c^j) K inSet each
  have d := recordCount q (Fin 4) j
  rw [Fintype.card_fin] at d
  exact h.trans (Nat.mul_le_mul_right _ d)

theorem countBadSlice {m q r : Nat} [NeZero (3*m)] (hm : 2*r≤3*m)
    (ask : Query q (Vid m)) (family : Answer q→Finset (Word m)) :
    (slice ask family r r).card*(3*m-2*r)^r ≤ (q.choose r * 4^r)*(3*m).factorial := by
  classical
  let W := slice ask family r r
  let R := records q (Fin 4) r
  let f := recordOf ask r
  let c := 3*m-2*r
  have inSet : ∀ p ∈ W, f p ∈ R := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(memSlice.mp hp).2⟩
  have each (z : Marks q (Fin 4)) (hz : z ∈ R) : (W.filter (fun p => f p=z)).card*c^r≤(3*m).factorial := by
    let C := W.filter (fun p => f p=z)
    let u := unions (restored ask z)
    have hc : (spots z).card=r := (Finset.mem_filter.mp hz).2
    by_cases en : C.Nonempty
    · obtain ⟨s,hs⟩ := en
      obtain ⟨roots,supp,_,tch,nd⟩ := restoreCount (Finset.mem_filter.mp hs).2 hc
      have h := countPrefix (fun _ : Vid m => ()) (fun _ : Vid m => ()) C u r c roots supp tch
        (fun i => by simp [c,show 2*r+(3*m-2*r)=3*m by omega])
        (fun p hp => ⟨fun _ => rfl,(restoreCount (Finset.mem_filter.mp hp).2 hc).2.2.1⟩)
      rw [nd] at h
      simpa [colors,Fintype.card_perm] using h
    · have h : C=∅ := Finset.not_nonempty_iff_eq_empty.mp en
      change C.card*c^r≤_
      simp [h]
  have h := countFibers W R f (c^r) (3*m).factorial inSet each
  have d := recordCount q (Fin 4) r
  rw [Fintype.card_fin] at d
  exact h.trans (Nat.mul_le_mul_right _ d)

def wordCount (m : Nat) := (3*m).choose m * (2*m).choose m

theorem wordCountPos (m : Nat) : 0 < wordCount m := by
  unfold wordCount
  exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

theorem binomThrough (q r : Nat) (a : ℝ) (ha : 0 ≤ a) :
    (∑ j ∈ Finset.range r, (q.choose j:ℝ)*a^j) ≤ (1+a)^q := by
  calc
    _ = ∑ j ∈ (Finset.range r ∩ Finset.range (q+1)), (q.choose j:ℝ)*a^j := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left ?_
      intro i hi wo
      have no : i ∉ Finset.range (q+1) := fun h => wo (Finset.mem_inter.mpr ⟨hi,h⟩)
      rw [Finset.mem_range] at no
      have lt : q < i := by omega
      simp [Nat.choose_eq_zero_of_lt lt]
    _ ≤ ∑ j ∈ Finset.range (q+1), (q.choose j:ℝ)*a^j :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun j _ _ => by positivity)
    _ = _ := by
      rw [add_comm (1:ℝ) a,add_pow]
      apply Finset.sum_congr rfl
      intro i _
      simp [mul_comm]

theorem normalizedGood {m q c j T score : Nat} (hc : 0 < c)
    (h : T*c^j ≤ (q.choose j * 4^j)*(score*m.factorial^3)) :
    (T:ℝ)/((3*m).factorial:ℝ) ≤
      (score:ℝ)/(wordCount m:ℝ) * (q.choose j:ℝ)*((4:ℝ)/(c:ℝ))^j := by
  have cp : 0 < (c:ℝ) := by exact_mod_cast hc
  have fp : 0 < ((3*m).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (3*m)
  have mp : 0 < (m.factorial:ℝ)^3 := by positivity
  have wp : 0 < (wordCount m:ℝ) := by exact_mod_cast wordCountPos m
  have e : (wordCount m:ℝ)*(m.factorial:ℝ)^3=((3*m).factorial:ℝ) := by
    exact_mod_cast wordFactorials m
  have a : (T:ℝ)*(c:ℝ)^j ≤ ((q.choose j:ℝ)*4^j)*((score:ℝ)*(m.factorial:ℝ)^3) := by
    exact_mod_cast h
  calc
    _ = ((T:ℝ)*(c:ℝ)^j)/(((3*m).factorial:ℝ)*(c:ℝ)^j) := by field_simp
    _ ≤ ((q.choose j:ℝ)*4^j*((score:ℝ)*(m.factorial:ℝ)^3))/
        (((3*m).factorial:ℝ)*(c:ℝ)^j) :=
      div_le_div_of_nonneg_right a (by positivity)
    _ = _ := by rw [← e,div_pow]; field_simp

theorem normalizedBad {m q c r T : Nat} (hc : 0<c)
    (h : T*c^r ≤ (q.choose r * 4^r)*(3*m).factorial) :
    (T:ℝ)/((3*m).factorial:ℝ) ≤ (q.choose r:ℝ)*((4:ℝ)/(c:ℝ))^r := by
  have cp : 0 < (c:ℝ) := by exact_mod_cast hc
  have fp : 0 < ((3*m).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (3*m)
  have a : (T:ℝ)*(c:ℝ)^r ≤ ((q.choose r:ℝ)*4^r)*((3*m).factorial:ℝ) := by exact_mod_cast h
  calc
    _ = ((T:ℝ)*(c:ℝ)^r)/(((3*m).factorial:ℝ)*(c:ℝ)^r) := by field_simp
    _ ≤ ((q.choose r:ℝ)*4^r)*((3*m).factorial:ℝ)/(((3*m).factorial:ℝ)*(c:ℝ)^r) :=
      div_le_div_of_nonneg_right a (by positivity)
    _ = _ := by rw [div_pow]; field_simp

set_option maxHeartbeats 1500000 in
theorem successBound {m q r B : Nat} (hr : 0<r) (hm : 4*r ≤ m)
    (ask : Query q (Vid m)) (family : Answer q→Finset (Word m))
    (adapt : ∀ i a b, (∀ k, k < i → a k=b k) → ask i a=ask i b)
    (cap : ∀ a, (family a).card ≤ B) :
    ((winSet ask family).card:ℝ)/((3*m).factorial:ℝ) ≤
      ((6*B*bestMask m:Nat):ℝ)/(wordCount m:ℝ) * (1+4/((m-2*r:Nat):ℝ))^q +
      (q.choose r:ℝ)*(4/((3*m-2*r:Nat):ℝ))^r := by
  classical
  letI : NeZero (3*m) := ⟨by omega⟩
  let S := winSet ask family
  let part := slice ask family r
  let c := m-2*r
  let C := 3*m-2*r
  let D := 6*B*bestMask m
  let N := (3*m).factorial
  let a : ℝ := 4/(c:ℝ)
  let b : ℝ := 4/(C:ℝ)
  let score : ℝ := (D:ℝ)/(wordCount m:ℝ)
  have cn : 0<c := by unfold c; omega
  have Cn : 0<C := by unfold C; omega
  have cover : S ⊆ (Finset.range (r+1)).biUnion part := by
    intro p hp
    let j := (spots (recordOf ask r p)).card
    have h := numDiscoveries ask r p
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr (by change j≤r at h; omega),
      memSlice.mpr ⟨memWin.mp hp,rfl⟩⟩
  have ncard : S.card ≤ ∑ j ∈ Finset.range (r+1), (part j).card :=
    (Finset.card_le_card cover).trans Finset.card_biUnion_le
  have fp : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  have upper (j : Nat) (hj : j<r) :
      ((part j).card:ℝ)/(N:ℝ) ≤ score*(q.choose j:ℝ)*a^j :=
    normalizedGood cn (countGoodSlice (by omega) (by omega) hj ask family adapt cap)
  have tail : ((part r).card:ℝ)/(N:ℝ) ≤ (q.choose r:ℝ)*b^r :=
    normalizedBad Cn (countBadSlice (by omega) ask family)
  have sn : 0 ≤ score := by unfold score; positivity
  change (S.card:ℝ)/(N:ℝ) ≤ score*(1+a)^q+(q.choose r:ℝ)*b^r
  calc
    _ ≤ (↑(∑ j ∈ Finset.range (r+1), (part j).card):ℝ)/(N:ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast ncard) fp
    _ = (∑ j ∈ Finset.range r, ((part j).card:ℝ)/(N:ℝ))+((part r).card:ℝ)/(N:ℝ) := by
      rw [Nat.cast_sum,Finset.sum_range_succ,add_div]
      simp only [div_eq_mul_inv,Finset.sum_mul]
    _ ≤ (∑ j ∈ Finset.range r, score*((q.choose j:ℝ)*a^j))+(q.choose r:ℝ)*b^r := by
      exact add_le_add (Finset.sum_le_sum (fun j hj => by
        rw [← mul_assoc]
        exact upper j (Finset.mem_range.mp hj))) tail
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (binomThrough q r a (by unfold a; positivity)) sn) le_rfl

def rawWins {m q : Nat} (ask : Query q (Vid m)) (family : Answer q→Finset (Word m)) (s : Perm m) :=
  ∃ a : Answer q, (∀ i, a i=true ↔ Adj (s (ask i a).1) (s (ask i a).2)) ∧
    ∃ c : Word m, (∀ x y, Adj (s x) (s y) → c x ≠ c y) ∧
      ∃ mask ∈ family a, ∀ v, c v ≠ mask v

noncomputable def rawWinSet {m q : Nat} (ask : Query q (Vid m)) (family : Answer q→Finset (Word m)) :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  (Finset.univ : Finset (Perm m)).filter (rawWins ask family)

theorem rawWinEq {m q : Nat} (ask : Query q (Vid m)) (family : Answer q→Finset (Word m)) :
    rawWinSet ask family = winSet ask family := by
  ext s
  rw [memWin]
  unfold rawWinSet
  rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _)]
  simp only [Finset.mem_univ,true_and]
  unfold rawWins wins realAnswers
  simp only [adjTag]

noncomputable def rawClass {m : Nat} (w : Word m) (j : Fin 3) : Finset (Vid m) :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  (Finset.univ : Finset (Vid m)).filter (fun v => w v=j)

theorem rawClassEq {m : Nat} (w : Word m) (j : Fin 3) :
    rawClass w j = (Finset.univ : Finset (Vid m)).filter (fun v => w v=j) := by
  ext v
  unfold rawClass
  rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _),Finset.mem_filter]

noncomputable def rawBalanced (m : Nat) : Finset (Word m) :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  (Finset.univ : Finset (Word m)).filter (fun w => ∀ j, (rawClass w j).card=m)

theorem rawBalancedEq (m : Nat) : rawBalanced m=balancedSet m := by
  classical
  ext w
  unfold rawBalanced balancedSet
  rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _),Finset.mem_filter]
  simp only [rawClassEq,balanced,Finset.mem_univ,true_and]

noncomputable def rawBest (m : Nat) : Nat :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  (Finset.univ : Finset (Word m)).sup (fun b => ((rawBalanced m).filter (fun w => ∀ v, w v ≠ b v)).card)

theorem rawBestEq (m : Nat) : rawBest m=bestMask m := by
  unfold rawBest bestMask
  refine Finset.sup_congr (by ext; simp) ?_
  intro b _
  congr 1
  ext w
  rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _),memAvoid,rawBalancedEq]
  classical
  simp [balancedSet]

end PEqualNP.Outside.L_lib_2945_aux

open PEqualNP.Outside.L_lib_2945_aux in
theorem PEqualNP.Outside.L_lib_2945 : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ m q r B : Nat, 0 < r → 4*r ≤ m →
  let n := 3*m
  let V := Fin n
  let Word := V → Fin 3
  let Tr := Fin q → Bool
  let step := fun (x y : V) =>
    y.val = (x.val+1) % n ∨ y.val = (x.val+2) % n
  let adj := fun (s : Equiv.Perm V) (x y : V) =>
    step (s x) (s y) ∨ step (s y) (s x)
  ∀ (ask : Fin q → Tr → V × V) (family : Tr → Finset Word),
    (∀ (i : Fin q) (a b : Tr), (∀ j, j < i → a j = b j) → ask i a = ask i b) →
    (∀ a, (family a).card ≤ B) →
    let success := (Finset.univ : Finset (Equiv.Perm V)).filter (fun s =>
      ∃ a : Tr, (∀ i, a i = true ↔ adj s (ask i a).1 (ask i a).2) ∧
        ∃ c : Word, (∀ x y, adj s x y → c x ≠ c y) ∧
          ∃ mask ∈ family a, ∀ v, c v ≠ mask v)
    let balanced := (Finset.univ : Finset Word).filter (fun w =>
      ∀ j : Fin 3, (Finset.univ.filter (fun v => w v = j)).card = m)
    let K := (Finset.univ : Finset Word).sup (fun b =>
      (balanced.filter (fun w => ∀ v, w v ≠ b v)).card)
    let words := n.choose m * (2*m).choose m
    (success.card : ℝ) / (n.factorial : ℝ) ≤
      ((6*B*K : Nat) : ℝ) / (words : ℝ) * (1+4/((m-2*r : Nat) : ℝ))^q +
        (q.choose r : ℝ) * (4/((n-2*r : Nat) : ℝ))^r := by
  intro m q r B hr hm
  dsimp only
  intro ask family adapt cap
  change ((rawWinSet ask family).card:ℝ)/((3*m).factorial:ℝ) ≤
    ((6*B*rawBest m:Nat):ℝ)/(wordCount m:ℝ) * (1+4/((m-2*r:Nat):ℝ))^q +
      (q.choose r:ℝ)*(4/((3*m-2*r:Nat):ℝ))^r
  rw [PEqualNP.Outside.L_lib_2945_aux.rawWinEq,PEqualNP.Outside.L_lib_2945_aux.rawBestEq]
  exact PEqualNP.Outside.L_lib_2945_aux.successBound hr hm ask family adapt cap
