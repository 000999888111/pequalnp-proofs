import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2973_aux


namespace K2973

def pack {k h : Nat} (u : Fin 3 × (Fin k → Fin 3) × Fin 3 × (Fin h → Fin 3)) :
    Fin (k+h+2) → Fin 3 :=
  Fin.append (Fin.append u.2.1 u.2.2.2) (fun i => if i = 0 then u.1 else u.2.2.1)

lemma pack_inj {k h : Nat} : Function.Injective (@pack k h) := by
  intro a b he
  have h₀ := congrFun he (Fin.natAdd (k+h) 0)
  have h₁ := congrFun he (Fin.natAdd (k+h) 1)
  refine Prod.ext (by simpa [pack] using h₀) (Prod.ext ?_ (Prod.ext (by simpa [pack] using h₁) ?_))
  · funext i
    simpa [pack] using congrFun he (Fin.castAdd 2 (Fin.castAdd h i))
  · funext i
    simpa [pack] using congrFun he (Fin.castAdd 2 (Fin.natAdd k i))

lemma pack_add {k h : Nat} (u v : Fin 3 × (Fin k → Fin 3) × Fin 3 × (Fin h → Fin 3)) :
    pack (u+v) = pack u + pack v := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun z => ?_) (fun z => ?_) j <;> simp [pack]
  · fin_cases j <;> simp [pack]

lemma pack_zero {k h : Nat} : @pack k h 0 = 0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun z => ?_) (fun z => ?_) j <;> simp [pack]
  · fin_cases j <;> simp [pack]

lemma pack_zero3 {k h : Nat} (u v w : Fin 3 × (Fin k → Fin 3) × Fin 3 × (Fin h → Fin 3)) :
    pack u + pack v + pack w = 0 ↔ u+v+w=0 := by
  rw [←pack_add,←pack_add,←pack_zero]
  exact pack_inj.eq_iff

lemma names {n k : Nat} (hn : n ≤ 2^k) :
    ∃ f : Fin n → (Fin k → Fin 3), Function.Injective f ∧
      ∀ i j l, f i+f j+f l=0 → i=j ∧ j=l := by
  classical
  have hc : Fintype.card (Fin n) ≤ Fintype.card (Fin k → Fin 2) := by simpa using hn
  let emb : Fin n ↪ Fin (Fintype.card (Fin k → Fin 2)) := Fin.castLEEmb (by simpa using hc)
  let g : Fin n ↪ (Fin k → Fin 2) := emb.trans (Fintype.equivFin _).symm.toEmbedding
  let b : Fin 2 → Fin 3 := Fin.castLE (by decide)
  have hb : Function.Injective b := Fin.castLE_injective _
  let f := fun (i : Fin n) (s : Fin k) => b (g i s)
  have hf : Function.Injective f := fun i j e => g.injective (funext fun s => hb (congrFun e s))
  have hbit : ∀ x y z : Fin 2, b x+b y+b z=0 → x=y ∧ y=z := by decide
  refine ⟨f,hf,?_⟩
  intro i j l eq
  have pointwise (s : Fin k) := hbit (g i s) (g j s) (g l s) (congrFun eq s)
  exact ⟨g.injective (funext fun s => (pointwise s).1),g.injective (funext fun s => (pointwise s).2)⟩

end K2973

namespace K2973
abbrev P (n : Nat) := Fin n × Fin 3
abbrev Q (m : Nat) := Fin m × Fin 3
abbrev I (n m : Nat) := P n ⊕ Q m
abbrev F (k h : Nat) := Fin 3 × (Fin k → Fin 3) × Fin 3 × (Fin h → Fin 3)
variable {n m k h : Nat}
def port (vn : Fin n → Fin k → Fin 3) (z : P n) : F k h := (0,vn z.1,z.2,0)
def joint (en : Fin m → Fin h → Fin 3) (e : Fin m) : F k h := (1,0,0,en e)
def arm (vn : Fin n → Fin k → Fin 3) (en : Fin m → Fin h → Fin 3)
    (a : Fin m × Bool → P n) (e : Fin m) (b : Bool) : F k h := -port vn (a (e,b)) - joint en e
def cap (vn : Fin n → Fin k → Fin 3) (en : Fin m → Fin h → Fin 3)
    (a : Fin m × Bool → P n) (e : Fin m) : F k h := -arm vn en a e false - arm vn en a e true
def raw (vn : Fin n → Fin k → Fin 3) (en : Fin m → Fin h → Fin 3)
    (a : Fin m × Bool → P n) : P n ⊕ (Fin m × Fin 4) → F k h :=
  Sum.elim (port vn) (fun (e,j) => if j=0 then arm vn en a e false else
    if j=1 then arm vn en a e true else if j=2 then joint en e else cap vn en a e)
def sw (on : Fin m → Bool) (z : Q m) : Fin 4 :=
  if z.2=0 then 0 else if z.2=1 then 1 else if on z.1 then 2 else 3
def word (vn : Fin n → Fin k → Fin 3) (en : Fin m → Fin h → Fin 3)
    (a : Fin m × Bool → P n) (on : Fin m → Bool) : I n m → F k h :=
  Sum.elim (port vn) (fun z => raw vn en a (.inr (z.1, sw on z)))
def lit (on : Fin m → Bool) (z : Q m) : Prop := z.2=2 ∧ on z.1=true
abbrev pr {n m : Nat} (z : P n) : I n m := .inl z
abbrev qr {n m : Nat} (e : Fin m) (j : Fin 3) : I n m := .inr (e,j)
def lines (a : Fin m × Bool → P n) (on : Fin m → Bool) (s : Finset (I n m)) : Prop :=
  (∃ x : Fin n,s={pr (x,0),pr (x,1),pr (x,2)}) ∨
  (∃ e : Fin m,on e=true ∧ (s={pr (a (e,false)),qr e 0,qr e 2} ∨ s={pr (a (e,true)),qr e 1,qr e 2})) ∨
  (∃ e : Fin m,on e=false ∧ s={qr e 0,qr e 1,qr e 2})

theorem triple (x : Fin 3) : x+x+x=0 := by fin_cases x <;> decide
theorem funTriple {t : Nat} (x : Fin t → Fin 3) : x+x+x=0 := by funext i; exact triple (x i)
theorem tripleF (x : F k h) : x+x+x=0 := by
  exact Prod.ext (triple _) (Prod.ext (funTriple _) (Prod.ext (triple _) (funTriple _)))
theorem port_injective (vn : Fin n → Fin k → Fin 3) (hu : Function.Injective vn) :
    Function.Injective (@port n k h vn) := by
  intro x y eq
  exact Prod.ext (hu (congrArg (fun u : F k h => u.2.1) eq)) (congrArg (fun u : F k h => u.2.2.1) eq)
end K2973

namespace K2973
open scoped Classical
variable {n m k h : Nat}
variable (vn : Fin n → Fin k → Fin 3) (en : Fin m → Fin h → Fin 3)
variable (a : Fin m × Bool → P n) (on : Fin m → Bool)

theorem cap_edge (e : Fin m) : (cap vn en a e).2.2.2 = -en e := by
  simp [cap,arm,port,joint,sub_eq_add_neg]
  have z := funTriple (en e)
  exact eq_neg_of_add_eq_zero_left z

theorem qtag (z : Q m) : (word vn en a on (.inr z)).1 = if lit on z then 1 else 2 := by
  obtain ⟨e,j⟩ := z
  fin_cases j <;> cases hh : on e <;> simp [word,raw,sw,lit,arm,cap,port,joint,hh] <;> decide

theorem qedge (z : Q m) : (word vn en a on (.inr z)).2.2.2 = if lit on z then en z.1 else -en z.1 := by
  obtain ⟨e,j⟩ := z
  fin_cases j <;> cases hh : on e <;> simp [word,raw,sw,lit,cap_edge,arm,port,joint,hh]

theorem triple_cases {x y z : Fin 3} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ({x,y,z} : Finset (Fin 3)) = {0,1,2} := by
  revert x y z; decide

theorem sets_from_fin {T : Type*} [DecidableEq T] (f : Fin 3 → T) {x y z : Fin 3}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ({f x,f y,f z} : Finset T) = {f 0,f 1,f 2} := by
  simpa using congrArg (Finset.image f) (triple_cases xy xz yz)

theorem q0 (e : Fin m) : word vn en a on (qr e 0) = arm vn en a e false := by simp [word,qr,raw,sw]
theorem q1 (e : Fin m) : word vn en a on (qr e 1) = arm vn en a e true := by simp [word,qr,raw,sw]
theorem q2 (e : Fin m) : word vn en a on (qr e 2) = if on e then joint en e else cap vn en a e := by
  cases he : on e <;> simp [word,qr,raw,sw,he]
end K2973

namespace K2973
variable {n m k h : Nat}
variable (vn : Fin n → Fin k → Fin 3) (en : Fin m → Fin h → Fin 3)
variable (a : Fin m × Bool → P n)

theorem aux_tag (e : Fin m) (j : Fin 4) :
    (raw vn en a (.inr (e,j))).1 = if j=2 then 1 else 2 := by
  fin_cases j <;> simp [raw,arm,cap,port,joint] <;> decide

theorem aux_edge (e : Fin m) (j : Fin 4) :
    (raw vn en a (.inr (e,j))).2.2.2 = if j=2 then en e else -en e := by
  fin_cases j <;> simp [raw,cap_edge,arm,port,joint]

theorem pair_left {x y : F k h} (e : -x-y = x) : x=y := by
  have hh : x+x+y=0 := calc
    x+x+y = (-x-y)+x+y := by rw [e]
    _ = 0 := by abel
  exact add_left_cancel ((tripleF x).trans hh.symm)

theorem aux_slot (hu : Function.Injective vn) (ha : Function.Injective a) (e : Fin m) :
    Function.Injective (fun j : Fin 4 => raw vn en a (.inr (e,j))) := by
  have neA : arm vn en a e false ≠ arm vn en a e true := by
    intro eq
    have hport : port vn (a (e,false)) = (port vn (a (e,true)) : F k h) :=
      neg_injective (sub_left_inj.mp eq)
    have hh := congrArg Prod.snd (ha (port_injective vn hu hport))
    contradiction
  have cf : cap vn en a e ≠ arm vn en a e false := fun eq => neA (pair_left eq)
  have ct : cap vn en a e ≠ arm vn en a e true := by
    intro eq
    have t : -arm vn en a e true-arm vn en a e false = arm vn en a e true :=
      calc _ = cap vn en a e := by unfold cap; abel
           _ = _ := eq
    exact neA (pair_left t).symm
  intro j s eq
  have ht := congrArg Prod.fst eq
  rw [aux_tag, aux_tag] at ht
  fin_cases j <;> fin_cases s <;> first
    | rfl
    | exact False.elim (neA eq)
    | exact False.elim (neA eq.symm)
    | exact False.elim (cf eq)
    | exact False.elim (cf eq.symm)
    | exact False.elim (ct eq)
    | exact False.elim (ct eq.symm)
    | exfalso; exact (by decide : ¬ ((1 : Fin 3) = 2)) ht
    | exfalso; exact (by decide : ¬ ((2 : Fin 3) = 1)) ht

theorem raw_injective (hv : Function.Injective vn) (he : Function.Injective en)
    (ha : Function.Injective a) (_ends : ∀ e,(a (e,false)).1 ≠ (a (e,true)).1) :
    Function.Injective (raw vn en a) := by
  have sep (p : P n) (e : Fin m) (j : Fin 4) :
      raw vn en a (.inl p) ≠ raw vn en a (.inr (e,j)) := by
    intro eq
    have ht := congrArg Prod.fst eq
    rw [aux_tag] at ht
    change (0 : Fin 3) = _ at ht
    split at ht <;> revert ht <;> decide
  intro x y eq
  rcases x with p|⟨e,j⟩ <;> rcases y with q|⟨f,s⟩
  · exact congrArg Sum.inl (port_injective vn hv eq)
  · exact (sep _ _ _ eq).elim
  · exact (sep _ _ _ eq.symm).elim
  · have ht := congrArg Prod.fst eq
    rw [aux_tag,aux_tag] at ht
    have hed := congrArg (fun v : F k h => v.2.2.2) eq
    rw [aux_edge,aux_edge] at hed
    have ee : e=f := by
      split at ht <;> split at ht <;> simp_all <;> exact he hed
    subst f
    exact congrArg (fun z : Fin 4 => Sum.inr (e,z)) (aux_slot vn en a hv ha e eq)
end K2973

namespace K2973
open scoped Classical
variable {n m k h : Nat}
variable (vn : Fin n → Fin k → Fin 3) (en : Fin m → Fin h → Fin 3)
variable (a : Fin m × Bool → P n) (on : Fin m → Bool)

theorem ppp {x y z : P n} (xy:x≠y) (xz:x≠z) (yz:y≠z)
    (v3 : ∀ i j l, vn i+vn j+vn l=0 → i=j ∧ j=l)
    (eq : (word vn en a on) (.inl x)+(word vn en a on) (.inl y)+(word vn en a on) (.inl z)=0) :
    lines a on {pr x,pr y,pr z} := by
  obtain ⟨⟨i,b⟩,⟨j,c⟩,⟨l,d⟩⟩ := x,y,z
  obtain ⟨rfl,rfl⟩ := v3 i j l (congrArg (fun t : F k h => t.2.1) eq)
  left
  exact ⟨i,sets_from_fin (fun t => pr (m:=m) (i,t))
    (fun h => xy (Prod.ext rfl h)) (fun h => xz (Prod.ext rfl h)) (fun h => yz (Prod.ext rfl h))⟩

theorem ppq (x y : P n) (z : Q m) (eq : (word vn en a on) (.inl x)+(word vn en a on) (.inl y)+(word vn en a on) (.inr z)=0) : False := by
  have ht : (0:Fin 3)+0+((word vn en a on) (.inr z)).1=0 := congrArg Prod.fst eq
  rw [qtag] at ht
  split at ht <;> contradiction

theorem qqq (x y z : Q m) (xy:x≠y) (xz:x≠z) (yz:y≠z)
    (e3 : ∀ i j l, en i+en j+en l=0 → i=j ∧ j=l)
    (eq : (word vn en a on) (.inr x)+(word vn en a on) (.inr y)+(word vn en a on) (.inr z)=0) :
    lines a on {qr x.1 x.2,qr y.1 y.2,qr z.1 z.2} := by
  have tt : ((word vn en a on) (.inr x)).1+((word vn en a on) (.inr y)).1+((word vn en a on) (.inr z)).1=0 := congrArg Prod.fst eq
  have ee : ((word vn en a on) (.inr x)).2.2.2+((word vn en a on) (.inr y)).2.2.2+((word vn en a on) (.inr z)).2.2.2=0 :=
    congrArg (fun t : F k h => t.2.2.2) eq
  simp only [qtag] at tt
  simp only [qedge] at ee
  by_cases s : lit on x <;> by_cases t : lit on y <;> by_cases u : lit on z
  all_goals simp only [s,t,u,ite_true,ite_false] at tt ee
  all_goals try contradiction
  · obtain ⟨eq1,eq2⟩ := e3 _ _ _ ee
    exact False.elim (xy (Prod.ext eq1 (s.1.trans t.1.symm)))
  · have ee' : en x.1+en y.1+en z.1=0 := by
      have hh := congrArg Neg.neg ee
      simpa [neg_add_rev,add_comm,add_left_comm,add_assoc] using hh
    obtain ⟨⟨i,b⟩,⟨j,c⟩,⟨l,d⟩⟩ := x,y,z
    obtain ⟨rfl,rfl⟩ := e3 i j l ee'
    have bc : b≠c := fun h => xy (Prod.ext rfl h)
    have bd : b≠d := fun h => xz (Prod.ext rfl h)
    have cd : c≠d := fun h => yz (Prod.ext rfl h)
    have cover := triple_cases bc bd cd
    have hoff : on i = false := by
      cases ho : on i
      · rfl
      exfalso
      have mem : (2 : Fin 3) ∈ ({b,c,d} : Finset (Fin 3)) := by rw [cover]; simp
      simp only [Finset.mem_insert,Finset.mem_singleton] at mem
      rcases mem with e|e|e
      · exact s ⟨e.symm,ho⟩
      · exact t ⟨e.symm,ho⟩
      · exact u ⟨e.symm,ho⟩
    exact Or.inr (Or.inr ⟨i,hoff,sets_from_fin (qr (n:=n) i) bc bd cd⟩)

theorem mix_ordered (x : P n) (y z : Q m) (nyi : ¬lit on y) (zi : lit on z)
    (hv : Function.Injective vn) (he : Function.Injective en)
    (eq : (word vn en a on) (.inl x)+(word vn en a on) (.inr y)+(word vn en a on) (.inr z)=0) :
    lines a on {pr x,qr y.1 y.2,qr z.1 z.2} := by
  have ee : (0 : Fin h → Fin 3)+((word vn en a on) (.inr y)).2.2.2+((word vn en a on) (.inr z)).2.2.2=0 :=
    congrArg (fun t : F k h => t.2.2.2) eq
  rw [qedge,qedge,if_neg nyi,if_pos zi,zero_add] at ee
  obtain ⟨⟨i,b⟩,⟨j,c⟩⟩ := y,z
  have same : i=j := he (neg_add_eq_zero.mp ee)
  subst j
  obtain ⟨rfl,ho⟩ := zi
  have b2 : b≠2 := fun h => nyi ⟨h,ho⟩
  change (word vn en a on) (pr x) + (word vn en a on) (qr i b) + (word vn en a on) (qr i 2) = 0 at eq
  rw [q2,if_pos ho] at eq
  right; left
  refine ⟨i,ho,?_⟩
  have common (flag) (hz : port vn x+arm vn en a i flag+joint en i=0) : x=a (i,flag) := by
    apply port_injective vn hv
    apply sub_eq_zero.mp
    calc
      _ = port vn x + arm vn en a i flag + joint en i := by unfold arm; abel
      _ = 0 := hz
  fin_cases b
  · change port vn x + arm vn en a i false + joint en i=0 at eq
    rw [common false eq]
    exact Or.inl rfl
  · change port vn x + arm vn en a i true + joint en i=0 at eq
    rw [common true eq]
    exact Or.inr rfl
  · contradiction

theorem pqq (x : P n) (y z : Q m)
    (hv : Function.Injective vn) (he : Function.Injective en)
    (eq : (word vn en a on) (.inl x)+(word vn en a on) (.inr y)+(word vn en a on) (.inr z)=0) :
    lines a on {pr x,qr y.1 y.2,qr z.1 z.2} := by
  have tt : (0:Fin 3)+((word vn en a on) (.inr y)).1+((word vn en a on) (.inr z)).1=0 := congrArg Prod.fst eq
  simp only [qtag,zero_add] at tt
  by_cases t : lit on y <;> by_cases u : lit on z
  all_goals simp only [t,u,ite_true,ite_false] at tt
  all_goals try contradiction
  · have eq' : (word vn en a on) (.inl x)+(word vn en a on) (.inr z)+(word vn en a on) (.inr y)=0 := by simpa [add_right_comm] using eq
    have h := mix_ordered vn en a on x z y u t hv he eq'
    have hs : ({pr x,qr z.1 z.2,qr y.1 y.2} : Finset (I n m)) = {pr x,qr y.1 y.2,qr z.1 z.2} := by
      ext; simp [or_comm]
    rwa [hs] at h
  · exact mix_ordered vn en a on x y z t u hv he eq
theorem forward_sum (u v w : I n m) (uv : u≠v) (uw : u≠w) (vw : v≠w)
    (hv : Function.Injective vn) (he : Function.Injective en)
    (v3 : ∀ i j l, vn i+vn j+vn l=0 → i=j ∧ j=l)
    (e3 : ∀ i j l, en i+en j+en l=0 → i=j ∧ j=l)
    (eq : (word vn en a on) u+(word vn en a on) v+(word vn en a on) w=0) : lines a on {u,v,w} := by
  let R (u v w : I n m) := u≠v → u≠w → v≠w → (word vn en a on) u+(word vn en a on) v+(word vn en a on) w=0 → lines a on {u,v,w}
  have sw12 {u v w : I n m} (r : R u v w) : R v u w := by
    intro vu vw uw eq
    have got := r vu.symm uw vw (by simpa [add_comm ((word vn en a on) u) ((word vn en a on) v)] using eq)
    rwa [Finset.insert_comm u v] at got
  have sw23 {u v w : I n m} (r : R u v w) : R u w v := by
    intro uw uv wv eq
    have got := r uv uw wv.symm (by simpa [add_right_comm] using eq)
    have se : ({u,v,w} : Finset (I n m)) = {u,w,v} := by
      ext; simp [or_comm]
    rwa [se] at got
  have ps (x y z : P n) : R (.inl x) (.inl y) (.inl z) := by
    intro xy xz yz hs
    exact ppp vn en a on (fun h => xy (congrArg Sum.inl h)) (fun h => xz (congrArg Sum.inl h))
      (fun h => yz (congrArg Sum.inl h)) v3 hs
  have qs (x y z : Q m) : R (.inr x) (.inr y) (.inr z) := by
    intro xy xz yz hs
    exact qqq vn en a on x y z (fun h => xy (congrArg Sum.inr h)) (fun h => xz (congrArg Sum.inr h))
      (fun h => yz (congrArg Sum.inr h)) e3 hs
  have pq (x y : P n) (z : Q m) : R (.inl x) (.inl y) (.inr z) :=
    fun _ _ _ hs => (ppq vn en a on x y z hs).elim
  have qp (x : P n) (y z : Q m) : R (.inl x) (.inr y) (.inr z) :=
    fun _ _ _ hs => pqq vn en a on x y z hv he hs
  suffices all : R u v w from all uv uw vw eq
  cases u with
  | inl u =>
    cases v with
    | inl v => cases w with | inl w => exact ps u v w | inr w => exact pq u v w
    | inr v => cases w with | inl w => exact sw23 (pq u w v) | inr w => exact qp u v w
  | inr u =>
    cases v with
    | inl v => cases w with | inl w => exact sw12 (sw23 (pq v w u)) | inr w => exact sw12 (qp v u w)
    | inr v => cases w with | inl w => exact sw23 (sw12 (qp w u v)) | inr w => exact qs u v w
end K2973

namespace K2973
open scoped Classical
variable {n m k h : Nat}

private theorem lift_eq {T M : Type*} [DecidableEq T] [AddCommMonoid M] (f : T → M)
    {u v w x y z : T} (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hs : ({u,v,w} : Finset T) = {x,y,z}) : f u + f v + f w = f x + f y + f z := by
  simpa [uv,uw,vw,xy,xz,yz,add_assoc] using congrArg (fun s : Finset T => ∑ i ∈ s, f i) hs

theorem reverse_sum (vn : Fin n → Fin k → Fin 3) (en : Fin m → Fin h → Fin 3)
    (a : Fin m × Bool → P n) (on : Fin m → Bool) (u v w : I n m)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (hs : lines a on {u,v,w}) :
    word vn en a on u + word vn en a on v + word vn en a on w = 0 := by
  rcases hs with ⟨i,hei⟩ | ⟨e,he,h | h⟩ | ⟨e,he,h⟩
  · rw [lift_eq _ uv uw vw (by simp [pr]) (by simp [pr]) (by simp [pr]) hei]
    exact Prod.ext (by change (0:Fin 3)+0+0=0; decide) (Prod.ext (funTriple (vn i)) (Prod.ext (by change (0:Fin 3)+1+2=0; decide) (by simp [word,port,pr])))
  · rw [lift_eq _ uv uw vw (by simp [pr,qr]) (by simp [pr,qr]) (by simp [qr]) h,
        q0, q2, he]
    change port vn (a (e,false)) + (-port vn (a (e,false)) - joint en e) + joint en e = 0
    abel
  · rw [lift_eq _ uv uw vw (by simp [pr,qr]) (by simp [pr,qr]) (by simp [qr]) h,
        q1, q2, he]
    change port vn (a (e,true)) + (-port vn (a (e,true)) - joint en e) + joint en e = 0
    abel
  · rw [lift_eq _ uv uw vw (by simp [qr]) (by simp [qr]) (by simp [qr]) h,
        q0, q1, q2, he]
    change arm vn en a e false + arm vn en a e true + (-arm vn en a e false - arm vn en a e true) = 0
    abel

end K2973

end PEqualNP.Outside.L_lib_2973_aux

open PEqualNP.Outside.L_lib_2973_aux.K2973 in
theorem PEqualNP.Outside.L_lib_2973 : ∀ n m k h : Nat, n ≤ 2^k → m ≤ 2^h →
  ∀ a : Fin m × Bool → Fin n × Fin 3, Function.Injective a →
  (∀ e, (a (e,false)).1 ≠ (a (e,true)).1) →
  let I := (Fin n × Fin 3) ⊕ (Fin m × Fin 3)
  let W := Fin (k+h+2) → Fin 3
  let p := fun z : Fin n × Fin 3 => (Sum.inl z : I)
  let q := fun (e : Fin m) (j : Fin 3) => (Sum.inr (e,j) : I)
  ∃ code : (Fin n × Fin 3) ⊕ (Fin m × Fin 4) → W,
    Function.Injective code ∧ ∀ on : Fin m → Bool,
    let f : I → W := Sum.elim (fun z => code (.inl z)) (fun z =>
      code (.inr (z.1,if z.2 = 0 then 0 else if z.2 = 1 then 1
        else if on z.1 then 2 else 3)))
    ∀ u v w : I, u ≠ v → u ≠ w → v ≠ w →
      let s : Finset I := {u,v,w}
      (f u + f v + f w = 0) ↔
        (∃ x : Fin n, s = {p (x,0),p (x,1),p (x,2)}) ∨
        (∃ e : Fin m, on e = true ∧
          (s = {p (a (e,false)),q e 0,q e 2} ∨
           s = {p (a (e,true)),q e 1,q e 2})) ∨
        (∃ e : Fin m, on e = false ∧ s = {q e 0,q e 1,q e 2}) := by
  classical
  intro n m k h hn hm a ha ends
  obtain ⟨vn,hv,v3⟩ := names hn
  obtain ⟨en,he,e3⟩ := names hm
  let code := fun i => pack (raw vn en a i)
  refine ⟨code,pack_inj.comp (raw_injective vn en a hv he ha ends),?_⟩
  intro on
  let f : I n m → Fin (k+h+2) → Fin 3 :=
    Sum.elim (fun z => code (.inl z)) (fun z => code (.inr (z.1,sw on z)))
  have compat (z : I n m) : f z = pack (word vn en a on z) := by cases z <;> rfl
  change ∀ u v w : I n m, u≠v → u≠w → v≠w → (f u+f v+f w=0 ↔ lines a on {u,v,w})
  intro u v w uv uw vw
  rw [compat u,compat v,compat w,pack_zero3]
  exact ⟨forward_sum vn en a on u v w uv uw vw hv he v3 e3,
    reverse_sum vn en a on u v w uv uw vw⟩
