import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_118233

namespace FreeGateElim


abbrev Fn (α : Type) := α → Bool
abbrev K {α : Type} (c : Bool) : Fn α := fun _ => c
abbrev N {α : Type} (a : Fn α) : Fn α := fun x => !a x
abbrev A {α : Type} (a b : Fn α) : Fn α := fun x => a x && b x
abbrev liftF {α β : Type} (r : β → α) (f : Fn α) : Fn β := fun x => f (r x)
def more {α : Type} (S : Fn α → Prop) (g t : Fn α) : Prop := S t ∨ t = g ∨ t = N g

inductive Build {α : Type} : (Fn α → Prop) → Nat → Fn α → Prop where
  | done {S t} (ht : S t) : Build S 0 t
  | step {S t u v k} (hu : S u) (hv : S v) (tail : Build (more S (A u v)) k t) :
      Build S (k+1) t

structure Closed {α : Type} (S : Fn α → Prop) : Prop where
  const : ∀ b, S (K b)
  neg : ∀ t, S t → S (N t)

theorem closedMore {α : Type} {S : Fn α → Prop} (good : Closed S) (g : Fn α) :
    Closed (more S g) := by
  refine ⟨fun b => Or.inl (good.const b), ?_⟩
  intro t ht
  rcases ht with ht | rfl | rfl
  · exact Or.inl (good.neg _ ht)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl (by funext x; simp))

theorem mapsMore {α β : Type} {S : Fn α → Prop} {T : Fn β → Prop} {r : β → α}
    (map : ∀ t, S t → T (liftF r t)) (g : Fn α) :
    ∀ t, more S g t → more T (liftF r g) (liftF r t) := by
  intro t ht
  rcases ht with h | rfl | rfl
  · exact Or.inl (map _ h)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem mapsFold {α β : Type} {S : Fn α → Prop} {T : Fn β → Prop} {r : β → α}
    (good : Closed T) (map : ∀ t, S t → T (liftF r t)) {g : Fn α} (hg : T (liftF r g)) :
    ∀ t, more S g t → T (liftF r t) := by
  intro t ht
  rcases ht with h | rfl | rfl
  · exact map _ h
  · exact hg
  · exact good.neg _ hg

theorem mapBuild {α β : Type} (r : β → α) {S : Fn α → Prop} {T : Fn β → Prop}
    {k t} (h : Build S k t) (map : ∀ f, S f → T (liftF r f)) : Build T k (liftF r t) := by
  induction h generalizing T with
  | done h => exact .done (map _ h)
  | step hu hv _ ih => exact .step (map _ hu) (map _ hv) (ih (mapsMore map _))

theorem constLeft {α : Type} {T : Fn α → Prop} (good : Closed T) {u v : Fn α}
    (h : ∃ b, u = K b) (hv : T v) : T (A u v) := by
  obtain ⟨b,rfl⟩ := h
  cases b
  · exact good.const false
  · exact hv

theorem constRight {α : Type} {T : Fn α → Prop} (good : Closed T) {u v : Fn α}
    (h : ∃ b, v = K b) (hu : T u) : T (A u v) := by
  have e : A u v = A v u := funext fun x => Bool.and_comm _ _
  rw [e]
  exact constLeft good h hu

theorem saveOne {α β : Type} {S : Fn α → Prop} {T : Fn β → Prop}
    (r : β → α) (I : Fn α → Prop) (iand : ∀ u v, I u → I v → I (A u v))
    (ineg : ∀ u, I u → I (N u)) {k t} (h : Build S k t)
    (good : Closed T) (map : ∀ f, S f → T (liftF r f))
    (shape : ∀ f, S f → I f ∨ ∃ b, liftF r f = K b)
    (depends : ¬ I t) (nc : ∀ b, liftF r t ≠ K b) :
    ∃ q, q+1 ≤ k ∧ Build T q (liftF r t) := by
  classical
  induction h generalizing T with
  | done ht =>
    rcases shape _ ht with indep | ⟨b,eq⟩
    · exact (depends indep).elim
    · exact (nc _ eq).elim
  | @step S t u v k hu hv tail ih =>
    by_cases iu : I u
    · by_cases iv : I v
      · have ig := iand _ _ iu iv
        have next : ∀ f, more S (A u v) f → I f ∨ ∃ b, liftF r f = K b := by
          intro f hf
          rcases hf with hf | rfl | rfl
          · exact shape _ hf
          · exact Or.inl ig
          · exact Or.inl (ineg _ ig)
        obtain ⟨q,hq,hbuild⟩ := ih (closedMore good _) (mapsMore map _) next depends nc
        exact ⟨q+1,by omega,.step (map _ hu) (map _ hv) hbuild⟩
      · have hc := (shape v hv).resolve_left iv
        exact ⟨k,le_rfl,mapBuild r tail (mapsFold good map (constRight good hc (map _ hu)))⟩
    · have hc := (shape u hu).resolve_left iu
      exact ⟨k,le_rfl,mapBuild r tail (mapsFold good map (constLeft good hc (map _ hv)))⟩

def atom {α β : Type} (r : Bool → β → α) (f : Fn α) : Prop :=
  (∃ b, liftF (r b) f = K false) ∧ ∀ b, ∃ c, liftF (r b) f = K c

theorem saveTwo {α β : Type} {S : Fn α → Prop} (T : Bool → Fn β → Prop)
    (r : Bool → β → α) (I : Fn α → Prop) (iand : ∀ u v, I u → I v → I (A u v))
    (ineg : ∀ u, I u → I (N u)) {k t} (h : Build S k t)
    (good : ∀ b, Closed (T b)) (map : ∀ b f, S f → T b (liftF (r b) f))
    (shape : ∀ f, S f → I f ∨ atom r f)
    (depends : ¬ I t) (nc : ∀ b c, liftF (r b) t ≠ K c) :
    ∃ b q, q+2 ≤ k ∧ Build (T b) q (liftF (r b) t) := by
  classical
  induction h generalizing T with
  | done ht =>
    rcases shape _ ht with indep | ha
    · exact (depends indep).elim
    · obtain ⟨c,hc⟩ := ha.2 false
      exact (nc _ _ hc).elim
  | @step S t u v k hu hv tail ih =>
    by_cases both : I u ∧ I v
    · have ig := iand _ _ both.1 both.2
      have next : ∀ f, more S (A u v) f → I f ∨ atom r f := by
        intro f hf
        rcases hf with hf | rfl | rfl
        · exact shape _ hf
        · exact Or.inl ig
        · exact Or.inl (ineg _ ig)
      obtain ⟨b,q,hq,bb⟩ := ih (fun b => more (T b) (liftF (r b) (A u v)))
        (fun b => closedMore (good b) _) (fun b => mapsMore (map b) _) next depends nc
      exact ⟨b,q+1,by omega,.step (map b _ hu) (map b _ hv) bb⟩
    · have kz : ∃ b, liftF (r b) (A u v) = K false := by
        by_cases iu : I u
        · have iv : ¬ I v := fun hv' => both ⟨iu,hv'⟩
          obtain ⟨b,hb⟩ := ((shape _ hv).resolve_left iv).1
          refine ⟨b, funext fun x => ?_⟩
          have ex := congrFun hb x
          change v (r b x) = false at ex
          simp [liftF,A,K,ex]
        · obtain ⟨b,hb⟩ := ((shape _ hu).resolve_left iu).1
          refine ⟨b, funext fun x => ?_⟩
          have ex := congrFun hb x
          change u (r b x) = false at ex
          simp [liftF,A,K,ex]
      obtain ⟨b,hzero⟩ := kz
      have next : ∀ f, more S (A u v) f → I f ∨ ∃ c, liftF (r b) f = K c := by
        intro f hf
        rcases hf with h0 | rfl | rfl
        · exact (shape f h0).imp_right (fun h0 => h0.2 b)
        · exact Or.inr ⟨false,hzero⟩
        · exact Or.inr ⟨true,congrArg N hzero⟩
      have hg : T b (liftF (r b) (A u v)) := hzero ▸ (good b).const false
      obtain ⟨q,hq,hbuild⟩ := saveOne (r b) I iand ineg tail (good b)
        (mapsFold (good b) (map b) hg) next depends (nc b)
      exact ⟨b,q,by omega,hbuild⟩

end FreeGateElim

namespace FreeGateInputs


open PEqualNP.Outside.L_meta_118233.FreeGateElim

abbrev Input (n : Nat) := Fin n → Bool
def lit {n} (i : Fin n) (s : Bool) (x : Input n) := if s then !(x i) else x i
def Base (n : Nat) (f : Fn (Input n)) : Prop := (∃ b, f = K b) ∨ ∃ i s, f = lit i s
theorem baseClosed (n : Nat) : Closed (Base n) := by
  refine ⟨fun b => Or.inl ⟨b,rfl⟩, ?_⟩
  intro f h
  rcases h with ⟨b,rfl⟩ | ⟨i,s,rfl⟩
  · exact Or.inl ⟨!b,rfl⟩
  · exact Or.inr ⟨i,!s,by funext x; cases s <;> simp [lit,N]⟩

abbrev put {n} (p : Fin n) (b : Bool) (x : Input n) := Function.update x p b
def indep {n} (p : Fin n) (f : Fn (Input n)) := ∀ x, f (put p false x) = f (put p true x)

theorem indepA {n} (p : Fin n) (u v : Fn (Input n)) (hu : indep p u) (hv : indep p v) :
    indep p (A u v) := fun x => congrArg₂ (· && ·) (hu x) (hv x)
theorem indepN {n} (p : Fin n) (u : Fn (Input n)) (hu : indep p u) : indep p (N u) :=
  fun x => congrArg (fun b => !b) (hu x)

theorem shapes {n} (p : Fin n) (f : Fn (Input n)) (hf : Base n f) :
    indep p f ∨ atom (put p) f := by
  rcases hf with ⟨b,rfl⟩ | ⟨i,s,rfl⟩
  · exact Or.inl (fun _ => rfl)
  · by_cases h : i = p
    · subst i
      right
      refine ⟨⟨s,?_⟩,fun b => ⟨if s then !b else b,?_⟩⟩
      · funext x; cases s <;> simp [liftF,lit,put,K]
      · funext x; cases s <;> simp [liftF,lit,put,K]
    · left
      intro x
      simp [lit,put,h]

theorem pinBase {n} (p : Fin n) (b) (f : Fn (Input n)) (hf : Base n f) :
    Base n (liftF (put p b) f) := by
  rcases hf with ⟨c,rfl⟩ | ⟨i,s,rfl⟩
  · exact Or.inl ⟨c,rfl⟩
  · by_cases h : i = p
    · subst i
      exact Or.inl ⟨if s then !b else b,by funext x; simp [liftF,lit,put,K]⟩
    · exact Or.inr ⟨i,s,by funext x; simp [liftF,lit,put,h]⟩

theorem keepOne {n k} {t : Fn (Input n)} (p : Fin n) (b : Bool) (h : Build (Base n) k t)
    (w : Input n) (hw : t (put p false w) ≠ t (put p true w))
    (x y : Input n) (hnc : t (put p b x) ≠ t (put p b y)) :
    ∃ q, q+1 ≤ k ∧ Build (Base n) q (liftF (put p b) t) := by
  apply saveOne (put p b) (indep p) (indepA p) (indepN p) h (baseClosed n) (pinBase p b)
  · exact fun f hf => (shapes p f hf).imp_right (fun a => a.2 b)
  · exact fun hi => hw (hi w)
  · intro c eq
    exact hnc ((congrFun eq x).trans (congrFun eq y).symm)

theorem keepTwo {n k} {t : Fn (Input n)} (p : Fin n) (h : Build (Base n) k t)
    (w : Input n) (hw : t (put p false w) ≠ t (put p true w))
    (x y : Input n) (hnc : ∀ b, t (put p b x) ≠ t (put p b y)) :
    ∃ b q, q+2 ≤ k ∧ Build (Base n) q (liftF (put p b) t) := by
  apply saveTwo (fun _ => Base n) (put p) (indep p) (indepA p) (indepN p) h
    (fun _ => baseClosed n) (pinBase p) (shapes p)
  · exact fun hi => hw (hi w)
  · intro b c eq
    exact hnc b ((congrFun eq x).trans (congrFun eq y).symm)

end FreeGateInputs

namespace FreeGateCircuit


open PEqualNP.CircuitLowerBounds PEqualNP.Outside.L_meta_118233.FreeGateElim PEqualNP.Outside.L_meta_118233.FreeGateInputs

def Allowed (gs : List Gate) := ∀ g ∈ gs,
  (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2
def wt (g : Gate) : Nat := match g.op with | .not => 0 | _ => 1
def count (gs : List Gate) : Nat := (gs.map wt).sum
theorem wt_le (g : Gate) : wt g ≤ 1 := by cases g with | mk op ins => cases op <;> simp [wt]
theorem cnt_le (gs : List Gate) : count gs ≤ gs.length := by
  induction gs with
  | nil => exact le_rfl
  | cons g gs ih =>
    have := wt_le g
    simp only [count,List.map_cons,List.sum_cons,List.length_cons] at *
    omega
theorem cnt_lt {gs : List Gate} (hn : ∃ g ∈ gs, g.op = GateOp.not) : count gs+1 ≤ gs.length := by
  induction gs with
  | nil => simp at hn
  | cons g gs ih =>
    obtain ⟨u,hu,eu⟩ := hn
    rcases List.mem_cons.mp hu with rfl | hu
    · have he : wt u = 0 := by simp [wt,eu]
      simpa [count,he] using cnt_le gs
    · have := ih ⟨u,hu,eu⟩
      have := wt_le g
      simp only [count,List.map_cons,List.sum_cons,List.length_cons] at *
      omega

def wire {α : Type} (w : List (Fn α)) (i : Nat) : Fn α := w[i]?.getD (K false)
def gateVal {α : Type} (g : Gate) (w : List (Fn α)) (x : α) : Bool :=
  g.op.eval (g.inputs.map fun i => wire w i x)
def grow {α : Type} (w : List (Fn α)) (g : Gate) := w ++ [gateVal g w]
def result {α : Type} (gs : List Gate) (w : List (Fn α)) (o : Nat) := wire (gs.foldl grow w) o

theorem avail {α : Type} {S : Fn α → Prop} {w : List (Fn α)} (good : Closed S)
    (hw : ∀ f ∈ w, S f) (i : Nat) : S (wire w i) := by
  unfold wire
  cases h : w[i]? with
  | none => exact good.const false
  | some v =>
    obtain ⟨hi,e⟩ := List.getElem?_eq_some_iff.mp h
    exact hw _ (e ▸ List.getElem_mem hi)

theorem gateChoice {α : Type} {S : Fn α → Prop} (good : Closed S)
    (w : List (Fn α)) (hw : ∀ f ∈ w, S f) (g : Gate)
    (hg : (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2) :
    S (gateVal g w) ∨ (wt g = 1 ∧ ∃ a b, S a ∧ S b ∧ more S (A a b) (gateVal g w)) := by
  have src := avail good hw
  obtain ⟨op,args⟩ := g
  obtain ⟨ops,le⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at ops
  change args.length ≤ 2 at le
  rcases ops with rfl | rfl | rfl
  · cases args with
    | nil => exact Or.inl (good.const true)
    | cons i rest =>
      cases rest with
      | nil =>
        left
        convert src i using 1
        funext x; simp [gateVal,GateOp.eval]
      | cons j tail =>
        cases tail with
        | nil =>
          right
          refine ⟨rfl,wire w i,wire w j,src i,src j,Or.inr (Or.inl ?_)⟩
          funext x; simp [gateVal,GateOp.eval,A]
        | cons j ts => simp at le
  · cases args with
    | nil => exact Or.inl (good.const false)
    | cons i rest =>
      cases rest with
      | nil =>
        left
        convert src i using 1
        funext x; simp [gateVal,GateOp.eval]
      | cons j tail =>
        cases tail with
        | nil =>
          right
          refine ⟨rfl,N (wire w i),N (wire w j),good.neg _ (src i),good.neg _ (src j),
            Or.inr (Or.inr ?_)⟩
          funext x; simp [gateVal,GateOp.eval,N,A]
        | cons j ts => simp at le
  · cases args with
    | nil => exact Or.inl (good.const true)
    | cons i is => exact Or.inl (good.neg _ (src i))

theorem convertGates {α : Type} (gs : List Gate) (o : Nat) (ok : Allowed gs)
    (w : List (Fn α)) (S : Fn α → Prop) (good : Closed S) (hw : ∀ f ∈ w, S f) :
    ∃ k, k ≤ count gs ∧ Build S k (result gs w o) := by
  induction gs generalizing w S with
  | nil => exact ⟨0,le_rfl,.done (avail good hw o)⟩
  | cons g gs ih =>
    have tail : Allowed gs := fun f hf => ok f (List.mem_cons_of_mem _ hf)
    have hg := gateChoice good w hw g (ok _ (List.mem_cons_self ..))
    rcases hg with keep | ⟨weight,a,b,ha,hb,inc⟩
    · have hw' : ∀ f ∈ grow w g, S f := by
        intro f hf
        rcases List.mem_append.mp hf with h | h
        · exact hw _ h
        · exact (List.mem_singleton.mp h) ▸ keep
      obtain ⟨k,hk,hh⟩ := ih tail (grow w g) S good hw'
      refine ⟨k,?_,hh⟩
      simpa only [count,List.map_cons,List.sum_cons] using hk.trans (Nat.le_add_left _ (wt g))
    · have hw' : ∀ f ∈ grow w g, more S (A a b) f := by
        intro f hf
        rcases List.mem_append.mp hf with h | h
        · exact Or.inl (hw _ h)
        · exact (List.mem_singleton.mp h) ▸ inc
      obtain ⟨k,hk,hh⟩ := ih tail (grow w g) _ (closedMore good _) hw'
      refine ⟨k+1,?_,.step ha hb hh⟩
      simp only [count,List.map_cons,List.sum_cons,weight] at *
      omega

theorem readMap {α : Type} (w : List (Fn α)) (i : Nat) (x : α) :
    (w.map fun f => f x).getD i false = wire w i x := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map,wire]
  cases w[i]? <;> rfl

theorem evalFold {α : Type} (gs : List Gate) (w : List (Fn α)) (x : α) :
    (gs.foldl grow w).map (fun f => f x) =
      gs.foldl (fun q g => q ++ [g.op.eval (g.inputs.map fun i => q.getD i false)])
        (w.map fun f => f x) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons,ih,grow,List.map_append,List.map_cons,List.map_nil,gateVal,readMap]

theorem root (n : Nat) (gs : List Gate) (o : Nat) (ok : Allowed gs) :
    ∃ k, k ≤ count gs ∧ Build (Base n) k (fun x : Input n => Circuit.eval ⟨gs,o⟩ (List.ofFn x)) := by
  let ws : List (Fn (Input n)) := List.ofFn (fun i : Fin n => fun x : Input n => x i)
  have hw : ∀ f ∈ ws, Base n f := by
    intro f hf
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
    exact Or.inr ⟨i,false,rfl⟩
  obtain ⟨k,hk,build⟩ := convertGates gs o ok ws (Base n) (baseClosed n) hw
  refine ⟨k,hk,?_⟩
  convert build using 1
  funext x
  change (gs.foldl _ (List.ofFn x)).getD o false = wire (gs.foldl grow ws) o x
  rw [← readMap,evalFold]
  have e : ws.map (fun f => f x) = List.ofFn x := by simp [ws,List.map_ofFn,Function.comp_def]
  rw [e]

end FreeGateCircuit

namespace FreeMajority


open PEqualNP.Outside.L_meta_118233.FreeGateElim PEqualNP.Outside.L_meta_118233.FreeGateInputs

abbrev Word := BitVec 8
def row (r : Fin 8) (i : Fin 3) : Bool := r.val.testBit i.val
def Rep (f : Fn (Input 3)) (w : Word) : Prop := ∀ r : Fin 8, w.getLsbD r.val = f (row r)
def maj (x : Input 3) : Bool := (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)
def sources : List Word := [0,255,170,85,204,51,240,15]

theorem unique {f : Fn (Input 3)} {a b : Word} (ha : Rep f a) (hb : Rep f b) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact (ha ⟨i,hi⟩).trans (hb ⟨i,hi⟩).symm

theorem repA {f g : Fn (Input 3)} {a b : Word} (ha : Rep f a) (hb : Rep g b) :
    Rep (A f g) (a &&& b) := by
  intro r
  simp only [BitVec.getLsbD_and,A,ha r,hb r]
theorem repN {f : Fn (Input 3)} {a : Word} (ha : Rep f a) : Rep (N f) (~~~a) := by
  intro r
  rw [BitVec.getLsbD_not,ha r]
  simp [N,r.isLt]

def products (p : List Word) : List Word :=
  (p.flatMap fun a => p.map fun b => a &&& b).eraseDups
theorem inProducts {p : List Word} {a b : Word} (ha : a ∈ p) (hb : b ∈ p) :
    a &&& b ∈ products p := by
  simp only [products,List.mem_eraseDups,List.mem_flatMap,List.mem_map]
  exact ⟨a,ha,b,hb,rfl⟩

def lastPair (goal : Word) (p : List Word) : Bool :=
  let q := p.filter (fun a => (goal &&& a) == goal)
  q.any (fun a => q.any (fun b => (a &&& b) == goal))

theorem lastPair_ok {p : List Word} {a b goal : Word} (ha : a ∈ p) (hb : b ∈ p)
    (eq : a &&& b = goal) : lastPair goal p = true := by
  subst goal
  have left : (a &&& b) &&& a = a &&& b := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and]
    cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
  have right : (a &&& b) &&& b = a &&& b := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and]
    cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
  simp only [lastPair,List.any_eq_true,List.mem_filter,beq_iff_eq]
  exact ⟨a,⟨ha,left⟩,b,⟨hb,right⟩,rfl⟩

def scan (goal : Word) : Nat → List Word → Bool
  | 0, p => p.contains goal
  | k+1, p => p.contains goal || if k = 0 then
      lastPair goal p || lastPair (~~~goal) p
    else (products p).any (fun g => scan goal k (g :: (~~~g) :: p))

theorem follow {k} (goal : Word) {p : List Word} {a b : Word} (ha : a ∈ p) (hb : b ∈ p)
    (h : scan goal k ((a &&& b) :: (~~~(a &&& b)) :: p) = true) :
    scan goal (k+1) p = true := by
  cases k with
  | zero =>
    have hm : goal ∈ ((a &&& b) :: (~~~(a &&& b)) :: p) := List.contains_iff_mem.mp h
    simp only [List.mem_cons] at hm
    change (p.contains goal || (lastPair goal p || lastPair (~~~goal) p)) = true
    simp only [Bool.or_eq_true,List.contains_iff_mem]
    rcases hm with rfl | rfl | hp
    · exact Or.inr (Or.inl (lastPair_ok ha hb rfl))
    · exact Or.inr (Or.inr (lastPair_ok ha hb (by simp)))
    · exact Or.inl hp
  | succ k =>
    change (p.contains goal || (products p).any
      (fun w => scan goal (k+1) (w :: (~~~w) :: p))) = true
    simp only [Bool.or_eq_true,List.any_eq_true]
    exact Or.inr ⟨_,inProducts ha hb,h⟩

theorem represented {S : Fn (Input 3) → Prop} {k t} (h : Build S k t) (goal : Word)
    (ht : Rep t goal) (p : List Word) (s : ∀ f, S f → ∃ a ∈ p, Rep f a) : scan goal k p = true := by
  induction h generalizing p with
  | done mem =>
    obtain ⟨a,ha,hrep⟩ := s _ mem
    exact List.contains_iff_mem.mpr ((unique hrep ht) ▸ ha)
  | @step S t u v k hu hv tail ih =>
    obtain ⟨a,ha,ra⟩ := s _ hu
    obtain ⟨b,hb,rb⟩ := s _ hv
    apply follow goal ha hb
    apply ih ht
    intro f hf
    rcases hf with mem | rfl | rfl
    · obtain ⟨w,hw,hr⟩ := s _ mem
      exact ⟨w,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw),hr⟩
    · exact ⟨_,List.mem_cons_self ..,repA ra rb⟩
    · exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_self ..),repN (repA ra rb)⟩

theorem initial (f : Fn (Input 3)) (hf : Base 3 f) : ∃ w ∈ sources, Rep f w := by
  rcases hf with ⟨b,rfl⟩ | ⟨i,s,rfl⟩
  · cases b
    · exact ⟨0,by decide,by intro r; exact (by decide : ∀ r : Fin 8, (0 : Word).getLsbD r.val = false) r⟩
    · exact ⟨255,by decide,by intro r; exact (by decide : ∀ r : Fin 8, (255 : Word).getLsbD r.val = true) r⟩
  · have h : ∀ j : Fin 3, ∀ b : Bool, ∃ w ∈ sources, ∀ r : Fin 8, w.getLsbD r.val = lit j b (row r) := by
      decide
    exact h i s

theorem tail0 : scan 232 2 ((0 : Word) :: (~~~(0 : Word)) :: sources) = false := by decide

theorem tail3 : scan 232 2 ((3 : Word) :: (~~~(3 : Word)) :: sources) = false := by decide

theorem tail5 : scan 232 2 ((5 : Word) :: (~~~(5 : Word)) :: sources) = false := by decide

theorem tail10 : scan 232 2 ((10 : Word) :: (~~~(10 : Word)) :: sources) = false := by decide

theorem tail12 : scan 232 2 ((12 : Word) :: (~~~(12 : Word)) :: sources) = false := by decide

theorem tail15 : scan 232 2 ((15 : Word) :: (~~~(15 : Word)) :: sources) = false := by decide

theorem tail17 : scan 232 2 ((17 : Word) :: (~~~(17 : Word)) :: sources) = false := by decide

theorem tail34 : scan 232 2 ((34 : Word) :: (~~~(34 : Word)) :: sources) = false := by decide

theorem tail48 : scan 232 2 ((48 : Word) :: (~~~(48 : Word)) :: sources) = false := by decide

theorem tail51 : scan 232 2 ((51 : Word) :: (~~~(51 : Word)) :: sources) = false := by decide

theorem tail68 : scan 232 2 ((68 : Word) :: (~~~(68 : Word)) :: sources) = false := by decide

theorem tail80 : scan 232 2 ((80 : Word) :: (~~~(80 : Word)) :: sources) = false := by decide

theorem tail85 : scan 232 2 ((85 : Word) :: (~~~(85 : Word)) :: sources) = false := by decide

theorem tail136 : scan 232 2 ((136 : Word) :: (~~~(136 : Word)) :: sources) = false := by decide

theorem tail160 : scan 232 2 ((160 : Word) :: (~~~(160 : Word)) :: sources) = false := by decide

theorem tail170 : scan 232 2 ((170 : Word) :: (~~~(170 : Word)) :: sources) = false := by decide

theorem tail192 : scan 232 2 ((192 : Word) :: (~~~(192 : Word)) :: sources) = false := by decide

theorem tail204 : scan 232 2 ((204 : Word) :: (~~~(204 : Word)) :: sources) = false := by decide

theorem tail240 : scan 232 2 ((240 : Word) :: (~~~(240 : Word)) :: sources) = false := by decide

theorem tail255 : scan 232 2 ((255 : Word) :: (~~~(255 : Word)) :: sources) = false := by decide

theorem checked3 : scan 232 3 sources = false := by
  change (sources.contains 232 || (products sources).any
    (fun g => scan 232 2 (g :: (~~~g) :: sources))) = false
  have no : sources.contains 232 = false := by decide
  simp only [no,Bool.false_or,List.any_eq_false]
  intro g hg
  have covers : (products sources).all (fun w => ([0,3,5,10,12,15,17,34,48,51,68,80,85,136,160,170,192,204,240,255] : List Word).contains w) = true := by decide
  have hcases := List.contains_iff_mem.mp (List.all_eq_true.mp covers g hg)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hcases
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun eq => Bool.noConfusion (eq.symm.trans tail0)
  · exact fun eq => Bool.noConfusion (eq.symm.trans tail3)
  · exact fun eq => Bool.noConfusion (eq.symm.trans tail5)
  · exact fun eq => Bool.noConfusion (eq.symm.trans tail10)
  · exact fun eq => Bool.noConfusion (eq.symm.trans tail12)
  · exact fun eq => Bool.noConfusion (eq.symm.trans tail15)
  · exact fun eq => Bool.noConfusion (eq.symm.trans tail17)
  · exact fun eq => Bool.noConfusion (eq.symm.trans tail34)
  · exact fun eq => Bool.noConfusion (eq.symm.trans tail48)
  · exact fun eq => Bool.noConfusion (eq.symm.trans tail51)
  · exact fun eq => Bool.noConfusion (eq.symm.trans tail68)
  · exact fun eq => Bool.noConfusion (eq.symm.trans tail80)
  · exact fun eq => Bool.noConfusion (eq.symm.trans tail85)
  · exact fun eq => Bool.noConfusion (eq.symm.trans tail136)
  · exact fun eq => Bool.noConfusion (eq.symm.trans tail160)
  · exact fun eq => Bool.noConfusion (eq.symm.trans tail170)
  · exact fun eq => Bool.noConfusion (eq.symm.trans tail192)
  · exact fun eq => Bool.noConfusion (eq.symm.trans tail204)
  · exact fun eq => Bool.noConfusion (eq.symm.trans tail240)
  · exact fun eq => Bool.noConfusion (eq.symm.trans tail255)

theorem lower (k) (h : Build (Base 3) k maj) : 4 ≤ k := by
  have r : Rep maj 232 := (by decide : ∀ i : Fin 8, (232 : Word).getLsbD i.val = maj (row i))
  have e := represented h 232 r sources initial
  by_contra! hsmall
  have allSmall : ∀ i : Fin 4, scan 232 i.val sources = false := by
    intro i
    fin_cases i
    · decide
    · decide
    · decide
    · exact checked3
  exact Bool.noConfusion (e.symm.trans (allSmall ⟨k,by omega⟩))

end FreeMajority

open PEqualNP.CircuitLowerBounds
open FreeGateElim FreeGateInputs FreeGateCircuit

def pick (m : Nat) (i : Fin 8) := m.testBit i.val
theorem all8 (P : Input 8 → Prop) (h : ∀ a b c d e f g h : Bool, P ![a,b,c,d,e,f,g,h]) :
    ∀ x, P x := by
  intro x
  have hx : x = ![x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7] := by funext i; fin_cases i <;> rfl
  rw [hx]
  exact h _ _ _ _ _ _ _ _
theorem all3 (P : Input 3 → Prop) (h : ∀ a b c : Bool, P ![a,b,c]) : ∀ x, P x := by
  intro x
  have eq : x = ![x 0,x 1,x 2] := by funext i; fin_cases i <;> rfl
  rw [eq]
  exact h _ _ _
def f0 (x : Input 8) := (x 0 && x 4) || (x 1 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 4 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 0 && x 7) || (x 1 && x 7) || (x 2 && x 7) || (x 3 && x 7) || (x 4 && x 7)
def f1 (x : Input 8) := (x 1 && x 4) || (x 1 && x 5) || (x 4 && x 5) || (x 2 && x 6) || (x 3 && x 6) || (x 1 && x 7) || (x 2 && x 7) || (x 3 && x 7) || (x 4 && x 7)
def f2 (x : Input 8) := (x 1 && x 4) || (x 1 && x 5) || (x 4 && x 5) || (x 3 && x 6) || (x 1 && x 7) || (x 3 && x 7) || (x 4 && x 7)
def f3 (x : Input 8) := (x 1 && x 4) || (x 3 && x 6) || (x 1 && x 7) || (x 3 && x 7) || (x 4 && x 7)
def f4 (x : Input 8) := (x 1 && x 4) || (x 1 && x 7) || (x 3 && x 7) || (x 4 && x 7)
def f5 (x : Input 8) := (x 3) || (x 1 && x 4) || (x 1 && x 7) || (x 4 && x 7)
def f6 (x : Input 8) := (x 1 && x 4) || (x 1 && x 7) || (x 4 && x 7)
def embedding (y : Input 3) : Input 8 := ![false,y 0,false,false,y 1,false,false,y 2]
theorem embedBase (f : Fn (Input 8)) (h : Base 8 f) : Base 3 (liftF embedding f) := by
  rcases h with ⟨b,rfl⟩ | ⟨i,s,rfl⟩
  · exact Or.inl ⟨b,rfl⟩
  · fin_cases i
    · exact Or.inl ⟨s,by cases s <;> rfl⟩
    · exact Or.inr ⟨0,s,rfl⟩
    · exact Or.inl ⟨s,by cases s <;> rfl⟩
    · exact Or.inl ⟨s,by cases s <;> rfl⟩
    · exact Or.inr ⟨1,s,rfl⟩
    · exact Or.inl ⟨s,by cases s <;> rfl⟩
    · exact Or.inl ⟨s,by cases s <;> rfl⟩
    · exact Or.inr ⟨2,s,rfl⟩
theorem tiny (k : Nat) (h : Build (Base 8) k f6) : 4 ≤ k := by
  have c := mapBuild embedding h embedBase
  have e : liftF embedding f6 = FreeMajority.maj := funext (all3 _ (by decide))
  exact FreeMajority.lower k (e ▸ c)

theorem lower (k : Nat) (h0 : Build (Base 8) k f0) : 10 ≤ k := by
  obtain ⟨n1,le1,h1⟩ := keepOne 0 false h0 (pick 16) (by decide) (pick 0) (pick 255) (by decide)
  have eq1 : liftF (put 0 false) f0 = f1 := funext (all8 _ (by decide))
  rw [eq1] at h1
  obtain ⟨n2,le2,h2⟩ := keepOne 2 false h1 (pick 64) (by decide) (pick 0) (pick 255) (by decide)
  have eq2 : liftF (put 2 false) f1 = f2 := funext (all8 _ (by decide))
  rw [eq2] at h2
  obtain ⟨n3,le3,h3⟩ := keepOne 5 false h2 (pick 2) (by decide) (pick 0) (pick 255) (by decide)
  have eq3 : liftF (put 5 false) f2 = f3 := funext (all8 _ (by decide))
  rw [eq3] at h3
  obtain ⟨b,v,le4,h4⟩ := keepTwo 6 h3 (pick 8) (by decide) (pick 0) (pick 255) (by decide)
  cases b
  · have eq : liftF (put 6 false) f3 = f4 := funext (all8 _ (by decide))
    rw [eq] at h4
    obtain ⟨z,le5,h5⟩ := keepOne 3 false h4 (pick 128) (by decide) (pick 0) (pick 255) (by decide)
    have last : liftF (put 3 false) f4 = f6 := funext (all8 _ (by decide))
    have := tiny z (last ▸ h5)
    omega
  · have eq : liftF (put 6 true) f3 = f5 := funext (all8 _ (by decide))
    rw [eq] at h4
    obtain ⟨z,le5,h5⟩ := keepOne 3 false h4 (pick 0) (by decide) (pick 0) (pick 255) (by decide)
    have last : liftF (put 3 false) f5 = f6 := funext (all8 _ (by decide))
    have := tiny z (last ▸ h5)
    omega
def target (x : Input 8) : Bool := decide (∃ i < ([0, 4, 1, 4, 0, 5, 1, 5, 4, 5, 0, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 4, 5, 0, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 4, 5, 0, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i + 1) 0) false = true)
theorem targetEq : target = f0 := funext (all8 _ (by decide))
def witness : List Gate := [⟨.or,[6,7]⟩, ⟨.or,[5,7]⟩, ⟨.or,[2,3]⟩, ⟨.or,[0,1]⟩, ⟨.or,[4,9]⟩, ⟨.or,[0,10]⟩, ⟨.and,[11,12]⟩, ⟨.and,[13,8]⟩, ⟨.and,[4,9]⟩, ⟨.or,[14,15]⟩, ⟨.or,[17,16]⟩]
theorem ok : ∀ g ∈ witness, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [witness,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ⟨Or.inl rfl, by decide⟩ | exact ⟨Or.inr rfl, by decide⟩
theorem outputs : ∀ x : Input 8, Circuit.eval ⟨witness,18⟩ (List.ofFn x) = f0 x := all8 _ (by decide)
end PEqualNP.Outside.L_meta_118233
open PEqualNP.Outside.L_meta_118233 PEqualNP.Outside.L_meta_118233.FreeGateCircuit in
theorem PEqualNP.Outside.L_meta_118233 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 0, 5, 1, 5, 4, 5, 0, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 4, 5, 0, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 4, 5, 0, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 0, 5, 1, 5, 4, 5, 0, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 4, 5, 0, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 4, 5, 0, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gs o hg _ he
  by_cases withNot : ∃ g ∈ gs, g.op = PEqualNP.CircuitLowerBounds.GateOp.not
  · obtain ⟨k,hk,hb⟩ := root 8 gs o hg
    have e : (fun x : Fin 8 → Bool => PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gs,o⟩ (List.ofFn x)) = f0 :=
      funext (fun x => (he x).trans (congrFun targetEq x))
    rw [e] at hb
    have hl := lower k hb
    have hc := cnt_lt withNot
    exact ⟨witness,18,ok,by change 11 ≤ gs.length; omega,
      fun x => (outputs x).trans (congrFun targetEq.symm x)⟩
  · refine ⟨gs,o,?_,le_rfl,he⟩
    intro g h
    obtain ⟨op,ar⟩ := hg g h
    rcases op with h₁ | h₂ | h₃
    · exact ⟨Or.inl h₁,ar⟩
    · exact ⟨Or.inr h₂,ar⟩
    · exact (withNot ⟨_,h,h₃⟩).elim
