import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_108266__k10_aux

namespace FreeAIG
abbrev Fn (α : Type*) := α → Bool
def neg {α} (f : Fn α) : Fn α := fun x => !(f x)
def meet {α} (a b : Fn α) : Fn α := fun x => a x && b x

inductive Avail {α : Type*} (S : Set (Fn α)) : Fn α → Prop where
  | src {f} : f∈S → Avail S f
  | const (b : Bool) : Avail S (fun _ => b)
  | neg {f} : Avail S f → Avail S (FreeAIG.neg f)

inductive Has {α : Type*} : Set (Fn α) → Nat → Fn α → Prop where
  | done {S k f} : Avail S f → Has S k f
  | step {S k a b f} : Avail S a → Avail S b → Has (insert (meet a b) S) k f → Has S (k+1) f

theorem Avail.lift {α : Type*} {S T : Set (Fn α)} (h : ∀g∈S,Avail T g) {f} (p : Avail S f) :
    Avail T f := by
  induction p with
  | src hs => exact h _ hs
  | const b => exact .const b
  | neg _ ih => exact .neg ih

theorem Avail.extend {α : Type*} {S : Set (Fn α)} {a f} (p : Avail S f) :
    Avail (insert a S) f := p.lift (fun _ hs=>.src (Set.mem_insert_of_mem _ hs))

theorem Avail.map {α β : Type*} {S : Set (Fn α)} {T : Set (Fn β)} (φ : β→α)
    (h : ∀g∈S,Avail T (g∘φ)) {f} (p : Avail S f) : Avail T (f∘φ) := by
  induction p with
  | src hs => exact h _ hs
  | const b => exact .const b
  | neg _ ih => exact .neg ih

theorem Has.map {α β : Type*} {S : Set (Fn α)} {T : Set (Fn β)} (φ : β→α)
    (h : ∀g∈S,Avail T (g∘φ)) {k f} (p : Has S k f) : Has T k (f∘φ) := by
  induction p generalizing T with
  | done hp => exact .done (hp.map φ h)
  | @step S k a b f ha hb _ ih =>
    apply Has.step (ha.map φ h) (hb.map φ h)
    apply ih
    rintro g (rfl|hg)
    · exact .src (Set.mem_insert _ _)
    · exact (h g hg).extend

def Inputs {n} : Set (Fn (Fin n→Bool)) := {g | ∃ i : Fin n,g=fun x=>x i}

theorem meetFalseR {α} (a : Fn α) : meet a (fun _=>false)=(fun _=>false) := by funext x;simp [meet]
theorem meetTrueR {α} (a : Fn α) : meet a (fun _=>true)=a := by funext x;simp [meet]
theorem meetFalseL {α} (b : Fn α) : meet (fun _=>false) b=(fun _=>false) := by funext x;simp [meet]
theorem meetTrueL {α} (b : Fn α) : meet (fun _=>true) b=b := by funext x;simp [meet]

def Restricted {α} (φ : α→α) (f : Fn α) := f∘φ=f ∨ ∃ b : Bool, f∘φ=fun _=>b

theorem Avail.restricted {α : Type*} {φ : α→α} {S : Set (Fn α)}
    (h : ∀g∈S,Restricted φ g) {f} (p : Avail S f) : Restricted φ f := by
  induction p with
  | src hs => exact h _ hs
  | const b => exact Or.inl rfl
  | @neg g _ ih =>
    rcases ih with eq|⟨b,eq⟩
    · exact Or.inl (congrArg FreeAIG.neg eq)
    · exact Or.inr ⟨!b,congrArg FreeAIG.neg eq⟩

theorem Has.save {α : Type*} {S T : Set (Fn α)} (φ : α→α) (mapS : ∀g∈S,Avail T (g∘φ))
    (good : ∀g∈S,Restricted φ g) {k f} (p : Has S k f) (hn : ¬Restricted φ f) :
    ∃ t, t+1≤k ∧ Has T t (f∘φ) := by
  induction p generalizing T with
  | done hp => exact (hn (hp.restricted good)).elim
  | @step S k a b f ha hb tail ih =>
    have ma := ha.map φ mapS
    have mb := hb.map φ mapS
    have finish (cheap : Avail T ((meet a b)∘φ)) : ∃ t, t+1≤k+1 ∧ Has T t (f∘φ) := by
      refine ⟨k,le_rfl,tail.map φ ?_⟩
      rintro g (rfl|hg)
      · exact cheap
      · exact mapS g hg
    rcases ha.restricted good with ea|⟨ba,ea⟩
    · rcases hb.restricted good with eb|⟨bb,eb⟩
      · have join : (meet a b)∘φ=meet a b := congrArg₂ meet ea eb
        obtain ⟨t,ht,sm⟩ := ih (T:=insert (meet (a∘φ) (b∘φ)) T) (by
          rintro g (rfl|hg)
          · exact .src (Set.mem_insert _ _)
          · exact (mapS g hg).extend) (by
          rintro g (rfl|hg)
          · exact Or.inl join
          · exact good g hg) hn
        exact ⟨t+1,by omega,.step ma mb sm⟩
      · apply finish
        change Avail T (meet (a∘φ) (b∘φ))
        rw [eb]
        cases bb
        · rw [meetFalseR];exact .const false
        · rw [meetTrueR];exact ma
    · apply finish
      change Avail T (meet (a∘φ) (b∘φ))
      rw [ea]
      cases ba
      · rw [meetFalseL];exact .const false
      · rw [meetTrueL];exact mb

theorem fixSave {n} (f : Fn (Fin n→Bool)) (i : Fin n) (b : Bool)
    (dep : ∃ x, f (Function.update x i b) ≠ f x)
    (nc : ∃ x x', f (Function.update x i b) ≠ f (Function.update x' i b))
    {k} (p : Has Inputs k f) :
    ∃ t, t+1≤k ∧ Has Inputs t (fun x=>f (Function.update x i b)) := by
  let φ : (Fin n→Bool)→(Fin n→Bool) := fun x=>Function.update x i b
  have other {j : Fin n} (ne : j≠i) : ((fun x : Fin n→Bool=>x j)∘φ)=(fun x=>x j) := by
    funext x;simp [φ,ne]
  have same : ((fun x : Fin n→Bool=>x i)∘φ)=(fun _=>b) := by funext x;simp [φ]
  apply p.save φ
  · rintro g ⟨j,rfl⟩
    by_cases e : j=i
    · subst j;rw [same];exact .const b
    · rw [other e];exact .src ⟨j,rfl⟩
  · rintro g ⟨j,rfl⟩
    by_cases e : j=i
    · subst j; exact Or.inr ⟨b,same⟩
    · exact Or.inl (other e)
  · rintro (eq|⟨v,eq⟩)
    · obtain ⟨x,h⟩ := dep
      exact h (congrFun eq x)
    · obtain ⟨x,x',h⟩ := nc
      exact h ((congrFun eq x).trans (congrFun eq x').symm)

def PinPattern {α : Type*} (φ : Bool→α→α) (g : Fn α) : Prop :=
  (∀ b,g∘φ b=g) ∨ ∃ q : Bool,∀ b,g∘φ b=(fun _=>decide (b≠q))

theorem PinPattern.restrict {α : Type*} {φ : Bool→α→α} {g : Fn α}
    (h : PinPattern φ g) (b : Bool) : Restricted (φ b) g := by
  rcases h with same|⟨q,eq⟩
  · exact .inl (same b)
  · exact .inr ⟨_,eq b⟩

theorem Avail.pattern {α : Type*} {φ : Bool→α→α} {S : Set (Fn α)} {g : Fn α}
    (h : ∀ f∈S,PinPattern φ f) (a : Avail S g) : PinPattern φ g := by
  induction a with
  | src hs=>exact h _ hs
  | const v=>exact .inl (fun _=>rfl)
  | @neg f orig ih=>
    rcases ih with same|⟨q,eq⟩
    · exact .inl (fun b=>congrArg FreeAIG.neg (same b))
    · refine .inr ⟨!q,?_⟩
      intro v
      have z:=congrArg FreeAIG.neg (eq v)
      cases q <;> cases v <;> exact z

theorem Has.saveTwo {α : Type*} {S : Set (Fn α)} {k : Nat} {f : Fn α}
    (p : Has S k f) (φ : Bool→α→α) {T : Bool→Set (Fn α)}
    (maps : ∀ v g,g∈S → Avail (T v) (g∘φ v))
    (shapes : ∀g∈S,PinPattern φ g) (nontrivial : ∀v,¬Restricted (φ v) f) :
    ∃ v t,t+2≤k ∧ Has (T v) t (f∘φ v) := by
  induction p generalizing T with
  | done last=>exact (nontrivial false ((last.pattern shapes).restrict false)).elim
  | @step S k a b f ha hb tail ih=>
    have finish (v : Bool) (dead : (meet a b)∘φ v=(fun _=>false)) :
        ∃ v t,t+2≤k+1 ∧ Has (T v) t (f∘φ v) := by
      obtain ⟨q,sz,net⟩:=tail.save (T:=T v) (φ v) (by
        rintro g (rfl|m)
        · rw [dead];exact .const false
        · exact maps _ _ m) (by
        rintro g (rfl|m)
        · exact .inr ⟨false,dead⟩
        · exact (shapes _ m).restrict v) (nontrivial v)
      exact ⟨v,q,by omega,net⟩
    rcases ha.pattern shapes with sa|⟨v,eq⟩
    · rcases hb.pattern shapes with sb|⟨v,eq⟩
      · obtain ⟨v,q,sz,net⟩:=ih (T:=fun v=>insert (meet (a∘φ v) (b∘φ v)) (T v))
          (by intro v g m;rcases m with rfl|m
              · exact .src (Set.mem_insert _ _)
              · exact (maps _ _ m).extend)
          (by rintro g (rfl|m)
              · exact .inl (fun v=>congrArg₂ meet (sa v) (sb v))
              · exact shapes _ m) nontrivial
        exact ⟨v,q+1,by omega,.step (ha.map _ (maps v)) (hb.map _ (maps v)) net⟩
      · apply finish v
        change meet (a∘φ v) (b∘φ v) = _
        rw [eq v];simp [meetFalseR]
    · apply finish v
      change meet (a∘φ v) (b∘φ v) = _
      rw [eq v];simp [meetFalseL]

theorem pinTwo {n} (f : Fn (Fin n→Bool)) (i : Fin n)
    (dep : ∀b,∃ x, f (Function.update x i b) ≠ f x)
    (nc : ∀b,∃ x y,f (Function.update x i b) ≠ f (Function.update y i b))
    {k} (p : Has Inputs k f) :
    ∃ b t,t+2≤k ∧ Has Inputs t (fun x=>f (Function.update x i b)) := by
  let φ := fun (b : Bool) (x : Fin n→Bool)=>Function.update x i b
  have own (b : Bool) : ((fun x : Fin n→Bool=>x i)∘φ b)=(fun _=>b) := by funext x;simp [φ]
  have other (j : Fin n) (h : j≠i) (b : Bool) : ((fun x : Fin n→Bool=>x j)∘φ b)=(fun x=>x j) := by
    funext x;simp [φ,h]
  apply p.saveTwo (T:=fun _=>Inputs) φ
  · rintro b _ ⟨j,rfl⟩
    by_cases e:j=i
    · subst j;rw [own];exact .const b
    · rw [other j e];exact .src ⟨j,rfl⟩
  · rintro g ⟨j,rfl⟩
    by_cases e:j=i
    · subst j
      exact .inr ⟨false,fun b=>by cases b <;> exact own _⟩
    · exact .inl (other j e)
  · intro b
    rintro (same|⟨v,eq⟩)
    · obtain ⟨x,h⟩:=dep b
      exact h (congrFun same x)
    · obtain ⟨x,y,h⟩:=nc b
      exact h ((congrFun eq x).trans (congrFun eq y).symm)

variable {n : Nat}

def cofactorAt (f : Fn (Fin (n + 1) → Bool)) (i : Fin (n + 1)) (b : Bool) :
    Fn (Fin n → Bool) :=
  fun x => f (i.insertNth (α := fun _ => Bool) b x)

variable {f : Fn (Fin (n + 1) → Bool)} {i : Fin (n + 1)} {b : Bool} {k m : Nat}

theorem Has.cofactorAt (h : Has Inputs k f) (i : Fin (n + 1)) (b : Bool) :
    Has Inputs k (cofactorAt f i b) := by
  apply h.map (i.insertNth (α := fun _ => Bool) b)
  rintro _ ⟨j, rfl⟩
  refine Fin.succAboveCases i ?_ (fun a => ?_) j
  · simpa [Function.comp_def] using (Avail.const (S := Inputs) b)
  · simpa [Function.comp_def] using
      (Avail.src (S := Inputs) (show (fun x : Fin n → Bool => x a) ∈ Inputs from ⟨a, rfl⟩))

private theorem canChange (dep : ∃ x, cofactorAt f i false x ≠ cofactorAt f i true x)
    (b : Bool) : ∃ x, f (Function.update x i b) ≠ f x := by
  obtain ⟨x, hx⟩ := dep
  refine ⟨i.insertNth (α := fun _ => Bool) (!b) x, ?_⟩
  cases b
  · simpa only [FreeAIG.cofactorAt, Bool.not_false, Fin.update_insertNth] using hx
  · simpa only [FreeAIG.cofactorAt, Bool.not_true, Fin.update_insertNth] using Ne.symm hx

private theorem canVary (nc : ∃ x y, cofactorAt f i b x ≠ cofactorAt f i b y) :
    ∃ x y, f (Function.update x i b) ≠ f (Function.update y i b) := by
  obtain ⟨x, y, h⟩ := nc
  exact ⟨i.insertNth (α := fun _ => Bool) b x, i.insertNth (α := fun _ => Bool) b y,
    by simpa only [FreeAIG.cofactorAt, Fin.update_insertNth] using h⟩

private theorem shrink {q : Nat} (h : Has Inputs q (fun x => f (Function.update x i b))) :
    Has Inputs q (cofactorAt f i b) := by
  have eq : cofactorAt (fun x => f (Function.update x i b)) i b = cofactorAt f i b := by
    funext x
    exact congrArg f (Fin.update_insertNth (α := fun _ => Bool) i b b x)
  exact eq ▸ h.cofactorAt i b

theorem saveOneCofactor (dep : ∃ x, cofactorAt f i false x ≠ cofactorAt f i true x)
    (nc : ∃ x y, cofactorAt f i b x ≠ cofactorAt f i b y) (h : Has Inputs k f) :
    ∃ q, q + 1 ≤ k ∧ Has Inputs q (cofactorAt f i b) := by
  obtain ⟨q, hq, net⟩ := fixSave f i b (canChange dep b) (canVary nc) h
  exact ⟨q, hq, shrink net⟩

theorem saveTwoCofactors (dep : ∃ x, cofactorAt f i false x ≠ cofactorAt f i true x)
    (nc : ∀ v, ∃ x y, cofactorAt f i v x ≠ cofactorAt f i v y) (h : Has Inputs k f) :
    ∃ v q, q + 2 ≤ k ∧ Has Inputs q (cofactorAt f i v) := by
  obtain ⟨v, q, hq, net⟩ := pinTwo f i (canChange dep) (fun v => canVary (nc v)) h
  exact ⟨v, q, hq, shrink net⟩

private theorem variesOfPositiveLower {g : Fn (Fin n → Bool)} (positive : 0 < m)
    (lower : ∀ {q}, Has Inputs q g → m ≤ q) : ∃ x y, g x ≠ g y := by
  classical
  by_contra! h
  let zero : Fin n → Bool := fun _ => false
  have eq : g = fun _ => g zero := funext (fun x => h x zero)
  have trivial : Has Inputs 0 g := by
    conv => arg 3; rw [eq]
    exact .done (.const _)
  exact (Nat.not_le_of_gt positive) (lower trivial)

theorem oneCofactorLower (positive : 0 < m)
    (dep : ∃ x, cofactorAt f i false x ≠ cofactorAt f i true x)
    (lower : ∀ {q}, Has Inputs q (cofactorAt f i b) → m ≤ q)
    (h : Has Inputs k f) : m + 1 ≤ k := by
  obtain ⟨q, hq, net⟩ := saveOneCofactor dep (variesOfPositiveLower positive lower) h
  exact le_trans (Nat.add_le_add_right (lower net) 1) hq

theorem twoCofactorsLower (positive : 0 < m)
    (dep : ∃ x, cofactorAt f i false x ≠ cofactorAt f i true x)
    (lower : ∀ v {q}, Has Inputs q (cofactorAt f i v) → m ≤ q)
    (h : Has Inputs k f) : m + 2 ≤ k := by
  obtain ⟨v, q, hq, net⟩ := saveTwoCofactors dep (fun v => variesOfPositiveLower positive (lower v)) h
  exact le_trans (Nat.add_le_add_right (lower v net) 2) hq

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def price : GateOp → Nat | .not => 0 | _ => 1
def binaryCount : List Gate → Nat
  | [] => 0
  | g::gs => price g.op + binaryCount gs

theorem leLength (gs : List Gate) : binaryCount gs ≤ gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases h:g.op <;> simp [binaryCount,h,price] <;> omega

theorem notDiscount {gs : List Gate} (h : ∃ g∈gs,g.op=.not) : binaryCount gs+1≤gs.length := by
  induction gs with
  | nil => simp at h
  | cons g gs ih =>
    obtain ⟨u,hu,op⟩ := h
    rcases List.mem_cons.mp hu with rfl|hg
    · simpa [binaryCount,op,price] using leLength gs
    · have hlt := ih ⟨u,hg,op⟩
      cases h:g.op <;> simp [binaryCount,h,price] <;> omega

theorem Has.bump {α : Type*} {S : Set (Fn α)} {k f} (p : Has S k f) : Has S (k+1) f := by
  induction p with
  | done h => exact .done h
  | step a b _ ih => exact .step a b ih

def applied {α} (g : Gate) (state : List (Fn α)) : Fn α := fun x =>
  g.op.eval (g.inputs.map (fun i => (state.getD i (fun _=>false)) x))
def run {α} (gs : List Gate) (state : List (Fn α)) : List (Fn α) :=
  gs.foldl (fun s g=>s++[applied g s]) state

theorem availGet {α : Type*} {S : Set (Fn α)} {st : List (Fn α)} (hs : ∀f∈st,Avail S f)
    (i : Nat) : Avail S (st.getD i (fun _=>false)) := by
  by_cases h : i<st.length
  · rw [List.getD_eq_getElem _ _ h]; exact hs _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (by omega)]; exact .const false

theorem Has.same {α : Type*} {S T : Set (Fn α)} {k f} (p : Has S k f) (h : ∀g∈S,Avail T g) :
    Has T k f := p.map id h

theorem gateCost {α : Type*} {S : Set (Fn α)} (g : Gate) (st : List (Fn α))
    (old : ∀f∈st,Avail S f)
    (legal : (g.op=.and ∨ g.op=.or ∨ g.op=.not) ∧ g.inputs.length≤2)
    {f k} (tail : ∀ T : Set (Fn α), (∀ a∈st,Avail T a) → Avail T (applied g st) → Has T k f) :
    Has S (price g.op + k) f := by
  have base (A : Avail S (applied g st)) : Has S k f := tail S old A
  have ext (a : Fn α) : ∀u∈st,Avail (insert a S) u := fun u hu=>(old u hu).extend
  obtain ⟨op,len⟩ := legal
  cases g with | mk opg ins =>
  change opg=.and ∨ opg=.or ∨ opg=.not at op
  change ins.length≤2 at len
  match ins,len with
  | [],_ =>
    have free := base (Avail.const (opg.eval []))
    rcases op with rfl|rfl|rfl <;> simp [price,Nat.add_comm] <;> first | exact free.bump | exact free
  | [i],_ =>
    let a := st.getD i (fun _=>false)
    have ha : Avail S a := availGet old i
    rcases op with rfl|rfl|rfl
    · have e : applied ⟨.and,[i]⟩ st=a := by funext x;simp [applied,a,GateOp.eval]
      simpa [price,Nat.add_comm] using (base (e ▸ ha)).bump
    · have e : applied ⟨.or,[i]⟩ st=a := by funext x;simp [applied,a,GateOp.eval]
      simpa [price,Nat.add_comm] using (base (e ▸ ha)).bump
    · simpa [price] using base ha.neg
  | [i,j],_ =>
    let a := st.getD i (fun _=>false)
    let b := st.getD j (fun _=>false)
    have ha : Avail S a := availGet old i
    have hb : Avail S b := availGet old j
    rcases op with rfl|rfl|rfl
    · have e : applied ⟨.and,[i,j]⟩ st=meet a b := by funext x;simp [applied,a,b,meet,GateOp.eval]
      have h := tail (insert (meet a b) S) (ext _) (e ▸ Avail.src (Set.mem_insert _ _))
      simpa [price,Nat.add_comm] using Has.step ha hb h
    · have e : applied ⟨.or,[i,j]⟩ st=neg (meet (neg a) (neg b)) := by
        funext x;simp [applied,a,b,meet,neg,GateOp.eval]
      have h := tail (insert (meet (neg a) (neg b)) S) (ext _)
        (e ▸ (Avail.src (Set.mem_insert _ _)).neg)
      simpa [price,Nat.add_comm] using Has.step ha.neg hb.neg h
    · simpa [price] using base ha.neg

theorem listAIG {α : Type*} (gs : List Gate) (legal : ∀g∈gs,
    (g.op=.and ∨ g.op=.or ∨ g.op=.not) ∧ g.inputs.length≤2)
    (st : List (Fn α)) (S : Set (Fn α)) (old : ∀f∈st,Avail S f) (o) :
    Has S (binaryCount gs) ((run gs st).getD o (fun _=>false)) := by
  induction gs generalizing st S with
  | nil => exact .done (availGet old o)
  | cons g gs ih =>
    apply gateCost g st old (legal g (by simp))
    intro T prev h
    apply ih (fun u hu=>legal u (by simp [hu])) (st++[applied g st]) T
    intro u hu
    rcases List.mem_append.mp hu with u0|u1
    · exact prev u u0
    · have eq := List.mem_singleton.mp u1;exact eq ▸ h

theorem mapRun {α} (gs : List Gate) (st : List (Fn α)) (x : α) :
    (run gs st).map (fun a=>a x) =
    gs.foldl (fun s g=>s++[g.op.eval (g.inputs.map (fun j=>s.getD j false))]) (st.map (fun a=>a x)) := by
  induction gs generalizing st with
  | nil => rfl
  | cons g gs ih =>
    simp only [run,List.foldl_cons] at ih ⊢
    rw [ih]
    congr 1
    simp only [List.map_append,List.map_cons,List.map_nil,List.append_cancel_left_eq]
    congr 2
    unfold applied
    congr 1
    apply List.map_congr_left
    intro i _
    exact (List.getD_map st (fun _=>false) (n:=i) (fun a : Fn α=>a x)).symm

theorem circuitAIG {n} (C : Circuit) (legal : ∀g∈C.gates,
    (g.op=.and ∨ g.op=.or ∨ g.op=.not) ∧ g.inputs.length≤2) :
    Has Inputs (binaryCount C.gates) (fun x : Fin n→Bool=>C.eval (List.ofFn x)) := by
  let st : List (Fn (Fin n→Bool)) := List.ofFn (fun i x=>x i)
  have h := listAIG C.gates legal st Inputs (by
    intro f hf
    obtain ⟨i,eq⟩ := List.mem_ofFn.mp hf
    exact .src ⟨i,eq.symm⟩) C.output
  convert h using 1
  funext x
  have hst : st.map (fun a=>a x)=List.ofFn x := by simp [st,List.map_ofFn,Function.comp_def]
  have eq := mapRun C.gates st x
  rw [hst] at eq
  change (C.wires (List.ofFn x)).getD C.output false=_
  rw [show C.wires (List.ofFn x)=(run C.gates st).map (fun a=>a x) from eq.symm]
  exact List.getD_map _ (fun _=>false) (n:=C.output) (fun a : Fn (Fin n→Bool)=>a x)

end FreeAIG
namespace Monotone
open PEqualNP.CircuitLowerBounds

def wf (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem getD_snoc_lt (L : List Bool) (a : Bool) (w : ℕ) (h : w < L.length) :
    (L ++ [a]).getD w false = L.getD w false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc_eq (L : List Bool) (a : Bool) : (L ++ [a]).getD L.length false = a := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_snoc_gt (L : List Bool) (a : Bool) (w : ℕ) (h : L.length < w) :
    (L ++ [a]).getD w false = false := by
  rw [List.getD_eq_default]; simp; omega

theorem eval_mono (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (ins : List ℕ)
    (U V : List Bool) (h : ∀ i, U.getD i false = true → V.getD i false = true) :
    op.eval (ins.map fun i => U.getD i false) = true →
    op.eval (ins.map fun i => V.getD i false) = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp, id]
    exact fun hall i hi => h i (hall i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp, id]
    exact fun ⟨i, hi, hv⟩ => ⟨i, hi, h i hv⟩

theorem ofFn_mono (n : ℕ) (x y : Fin n → Bool) (hxy : ∀ v : Fin n, x v = true → y v = true)
    (w : ℕ) : (List.ofFn x).getD w false = true → (List.ofFn y).getD w false = true := by
  by_cases hw : w < n
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hw, dite_true, Option.getD_some]
    exact hxy ⟨w, hw⟩
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    simp

theorem mono2 (gs : List Gate)
    (hleg : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) :
    ∀ U V : List Bool, U.length = V.length →
      (∀ i, U.getD i false = true → V.getD i false = true) →
      ∀ i, (wf gs U).getD i false = true → (wf gs V).getD i false = true := by
  induction gs with
  | nil => intro U V _ h i; exact h i
  | cons g gs ih =>
    intro U V hlen h i
    have hg := (hleg g (by simp)).1
    have := ih (fun g' hg' => hleg g' (by simp [hg']))
      (U ++ [g.op.eval (g.inputs.map fun i => U.getD i false)])
      (V ++ [g.op.eval (g.inputs.map fun i => V.getD i false)]) (by simp [hlen]) (by
        intro t
        rcases Nat.lt_trichotomy t U.length with ht | ht | ht
        · rw [getD_snoc_lt _ _ _ ht, getD_snoc_lt _ _ _ (by omega)]; exact h t
        · subst ht
          rw [getD_snoc_eq]
          have e2 := getD_snoc_eq V (g.op.eval (g.inputs.map fun i => V.getD i false))
          rw [← hlen] at e2
          rw [e2]
          exact eval_mono g.op hg g.inputs U V h
        · rw [getD_snoc_gt _ _ _ ht]; intro hf; exact absurd hf (by simp)) i
    simpa [wf] using this

end Monotone

open FreeAIG
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev Word := BitVec 8
def testAt (m : Nat) : Fin 3 → Bool := fun i => m.testBit i.val

def codeAux (g : (Fin 3 → Bool) → Bool) : Nat → Word
  | 0 => 0#8
  | k + 1 => if g (testAt k) then codeAux g k ||| (1#8 <<< k) else codeAux g k

def code (g : (Fin 3 → Bool) → Bool) : Word := codeAux g 8

lemma codeAux_getLsbD (g : (Fin 3 → Bool) → Bool) (n m : Nat) (hm : m < 8) :
    (codeAux g n).getLsbD m = if m < n then g (testAt m) else false := by
  induction n with
  | zero => simp [codeAux]
  | succ k ih =>
    unfold codeAux
    by_cases hg : g (testAt k) = true
    · rw [ite_eq_left_iff.mpr (fun h => absurd hg h), BitVec.getLsbD_or, ih]
      by_cases hmk : m < k
      · have hmk1 : m < k + 1 := by omega
        simp [hmk, hmk1, hm]
      · by_cases heq : m = k
        · subst heq; simp [hm, hg]
        · have hmk1 : ¬(m < k + 1) := by omega
          simp [hmk, hmk1, hm]; omega
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hg), ih]
      by_cases hmk : m < k
      · have hmk1 : m < k + 1 := by omega
        simp [hmk, hmk1]
      · by_cases heq : m = k
        · subst heq; simp [hg]
        · have hmk1 : ¬(m < k + 1) := by omega
          simp [hmk, hmk1]

lemma code_getLsbD (g : (Fin 3 → Bool) → Bool) (m : Nat) (hm : m < 8) :
    (code g).getLsbD m = g (testAt m) := by
  unfold code
  rw [codeAux_getLsbD g 8 m hm, ite_eq_left_iff.mpr (fun h => absurd hm h)]

theorem codeNeg (f : Fn (Fin 3 → Bool)) : code (neg f) = ~~~(code f) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_not, code_getLsbD (neg f) i hi, code_getLsbD f i hi]
  simp [hi, neg]

theorem codeMeet (a b : Fn (Fin 3 → Bool)) : code (meet a b) = code a &&& code b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [code_getLsbD _ i hi, BitVec.getLsbD_and, meet]

def polarityClosed (ws : List Word) : Prop := ∀ w ∈ ws, ~~~w ∈ ws
def represents (S : Set (Fn (Fin 3 → Bool))) (ws : List Word) : Prop :=
  ∀ f ∈ S, code f ∈ ws

theorem closedCons (w : Word) {ws : List Word} (hc : polarityClosed ws) :
    polarityClosed (w :: (~~~w) :: ws) := by
  intro v hv
  simp only [List.mem_cons] at hv ⊢
  rcases hv with rfl | rfl | hv
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (by simp)
  · exact Or.inr (Or.inr (hc _ hv))

theorem codeAvail {S : Set (Fn (Fin 3 → Bool))} {f} {ws : List Word}
    (hs : represents S ws) (hc : polarityClosed ws) (hz : (0 : Word) ∈ ws)
    (h : Avail S f) : code f ∈ ws := by
  induction h with
  | src h => exact hs _ h
  | const b =>
    cases b
    · exact hz
    · exact hc 0 hz
  | neg _ ih => rw [codeNeg]; exact hc _ ih

def canBuild (goal : Word) : Nat → List Word → Bool
  | 0, ws => ws.contains goal
  | k+1, ws => canBuild goal k ws || ws.any (fun a => ws.any (fun b =>
      let z := a &&& b
      if z ∈ ws then false else canBuild goal k (z :: (~~~z) :: ws)))

theorem canBuildMem {w : Word} {ws : List Word} (hm : w ∈ ws) (k : Nat) :
    canBuild w k ws = true := by
  induction k with
  | zero => simpa [canBuild] using hm
  | succ k ih => simp [canBuild, ih]

theorem canBuildComplete {k} {S : Set (Fn (Fin 3 → Bool))} {f} (h : Has S k f)
    (ws : List Word) (hs : represents S ws) (hc : polarityClosed ws) (hz : (0 : Word) ∈ ws) :
    canBuild (code f) k ws = true := by
  induction h generalizing ws with
  | done hp => exact canBuildMem (codeAvail hs hc hz hp) _
  | @step S k a b f ha hb _ ih =>
    let z := code a &&& code b
    have hmeet : code (meet a b) = z := codeMeet a b
    simp only [canBuild, Bool.or_eq_true, List.any_eq_true]
    by_cases hin : z ∈ ws
    · left
      apply ih ws _ hc hz
      intro f hf
      rcases Set.mem_insert_iff.mp hf with rfl | hf
      · simpa only [hmeet] using hin
      · exact hs _ hf
    · right
      refine ⟨code a, codeAvail hs hc hz ha, code b, codeAvail hs hc hz hb, ?_⟩
      change (if z ∈ ws then false else canBuild (code f) k (z :: ~~~z :: ws)) = true
      rw [if_neg hin]
      apply ih _ _ (closedCons _ hc) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
      intro u hu
      rcases Set.mem_insert_iff.mp hu with rfl | hu
      · simp [hmeet]
      · simp [hs _ hu]

def initialWords : List Word := [0,255,170,85,204,51,240,15]

theorem initialRep : represents Inputs initialWords := by
  rintro f ⟨i,rfl⟩
  have h : ∀ j : Fin 3, code (fun x => x j) ∈ initialWords := by decide +kernel
  exact h i

theorem initialClosed : polarityClosed initialWords := by
  unfold polarityClosed
  decide +kernel

theorem noThree {f : Fn (Fin 3 → Bool)} (test : canBuild (code f) 3 initialWords = false)
    {q} (h : Has Inputs q f) : 4 ≤ q := by
  by_contra! small
  have grow : ∀ (a b : ℕ), a ≤ b → Has Inputs a f → Has Inputs b f := by
    intro a b hab ha
    induction hab with
    | refl => exact ha
    | step _ ih => exact Has.bump ih
  have hh := canBuildComplete (grow q 3 (by omega) h) initialWords initialRep initialClosed (by decide)
  rw [test] at hh
  contradiction

theorem noBelow {f : Fn (Fin 3 → Bool)} (k : Nat) (test : canBuild (code f) k initialWords = false)
    {q} (h : Has Inputs q f) : k + 1 ≤ q := by
  by_contra! small
  have grow : ∀ (a b : ℕ), a ≤ b → Has Inputs a f → Has Inputs b f := by
    intro a b hab ha
    induction hab with
    | refl => exact ha
    | step _ ih => exact Has.bump ih
  have hh := canBuildComplete (grow q k (by omega) h) initialWords initialRep initialClosed (by decide)
  rw [test] at hh
  contradiction

def target (x : Fin 7 → Bool) : Bool := (340282365574040357926141720754397380608 : ℕ).testBit (tableIndex x)

def cut_1 : (Fin 6 → Bool) → Bool := cofactorAt target (0 : Fin 7) false
def cut_2_0 : (Fin 5 → Bool) → Bool := cofactorAt cut_1 (0 : Fin 6) false
def cut_3_0 : (Fin 4 → Bool) → Bool := cofactorAt cut_2_0 (0 : Fin 5) false
def cut_4 : (Fin 3 → Bool) → Bool := cofactorAt cut_3_0 (0 : Fin 4) true
def cut_5_1 : (Fin 4 → Bool) → Bool := cofactorAt cut_2_0 (0 : Fin 5) true
def cut_6 : (Fin 3 → Bool) → Bool := cofactorAt cut_5_1 (0 : Fin 4) true
def cut_7_1 : (Fin 5 → Bool) → Bool := cofactorAt cut_1 (0 : Fin 6) true
def cut_8_0 : (Fin 4 → Bool) → Bool := cofactorAt cut_7_1 (0 : Fin 5) false
def cut_9 : (Fin 3 → Bool) → Bool := cofactorAt cut_8_0 (0 : Fin 4) true
def cut_10_1 : (Fin 4 → Bool) → Bool := cofactorAt cut_7_1 (0 : Fin 5) true
def cut_11 : (Fin 3 → Bool) → Bool := cofactorAt cut_10_1 (0 : Fin 4) true

theorem floor_5Code : code cut_4 = 232 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem floor_5Check : canBuild 232 3 initialWords = false := by decide +kernel

theorem floor_5 {q} (h : Has Inputs q cut_4) : 4 ≤ q :=
  noBelow 3 (by rw [floor_5Code]; exact floor_5Check) h

theorem floor_4 {q} (h : Has Inputs q cut_3_0) : 5 ≤ q := by
  apply oneCofactorLower (m := 4) (i := (0 : Fin 4)) (b := true) (by decide) _ _ h
  · decide +kernel
  · intro u hu
    exact floor_5 hu

theorem floor_7Code : code cut_6 = 232 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem floor_7Check : canBuild 232 3 initialWords = false := by decide +kernel

theorem floor_7 {q} (h : Has Inputs q cut_6) : 4 ≤ q :=
  noBelow 3 (by rw [floor_7Code]; exact floor_7Check) h

theorem floor_6 {q} (h : Has Inputs q cut_5_1) : 5 ≤ q := by
  apply oneCofactorLower (m := 4) (i := (0 : Fin 4)) (b := true) (by decide) _ _ h
  · decide +kernel
  · intro u hu
    exact floor_7 hu

theorem floor_3 {q} (h : Has Inputs q cut_2_0) : 7 ≤ q := by
  apply twoCofactorsLower (m := 5) (i := (0 : Fin 5)) (by decide) _ _ h
  · decide +kernel
  · intro v u hu
    cases v
    · exact le_trans (by decide) (floor_4 hu)
    · exact le_trans (by decide) (floor_6 hu)

theorem floor_10Code : code cut_9 = 232 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem floor_10Check : canBuild 232 3 initialWords = false := by decide +kernel

theorem floor_10 {q} (h : Has Inputs q cut_9) : 4 ≤ q :=
  noBelow 3 (by rw [floor_10Code]; exact floor_10Check) h

theorem floor_9 {q} (h : Has Inputs q cut_8_0) : 5 ≤ q := by
  apply oneCofactorLower (m := 4) (i := (0 : Fin 4)) (b := true) (by decide) _ _ h
  · decide +kernel
  · intro u hu
    exact floor_10 hu

theorem floor_12Code : code cut_11 = 232 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem floor_12Check : canBuild 232 3 initialWords = false := by decide +kernel

theorem floor_12 {q} (h : Has Inputs q cut_11) : 4 ≤ q :=
  noBelow 3 (by rw [floor_12Code]; exact floor_12Check) h

theorem floor_11 {q} (h : Has Inputs q cut_10_1) : 5 ≤ q := by
  apply oneCofactorLower (m := 4) (i := (0 : Fin 4)) (b := true) (by decide) _ _ h
  · decide +kernel
  · intro u hu
    exact floor_12 hu

theorem floor_8 {q} (h : Has Inputs q cut_7_1) : 7 ≤ q := by
  apply twoCofactorsLower (m := 5) (i := (0 : Fin 5)) (by decide) _ _ h
  · decide +kernel
  · intro v u hu
    cases v
    · exact le_trans (by decide) (floor_9 hu)
    · exact le_trans (by decide) (floor_11 hu)

theorem floor_2 {q} (h : Has Inputs q cut_1) : 9 ≤ q := by
  apply twoCofactorsLower (m := 7) (i := (0 : Fin 6)) (by decide) _ _ h
  · decide +kernel
  · intro v u hu
    cases v
    · exact le_trans (by decide) (floor_3 hu)
    · exact le_trans (by decide) (floor_8 hu)

theorem floor_1 {q} (h : Has Inputs q target) : 10 ≤ q := by
  apply oneCofactorLower (m := 9) (i := (0 : Fin 7)) (b := false) (by decide) _ _ h
  · decide +kernel
  · intro u hu
    exact floor_2 hu

def witness : Circuit :=
  ⟨[⟨.or, [5, 2]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [11, 0]⟩,
    ⟨.and, [13, 5]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [10, 15]⟩], 16⟩

theorem upper : HasCircuitSize 7 target 10 := by
  refine ⟨witness, ?_, by decide, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel

theorem lower (t : ℕ) (h : HasCircuitSize 7 target t) : 10 ≤ t := by
  obtain ⟨C, hl, hs, he⟩ := h
  have net := circuitAIG (n := 7) C hl
  rw [funext he] at net
  have hb := floor_1 net
  have hn := leLength C.gates
  change C.gates.length ≤ t at hs
  omega

end PEqualNP.Outside.V_meta_108266__k10_aux

theorem PEqualNP.Outside.V_meta_108266__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365574040357926141720754397380608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365574040357926141720754397380608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_108266__k10_aux.upper, PEqualNP.Outside.V_meta_108266__k10_aux.lower⟩
