import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_3291_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover (ReadsBack gateAt)

def fallback : Gate := ⟨.or, []⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def run (gs : List Gate) (w : List Bool) := gs.foldl step w

theorem runCons (g : Gate) (gs : List Gate) (w : List Bool) :
    run (g::gs) w = run gs (step w g) := rfl

theorem runAppend (gs hs : List Gate) (w : List Bool) :
    run (gs++hs) w = run hs (run gs w) := List.foldl_append

theorem runPrefix (gs : List Gate) (w : List Bool) :
    ∃ t, run gs w = w ++ t ∧ t.length = gs.length := by
  induction gs generalizing w with
  | nil => exact ⟨[],by simp [run],rfl⟩
  | cons g gs ih =>
    obtain ⟨t,ht,sz⟩ := ih (step w g)
    exact ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t,
      by rw [runCons,ht]; simp [step],by simp [sz]⟩

theorem runLength (gs : List Gate) (w : List Bool) : (run gs w).length = w.length+gs.length := by
  obtain ⟨t,e,s⟩ := runPrefix gs w
  simp [e,s]

theorem runRead (gs : List Gate) (w : List Bool) {i : ℕ} (h : i < w.length) :
    (run gs w).getD i false = w.getD i false := by
  obtain ⟨t,e,_⟩ := runPrefix gs w
  rw [e,List.getD_append _ _ _ _ h]

theorem stepLength (w : List Bool) (g : Gate) : (step w g).length=w.length+1 := by simp [step]

theorem stepLast (w : List Bool) (g : Gate) :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step,List.getD_eq_getElem?_getD]

def back (m : ℕ) (gs : List Gate) : Prop :=
  ∀ j < gs.length, ∀ i∈(gs.getD j fallback).inputs, i < m+j

theorem backCons {gs : List Gate} {g : Gate} {m : ℕ} :
    back m (g::gs) ↔ (∀ i∈g.inputs, i < m) ∧ back (m+1) gs := by
  constructor
  · intro h
    refine ⟨fun i hi => by simpa using h 0 (by simp) i hi,?_⟩
    intro j jh i hi
    have t := h (j+1) (by simp; omega) i hi
    omega
  · rintro ⟨hg,ht⟩ (j|j) hj i hi
    · simpa using hg i hi
    · have h := ht j (by simp at hj; omega) i hi
      omega

theorem backAppend {m : ℕ} {gs hs : List Gate}
    (hgs : back m gs) (hhs : back (m+gs.length) hs) : back m (gs++hs) := by
  intro j hj i hi
  by_cases b : j < gs.length
  · rw [List.getD_append _ _ _ _ b] at hi
    exact hgs j b i hi
  · have le : gs.length≤j := by omega
    have h : (gs++hs).getD j fallback = hs.getD (j-gs.length) fallback := by
      simp [List.getD_eq_getElem?_getD,List.getElem?_append_right le]
    rw [h] at hi
    have z := hhs (j-gs.length) (by simp at hj; omega) i hi
    omega

def validBits (m : ℕ) (gs : List Gate) (bits : ℕ→Bool) : Prop :=
  ∀ j < gs.length, let g := gs.getD j fallback
    bits (m+j) = g.op.eval (g.inputs.map bits)

theorem runCertificate (gs : List Gate) (w : List Bool) (b : back w.length gs) :
    validBits w.length gs (fun i => (run gs w).getD i false) := by
  induction gs generalizing w with
  | nil => simp [validBits]
  | cons g gs ih =>
    obtain ⟨inputs,backtail⟩ := backCons.mp b
    have back' : back (step w g).length gs := by simpa [stepLength] using backtail
    have tail := ih (step w g) back'
    intro j hj
    cases j with
    | zero =>
      change (run (g::gs) w).getD w.length false =
        g.op.eval (g.inputs.map fun i => (run (g::gs) w).getD i false)
      have h : w.length < (step w g).length := by simp [stepLength]
      rw [runCons,runRead _ _ h,stepLast]
      congr 1
      apply List.map_congr_left
      intro i hi
      exact (runRead (g::gs) w (inputs i hi)).symm
    | succ j =>
      have h : j < gs.length := by simp at hj; omega
      change (run gs (step w g)).getD (w.length+(j+1)) false =
        (gs.getD j fallback).op.eval
          ((gs.getD j fallback).inputs.map fun i => (run gs (step w g)).getD i false)
      simpa only [stepLength,Nat.add_assoc,Nat.add_comm 1 j] using tail j h

theorem certificateRun (gs : List Gate) (w : List Bool) (a : ℕ → Bool)
    (b : back w.length gs) (gates : validBits w.length gs a)
    (input : ∀ i < w.length, w.getD i false = a i) :
    ∀ i < w.length+gs.length, (run gs w).getD i false=a i := by
  induction gs generalizing w with
  | nil => simpa [run] using input
  | cons g gs ih =>
    obtain ⟨inp,tail⟩ := backCons.mp b
    have tailback : back (step w g).length gs := by simpa [stepLength] using tail
    have tailgate : validBits (step w g).length gs a := by
      intro j hj
      have h := gates (j+1) (by simp; omega)
      change a (w.length+(j+1)) = (gs.getD j fallback).op.eval ((gs.getD j fallback).inputs.map a) at h
      simpa only [stepLength,Nat.add_assoc,Nat.add_comm 1 j] using h
    have agrees : ∀ i < (step w g).length, (step w g).getD i false = a i := by
      intro i h
      by_cases small : i < w.length
      · rw [step,List.getD_append _ _ _ _ small]
        exact input i small
      have iEq : i=w.length := by simp [stepLength] at h; omega
      subst i
      rw [stepLast]
      have h := gates 0 (by simp)
      change a w.length = g.op.eval (g.inputs.map a) at h
      rw [h]
      congr 1
      exact List.map_congr_left (fun j hj => input j (inp j hj))
    intro i hi
    apply ih (step w g) tailback tailgate agrees i
    simp only [stepLength,List.length_cons] at hi ⊢
    omega

theorem backCircuit (C : Circuit) (m : ℕ) : ReadsBack m C ↔ back m C.gates := Iff.rfl

def legalGate (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length≤2

theorem finishBack {m : ℕ} {gs : List Gate} {g : Gate} (h : back m gs)
    (b : ∀ i∈g.inputs, i < m+gs.length) : back m (gs++[g]) := by
  apply backAppend h
  exact backCons.mpr ⟨b,by simp [back]⟩

inductive Form
  | atom (i : ℕ)
  | yes
  | neg (a : Form)
  | join (meet : Bool) (a b : Form)

def Form.eval (x : ℕ→Bool) : Form→Bool
  | .atom i => x i
  | .yes => true
  | .neg a => !(a.eval x)
  | .join m a b => if m then a.eval x && b.eval x else a.eval x || b.eval x

def Form.scopedTo (m : ℕ) : Form→Prop
  | .atom i => i < m
  | .yes => True
  | .neg a => a.scopedTo m
  | .join _ a b => a.scopedTo m ∧ b.scopedTo m

def Form.cost : Form→ℕ
  | .atom _ => 0
  | .yes => 1
  | .neg a => a.cost+1
  | .join _ a b => a.cost+b.cost+1

theorem scopeMono {m n : ℕ} (h : m≤n) (f : Form) (b : f.scopedTo m) :
    f.scopedTo n := by
  induction f with
  | atom i => change i < n; exact (show i < m from b).trans_le h
  | yes => trivial
  | neg a ih => exact ih b
  | join _ a b' ia ib => exact ⟨ia b.1,ib b.2⟩

theorem formEvalCongr {x y : ℕ→Bool} {m : ℕ} (h : ∀ i < m,x i=y i)
    (f : Form) (sc : f.scopedTo m) : f.eval x=f.eval y := by
  induction f with
  | atom i => exact h i sc
  | yes => rfl
  | neg a ih => exact congrArg Bool.not (ih sc)
  | join b a c ia ic =>
    change (if b then a.eval x && c.eval x else a.eval x || c.eval x)=_
    rw [ia sc.1,ic sc.2]
    rfl

def endGate (b : Bool) (i j : ℕ) : Gate := ⟨if b then .and else .or,[i,j]⟩

theorem lastSingleton (g : Gate) (v : List Bool) :
    (run [g] v).getD v.length false=g.op.eval (g.inputs.map fun i => v.getD i false) :=
  stepLast v g

theorem compileForm (F : Form) (m : ℕ) (sc : F.scopedTo m) :
    ∃ (gs : List Gate) (out : ℕ), (∀ g∈gs, legalGate g) ∧ back m gs ∧ out < m+gs.length ∧
      gs.length≤F.cost ∧ ∀ x : List Bool, x.length=m →
        (run gs x).getD out false=F.eval (fun i => x.getD i false) := by
  induction F generalizing m with
  | atom i =>
    change i < m at sc
    refine ⟨[],i,by simp,by simp [back],by simpa using sc,by simp [Form.cost],?_⟩
    intro x _
    rfl
  | yes =>
    refine ⟨[⟨.and,[]⟩],m,by simp [legalGate],by simp [back,fallback],by simp,
      by simp [Form.cost],?_⟩
    intro x len
    rw [← len,lastSingleton]
    rfl
  | neg f ih =>
    obtain ⟨gs,o,hg,hb,ho,hc,he⟩ := ih m sc
    let c : Gate := ⟨.not,[o]⟩
    refine ⟨gs++[c],m+gs.length,?_,finishBack hb (by simpa [c] using ho),by simp,
      by simp [Form.cost]; omega,?_⟩
    · intro g h
      rcases List.mem_append.mp h with h|h
      · exact hg _ h
      · obtain rfl := List.mem_singleton.mp h
        simp [c,legalGate]
    · intro x len
      have wx : (run gs x).length=m+gs.length := by simp [runLength,len]
      rw [runAppend,← wx,lastSingleton]
      change (!(run gs x).getD o false) = !(f.eval (fun i => x.getD i false))
      rw [he x len]
  | join b f g ihf ihg =>
    obtain ⟨gs,i,lg,bg,oi,cg,eg⟩ := ihf m sc.1
    let m' := m+gs.length
    obtain ⟨hs,j,lh,bh,oj,ch,eh⟩ := ihg m' (scopeMono (by dsimp [m']; omega) g sc.2)
    let v := gs++hs
    let e := endGate b i j
    have t : m+v.length=m'+hs.length := by simp [v,m',Nat.add_assoc]
    have ib : i < m+v.length := by rw [t]; dsimp [m'] at *; omega
    have jb : j < m+v.length := t ▸ oj
    refine ⟨v++[e],m+v.length,?_,finishBack (backAppend bg bh) ?_,by simp,
      by simp [v,Form.cost]; omega,?_⟩
    · intro z hz
      rcases List.mem_append.mp hz with hz|hz
      · exact (List.mem_append.mp hz).elim (lg z) (lh z)
      · obtain rfl := List.mem_singleton.mp hz
        cases b <;> simp [e,endGate,legalGate]
    · intro z hz
      rcases (by simpa [e,endGate] using hz : z=i ∨ z=j) with rfl|rfl
      · exact ib
      · exact jb
    · intro x nx
      have plen : (run gs x).length=m' := by simp [runLength,nx,m']
      have len : (run v x).length=m+v.length := by simp [runLength,nx]
      have fi : (run v x).getD i false=f.eval (fun k => x.getD k false) := by
        rw [show run v x=run hs (run gs x) from runAppend _ _ _,runRead hs _ (plen.symm ▸ oi)]
        exact eg x nx
      have fj : (run v x).getD j false=g.eval (fun k => x.getD k false) := by
        rw [show run v x=run hs (run gs x) from runAppend _ _ _,eh _ plen]
        apply formEvalCongr (m:=m) (fun k hk => runRead gs _ (nx.symm ▸ hk)) g sc.2
      rw [runAppend,← len,lastSingleton]
      simp only [List.getD_eq_getElem?_getD] at fi fj
      cases b <;> simp [e,endGate,GateOp.eval,Form.eval,fi,fj]

def conjunction : List Form→Form
  | [] => .yes
  | f::gs => .join true f (conjunction gs)

theorem conjunctionEval (fs : List Form) (x : ℕ→Bool) :
    (conjunction fs).eval x=true ↔ ∀ f∈fs,f.eval x=true := by
  induction fs with
  | nil => simp [conjunction,Form.eval]
  | cons f fs ih => simp [conjunction,Form.eval,ih]

theorem conjunctionScope (fs : List Form) (m : ℕ) (h : ∀ f∈fs,f.scopedTo m) :
    (conjunction fs).scopedTo m := by
  induction fs with
  | nil => trivial
  | cons f fs ih => exact ⟨h f (by simp),ih (fun g hg => h g (by simp [hg]))⟩

theorem conjunctionCost (fs : List Form) (n : ℕ) (h : ∀ f∈fs,f.cost≤n) :
    (conjunction fs).cost≤1+(n+1)*fs.length := by
  induction fs with
  | nil => simp [conjunction,Form.cost]
  | cons f fs ih =>
    have a := ih (fun g hg => h g (by simp [hg]))
    have fsz := h f (by simp)
    simp only [conjunction,Form.cost,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

open Finset

abbrev Shade := Fin 3

def shade (a b : Bool) : Shade := if a then 1 else if b then 2 else 0

def shadeCode (c : Shade) : Bool × Bool := (decide (c=1),decide (c=2))

theorem shadeCodeRight : ∀ c : Shade, shade (shadeCode c).1 (shadeCode c).2=c := by decide

def bXor (a b : Bool) : Bool := (a && !b) || (!a && b)

theorem shadeNonzero : ∀ a b : Bool, (a || b)=true ↔ shade a b≠0 := by decide

theorem shadeDistinct : ∀ a b c d : Bool,
    (bXor a c || bXor (!a && b) (!c && d))=true ↔ shade a b≠shade c d := by decide

def fXor (a b : Form) : Form := .join false (.join true a (.neg b)) (.join true (.neg a) b)

def lowBit {v : ℕ} (n : ℕ) (p : Fin v) : Form := .atom (n+p.val)
def highBit {v : ℕ} (n : ℕ) (p : Fin v) : Form := .atom (n+v+p.val)

def checkedShade {v : ℕ} (n : ℕ) (x : ℕ→Bool) (p : Fin v) :=
  shade (x (n+p.val)) (x (n+v+p.val))

def shadeNonzeroForm {v : ℕ} (n : ℕ) (p : Fin v) : Form :=
  .join false (lowBit n p) (highBit n p)

def shadeDistinctForm {v : ℕ} (n : ℕ) (p q : Fin v) : Form :=
  let mask (j : Fin v) := Form.join true (.neg (lowBit n j)) (highBit n j)
  .join false (fXor (lowBit n p) (lowBit n q)) (fXor (mask p) (mask q))

theorem shadeNonzeroEval {v : ℕ} (n : ℕ) (p : Fin v) (x : ℕ→Bool) :
    (shadeNonzeroForm n p).eval x=true ↔ checkedShade n x p≠0 := shadeNonzero _ _

theorem shadeDistinctEval {v : ℕ} (n : ℕ) (p q : Fin v) (x : ℕ→Bool) :
    (shadeDistinctForm n p q).eval x=true ↔ checkedShade n x p≠checkedShade n x q :=
  shadeDistinct _ _ _ _

theorem nonzeroScope {v : ℕ} (n : ℕ) (p : Fin v) :
    (shadeNonzeroForm n p).scopedTo (n+(v+v)) := by
  have h := p.isLt
  simp only [shadeNonzeroForm,lowBit,highBit,Form.scopedTo]
  omega

theorem distinctScope {v : ℕ} (n : ℕ) (p q : Fin v) :
    (shadeDistinctForm n p q).scopedTo (n+(v+v)) := by
  have h := p.isLt
  have g := q.isLt
  simp only [shadeDistinctForm,fXor,lowBit,highBit,Form.scopedTo]
  omega

noncomputable def arcs {v : ℕ} (G : SimpleGraph (Fin v)) : Finset (Σ _ : Fin v, Fin v) :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  univ.sigma (fun i => univ.filter (G.Adj i))

theorem arcsMem {v : ℕ} (G : SimpleGraph (Fin v)) (u w : Fin v) :
    (⟨u,w⟩ : Σ _ : Fin v,Fin v)∈arcs G ↔ G.Adj u w := by simp [arcs]

theorem arcsCard {v : ℕ} (G : SimpleGraph (Fin v))
    (h : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
         ∀ u,(univ.filter (G.Adj u)).card≤4) : (arcs G).card≤4*v := by
  unfold arcs
  rw [card_sigma]
  calc
    _ ≤ ∑ _ : Fin v, 4 := sum_le_sum (fun i _ => h i)
    _ = _ := by simp [Nat.mul_comm]

def chosenGuard {n v : ℕ} (port : Fin n⊕Bool → Fin v) (i : Fin n) : Form :=
  .join false (.neg (.atom i.val)) (shadeNonzeroForm n (port (Sum.inl i)))

noncomputable def graphChecks {n v : ℕ} (G : SimpleGraph (Fin v)) (port : Fin n⊕Bool → Fin v) : List Form :=
  (arcs G).toList.map (fun p => shadeDistinctForm n p.1 p.2) ++
  (List.ofFn (chosenGuard port) ++
    [shadeNonzeroForm n (port (Sum.inr false)),shadeNonzeroForm n (port (Sum.inr true))])

theorem guardKinds {n v : ℕ} (G : SimpleGraph (Fin v)) (port : Fin n⊕Bool → Fin v)
    (F : Form) (h : F∈graphChecks G port) :
    (∃ i j : Fin v,F=shadeDistinctForm n i j) ∨ (∃ i : Fin n,F=chosenGuard port i) ∨
      ∃ b : Bool,F=shadeNonzeroForm n (port (Sum.inr b)) := by
  simp only [graphChecks,List.mem_append,List.mem_map,List.mem_ofFn,List.mem_cons,List.mem_nil_iff,
    or_false] at h
  rcases h with ⟨p,_,rfl⟩|⟨i,rfl⟩|rfl|rfl
  · exact .inl ⟨_,_,rfl⟩
  · exact .inr (.inl ⟨_,rfl⟩)
  · exact .inr (.inr ⟨false,rfl⟩)
  · exact .inr (.inr ⟨true,rfl⟩)

theorem guardsScoped {n v : ℕ} (G : SimpleGraph (Fin v)) (port : Fin n⊕Bool → Fin v) :
    (conjunction (graphChecks G port)).scopedTo (n+(v+v)) := by
  apply conjunctionScope
  intro F h
  rcases guardKinds G port F h with ⟨p,q,rfl⟩|⟨i,rfl⟩|⟨b,rfl⟩
  · exact distinctScope n p q
  · exact ⟨i.isLt.trans_le (Nat.le_add_right _ _),nonzeroScope n _⟩
  · exact nonzeroScope n _

theorem guardsCost {n v : ℕ} (G : SimpleGraph (Fin v)) (port : Fin n⊕Bool → Fin v)
    (h : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
         ∀ u,(univ.filter (G.Adj u)).card≤4) :
    (conjunction (graphChecks G port)).cost≤1+20*(4*v+n+2) := by
  have hg (F : Form) (hm : F∈graphChecks G port) : F.cost≤19 := by
    rcases guardKinds G port F hm with ⟨p,q,rfl⟩|⟨i,rfl⟩|⟨b,rfl⟩
    · simp [shadeDistinctForm,Form.cost,fXor,lowBit,highBit]
    · simp [chosenGuard,shadeNonzeroForm,Form.cost,lowBit,highBit]
    · simp [shadeNonzeroForm,Form.cost,lowBit,highBit]
  refine (conjunctionCost _ 19 hg).trans ?_
  have l : (graphChecks G port).length=(arcs G).card+n+2 := by simp [graphChecks,Nat.add_assoc]
  rw [l]
  have b := arcsCard G h
  omega

def normalized {n v : ℕ} (G : SimpleGraph (Fin v)) (port : Fin n⊕Bool → Fin v)
    (S : Finset (Fin n)) (c : Fin v → Shade) : Prop :=
  (∀ i j,G.Adj i j → c i≠c j) ∧ (∀ i∈S,c (port (Sum.inl i))≠0) ∧
    ∀ b : Bool,c (port (Sum.inr b))≠0

theorem graphChecksSpec {n v : ℕ} (G : SimpleGraph (Fin v)) (port : Fin n⊕Bool → Fin v)
    (S : Finset (Fin n)) (x : ℕ→Bool) (hx : ∀ i : Fin n,x i.val=true ↔ i∈S) :
    (conjunction (graphChecks G port)).eval x=true ↔ normalized G port S (checkedShade n x) := by
  rw [conjunctionEval]
  constructor
  · intro r
    refine ⟨fun i j adj => ?_,fun i hi => ?_,fun b => ?_⟩
    · apply (shadeDistinctEval n i j x).mp
      apply r
      exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨i,j⟩,mem_toList.mpr ((arcsMem _ _ _).mpr adj),rfl⟩)
    · apply (shadeNonzeroEval n _ x).mp
      have e := r (chosenGuard port i)
        (List.mem_append_right _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)))
      simpa only [chosenGuard,Form.eval,ite_false,Bool.false_eq_true,(hx i).mpr hi,Bool.not_true,
        Bool.false_or] using e
    · apply (shadeNonzeroEval n _ x).mp
      apply r
      apply List.mem_append_right
      apply List.mem_append_right
      cases b <;> simp
  · rintro ⟨edge,sup,ctr⟩ F h
    simp only [graphChecks,List.mem_append,List.mem_map,List.mem_ofFn,List.mem_cons,List.mem_nil_iff,
      or_false] at h
    rcases h with ⟨⟨i,j⟩,h,rfl⟩|⟨i,rfl⟩|rfl|rfl
    · exact (shadeDistinctEval _ _ _ _).mpr (edge i j ((arcsMem _ _ _).mp (mem_toList.mp h)))
    · by_cases s : i∈S
      · have e := (shadeNonzeroEval n (port (Sum.inl i)) x).mpr (sup i s)
        simp [chosenGuard,Form.eval,(hx i).mpr s,e]
      · have z : x i.val=false := Bool.eq_false_iff.mpr (fun h => s ((hx i).mp h))
        simp [chosenGuard,Form.eval,z]
    · exact (shadeNonzeroEval _ _ _).mpr (ctr false)
    · exact (shadeNonzeroEval _ _ _).mpr (ctr true)

noncomputable def subsetBits {n : ℕ} (S : Finset (Fin n)) : Fin n→Bool :=
  fun i => @decide (i∈S) (Classical.propDecidable _)

noncomputable def verifierInput {n w : ℕ} (S : Finset (Fin n)) (y : Fin w→Bool) :=
  List.ofFn (subsetBits S) ++ List.ofFn y

theorem inputLength {n w : ℕ} (S : Finset (Fin n)) (y : Fin w→Bool) :
    (verifierInput S y).length=n+w := by simp [verifierInput]

theorem inputRead {n w : ℕ} (S : Finset (Fin n)) (y : Fin w→Bool) (i : Fin n) :
    (verifierInput S y).getD i.val false = subsetBits S i := by
  rw [verifierInput,List.getD_append _ _ _ _ (by simp)]
  simp [List.getD_eq_getElem?_getD,i.isLt]

theorem witnessRead {n w : ℕ} (S : Finset (Fin n)) (y : Fin w→Bool) (i : Fin w) :
    (verifierInput S y).getD (n+i.val) false = y i := by
  simp [verifierInput,List.getD_eq_getElem?_getD,i.isLt]

def encodeWitness {v : ℕ} (c : Fin v→Shade) : Fin (v+v)→Bool :=
  Sum.elim (fun p => (shadeCode (c p)).1) (fun p => (shadeCode (c p)).2) ∘
    (finSumFinEquiv (m:=v) (n:=v)).symm

theorem readEncode {n v : ℕ} (S : Finset (Fin n)) (c : Fin v→Shade) :
    checkedShade n (fun i => (verifierInput S (encodeWitness c)).getD i false)=c := by
  funext p
  have l := witnessRead S (encodeWitness c) (Fin.castAdd v p)
  have r := witnessRead S (encodeWitness c) (Fin.natAdd v p)
  change (verifierInput S (encodeWitness c)).getD (n+p.val) false = _ at l
  change (verifierInput S (encodeWitness c)).getD (n+(v+p.val)) false = _ at r
  change shade ((verifierInput S (encodeWitness c)).getD (n+p.val) false)
    ((verifierInput S (encodeWitness c)).getD (n+v+p.val) false)=c p
  rw [Nat.add_assoc,l,r]
  change shade
    ((Sum.elim (fun j => (shadeCode (c j)).1) (fun j => (shadeCode (c j)).2))
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl p))))
    ((Sum.elim (fun j => (shadeCode (c j)).1) (fun j => (shadeCode (c j)).2))
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr p)))) = _
  simp only [Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,shadeCodeRight]

theorem colorToVerifier {n v : ℕ} (G : SimpleGraph (Fin v)) (port : Fin n⊕Bool → Fin v)
    (inj : Function.Injective port)
    (degree : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
              ∀ u,(univ.filter (G.Adj u)).card≤4) :
    ∃ (C : Circuit), PEqualNP.MetaComplexity.FanInTwo C ∧ ReadsBack (n+(v+v)) C ∧
      C.output < n+(v+v)+C.size ∧ n+(v+v)+C.size≤110*(v+1) ∧
      ∀ S : Finset (Fin n), (∃ c, normalized G port S c) ↔
        ∃ y : Fin (v+v)→Bool,C.eval (verifierInput S y)=true := by
  let F := conjunction (graphChecks G port)
  obtain ⟨gs,o,hg,hb,ho,hc,he⟩ := compileForm F (n+(v+v)) (guardsScoped G port)
  have nv : n≤v := by
    have nv := Fintype.card_le_of_injective port inj
    simp at nv
    omega
  have fsz := guardsCost G port degree
  refine ⟨⟨gs,o⟩,hg,hb,ho,?_ ,fun S => ?_⟩
  · change n+(v+v)+gs.length≤_
    change F.cost≤_ at fsz
    omega
  · have ev (y : Fin (v+v)→Bool) :
        (⟨gs,o⟩ : Circuit).eval (verifierInput S y)=true ↔
          normalized G port S (checkedShade n (fun i => (verifierInput S y).getD i false)) := by
      change (run gs (verifierInput S y)).getD o false=true ↔ _
      rw [he _ (inputLength S y)]
      exact graphChecksSpec G port S _ (fun i => by rw [inputRead]; simp [subsetBits])
    constructor
    · rintro ⟨c,h⟩
      refine ⟨encodeWitness c,(ev _).mpr ?_⟩
      simpa only [readEncode] using h
    · rintro ⟨y,h⟩
      exact ⟨_,(ev y).mp h⟩

abbrev C3 := Fin 3
abbrev Literal (W : Type) := Option W × Bool
abbrev Clauses (W Q : Type) := Q → Fin 3 → Literal W
abbrev PaletteV (W Q : Type) := C3 ⊕ ((W⊕Q)×Bool) ⊕ (Q×Bool×C3)
abbrev PaletteE (W Q : Type) := C3 ⊕ ((W⊕Q)×C3) ⊕ (Q×Bool×C3×Bool)

def truthShade (b : Bool) : C3 := if b then 1 else 0
def parity (a b : Bool) : Bool := (a && !b) || (!a && b)
def litValue {W : Type} (b : W→Bool) (x : Literal W) : Bool := parity ((x.1.map b).getD false) x.2
def triple {X : Type} (a b c : X) (i : C3) : X := if i=0 then a else if i=1 then b else c
def nae (a b c : Bool) : Prop := ¬ (a=b ∧ b=c)

theorem triTable : ∀ a b c : Bool, nae a b c ↔
    ∃ f : C3→C3, (∀ i,f i≠f (i+1)) ∧ ∀ i,f i≠truthShade (triple a b c i) := by
  unfold nae
  decide

theorem naeTable : ∀ a b c : Bool,
    (∃ t : Bool, nae a b t ∧ nae (!t) c false) ↔ (a=true ∨ b=true ∨ c=true) := by
  unfold nae
  decide

theorem paletteStep : ∀ i : C3,i≠i+1 := by decide
theorem paletteCycle : ∀ i j : C3,i≠j → j=i+1 ∨ i=j+1 := by decide
theorem binaryPalette : ∀ b : Bool, truthShade b≠2 := by decide
theorem binaryOpposite : ∀ b : Bool, truthShade (parity b false)≠truthShade (parity b true) := by decide
theorem parityFalse : ∀ b : Bool, parity b false=b := by decide
theorem parityTrue : ∀ b : Bool, parity b true= !b := by decide
theorem truthNonzero : ∀ b : Bool, truthShade b≠0 ↔ b=true := by decide
theorem onlyBase : ∀ c : C3,c≠1 → c≠2 → c=0 := by decide

theorem variableColors : ∀ x y : C3,x≠2 → y≠2 → x≠y → ∀ b : Bool,
    (if b then y else x)=truthShade (parity (decide (x=1)) b) := by decide

def pal {W Q : Type} (i : C3) : PaletteV W Q := Sum.inl i
def variablePin {W Q : Type} (x : W⊕Q) (b : Bool) : PaletteV W Q := Sum.inr (Sum.inl (x,b))
def trianglePin {W Q : Type} (q : Q) (b : Bool) (i : C3) : PaletteV W Q := Sum.inr (Sum.inr (q,b,i))

def literalPin {W Q : Type} (l : Literal W) : PaletteV W Q :=
  match l with
  | (none,b) => pal (truthShade (parity false b))
  | (some x,b) => variablePin (Sum.inl x) b

def attached {W Q : Type} (L : Clauses W Q) (q : Q) (b : Bool) : C3 → PaletteV W Q :=
  if b then triple (variablePin (Sum.inr q) true) (literalPin (L q 2)) (pal 0)
  else triple (literalPin (L q 0)) (literalPin (L q 1)) (variablePin (Sum.inr q) false)

def palEdge {W Q : Type} (L : Clauses W Q) : PaletteE W Q→PaletteV W Q×PaletteV W Q
  | Sum.inl i => (pal i,pal (i+1))
  | Sum.inr (Sum.inl (x,i)) =>
    triple (variablePin x false,pal 2) (variablePin x true,pal 2)
      (variablePin x false,variablePin x true) i
  | Sum.inr (Sum.inr (q,b,i,t)) => (trianglePin q b i,if t then attached L q b i else trianglePin q b (i+1))

def acceptsPalette {W Q : Type} (L : Clauses W Q) (c : PaletteV W Q→C3) : Prop :=
  ∀ e : PaletteE W Q,c (palEdge L e).1≠c (palEdge L e).2

def acceptsClauses {W Q : Type} (L : Clauses W Q) (a : W→Bool) : Prop :=
  ∀ q, ∃ i : C3, litValue a (L q i)=true

theorem paletteInj {W Q : Type} (L : Clauses W Q) (c : PaletteV W Q→C3) (g : acceptsPalette L c) :
    Function.Injective (fun i => c (pal i)) := by
  intro i j eq
  by_contra ne
  rcases paletteCycle i j ne with h|h
  · subst j
    exact g (Sum.inl i) eq
  · subst i
    exact g (Sum.inl j) eq.symm

theorem litColors {W Q : Type} {c : PaletteV W Q→C3} {values : W⊕Q→Bool}
    (base : ∀ i,c (pal i)=i)
    (vars : ∀ x b,c (variablePin x b)=truthShade (parity (values x) b)) (l : Literal W) :
    c (literalPin l)=truthShade (litValue (values ∘ Sum.inl) l) := by
  rcases l with ⟨w,b⟩
  cases w
  · exact base _
  · exact vars _ _

def triInputs {W Q : Type} (L : Clauses W Q) (val : W⊕Q→Bool) (q : Q) (b : Bool) : C3→Bool :=
  if b then triple (!(val (Sum.inr q))) (litValue (val ∘ Sum.inl) (L q 2)) false
  else triple (litValue (val ∘ Sum.inl) (L q 0)) (litValue (val ∘ Sum.inl) (L q 1)) (val (Sum.inr q))

theorem attachedColors {W Q : Type} {L : Clauses W Q} {c : PaletteV W Q→C3} {val : W⊕Q→Bool}
    (base : ∀ i,c (pal i)=i)
    (vars : ∀ x b,c (variablePin x b)=truthShade (parity (val x) b)) (q : Q) (b : Bool) (i : C3) :
    c (attached L q b i)=truthShade (triInputs L val q b i) := by
  cases b <;> fin_cases i <;>
    simp [attached,triInputs,triple,litColors base vars,vars,base,parityFalse,parityTrue,truthShade]

theorem selectedLiteral {W Q : Type} (L : Clauses W Q) (a : W→Bool) (q : Q) :
    (∃ i : C3,litValue a (L q i)=true) ↔
      litValue a (L q 0)=true ∨ litValue a (L q 1)=true ∨ litValue a (L q 2)=true := by
  constructor
  · rintro ⟨i,h⟩
    fin_cases i
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · rintro (h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩

theorem readPalette {W Q : Type} (L : Clauses W Q) (c : PaletteV W Q→C3) (g : acceptsPalette L c)
    (base : ∀ i,c (pal i)=i) :
    ∃ a : W→Bool, acceptsClauses L a ∧ ∀ w,c (variablePin (Sum.inl w) false)=truthShade (a w) := by
  let val (x : W⊕Q) := decide (c (variablePin x false)=1)
  have vc (x : W⊕Q) (b : Bool) :
      c (variablePin x b)=truthShade (parity (val x) b) := by
    have x0 : c (variablePin x false)≠c (pal 2) := g (Sum.inr (Sum.inl (x,0)))
    have x1 : c (variablePin x true)≠c (pal 2) := g (Sum.inr (Sum.inl (x,1)))
    have sep : c (variablePin x false)≠c (variablePin x true) := g (Sum.inr (Sum.inl (x,2)))
    rw [base] at x0 x1
    cases b
    · exact variableColors _ _ x0 x1 sep false
    · exact variableColors _ _ x0 x1 sep true
  refine ⟨val ∘ Sum.inl,?_,fun w => by
    change _ = truthShade (val (Sum.inl w))
    simpa only [parityFalse] using vc (Sum.inl w) false⟩
  intro q
  have tri (b : Bool) :
      ∃ f : C3→C3,(∀ i,f i≠f (i+1)) ∧ ∀ i,f i≠truthShade (triInputs L val q b i) := by
    refine ⟨fun i => c (trianglePin q b i),fun i => g (Sum.inr (Sum.inr (q,b,i,false))),?_⟩
    intro i
    rw [← attachedColors base vc q b i]
    exact g (Sum.inr (Sum.inr (q,b,i,true)))
  let a := val ∘ Sum.inl
  let t := val (Sum.inr q)
  have u : nae (litValue a (L q 0)) (litValue a (L q 1)) t :=
    (triTable _ _ _).mpr (by simpa [triInputs,a,t] using tri false)
  have v : nae (!t) (litValue a (L q 2)) false :=
    (triTable _ _ _).mpr (by simpa [triInputs,a,t] using tri true)
  exact (selectedLiteral _ _ _).mpr ((naeTable _ _ _).mp ⟨t,u,v⟩)

theorem writePalette {W Q : Type} (L : Clauses W Q) (a : W→Bool) (ok : acceptsClauses L a) :
    ∃ c : PaletteV W Q→C3, acceptsPalette L c ∧ (∀ i,c (pal i)=i) ∧
      ∀ w,c (variablePin (Sum.inl w) false)=truthShade (a w) := by
  have t (q : Q) :
      ∃ t : Bool, nae (litValue a (L q 0)) (litValue a (L q 1)) t ∧
        nae (!t) (litValue a (L q 2)) false :=
    (naeTable _ _ _).mpr ((selectedLiteral _ _ _).mp (ok q))
  let v : W⊕Q→Bool := Sum.elim a (fun q => (t q).choose)
  have tri (q : Q) (b : Bool) :
      ∃ f : C3→C3,(∀ i,f i≠f (i+1)) ∧ ∀ i,f i≠truthShade (triInputs L v q b i) := by
    obtain ⟨h0,h1⟩ := (t q).choose_spec
    cases b
    · simpa [triInputs,v,Function.comp_def] using (triTable _ _ _).mp h0
    · simpa [triInputs,v,Function.comp_def] using (triTable _ _ _).mp h1
  let c : PaletteV W Q→C3 := fun x => match x with
    | Sum.inl i => i
    | Sum.inr (Sum.inl (x,b)) => truthShade (parity (v x) b)
    | Sum.inr (Sum.inr (q,b,i)) => (tri q b).choose i
  have base : ∀ i,c (pal i)=i := fun _ => rfl
  have vc : ∀ x b,c (variablePin x b)=truthShade (parity (v x) b) := fun _ _ => rfl
  refine ⟨c,?_,base,fun w => by
    change _ = truthShade (v (Sum.inl w))
    simpa only [parityFalse] using vc (Sum.inl w) false⟩
  rintro (i|(⟨x,i⟩|⟨q,b,i,p⟩))
  · exact paletteStep i
  · fin_cases i
    · exact binaryPalette _
    · exact binaryPalette _
    · exact binaryOpposite _
  · cases p
    · exact (tri q b).choose_spec.1 i
    · have h := (tri q b).choose_spec.2 i
      change c (trianglePin q b i)≠c (attached L q b i)
      rwa [attachedColors base vc]

abbrev Wire (m : ℕ) (C : Circuit) := Fin (m+C.size)
abbrev ClauseKey (C : Circuit) := Unit ⊕ (Fin C.size × (C3→Bool))

def totalBit {N : ℕ} (a : Fin N→Bool) (i : ℕ) : Bool :=
  if h : i<N then a ⟨i,h⟩ else false

theorem totalBitAt {N : ℕ} (a : Fin N→Bool) (i : Fin N) : totalBit a i.val=a i := by
  simp [totalBit,i.isLt]

def wireRef (N : ℕ) (l : List ℕ) (i : ℕ) : Option (Fin N) := do
  let j ← l[i]?
  if h : j<N then some ⟨j,h⟩ else none

theorem readsRef {N : ℕ} (l : List ℕ) (i : ℕ) (a : Fin N→Bool) :
    ((wireRef N l i).map a).getD false=(l.map (totalBit a)).getD i false := by
  simp only [wireRef,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases h : l[i]? with
  | none => rfl
  | some j => by_cases r : j<N <;> simp [r,totalBit]

theorem takeTwo (l : List Bool) (h : l.length≤2) :
    [l.getD 0 false,l.getD 1 false].take l.length=l := by
  rcases l with _|⟨a,_|⟨b,_|⟨c,l⟩⟩⟩ <;> simp_all

def gateRefs (m : ℕ) (C : Circuit) (j : Fin C.size) : C3→Option (Wire m C) :=
  let l := (gateAt C j.val).inputs
  triple (wireRef _ l 0) (wireRef _ l 1) (some ⟨m+j.val,Nat.add_lt_add_left j.isLt _⟩)

def evalTuple (g : Gate) (r : C3→Bool) : Bool :=
  g.op.eval ([r 0,r 1].take g.inputs.length)

def disallow {W : Type} (g : Gate) (refs : C3→Option W) (r : C3→Bool) : C3→Literal W :=
  if evalTuple g r=r 2 then fun _ => (none,true) else fun i => (refs i,r i)

theorem parityTest : ∀ a b : Bool, parity a b=true ↔ a≠b := by decide

theorem disallowSpec {W : Type} (g : Gate) (refs : C3→Option W) (a : W→Bool) :
    let b := fun i => ((refs i).map a).getD false
    (∀ r : C3→Bool, ∃ i : C3, litValue a (disallow g refs r i)=true) ↔ evalTuple g b=b 2 := by
  intro b
  constructor
  · intro h
    by_contra fail
    obtain ⟨i,hi⟩ := h b
    rw [disallow,ite_eq_right fail] at hi
    exact ((parityTest _ _).mp hi) rfl
  · intro hit r
    by_cases same : evalTuple g r=r 2
    · exact ⟨0,by rw [disallow,ite_eq_left same]; rfl⟩
    · have h : ¬ ∀ i,b i=r i := by
        intro e
        have eq : b=r := funext e
        exact same (eq ▸ hit)
      obtain ⟨i,ne⟩ := not_forall.mp h
      refine ⟨i,?_⟩
      rw [disallow,ite_eq_right same]
      exact (parityTest _ _).mpr ne

def wireClauses (m : ℕ) (C : Circuit) (ho : C.output < m+C.size) : Clauses (Wire m C) (ClauseKey C)
  | Sum.inl _, _ => (some ⟨C.output,ho⟩,false)
  | Sum.inr (j,r), i => disallow (gateAt C j.val) (gateRefs m C j) r i

theorem wireClausesSpec (m : ℕ) (C : Circuit) (out : C.output < m+C.size)
    (small : PEqualNP.MetaComplexity.FanInTwo C) (a : Wire m C→Bool) :
    acceptsClauses (wireClauses m C out) a ↔ validBits m C.gates (totalBit a) ∧ totalBit a C.output=true := by
  have localRule (j : Fin C.size) :
      (∀ r : C3→Bool, ∃ i : C3, litValue a (wireClauses m C out (Sum.inr (j,r)) i)=true) ↔
       totalBit a (m+j.val) = (gateAt C j.val).op.eval ((gateAt C j.val).inputs.map (totalBit a)) := by
    let g := gateAt C j.val
    let u : C3→Bool := fun i => ((gateRefs m C j i).map a).getD false
    have a0 : u 0 = (g.inputs.map (totalBit a)).getD 0 false := readsRef _ _ a
    have a1 : u 1 = (g.inputs.map (totalBit a)).getD 1 false := readsRef _ _ a
    have a2 : u 2 = totalBit a (m+j.val) :=
      (totalBitAt a ⟨m+j.val,Nat.add_lt_add_left j.isLt _⟩).symm
    have cap : g.inputs.length≤2 := (small g (by
      have h : j.val < C.gates.length := j.isLt
      simp [g,gateAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h])).2
    have e : evalTuple g u = g.op.eval (g.inputs.map (totalBit a)) := by
      unfold evalTuple
      rw [a0,a1]
      have h := takeTwo (g.inputs.map (totalBit a)) (by simpa using cap)
      congr 1
      simpa only [List.length_map] using h
    change (∀ r : C3→Bool, ∃ i : C3, litValue a (disallow g (gateRefs m C j) r i)=true) ↔
      totalBit a (m+j.val)=g.op.eval (g.inputs.map (totalBit a))
    have d : (∀ r : C3→Bool, ∃ i : C3, litValue a (disallow g (gateRefs m C j) r i)=true) ↔
        evalTuple g u=u 2 := disallowSpec g (gateRefs m C j) a
    refine d.trans ?_
    rw [e,a2,eq_comm]
  have output (i : C3) : litValue a (wireClauses m C out (Sum.inl ()) i)=totalBit a C.output := by
    change parity (a ⟨C.output,out⟩) false=_
    rw [parityFalse]
    exact (totalBitAt a ⟨C.output,out⟩).symm
  constructor
  · intro all
    refine ⟨?_,?_⟩
    · intro j hj
      exact (localRule ⟨j,hj⟩).mp (fun r => all (Sum.inr (⟨j,hj⟩,r)))
    · obtain ⟨i,h⟩ := all (Sum.inl ())
      rwa [output] at h
  · rintro ⟨gates,value⟩ (u|⟨j,r⟩)
    · cases u
      exact ⟨0,(output 0).trans value⟩
    · have h := gates j.val j.isLt
      exact (localRule j).mpr h r

def inputWire (n w : ℕ) (C : Circuit) (i : Fin n) : Wire (n+w) C :=
  ⟨i.val,by have := i.isLt; omega⟩

noncomputable def maskOf {n w : ℕ} {C : Circuit} (a : Wire (n+w) C→Bool) : Finset (Fin n) :=
  univ.filter (fun i => a (inputWire n w C i)=true)

theorem maskOfMem {n w : ℕ} {C : Circuit} (a : Wire (n+w) C→Bool) (i : Fin n) :
    i∈maskOf a ↔ a (inputWire n w C i)=true := by simp [maskOf]

theorem subsetBitTrue {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    subsetBits S i=true ↔ i∈S := by simp [subsetBits]

theorem trueBitEq {a b : Bool} (h : a=true ↔ b=true) : a=b := by
  cases a <;> cases b <;> simp_all

theorem readMask {n w : ℕ} {C : Circuit} (a : Wire (n+w) C→Bool) (i : Fin n) :
    subsetBits (maskOf a) i=totalBit a i.val := by
  calc
    _ = a (inputWire n w C i) := trueBitEq ((subsetBitTrue _ _).trans (maskOfMem a i))
    _ = _ := (totalBitAt a (inputWire n w C i)).symm

theorem encodeSuccess {n w : ℕ} {C : Circuit} (out : C.output<n+w+C.size)
    (small : PEqualNP.MetaComplexity.FanInTwo C) (rb : ReadsBack (n+w) C)
    (S : Finset (Fin n)) (y : Fin w→Bool) (ok : C.eval (verifierInput S y)=true) :
    ∃ a : Wire (n+w) C→Bool, acceptsClauses (wireClauses (n+w) C out) a ∧
      ∀ i : Fin n,a (inputWire n w C i)=subsetBits S i := by
  let xs := verifierInput S y
  let z := run C.gates xs
  let a (j : Wire (n+w) C) := z.getD j.val false
  have l : z.length=n+w+C.size := by simp [z,runLength,inputLength,Circuit.size,xs]
  have aRead (j : ℕ) : totalBit a j=z.getD j false := by
    by_cases h : j<n+w+C.size
    · simp [totalBit,h,a]
    · rw [totalBit,dite_eq_right h,List.getD_eq_default _ _ (by omega)]
  refine ⟨a,(wireClausesSpec _ _ out small a).mpr ⟨?_,?_⟩,?_⟩
  · rw [show totalBit a=(fun i => z.getD i false) from funext aRead]
    have len : xs.length=n+w := inputLength _ _
    have b : back xs.length C.gates := len.symm ▸ (backCircuit C _).mp rb
    simpa only [len,z] using runCertificate C.gates xs b
  · rw [aRead]
    exact ok
  · intro i
    change (run C.gates (verifierInput S y)).getD i.val false=_
    rw [runRead _ _ (by rw [inputLength]; have := i.isLt; omega)]
    exact inputRead S y i

theorem decodeSuccess {n w : ℕ} {C : Circuit} (out : C.output<n+w+C.size)
    (small : PEqualNP.MetaComplexity.FanInTwo C) (rb : ReadsBack (n+w) C)
    (a : Wire (n+w) C→Bool) (ok : acceptsClauses (wireClauses (n+w) C out) a) :
    ∃ y : Fin w→Bool, C.eval (verifierInput (maskOf a) y)=true := by
  let y (j : Fin w) := totalBit a (n+j.val)
  let xs := verifierInput (maskOf a) y
  have len : xs.length=n+w := inputLength _ _
  obtain ⟨loc,acc⟩ := (wireClausesSpec _ _ out small a).mp ok
  have b : back xs.length C.gates := len.symm ▸ (backCircuit C _).mp rb
  have g : validBits xs.length C.gates (totalBit a) := len.symm ▸ loc
  have cols (i : ℕ) (hi : i<xs.length) : xs.getD i false=totalBit a i := by
    by_cases t : i<n
    · exact (inputRead _ _ ⟨i,t⟩).trans (readMask a ⟨i,t⟩)
    · let j : Fin w := ⟨i-n,by omega⟩
      have h : n+j.val=i := by dsimp [j]; omega
      simpa only [y,h] using witnessRead (maskOf a) y j
  have idx : C.output<xs.length+C.gates.length := by simpa [len,Circuit.size] using out
  exact ⟨y,(certificateRun C.gates xs (totalBit a) b g cols C.output idx).trans acc⟩

abbrev Spines {V : Type} (m : V→ℕ) := Σ v : V, Fin (m v+1)
abbrev Tripods {V : Type} (m : V→ℕ) := Σ v : V, Fin (m v)
abbrev Copies {V : Type} (m : V→ℕ) := Spines m ⊕ Tripods m ⊕ (Tripods m × Bool)
abbrev Inc (E P : Type) := (E × Bool) ⊕ P

def spine {V : Type} {m : V→ℕ} (p : Spines m) : Copies m := Sum.inl p
def leaf {V : Type} {m : V→ℕ} (p : Tripods m) : Copies m := Sum.inr (Sum.inl p)
def helper {V : Type} {m : V→ℕ} (p : Tripods m) (b : Bool) : Copies m := Sum.inr (Sum.inr (p,b))

def stem {V : Type} {m : V→ℕ} (b : Bool) (p : Tripods m) : Spines m :=
  ⟨p.1,if b then p.2.succ else p.2.castSucc⟩

theorem stemInj {V : Type} {m : V→ℕ} (b : Bool) : Function.Injective (stem (m:=m) b) := by
  intro ⟨v,i⟩ ⟨w,j⟩ eq
  have fst : v=w := congrArg Sigma.fst eq
  subst w
  have snd := eq_of_heq (Sigma.mk.inj_iff.mp eq).2
  have ie : i=j := by
    cases b
    · exact Fin.castSucc_injective _ snd
    · exact Fin.succ_injective _ snd
  subst j
  rfl

def splitArc {V E P : Type} {m : V→ℕ} (e : Inc E P ≃ Tripods m) : Copies m → Copies m → Prop
  | Sum.inl s, Sum.inr (Sum.inr (t,_)) => ∃ b, stem b t=s
  | Sum.inr (Sum.inl p), Sum.inr (Sum.inr (t,_)) => p=t
  | Sum.inr (Sum.inr (t,b)), Sum.inr (Sum.inr (u,c)) => t=u ∧ b=false ∧ c=true
  | Sum.inr (Sum.inl p), Sum.inr (Sum.inl q) =>
    ∃ a : E,p=e (Sum.inl (a,false)) ∧ q=e (Sum.inl (a,true))
  | _, _ => False

def splitGraph {V E P : Type} {m : V→ℕ} (e : Inc E P ≃ Tripods m) : SimpleGraph (Copies m) where
  Adj x y := x≠y ∧ (splitArc e x y ∨ splitArc e y x)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def splitPort {V E P : Type} {m : V→ℕ} (e : Inc E P ≃ Tripods m) (p : P) :=
  leaf (e (Sum.inr p))

theorem splitPortInj {V E P : Type} {m : V→ℕ} (e : Inc E P ≃ Tripods m) :
    Function.Injective (splitPort e) := by
  intro p q eq
  exact Sum.inr.inj (e.injective (Sum.inl.inj (Sum.inr.inj eq)))

noncomputable def graphNeighbors {X : Type} [Fintype X] (G : SimpleGraph X) (x : X) : Finset X :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  univ.filter (G.Adj x)

theorem graphNeighborsMem {X : Type} [Fintype X] (G : SimpleGraph X) (x y : X) :
    y∈graphNeighbors G x ↔ G.Adj x y := by simp [graphNeighbors]

theorem spineDegree {V E P : Type} [Fintype V] {m : V→ℕ} (e : Inc E P ≃ Tripods m)
    (s : Spines m) : (graphNeighbors (splitGraph e) (spine s)).card≤4 := by
  classical
  let f (b : Bool) := (univ : Finset (Tripods m)).filter (fun t => stem b t=s)
  have fs (b) (t : Tripods m) : t∈f b ↔ stem b t=s := by simp [f]
  have one (b : Bool) : (f b).card≤1 := card_le_one.mpr (fun x hx y hy =>
    stemInj b (((fs b x).mp hx).trans ((fs b y).mp hy).symm))
  let u := f false ∪ f true
  have two : u.card≤2 := by
    have h := card_union_le (f false) (f true)
    have l := one false
    have r := one true
    change u.card≤_ at h
    omega
  let candid := (u ×ˢ (univ : Finset Bool)).image (fun x : Tripods m × Bool => helper x.1 x.2)
  have cap : candid.card≤4 := by
    refine card_image_le.trans ?_
    simp only [card_product,card_univ,Fintype.card_bool]
    omega
  apply (card_le_card ?_).trans cap
  intro z hz
  have h := (graphNeighborsMem _ _ _).mp hz
  rcases z with t|(t|⟨t,c⟩)
  · exact h.2.elim id id |>.elim
  · exact h.2.elim id id |>.elim
  · have ready : ∃ b,stem b t=s := h.2.elim id False.elim
    obtain ⟨b,hb⟩ := ready
    have inU : t∈u := by
      cases b
      · exact mem_union_left _ ((fs _ _).mpr hb)
      · exact mem_union_right _ ((fs _ _).mpr hb)
    exact mem_image.mpr ⟨(t,c),mem_product.mpr ⟨inU,mem_univ _⟩,rfl⟩

theorem helperDegree {V E P : Type} [Fintype V] {m : V→ℕ} (e : Inc E P ≃ Tripods m)
    (t : Tripods m) (b : Bool) : (graphNeighbors (splitGraph e) (helper t b)).card≤4 := by
  classical
  let s : Finset (Copies m) := {spine (stem false t), spine (stem true t),leaf t,helper t (!b)}
  have sz : s.card≤4 := by
    dsimp [s]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))
  apply (card_le_card (s:=graphNeighbors _ _) (t:=s) ?_).trans sz
  intro z hz
  have h := ((graphNeighborsMem _ _ _).mp hz).2
  rcases z with a|(a|⟨a,c⟩)
  · have hh : ∃ d, stem d t=a := h.elim False.elim id
    obtain ⟨d,rfl⟩ := hh
    cases d <;> simp [s,spine]
  · have ag : a=t := h.elim False.elim id
    subst a
    simp [s,leaf]
  · change (t=a ∧ b=false ∧ c=true) ∨ (a=t ∧ c=false ∧ b=true) at h
    rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> simp [s,helper]

theorem leafDegree {V E P : Type} [Fintype V] {m : V→ℕ} (e : Inc E P ≃ Tripods m)
    (p : Tripods m) : (graphNeighbors (splitGraph e) (leaf p)).card≤3 := by
  classical
  let k := e.symm p
  let extra : Copies m := match k with
    | Sum.inl (j,b) => leaf (e (Sum.inl (j,!b)))
    | Sum.inr _ => leaf p
  let s : Finset (Copies m) := {helper p false,helper p true,extra}
  have sz : s.card≤3 := by
    dsimp [s]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
  apply (card_le_card (s:=graphNeighbors _ _) (t:=s) ?_).trans sz
  intro z hz
  have h := ((graphNeighborsMem _ _ _).mp hz).2
  rcases z with a|(a|⟨a,b⟩)
  · exact (h.elim id id : False).elim
  · change (∃ j : E,p=e (Sum.inl (j,false)) ∧ a=e (Sum.inl (j,true))) ∨
      (∃ j : E,a=e (Sum.inl (j,false)) ∧ p=e (Sum.inl (j,true))) at h
    rcases h with ⟨j,hp,ha⟩|⟨j,ha,hp⟩ <;> simp [s,extra,k,hp,ha,leaf]
  · have eq : p=a := h.elim id False.elim
    subst a
    cases b <;> simp [s,helper]

noncomputable def portExtra {X P : Type} (f : P→X) (x : X) : ℕ :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  if ∃ p,f p=x then 1 else 0

theorem splitDegree {V E P : Type} [Fintype V] {m : V→ℕ} (e : Inc E P ≃ Tripods m) (x : Copies m) :
    (graphNeighbors (splitGraph e) x).card+portExtra (splitPort e) x≤4 := by
  rcases x with a|(a|⟨a,b⟩)
  · have ex : ¬∃ i : P, splitPort e i=spine a := by simp [splitPort,spine,leaf]
    change (graphNeighbors (splitGraph e) (spine a)).card+portExtra (splitPort e) (spine a)≤4
    simpa [portExtra,ex] using spineDegree e a
  · have d := leafDegree e a
    change (graphNeighbors (splitGraph e) (leaf a)).card+portExtra (splitPort e) (leaf a)≤4
    unfold portExtra
    split <;> omega
  · have ex : ¬∃ i : P, splitPort e i=helper a b := by simp [splitPort,helper,leaf]
    change (graphNeighbors (splitGraph e) (helper a b)).card+portExtra (splitPort e) (helper a b)≤4
    simpa [portExtra,ex] using helperDegree e a b

abbrev Pigment := Fin 3

def properColor {X : Type} (G : SimpleGraph X) (c : X→Pigment) : Prop :=
  ∀ x y,G.Adj x y → c x≠c y

theorem spareUnique : ∀ a b x y : Pigment,
    a≠b → x≠a → x≠b → y≠a → y≠b → x=y := by decide

theorem sameTripod {V E P : Type} {m : V→ℕ} (e : Inc E P ≃ Tripods m)
    (c : Copies m → Pigment) (ok : properColor (splitGraph e) c) (t : Tripods m) :
    c (leaf t)=c (spine (stem false t)) ∧ c (spine (stem true t))=c (spine (stem false t)) := by
  have compar : c (helper t false)≠c (helper t true) :=
    ok _ _ ⟨by simp [helper],.inl ⟨rfl,rfl,rfl⟩⟩
  have l (b : Bool) : c (leaf t)≠c (helper t b) :=
    ok _ _ ⟨by simp [leaf,helper],.inl rfl⟩
  have s (b d : Bool) : c (spine (stem b t))≠c (helper t d) :=
    ok _ _ ⟨by simp [spine,helper],.inl ⟨b,rfl⟩⟩
  exact ⟨spareUnique _ _ _ _ compar (l false) (l true) (s false false) (s false true),
    spareUnique _ _ _ _ compar (s true false) (s true true) (s false false) (s false true)⟩

def rootColor {V : Type} {m : V→ℕ} (c : Copies m→Pigment) (v : V) :=
  c (spine (⟨v,0⟩ : Spines m))

theorem constantStem {V E P : Type} {m : V→ℕ} (e : Inc E P ≃ Tripods m)
    (c : Copies m→Pigment) (ok : properColor (splitGraph e) c) (v : V) (i : Fin (m v+1)) :
    c (spine (⟨v,i⟩ : Spines m)) = rootColor c v := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => exact ((sameTripod e c ok (⟨v,i⟩ : Tripods m)).2.trans ih)

theorem constantLeaf {V E P : Type} {m : V→ℕ} (e : Inc E P ≃ Tripods m)
    (c : Copies m→Pigment) (ok : properColor (splitGraph e) c) (t : Tripods m) :
    c (leaf t)=rootColor c t.1 :=
  (sameTripod e c ok t).1.trans (constantStem e c ok t.1 t.2.castSucc)

def paint {V : Type} {m : V→ℕ} (c : V→Pigment) : Copies m→Pigment
  | Sum.inl v => c v.1
  | Sum.inr (Sum.inl v) => c v.1
  | Sum.inr (Sum.inr (v,b)) => c v.1 + (if b then 2 else 1)

theorem shadeOffsets : ∀ c : Pigment, c≠c+1 ∧ c≠c+2 ∧ c+1≠c+2 := by decide

theorem paintProper {V E P : Type} {m : V→ℕ} (e : Inc E P ≃ Tripods m) (c : V→Pigment)
    (edge : ∀ a : E,c (e (Sum.inl (a,false))).1≠c (e (Sum.inl (a,true))).1) :
    properColor (splitGraph e) (paint c) := by
  have oneWay (u v : Copies m) (h : splitArc e u v) : paint c u≠paint c v := by
    rcases u with u|(u|⟨u,b⟩) <;> rcases v with v|(v|⟨v,d⟩)
    all_goals try exact (False.elim h)
    · obtain ⟨a,rfl⟩ := (show ∃ a,stem a v=u from h)
      cases d
      · exact (shadeOffsets (c v.1)).1
      · exact (shadeOffsets (c v.1)).2.1
    · obtain ⟨j,rfl,rfl⟩ := (show ∃ j : E,u=e (Sum.inl (j,false)) ∧ v=e (Sum.inl (j,true)) from h)
      exact edge j
    · have eq : u=v := h
      subst u
      cases d
      · exact (shadeOffsets (c v.1)).1
      · exact (shadeOffsets (c v.1)).2.1
    · obtain ⟨rfl,rfl,rfl⟩ := (show u=v ∧ b=false ∧ d=true from h)
      exact (shadeOffsets (c u.1)).2.2
  intro u v h
  exact h.2.elim (oneWay _ _) (fun h => (oneWay _ _ h).symm)

noncomputable def incidenceCount {V K : Type} [DecidableEq V] [Fintype K] (key : K→V) (v : V) :=
  Fintype.card {k : K // key k=v}

noncomputable def incidenceChart {V K : Type} [DecidableEq V] [Fintype K] (key : K→V) :
    K ≃ Tripods (incidenceCount key) :=
  (Equiv.sigmaFiberEquiv key).symm.trans
    (Equiv.sigmaCongrRight fun v => Fintype.equivFin {k : K // key k=v})

theorem chartKey {V K : Type} [DecidableEq V] [Fintype K] (key : K→V) (k : K) :
    (incidenceChart key k).1=key k := rfl

theorem splitSize {V K : Type} [Fintype V] [Fintype K] {m : V→ℕ} (e : K ≃ Tripods m) :
    Fintype.card (Copies m)=Fintype.card V+4*Fintype.card K := by
  have c := Fintype.card_congr e
  simp only [Fintype.card_sigma,Fintype.card_fin] at c
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_sigma,Fintype.card_fin,
    sum_add_distrib,sum_const,card_univ,Nat.nsmul_eq_mul,mul_one]
  omega

def respectEdges {V E : Type} (ends : E→V×V) (c : V→C3) : Prop :=
  ∀ e,c (ends e).1≠c (ends e).2

def respectSpokes {V P : Type} (p : P→V) (c : V→C3) (a : C3) (on : P→Prop) : Prop :=
  ∀ i,on i → c (p i)≠a

def incidenceKey {V E P : Type} (ends : E→V×V) (p : P→V) : Inc E P→V
  | Sum.inl (i,b) => if b then (ends i).2 else (ends i).1
  | Sum.inr i => p i

theorem transportNeighbors {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (G : SimpleGraph X) (v : Y) :
    graphNeighbors (G.comap e.symm) v=(graphNeighbors G (e.symm v)).map e.toEmbedding := by
  ext i
  simp only [graphNeighborsMem,mem_map,Equiv.toEmbedding_apply]
  constructor
  · intro j
    exact ⟨e.symm i,j,e.apply_symm_apply _⟩
  · rintro ⟨x,h,rfl⟩
    change G.Adj (e.symm v) (e.symm (e x))
    simpa only [Equiv.symm_apply_apply] using h

theorem transportExtra {X Y P : Type} (e : X ≃ Y) (p : P→X) (v : Y) :
    portExtra (e ∘ p) v=portExtra p (e.symm v) := by
  have iff : (∃ i : P,(e ∘ p) i=v) ↔ ∃ i : P,p i=e.symm v := by
    constructor
    · rintro ⟨i,h⟩
      exact ⟨i,by simpa only [Function.comp_apply,Equiv.symm_apply_apply] using congrArg e.symm h⟩
    · rintro ⟨i,h⟩
      refine ⟨i,?_⟩
      change e (p i)=v
      simpa only [Equiv.apply_symm_apply] using congrArg e h
  unfold portExtra
  by_cases a : ∃ i : P,p i=e.symm v
  · rw [ite_eq_left a,ite_eq_left (iff.mpr a)]
  · rw [ite_eq_right a,ite_eq_right (fun h => a (iff.mp h))]

theorem splitEquivalence {V E P : Type} [Fintype V] [Fintype E] [Fintype P]
    (ends : E→V×V) (p : P→V) :
    ∃ (v : ℕ) (H : SimpleGraph (Fin v)) (q : P→Fin v),
      v=Fintype.card V+4*(Fintype.card E*2+Fintype.card P) ∧ Function.Injective q ∧
      (∀ i,(graphNeighbors H i).card+portExtra q i≤4) ∧
      ∀ on : P→Prop,
        (∃ c a,respectEdges ends c ∧ respectSpokes p c a on) ↔
          ∃ c a,properColor H c ∧ respectSpokes q c a on := by
  classical
  let key := incidenceKey ends p
  let T := Copies (incidenceCount key)
  let d := incidenceChart key
  let v := Fintype.card T
  let e : T ≃ Fin v := Fintype.equivFin T
  let H := (splitGraph d).comap e.symm
  let q := e ∘ splitPort d
  refine ⟨v,H,q,?_,e.injective.comp (splitPortInj d),?_,?_⟩
  · change Fintype.card (Copies (incidenceCount key))=_
    rw [splitSize d,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]
  · intro i
    change (graphNeighbors ((splitGraph d).comap e.symm) i).card+portExtra (e ∘ splitPort d) i≤4
    rw [transportNeighbors,card_map,transportExtra]
    exact splitDegree d (e.symm i)
  · intro on
    constructor
    · rintro ⟨c,a,g,s⟩
      have proper : properColor (splitGraph d) (paint c) := by
        apply paintProper
        intro j
        change c (incidenceChart key (Sum.inl (j,false))).1≠c (incidenceChart key (Sum.inl (j,true))).1
        rw [chartKey,chartKey]
        exact g j
      refine ⟨paint c ∘ e.symm,a,fun u v h => proper (e.symm u) (e.symm v) h,?_⟩
      intro i hi
      change paint c (e.symm (e (leaf (d (Sum.inr i)))))≠a
      rw [Equiv.symm_apply_apply]
      change c (incidenceChart key (Sum.inr i)).1≠a
      rw [chartKey]
      exact s i hi
    · rintro ⟨c,a,g,s⟩
      let cp := c ∘ e
      have proper : properColor (splitGraph d) cp := by
        intro u v adj
        apply g (e u) (e v)
        change (splitGraph d).Adj (e.symm (e u)) (e.symm (e v))
        simpa only [Equiv.symm_apply_apply] using adj
      let src := rootColor cp
      have incidence (k : Inc E P) : cp (leaf (d k))=src (key k) := by
        have h := constantLeaf d cp proper (d k)
        change cp (leaf (d k))=src (incidenceChart key k).1 at h
        rwa [chartKey] at h
      refine ⟨src,a,?_,?_⟩
      · intro j
        have ne : leaf (d (Sum.inl (j,false)))≠leaf (d (Sum.inl (j,true))) := by simp [leaf]
        have h := proper _ _ ⟨ne,Or.inl ⟨j,rfl,rfl⟩⟩
        rw [incidence,incidence] at h
        exact h
      · intro i hi
        have h := s i hi
        change cp (leaf (d (Sum.inr i)))≠a at h
        rw [incidence] at h
        exact h

def anchor (b : Bool) : C3 := if b then 2 else 1
theorem anchorNonzero : ∀ b : Bool, anchor b≠0 := by decide
theorem anchorDifferent : ∀ a b : Bool,a≠b → anchor a≠anchor b := by decide

def graphPort (n w : ℕ) (C : Circuit) : Fin n⊕Bool → PaletteV (Wire (n+w) C) (ClauseKey C)
  | Sum.inl i => variablePin (Sum.inl (inputWire n w C i)) false
  | Sum.inr b => pal (anchor b)

def selected {n : ℕ} (S : Finset (Fin n)) (A : Finset Bool) : Fin n⊕Bool → Prop :=
  Sum.elim (fun i => i∈S) (fun b => b∈A)

theorem splitSpokes {n : ℕ} {V : Type} (p : Fin n⊕Bool → V) (c : V→C3) (a : C3)
    (S : Finset (Fin n)) (A : Finset Bool) :
    respectSpokes p c a (selected S A) ↔
      (∀ i∈S,c (p (Sum.inl i))≠a) ∧ (∀ b∈A,c (p (Sum.inr b))≠a) := by
  refine ⟨fun h => ⟨fun i hi => h (Sum.inl i) hi,fun b hb => h (Sum.inr b) hb⟩,?_⟩
  rintro ⟨l,r⟩ (i|b) h
  · exact l i h
  · exact r b h

theorem paletteQueries {n w : ℕ} (f : Finset (Fin n)→Prop)
    (empty : f ∅) (down : ∀ S T,S⊆T → f T → f S) (C : Circuit)
    (out : C.output < n+w+C.size)
    (fan : PEqualNP.MetaComplexity.FanInTwo C) (reads : ReadsBack (n+w) C)
    (test : ∀ S, f S ↔ ∃ y : Fin w→Bool,C.eval (verifierInput S y)=true)
    (S : Finset (Fin n)) (A : Finset Bool) :
    (A≠univ ∨ f S) ↔ ∃ c a,respectEdges (palEdge (wireClauses (n+w) C out)) c ∧
      respectSpokes (graphPort n w C) c a (selected S A) := by
  classical
  let L := wireClauses (n+w) C out
  let p := graphPort n w C
  change _ ↔ ∃ c a,acceptsPalette L c ∧ respectSpokes p c a (selected S A)
  have built (T : Finset (Fin n)) (passed : f T) :
      ∃ c, acceptsPalette L c ∧ (∀ i,c (pal i)=i) ∧
        ∀ i : Fin n,c (p (Sum.inl i))=truthShade (subsetBits T i) := by
    obtain ⟨y,ev⟩ := (test T).mp passed
    obtain ⟨bits,ok,inputs⟩ := encodeSuccess out fan reads T y ev
    obtain ⟨c,cp,base,cv⟩ := writePalette L bits ok
    refine ⟨c,cp,base,fun i => ?_⟩
    change c (variablePin (Sum.inl (inputWire n w C i)) false)=_
    rw [cv,inputs]
  constructor
  · rintro (aBad|fs)
    · have notall : ¬∀ b : Bool,b∈A := by
        intro h
        apply aBad
        ext b
        simp [h b]
      obtain ⟨b,absent⟩ := not_forall.mp notall
      obtain ⟨c,cp,base,bits⟩ := built ∅ empty
      refine ⟨c,anchor b,cp,?_⟩
      rintro (i|j) hi
      · rw [bits]
        simpa [subsetBits,truthShade] using (anchorNonzero b).symm
      · change j∈A at hi
        change c (pal (anchor j))≠anchor b
        rw [base]
        exact anchorDifferent _ _ (by rintro rfl; exact absent hi)
    · obtain ⟨c,cp,base,bits⟩ := built S fs
      refine ⟨c,0,cp,?_⟩
      rintro (i|j) hi
      · rw [bits]
        exact (truthNonzero _).mpr ((subsetBitTrue _ _).mpr hi)
      · change c (pal (anchor j))≠0
        rw [base]
        exact anchorNonzero _
  · rintro ⟨c,a,cp,spokes⟩
    by_cases h : A=univ
    · subst A
      right
      let same : C3→C3 := fun i => c (pal i)
      have inj : Function.Injective same := paletteInj L c cp
      let e : C3 ≃ C3 := Equiv.ofBijective same ⟨inj,Finite.surjective_of_injective inj⟩
      let cc := e.symm ∘ c
      have base (i : C3) : cc (pal i)=i := e.symm_apply_apply i
      have proper : acceptsPalette L cc := fun j eq => cp j (e.symm.injective eq)
      have separated (i : Fin n⊕Bool) (hi : selected S (univ : Finset Bool) i) :
          cc (p i)≠e.symm a := fun eq => spokes i hi (e.symm.injective eq)
      have h1 := separated (Sum.inr false) (mem_univ false)
      have h2 := separated (Sum.inr true) (mem_univ true)
      change cc (pal 1)≠e.symm a at h1
      change cc (pal 2)≠e.symm a at h2
      rw [base] at h1 h2
      have zero : e.symm a=0 := onlyBase _ h1.symm h2.symm
      obtain ⟨bits,ok,colors⟩ := readPalette L cc proper base
      have sub : S⊆maskOf bits := by
        intro i hi
        apply (maskOfMem _ _).mpr
        apply (truthNonzero _).mp
        have h := separated (Sum.inl i) hi
        change cc (variablePin (Sum.inl (inputWire n w C i)) false)≠e.symm a at h
        rwa [zero,colors] at h
      exact down _ _ sub ((test _).mpr (decodeSuccess out fan reads bits ok))
    · exact .inl h

def verifierAt {n : ℕ} (f : Finset (Fin n)→Prop) (k : ℕ) : Prop :=
  ∃ (w : ℕ) (C : Circuit), PEqualNP.MetaComplexity.FanInTwo C ∧ ReadsBack (n+w) C ∧
    C.output < n+w+C.size ∧ n+w+C.size≤k ∧
    ∀ S, f S ↔ ∃ y : Fin w→Bool,C.eval (verifierInput S y)=true

def starAt {n : ℕ} (f : Finset (Fin n)→Prop) (k : ℕ) : Prop :=
  ∃ v≤k, ∃ (H : SimpleGraph (Fin v)) (p : Fin n⊕Bool → Fin v),
    Function.Injective p ∧ (∀ i,(graphNeighbors H i).card+portExtra p i≤4) ∧
    ∀ (S : Finset (Fin n)) (A : Finset Bool),
      (A≠univ ∨ f S) ↔ ∃ c a,properColor H c ∧
        (∀ i∈S,c (p (Sum.inl i))≠a) ∧ (∀ b∈A,c (p (Sum.inr b))≠a)

theorem paletteVCard (W Q : Type) [Fintype W] [Fintype Q] :
    Fintype.card (PaletteV W Q)=3+2*Fintype.card W+8*Fintype.card Q := by
  simp only [PaletteV,C3,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega

theorem paletteECard (W Q : Type) [Fintype W] [Fintype Q] :
    Fintype.card (PaletteE W Q)=3+3*Fintype.card W+15*Fintype.card Q := by
  simp only [PaletteE,C3,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega

theorem clauseCard (C : Circuit) : Fintype.card (ClauseKey C)=1+8*C.size := by
  simp [ClauseKey,C3,Fintype.card_sum,Fintype.card_prod,Nat.mul_comm]

theorem verifierToStar {n k : ℕ} {f : Finset (Fin n)→Prop} (empty : f ∅)
    (down : ∀ S T,S⊆T → f T → f S) (h : verifierAt f k) : starAt f (1200*(k+1)) := by
  obtain ⟨w,C,fan,rd,out,size,test⟩ := h
  obtain ⟨v,H,p,sz,inj,degree,sem⟩ :=
    splitEquivalence (palEdge (wireClauses (n+w) C out)) (graphPort n w C)
  refine ⟨v,?_,H,p,inj,degree,?_⟩
  · rw [paletteVCard,paletteECard,clauseCard,Fintype.card_fin,Fintype.card_sum,Fintype.card_fin,
      Fintype.card_bool] at sz
    omega
  · intro S A
    exact (paletteQueries f empty down C out fan rd test S A).trans ((sem (selected S A)).trans (by
      simp only [splitSpokes]))

theorem normalizeCenter {n v : ℕ} {G : SimpleGraph (Fin v)} {p : Fin n ⊕ Bool → Fin v} {S : Finset (Fin n)} :
    (∃ (c : Fin v → C3) (a : C3),properColor G c ∧
        (∀ i∈S,c (p (Sum.inl i))≠a) ∧ (∀ b : Bool,c (p (Sum.inr b))≠a)) ↔
      ∃ c,normalized G p S c := by
  constructor
  · rintro ⟨c,a,g,s,t⟩
    let e := Equiv.swap a (0:C3)
    have h : e a=0 := Equiv.swap_apply_left _ _
    refine ⟨e ∘ c,fun i j adj eq => g i j adj (e.injective eq),fun i hi eq => ?_,fun b eq => ?_⟩
    · exact s i hi (e.injective (eq.trans h.symm))
    · exact t b (e.injective (eq.trans h.symm))
  · rintro ⟨c,g,s,t⟩
    exact ⟨c,0,g,s,t⟩

theorem starToVerifier {n k : ℕ} {f : Finset (Fin n)→Prop} (h : starAt f k) :
    verifierAt f (1200*(k+1)) := by
  obtain ⟨v,vk,G,p,inj,degree,truth⟩ := h
  have deg : ∀ i,(graphNeighbors G i).card≤4 := fun i =>
    (Nat.le_add_right _ _).trans (degree i)
  obtain ⟨C,fan,back,output,size,sem⟩ := colorToVerifier G p inj deg
  refine ⟨v+v,C,fan,back,output,size.trans (by omega),fun S => ?_⟩
  have t := truth S (univ : Finset Bool)
  simp only [ne_self_iff_false,false_or,mem_univ,true_implies] at t
  exact t.trans (normalizeCenter.trans (sem S))

end PEqualNP.Outside.L_lib_3291_aux

open PEqualNP.Outside.L_lib_3291_aux in
theorem PEqualNP.Outside.L_lib_3291 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∃ c : Nat, 0 < c ∧ ∀ (n : Nat) (f : Finset (Fin n) → Prop),
    f ∅ → (∀ S T, S ⊆ T → f T → f S) →
    let verifier := fun (k : Nat) =>
      ∃ (w : Nat) (C : PEqualNP.CircuitLowerBounds.Circuit),
        PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+w) C ∧
        C.output < n+w+C.size ∧ n+w+C.size ≤ k ∧
        ∀ S, f S ↔ ∃ y : Fin w → Bool,
          C.eval ((List.ofFn (fun i : Fin n => decide (i ∈ S))) ++ List.ofFn y) = true
    let star := fun (k : Nat) => ∃ v ≤ k,
      ∃ (G : SimpleGraph (Fin v)) (port : Fin n ⊕ Bool → Fin v),
        Function.Injective port ∧
        (∀ u, (Finset.univ.filter (fun j => G.Adj u j)).card +
          (if ∃ i, port i = u then 1 else 0) ≤ 4) ∧
        ∀ (S : Finset (Fin n)) (A : Finset Bool),
          (A ≠ Finset.univ ∨ f S) ↔ ∃ (col : Fin v → Fin 3) (a : Fin 3),
            (∀ i j, G.Adj i j → col i ≠ col j) ∧
            (∀ i ∈ S, col (port (Sum.inl i)) ≠ a) ∧
            (∀ b ∈ A, col (port (Sum.inr b)) ≠ a)
    ∀ k : Nat, (verifier k → star (c*(k+1))) ∧ (star k → verifier (c*(k+1))) := by
  refine ⟨1200,by decide,?_⟩
  intro n f empty down
  change ∀ k, (verifierAt f k → starAt f (1200*(k+1))) ∧
    (starAt f k → verifierAt f (1200*(k+1)))
  exact fun k => ⟨verifierToStar empty down,starToVerifier⟩
