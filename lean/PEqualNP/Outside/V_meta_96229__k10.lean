import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96229__k10
namespace OneNotCut
open PEqualNP.CircuitLowerBounds PEqualNP.NotBracket

def wf (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem eval_eq (gs : List Gate) (o : ℕ) (x : List Bool) :
    Circuit.eval ⟨gs, o⟩ x = (wf gs x).getD o false := rfl

theorem wf_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    wf (gs ++ [g]) w = wf gs w ++ [g.op.eval (g.inputs.map fun i => (wf gs w).getD i false)] := by
  simp [wf, List.foldl_append]

theorem wf_len (gs : List Gate) : ∀ w : List Bool, (wf gs w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp [wf]
  | cons g gs ih =>
    intro w
    have := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    simp only [wf, List.foldl_cons] at this ⊢
    rw [this]; simp; omega

theorem wf_keep (gs : List Gate) : ∀ (w : List Bool) (i : ℕ), i < w.length →
    (wf gs w).getD i false = w.getD i false := by
  induction gs with
  | nil => intro w i _; rfl
  | cons g gs ih =>
    intro w i hi
    have := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) i (by simp; omega)
    simp only [wf, List.foldl_cons] at this ⊢
    rw [this]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem wf_prefix (pre post : List Gate) (w : List Bool) (i : ℕ)
    (hi : i < w.length + pre.length) :
    (wf (pre ++ post) w).getD i false = (wf pre w).getD i false := by
  have : wf (pre ++ post) w = wf post (wf pre w) := by simp [wf, List.foldl_append]
  rw [this]
  exact wf_keep post _ i (by rw [wf_len]; exact hi)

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

def beforeMap (n i : ℕ) : ℕ := if i<n then i else i+1
def afterMap (n p i : ℕ) : ℕ :=
  if i<n then i else if i<n+p then i+1 else if i=n+p then n else i
def mapped (k : ℕ → ℕ) (g : Gate) : Gate := ⟨g.op,g.inputs.map k⟩
def positive (gs : List Gate) : Prop :=
  ∀ g ∈ gs, (g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2

theorem inserted_read (x a : List Bool) (z : Bool) (i : ℕ) (d : Bool := false) :
    (x ++ z::a).getD (beforeMap x.length i) d = (x++a).getD i d := by
  unfold beforeMap
  by_cases low : i<x.length
  · simp only [ite_eq_left low]
    rw [List.getD_append _ _ _ _ low,List.getD_append _ _ _ _ low]
  · simp only [ite_eq_right low]
    rw [List.getD_append_right _ _ _ _ (by omega),List.getD_append_right _ _ _ _ (by omega)]
    rw [show i+1-x.length=(i-x.length)+1 by omega]
    rfl

theorem moved_read (x a b : List Bool) (z : Bool) (i : ℕ) :
    (x ++ z::(a++b)).getD (afterMap x.length a.length i) false =
    (x ++ (a ++ z::b)).getD i false := by
  unfold afterMap
  by_cases raw : i<x.length
  · simp only [ite_eq_left raw]
    rw [List.getD_append _ _ _ _ raw,List.getD_append _ _ _ _ raw]
  · simp only [ite_eq_right raw]
    by_cases pre : i<x.length+a.length
    · simp only [ite_eq_left pre]
      rw [List.getD_append_right _ _ _ _ (by omega),List.getD_append_right _ _ _ _ (by omega)]
      rw [show i+1-x.length=(i-x.length)+1 by omega]
      change (a++b).getD (i-x.length) false=(a++z::b).getD (i-x.length) false
      rw [List.getD_append _ _ _ _ (by omega),List.getD_append _ _ _ _ (by omega)]
    · simp only [ite_eq_right pre]
      by_cases atGate : i=x.length+a.length
      · subst i
        simp
      · simp only [ite_eq_right atGate]
        rw [List.getD_append_right _ _ _ _ (by omega),List.getD_append_right _ _ _ _ (by omega)]
        rw [show i-x.length=(i-x.length-1)+1 by omega]
        change (a++b).getD (i-x.length-1) false=(a++z::b).getD ((i-x.length-1)+1) false
        rw [List.getD_append_right _ _ _ _ (by omega),List.getD_append_right _ _ _ _ (by omega)]
        rw [show i-x.length-1+1-a.length=(i-x.length-1-a.length)+1 by omega]
        rfl

theorem gate_read (x y : List Bool) (k : ℕ → ℕ) (g : Gate)
    (same : ∀ i, y.getD (k i) false=x.getD i false) :
    (mapped k g).op.eval ((mapped k g).inputs.map fun j => y.getD j false) =
      g.op.eval (g.inputs.map fun j => x.getD j false) := by
  simp only [mapped,List.map_map,Function.comp_def,same]

theorem insert_run (gs : List Gate) (x : List Bool) (z : Bool) :
    ∃ a : List Bool, a.length=gs.length ∧ wf gs x=x++a ∧
      wf (gs.map (mapped (beforeMap x.length))) (x++[z])=x++z::a := by
  induction gs using List.reverseRecOn with
  | nil => exact ⟨[],rfl,by simp [wf],by simp [wf]⟩
  | append_singleton pre g ih =>
    obtain ⟨a,len,old,fresh⟩ := ih
    let value := g.op.eval (g.inputs.map fun j => (x++a).getD j false)
    refine ⟨a++[value],by simp [len],?_,?_⟩
    · rw [wf_snoc,old]
      simp [value,List.append_assoc]
    · simp only [List.map_append,List.map_cons,List.map_nil,wf_snoc,fresh]
      rw [gate_read _ _ _ _ (fun i => inserted_read x a z i)]
      simp [value,List.append_assoc]

theorem move_run (gs : List Gate) (x a : List Bool) (z : Bool) :
    ∃ b : List Bool, b.length=gs.length ∧ wf gs (x++(a++[z]))=x++(a++z::b) ∧
      wf (gs.map (mapped (afterMap x.length a.length))) (x++z::a)=x++z::(a++b) := by
  induction gs using List.reverseRecOn with
  | nil => exact ⟨[],rfl,by simp [wf],by simp [wf]⟩
  | append_singleton pre g ih =>
    obtain ⟨b,len,old,fresh⟩ := ih
    let value := g.op.eval (g.inputs.map fun j => (x++(a++z::b)).getD j false)
    refine ⟨b++[value],by simp [len],?_,?_⟩
    · rw [wf_snoc,old]
      simp [value,List.append_assoc]
    · simp only [List.map_append,List.map_cons,List.map_nil,wf_snoc,fresh]
      rw [gate_read _ _ _ _ (moved_read x a b z)]
      simp [value,List.append_assoc]

theorem positive_map {gs : List Gate} (law : positive gs) (k : ℕ → ℕ) :
    positive (gs.map (mapped k)) := by
  rintro g hg
  obtain ⟨g,h,rfl⟩ := List.mem_map.mp hg
  simpa [mapped] using law g h

theorem positive_append {a b : List Gate} (ha : positive a) (hb : positive b) : positive (a++b) := by
  intro g hg
  exact (List.mem_append.mp hg).elim (ha g) (hb g)

theorem mono_wire {k : ℕ} {gs : List Gate} (law : positive gs) (i : ℕ) :
    Monotone (fun x : Fin k → Bool => (wf gs (List.ofFn x)).getD i false) := by
  intro x y le
  let vx := (wf gs (List.ofFn x)).getD i false
  let vy := (wf gs (List.ofFn y)).getD i false
  change vx ≤ vy
  by_cases high : vx=true
  · have rise (j : Fin k) (h : x j=true) : y j=true := by
      have order := le j
      rw [h] at order
      exact le_antisymm le_top order
    have top : vy=true := mono2 gs law (List.ofFn x) (List.ofFn y) (by simp)
      (ofFn_mono k x y rise) i high
    rw [high,top]
  · cases v : vx <;> simp_all only [Bool.false_eq_true,not_false_eq_true,not_true_eq_false]
    exact bot_le

theorem ofFn_withZ {n : ℕ} (x : Fin n → Bool) (z : Bool) :
    List.ofFn (withZ x z)=List.ofFn x++[z] := by
  rw [List.ofFn_succ']
  simp [withZ]

def body (n : ℕ) (a b : List Gate) :=
  a.map (mapped (beforeMap n)) ++ b.map (mapped (afterMap n a.length))
def port (n : ℕ) (a : List Gate) (g : Gate) := g.inputs.headD (n+a.length)
def extra (n : ℕ) (a : List Gate) (g : Gate) : List Gate :=
  if port n a g<n+a.length then [] else [⟨.or,[]⟩]
def result (n : ℕ) (a : List Gate) (g : Gate) (b : List Gate) : Circuit :=
  ⟨body n a b ++ extra n a g,0⟩
def hidden (n : ℕ) (a : List Gate) (g : Gate) (b : List Gate) : ℕ :=
  if port n a g<n+a.length then beforeMap n (port n a g) else n+1+(body n a b).length
def originalHidden (n : ℕ) (a : List Gate) (g : Gate) (x : Fin n → Bool) :=
  (wf a (List.ofFn x)).getD (port n a g) false

theorem body_length (n : ℕ) (a b : List Gate) : (body n a b).length=a.length+b.length := by
  simp [body]
theorem extra_small (n : ℕ) (a : List Gate) (g : Gate) : (extra n a g).length≤1 := by
  unfold extra
  split <;> simp
theorem before_bound {n p w : ℕ} (h : w<n+p) : beforeMap n w<n+1+p := by
  unfold beforeMap
  split <;> omega
theorem after_bound {n p q w : ℕ} (h : w<n+p+1+q) : afterMap n p w<n+1+(p+q) := by
  unfold afterMap
  split_ifs <;> omega
theorem body_positive (n : ℕ) {a b : List Gate} (ha : positive a) (hb : positive b) :
    positive (body n a b) := positive_append (positive_map ha _) (positive_map hb _)
theorem result_positive (n : ℕ) {a b : List Gate} (g : Gate) (ha : positive a) (hb : positive b) :
    positive (result n a g b).gates := by
  apply positive_append (body_positive n ha hb)
  unfold extra
  split <;> simp [positive]

theorem wf_app (a b : List Gate) (x : List Bool) : wf (a++b) x=wf b (wf a x) := by
  simp [wf,List.foldl_append]
theorem neg_value (g : Gate) (neg : g.op=.not) (w : List Bool) (k : ℕ) (len : w.length=k) :
    g.op.eval (g.inputs.map fun j => w.getD j false)= !(w.getD (g.inputs.headD k) false) := by
  rw [neg]
  cases e : g.inputs with
  | nil =>
    change (!false) = !(w.getD k false)
    rw [List.getD_eq_default _ _ (by omega)]
  | cons j tail => rfl

theorem before_read (n : ℕ) (a : List Gate) (x : Fin n → Bool) (z : Bool) (i : ℕ) :
    (wf (a.map (mapped (beforeMap n))) (List.ofFn x++[z])).getD (beforeMap n i) false =
      (wf a (List.ofFn x)).getD i false := by
  obtain ⟨values,_,old,fresh⟩ := insert_run a (List.ofFn x) z
  simp only [List.length_ofFn] at fresh
  rw [old,fresh]
  simpa only [List.length_ofFn] using inserted_read (List.ofFn x) values z i

theorem simulate (n : ℕ) (a b : List Gate) (g : Gate) (neg : g.op=.not)
    (x : Fin n → Bool) (i : ℕ) :
    (wf (body n a b) (List.ofFn x++[!(originalHidden n a g x)])).getD (afterMap n a.length i) false =
      (wf (a++g::b) (List.ofFn x)).getD i false := by
  let xs := List.ofFn x
  let z := !(originalHidden n a g x)
  have nx : xs.length=n := by simp [xs]
  obtain ⟨initial,p,old,fresh⟩ := insert_run a xs z
  obtain ⟨tail,_,left,right⟩ := move_run b xs initial z
  rw [nx] at fresh
  rw [nx,p] at right
  have value : g.op.eval (g.inputs.map fun j => (wf a xs).getD j false)=z :=
    neg_value g neg _ _ (by rw [wf_len,nx])
  have actual : wf (a++g::b) xs=xs++(initial++z::tail) := by
    rw [wf_app]
    change wf b ((wf a xs)++[g.op.eval (g.inputs.map fun j => (wf a xs).getD j false)])=_
    rw [value,old,List.append_assoc,left]
  have copied : wf (body n a b) (xs++[z])=xs++z::(initial++tail) := by
    rw [body,wf_app,fresh,right]
  change (wf (body n a b) (xs++[z])).getD (afterMap n a.length i) false=(wf (a++g::b) xs).getD i false
  rw [actual,copied]
  simpa only [nx,p] using moved_read xs initial tail z i

def flags (gs : List Gate) (v : List Bool) : List Bool :=
  gs.foldl (fun d g => d++[g.inputs.any fun j => d.getD j false]) v
theorem flags_snoc (a : List Gate) (g : Gate) (v : List Bool) :
    flags (a++[g]) v=flags a v++[g.inputs.any fun j => (flags a v).getD j false] := by
  simp [flags,List.foldl_append]
theorem flags_len (gs : List Gate) (v : List Bool) : (flags gs v).length=v.length+gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [flags]
  | append_singleton p g ih => rw [flags_snoc]; simp [ih,Nat.add_assoc]
theorem flags_keep (gs : List Gate) (v : List Bool) {i : ℕ} (bound : i<v.length) :
    (flags gs v).getD i true=v.getD i true := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton p g ih =>
    rw [flags_snoc,List.getD_append _ _ _ _ (by rw [flags_len]; omega),ih]
theorem flags_app (a b : List Gate) (v : List Bool) : flags (a++b) v=flags b (flags a v) := by
  simp [flags,List.foldl_append]

theorem before_flags (n : ℕ) (a : List Gate) :
    flags (a.map (mapped (beforeMap n))) (List.replicate n false++[true]) =
      List.replicate n false++true::List.replicate a.length false := by
  induction a using List.reverseRecOn with
  | nil => simp [flags]
  | append_singleton a g ih =>
    simp only [List.map_append,List.map_cons,List.map_nil,flags_snoc,ih]
    have zero (i : ℕ) : (List.replicate n false++true::List.replicate a.length false).getD
        (beforeMap n i) false=false := by
      have same := inserted_read (List.replicate n false) (List.replicate a.length false) true i
      rw [List.length_replicate,←List.replicate_add] at same
      simpa [List.getD_eq_getElem?_getD] using same
    have step : (mapped (beforeMap n) g).inputs.any (fun j =>
        (List.replicate n false++true::List.replicate a.length false).getD j false)=false := by
      simp [mapped,List.any_map,Function.comp_def]
      exact fun i _ => zero i
    rw [step]
    simp [List.append_assoc,List.replicate_succ']

theorem hidden_bound (n : ℕ) (a b : List Gate) (g : Gate) :
    hidden n a g b<n+1+(result n a g b).size := by
  unfold hidden
  split
  · rename_i small
    have := before_bound small
    simp [result,Circuit.size,body_length,extra,small]
    omega
  · rename_i large
    simp [result,Circuit.size,extra,large]

theorem hidden_flag (n : ℕ) (a b : List Gate) (g : Gate) :
    (zReach n (result n a g b)).getD (hidden n a g b) true=false := by
  let v := List.replicate n false++[true]
  change (flags (body n a b++extra n a g) v).getD (hidden n a g b) true=false
  by_cases small : port n a g<n+a.length
  · simp only [extra,small,ite_true,List.append_nil,hidden,body,flags_app]
    rw [flags_keep _ _ (by rw [flags_len]; simp [v]; exact before_bound small),before_flags]
    have read := inserted_read (List.replicate n false) (List.replicate a.length false) true (port n a g) true
    rw [List.length_replicate,←List.replicate_add] at read
    apply read.trans
    rw [List.getD_eq_getElem _ _ (by simpa using small)]
    simp
  · simp only [extra,small,ite_false,hidden,flags_snoc,List.any_nil]
    have length : (flags (body n a b) v).length=n+1+(body n a b).length := by simp [flags_len,v]
    rw [←length]
    simp

theorem hidden_value (n : ℕ) (a b : List Gate) (g : Gate) (x : Fin n → Bool) (z : Bool) :
    PEqualNP.NotBracket.wireValue (result n a g b) (List.ofFn x++[z]) (hidden n a g b)=originalHidden n a g x := by
  change (wf (body n a b++extra n a g) (List.ofFn x++[z])).getD (hidden n a g b) false=_
  by_cases small : port n a g<n+a.length
  · simp only [extra,small,ite_true,List.append_nil,hidden,body]
    rw [wf_prefix _ _ _ _ (by simp; exact before_bound small)]
    exact before_read n a x z _
  · simp only [extra,small,ite_false,hidden,wf_snoc,GateOp.eval,List.map_nil,List.any_nil]
    have length : (wf (body n a b) (List.ofFn x++[z])).length=n+1+(body n a b).length := by simp [wf_len]
    rw [←length,getD_snoc_eq]
    exact (List.getD_eq_default _ _ (by rw [wf_len,List.length_ofFn]; omega)).symm

abbrev Family (n m : ℕ) := Fin m → (Fin n → Bool) → Bool

theorem build_bracket (n m : ℕ) (f : Family n m) (mono : ∀ i, Monotone (f i))
    (a b : List Gate) (g : Gate) (out : Fin m → ℕ) (neg : g.op=.not)
    (ha : positive a) (hb : positive b) (visible : ∀ i, out i<n+a.length+1+b.length)
    (computes : ∀ (i : Fin m) (x : Fin n → Bool), (wf (a++g::b) (List.ofFn x)).getD (out i) false=f i x) :
    HasBracketCost n m f (result n a g b).size := by
  let D := result n a g b
  let mark := fun i => afterMap n a.length (out i)
  let G := fun (i : Fin m) (y : Fin (n+1) → Bool) => (wf D.gates (List.ofFn y)).getD (mark i) false
  let h := originalHidden n a g
  have legal : positive D.gates := result_positive n g ha hb
  have beforeExtra (i : Fin m) : mark i < n+1+(body n a b).length := by
    rw [body_length]
    exact after_bound (visible i)
  have valid (i : Fin m) : mark i<n+1+D.size := by
    have small:=beforeExtra i
    change mark i < n+1+(body n a b++extra n a g).length
    rw [List.length_append]
    omega
  have plug (i : Fin m) (x : Fin n → Bool) : G i (withZ x (!(h x)))=f i x := by
    change (wf (body n a b++extra n a g) (List.ofFn (withZ x _))).getD (mark i) false=_
    rw [ofFn_withZ,wf_prefix _ _ _ _ (by simpa using beforeExtra i)]
    exact (simulate n a b g neg x (out i)).trans (computes i x)
  refine ⟨G,h,⟨mono,fun i => mono_wire legal (mark i),mono_wire ha (port n a g),plug⟩,
    D,mark,hidden n a g b,?_,le_rfl,?_⟩
  · exact ⟨fun k hk => (legal k hk).1,fun k hk => (legal k hk).2,valid,
      hidden_bound n a b g,hidden_flag n a b g⟩
  · intro x z
    refine ⟨fun i => ?_,hidden_value n a b g x z⟩
    change (wf D.gates (List.ofFn x++[z])).getD (mark i) false =
      (wf D.gates (List.ofFn (withZ x z))).getD (mark i) false
    rw [ofFn_withZ]

def signed (gs : List Gate) : Prop :=
  ∀ g ∈ gs, (g.op=.and ∨ g.op=.or ∨ g.op=.not) ∧ g.inputs.length≤2
def feedsWire (n : ℕ) (gs : List Gate) : Prop :=
  ∀ (a b : List Gate) (g : Gate), gs=a++g::b → g.op=.not →
    g.inputs.headD (n+a.length)<n+a.length

theorem split_one (gs : List Gate) (one : notCount ⟨gs,0⟩=1) :
    ∃ (a : List Gate) (g : Gate) (b : List Gate), gs=a++g::b ∧ g.op=.not ∧
      (∀ k ∈ a, k.op≠.not) ∧ ∀ k ∈ b, k.op≠.not := by
  induction gs with
  | nil => simp [notCount] at one
  | cons k rest ih =>
    by_cases yes : k.op=.not
    · have zero : notCount ⟨rest,0⟩=0 := by simpa [notCount,yes] using one
      refine ⟨[],k,rest,rfl,yes,by simp,?_⟩
      simpa [notCount] using zero
    · have one' : notCount ⟨rest,0⟩=1 := by simpa [notCount,yes] using one
      obtain ⟨a,g,b,shape,neg,pre,post⟩:=ih one'
      refine ⟨k::a,g,b,by simp [shape],neg,?_,post⟩
      intro j member
      rcases List.mem_cons.mp member with rfl | h
      · exact yes
      · exact pre _ h

theorem raise_bracket {n m s t : ℕ} {f : Family n m} (le : s≤t) (br : HasBracketCost n m f s) :
    HasBracketCost n m f t := by
  obtain ⟨G,h,spec,C,ports,hidden,legal,sz,eval⟩:=br
  exact ⟨G,h,spec,C,ports,hidden,legal,sz.trans le,eval⟩

theorem cut_witness (n m : ℕ) (f : Family n m) (mono : ∀ i, Monotone (f i))
    (C : Circuit) (out : Fin m → ℕ) (law : signed C.gates) (one : notCount C=1)
    (visible : ∀ i, out i<n+C.size)
    (compute : ∀ (i : Fin m) (x : Fin n → Bool), PEqualNP.NotBracket.wireValue C (List.ofFn x) (out i)=f i x) :
    HasBracketCost n m f C.size ∧ (feedsWire n C.gates → HasBracketCost n m f (C.size-1)) := by
  obtain ⟨gs,dest⟩:=C
  obtain ⟨a,g,b,shape,neg,pre,post⟩:=split_one gs one
  subst gs
  have ha : positive a := by
    intro k hk
    obtain ⟨op,arity⟩:=law k (by simp [hk])
    exact ⟨op.imp_right (fun alt => alt.resolve_right (pre _ hk)),arity⟩
  have hb : positive b := by
    intro k hk
    obtain ⟨op,arity⟩:=law k (by simp [hk])
    exact ⟨op.imp_right (fun alt => alt.resolve_right (post _ hk)),arity⟩
  have observable (i : Fin m) : out i<n+a.length+1+b.length := by
    have t:=visible i
    simp only [Circuit.size,List.length_append,List.length_cons] at t
    omega
  have br:=build_bracket n m f mono a b g out neg ha hb observable compute
  constructor
  · apply raise_bracket _ br
    change (body n a b++extra n a g).length≤(a++g::b).length
    simp only [List.length_append,body_length,List.length_cons]
    have := extra_small n a g
    omega
  · intro usable
    have present : port n a g<n+a.length := usable a b g rfl neg
    apply raise_bracket _ br
    change (body n a b++extra n a g).length≤(a++g::b).length-1
    simp [extra,present,body_length]

end OneNotCut

theorem OneNotCut :
    (∀ (n m s : ℕ) (f : Fin m → (Fin n → Bool) → Bool), (∀ i, Monotone (f i)) →
      PEqualNP.NotBracket.HasOneNotCost n m f s → PEqualNP.NotBracket.HasBracketCost n m f s) ∧
    (∀ (n m s : ℕ) (f : Fin m → (Fin n → Bool) → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit)
      (out : Fin m → ℕ), (∀ i, Monotone (f i)) →
      (∀ g ∈ C.gates,
        (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨
          g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) →
      PEqualNP.NotBracket.notCount C = 1 → C.size ≤ (s + 1) → (∀ i, out i < n + C.size) →
      (∀ (i : Fin m) (x : Fin n → Bool), PEqualNP.NotBracket.wireValue C (List.ofFn x) (out i) = f i x) →
      (∀ (a b : List PEqualNP.CircuitLowerBounds.Gate) (g : PEqualNP.CircuitLowerBounds.Gate),
        C.gates = a ++ (g :: b) → g.op = PEqualNP.CircuitLowerBounds.GateOp.not →
          g.inputs.headD (n + a.length) < n + a.length) →
      PEqualNP.NotBracket.HasBracketCost n m f s) := by
  constructor
  · rintro n m s f mono ⟨C,out,legal,one,size,ports,eval⟩
    exact OneNotCut.raise_bracket size (OneNotCut.cut_witness n m f mono C out legal one ports eval).1
  · intro n m s f C out mono legal one size ports eval proper
    exact OneNotCut.raise_bracket (by omega) ((OneNotCut.cut_witness n m f mono C out legal one ports eval).2 proper)

namespace OneNotGlue
open PEqualNP.CircuitLowerBounds PEqualNP.NotBracket

def wf (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem eval_eq (gs : List Gate) (o : ℕ) (x : List Bool) :
    Circuit.eval ⟨gs, o⟩ x = (wf gs x).getD o false := rfl

theorem wf_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    wf (gs ++ [g]) w = wf gs w ++ [g.op.eval (g.inputs.map fun i => (wf gs w).getD i false)] := by
  simp [wf, List.foldl_append]

theorem wf_len (gs : List Gate) : ∀ w : List Bool, (wf gs w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp [wf]
  | cons g gs ih =>
    intro w
    have := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    simp only [wf, List.foldl_cons] at this ⊢
    rw [this]; simp; omega

theorem wf_keep (gs : List Gate) : ∀ (w : List Bool) (i : ℕ), i < w.length →
    (wf gs w).getD i false = w.getD i false := by
  induction gs with
  | nil => intro w i _; rfl
  | cons g gs ih =>
    intro w i hi
    have := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) i (by simp; omega)
    simp only [wf, List.foldl_cons] at this ⊢
    rw [this]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem wf_prefix (pre post : List Gate) (w : List Bool) (i : ℕ)
    (hi : i < w.length + pre.length) :
    (wf (pre ++ post) w).getD i false = (wf pre w).getD i false := by
  have : wf (pre ++ post) w = wf post (wf pre w) := by simp [wf, List.foldl_append]
  rw [this]
  exact wf_keep post _ i (by rw [wf_len]; exact hi)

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

inductive Ref where
  | early (i : ℕ)
  | late (i : ℕ)
  | missing
  deriving DecidableEq
def Ref.lateFlag : Ref → Bool
  | .late _ => true
  | _ => false
def Ref.value (E L : List Bool) : Ref → Bool
  | .early i => E.getD i false
  | .late i => L.getD i false
  | .missing => false
def Ref.valid (e l : ℕ) : Ref → Prop
  | .early i => i<e
  | .late i => i<l
  | .missing => False
def Ref.earlyOK (e : ℕ) : Ref → Prop
  | .early i => i<e
  | _ => True
def Ref.earlyPort (absent : ℕ) : Ref → ℕ
  | .early i => i
  | _ => absent
def Ref.physical (base absent : ℕ) : Ref → ℕ
  | .early i => i
  | .late i => base+i
  | .missing => absent

structure Tagged where
  op : GateOp
  inputs : List Ref
structure Banks where
  early : List Gate
  late : List Tagged
  labels : List Ref

def initial (n : ℕ) : Banks := ⟨[],[],(List.range n).map Ref.early ++ [.late 0]⟩
def arguments (p : Banks) (g : Gate) := g.inputs.map fun i => p.labels.getD i .missing
def newEarly (n : ℕ) (p : Banks) (g : Gate) : Gate :=
  ⟨g.op,(arguments p g).map (Ref.earlyPort (n+p.early.length))⟩
def newLate (p : Banks) (g : Gate) : Tagged := ⟨g.op,arguments p g⟩
def earlyStep (n : ℕ) (p : Banks) (g : Gate) : Banks :=
  ⟨p.early++[newEarly n p g],p.late,p.labels++[.early (n+p.early.length)]⟩
def lateStep (p : Banks) (g : Gate) : Banks :=
  ⟨p.early,p.late++[newLate p g],p.labels++[.late (1+p.late.length)]⟩
def advance (n : ℕ) (p : Banks) (g : Gate) : Banks :=
  if (arguments p g).any Ref.lateFlag then lateStep p g else earlyStep n p g
def plan (n : ℕ) (gs : List Gate) := gs.foldl (advance n) (initial n)
theorem plan_snoc (n : ℕ) (gs : List Gate) (g : Gate) :
    plan n (gs++[g])=advance n (plan n gs) g := by simp [plan,List.foldl_append]

def Well (n : ℕ) (p : Banks) : Prop :=
  (∀ r∈p.labels, r.valid (n+p.early.length) (1+p.late.length)) ∧
  ∀ g∈p.late, ∀ r∈g.inputs, r.earlyOK (n+p.early.length)

theorem valid_mono {r : Ref} {e e' l l' : ℕ} (h : r.valid e l) (he : e≤e') (hl : l≤l') :
    r.valid e' l' := by cases r <;> simp_all [Ref.valid] <;> omega
theorem valid_early {r : Ref} {e l : ℕ} (h : r.valid e l) : r.earlyOK e := by
  cases r <;> simp_all [Ref.valid,Ref.earlyOK]
theorem early_mono {r : Ref} {e e' : ℕ} (h : r.earlyOK e) (le : e≤e') : r.earlyOK e' := by
  cases r <;> simp_all [Ref.earlyOK]
  omega

theorem initial_well (n : ℕ) : Well n (initial n) := by
  constructor
  · intro r hr
    simp only [initial,List.mem_append,List.mem_map,List.mem_range,List.mem_singleton] at hr
    rcases hr with ⟨i,hi,rfl⟩ | rfl
    · simpa [initial,Ref.valid] using hi
    · simp [initial,Ref.valid]
  · simp [initial]

theorem arguments_early {n : ℕ} {p : Banks} (well : Well n p) (g : Gate) :
    ∀ r∈arguments p g, r.earlyOK (n+p.early.length) := by
  intro r hr
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp hr
  by_cases live : i<p.labels.length
  · rw [List.getD_eq_getElem _ _ live]
    exact valid_early (well.1 _ (List.getElem_mem live))
  · rw [List.getD_eq_default _ _ (by omega)]
    trivial

theorem early_well {n : ℕ} {p : Banks} (well : Well n p) (g : Gate) : Well n (earlyStep n p g) := by
  constructor
  · intro r hr
    change r∈p.labels++[.early (n+p.early.length)] at hr
    simp only [List.mem_append,List.mem_singleton] at hr
    rcases hr with hold | rfl
    · exact valid_mono (well.1 _ hold) (by simp [earlyStep]) (by simp [earlyStep])
    · simp [earlyStep,Ref.valid]
  · intro k hk r hr
    exact early_mono (well.2 k hk r hr) (by simp [earlyStep])

theorem late_well {n : ℕ} {p : Banks} (well : Well n p) (g : Gate) : Well n (lateStep p g) := by
  constructor
  · intro r hr
    change r∈p.labels++[.late (1+p.late.length)] at hr
    simp only [List.mem_append,List.mem_singleton] at hr
    rcases hr with hold | rfl
    · exact valid_mono (well.1 _ hold) (by simp [lateStep]) (by simp [lateStep])
    · simp [lateStep,Ref.valid]
  · intro k hk r hr
    change k∈p.late++[newLate p g] at hk
    simp only [List.mem_append,List.mem_singleton] at hk
    rcases hk with old | rfl
    · exact well.2 _ old _ hr
    · exact arguments_early well g r hr

theorem plan_well (n : ℕ) (gs : List Gate) : Well n (plan n gs) := by
  induction gs using List.reverseRecOn with
  | nil => exact initial_well n
  | append_singleton a g ih =>
    rw [plan_snoc,advance]
    split
    · exact late_well ih g
    · exact early_well ih g

theorem sizes (n : ℕ) (gs : List Gate) :
    (plan n gs).early.length+(plan n gs).late.length=gs.length ∧
      (plan n gs).labels.length=n+1+gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [plan,initial]
  | append_singleton a g ih =>
    rw [plan_snoc,advance]
    split <;> simp only [earlyStep,lateStep,List.length_append,List.length_singleton] <;> omega

def depRun (gs : List Gate) (w : List Bool) :=
  gs.foldl (fun d g => d++[g.inputs.any fun j => d.getD j false]) w
theorem dep_snoc (a : List Gate) (g : Gate) (w : List Bool) :
    depRun (a++[g]) w=depRun a w++[g.inputs.any fun j => (depRun a w).getD j false] := by
  simp [depRun,List.foldl_append]

theorem lookup_map {α β : Type} (f : α → β) (l : List α) (i : ℕ) (d : α) :
    (l.map f).getD i (f d)=f (l.getD i d) := by
  by_cases hi : i<l.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hi),List.getD_eq_getElem _ _ hi]
    simp
  · rw [List.getD_eq_default _ _ (by simp; omega),List.getD_eq_default _ _ (by omega)]

theorem flags_match (n : ℕ) (gs : List Gate) :
    (plan n gs).labels.map Ref.lateFlag=depRun gs (List.replicate n false++[true]) := by
  induction gs using List.reverseRecOn with
  | nil => simp [plan,initial,depRun,List.map_map,Function.comp_def,Ref.lateFlag]
  | append_singleton a g ih =>
    rw [dep_snoc,←ih,plan_snoc]
    let p:=plan n a
    have query (j : ℕ) : (p.labels.map Ref.lateFlag).getD j false =
        (p.labels.getD j .missing).lateFlag := lookup_map Ref.lateFlag p.labels j .missing
    have bit : (g.inputs.any fun j => (p.labels.map Ref.lateFlag).getD j false) =
        (arguments p g).any Ref.lateFlag := by
      simp only [arguments,List.any_map,Function.comp_def,query]
    change (advance n p g).labels.map Ref.lateFlag = p.labels.map Ref.lateFlag ++ [_]
    rw [bit,advance]
    split <;> simp_all [lateStep,earlyStep,Ref.lateFlag]

def positive (gs : List Gate) : Prop :=
  ∀ g∈gs, (g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2
def taggedLegal (gs : List Tagged) : Prop :=
  ∀ g∈gs, (g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2
theorem positive_banks (n : ℕ) (gs : List Gate) (law : positive gs) :
    positive (plan n gs).early ∧ taggedLegal (plan n gs).late := by
  induction gs using List.reverseRecOn with
  | nil => simp [plan,initial,positive,taggedLegal]
  | append_singleton a g ih =>
    have used:=law g (by simp)
    obtain ⟨ea,la⟩:=ih (fun k hk => law k (by simp [hk]))
    rw [plan_snoc,advance]
    split
    · refine ⟨ea,?_⟩
      intro k hk
      change k∈(plan n a).late++[newLate (plan n a) g] at hk
      simp only [List.mem_append,List.mem_singleton] at hk
      rcases hk with old | rfl
      · exact la _ old
      · simpa [newLate,arguments] using used
    · refine ⟨?_,la⟩
      intro k hk
      change k∈(plan n a).early++[newEarly n (plan n a) g] at hk
      simp only [List.mem_append,List.mem_singleton] at hk
      rcases hk with old | rfl
      · exact ea _ old
      · simpa [newEarly,arguments] using used

def runTagged (gs : List Tagged) (E L : List Bool) : List Bool :=
  gs.foldl (fun v g => v++[g.op.eval (g.inputs.map (Ref.value E v))]) L
theorem tagged_snoc (gs : List Tagged) (g : Tagged) (E L : List Bool) :
    runTagged (gs++[g]) E L = runTagged gs E L ++
      [g.op.eval (g.inputs.map (Ref.value E (runTagged gs E L)))] := by
  simp [runTagged,List.foldl_append]
theorem tagged_len (gs : List Tagged) (E L : List Bool) :
    (runTagged gs E L).length=L.length+gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [runTagged]
  | append_singleton a g ih => rw [tagged_snoc]; simp [ih,Nat.add_assoc]

theorem value_early_snoc (r : Ref) (E L : List Bool) (v : Bool) (ok : r.earlyOK E.length) :
    r.value (E++[v]) L=r.value E L := by
  cases r with
  | early j => exact List.getD_append E [v] false j ok
  | late _ => rfl
  | missing => rfl
theorem value_late_snoc (r : Ref) (E L : List Bool) (v : Bool) (ok : r.valid E.length L.length) :
    r.value E (L++[v])=r.value E L := by
  cases r with
  | early _ => rfl
  | late j => exact List.getD_append L [v] false j ok
  | missing => rfl
theorem stable_tagged (gs : List Tagged) (E L : List Bool) (v : Bool)
    (valid : ∀ g∈gs, ∀ r∈g.inputs, r.earlyOK E.length) :
    runTagged gs (E++[v]) L=runTagged gs E L := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton a g ih =>
    rw [tagged_snoc,tagged_snoc,ih (fun k hk => valid k (by simp [hk]))]
    have same : g.inputs.map (Ref.value (E++[v]) (runTagged a E L)) =
        g.inputs.map (Ref.value E (runTagged a E L)) := by
      apply List.map_congr_left
      intro r hr
      exact value_early_snoc r E _ v (valid g (by simp) r hr)
    rw [same]

def decoded (p : Banks) (xs : List Bool) (z : Bool) : List Bool :=
  let E := wf p.early xs
  let L := runTagged p.late E [z]
  p.labels.map (Ref.value E L)
theorem initial_decoded (n : ℕ) (xs : List Bool) (z : Bool) (len : xs.length=n) :
    decoded (initial n) xs z=xs++[z] := by
  subst n
  have copy : (List.range xs.length).map (fun j => xs.getD j false)=xs := by
    apply List.ext_getElem
    · simp
    · intro i ha hb
      simp only [List.getElem_map,List.getElem_range]
      exact List.getD_eq_getElem xs false hb
  simpa [decoded,initial,wf,runTagged,List.map_map,Function.comp_def,Ref.value] using
    congrArg (fun l => l++[z]) copy

theorem value_early_port (r : Ref) (E L : List Bool) (no : r.lateFlag=false) :
    E.getD (r.earlyPort E.length) false=r.value E L := by
  cases r with
  | early i => rfl
  | late i => contradiction
  | missing => exact List.getD_eq_default _ _ le_rfl

theorem advance_decoded (n : ℕ) (p : Banks) (g : Gate) (xs : List Bool) (z : Bool)
    (len : xs.length=n) (well : Well n p) :
    decoded (advance n p g) xs z = decoded p xs z ++
      [g.op.eval (g.inputs.map fun j => (decoded p xs z).getD j false)] := by
  let E:=wf p.early xs
  let L:=runTagged p.late E [z]
  let value:=g.op.eval ((arguments p g).map (Ref.value E L))
  have elen : E.length=n+p.early.length := by simp [E,wf_len,len]
  have llen : L.length=1+p.late.length := by simp [L,tagged_len]
  have valid (r : Ref) (hr : r∈p.labels) : r.valid E.length L.length := by
    rw [elen,llen]
    exact well.1 _ hr
  have stepValue : g.op.eval (g.inputs.map fun j => (decoded p xs z).getD j false)=value := by
    unfold value arguments
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    exact lookup_map (Ref.value E L) p.labels i .missing
  rw [stepValue,advance]
  split
  · have formed : runTagged (p.late++[newLate p g]) E [z]=L++[value] := tagged_snoc _ _ _ _
    change (p.labels++[Ref.late (1+p.late.length)]).map (Ref.value E (runTagged (p.late++[newLate p g]) E [z])) =
      p.labels.map (Ref.value E L)++[value]
    rw [formed,List.map_append]
    have keep : p.labels.map (Ref.value E (L++[value]))=p.labels.map (Ref.value E L) :=
      List.map_congr_left (fun r hr => value_late_snoc r E L value (valid r hr))
    rw [keep,←llen]
    simp [Ref.value]
  · rename_i noLate
    have portOK (r : Ref) (hr : r∈arguments p g) : r.lateFlag=false := by
      cases eq : r.lateFlag with
      | false => rfl
      | true => exact (noLate (List.any_eq_true.mpr ⟨r,hr,eq⟩)).elim
    have inputs : ((arguments p g).map (Ref.earlyPort (n+p.early.length))).map (fun j => E.getD j false) =
        (arguments p g).map (Ref.value E L) := by
      rw [List.map_map,←elen]
      exact List.map_congr_left (fun r hr => value_early_port r E L (portOK r hr))
    have formed : wf (p.early++[newEarly n p g]) xs=E++[value] := by
      rw [wf_snoc]
      change E++[g.op.eval (((arguments p g).map (Ref.earlyPort (n+p.early.length))).map (fun i => E.getD i false))] =
        E++[g.op.eval ((arguments p g).map (Ref.value E L))]
      rw [inputs]
    have past : runTagged p.late (E++[value]) [z]=L :=
      stable_tagged p.late E [z] value (fun k hk r hr => elen ▸ well.2 k hk r hr)
    have keep : p.labels.map (Ref.value (E++[value]) L)=p.labels.map (Ref.value E L) :=
      List.map_congr_left (fun r hr => value_early_snoc r E L value (valid_early (valid r hr)))
    change (p.labels++[Ref.early (n+p.early.length)]).map (Ref.value (wf (p.early++[newEarly n p g]) xs)
      (runTagged p.late (wf (p.early++[newEarly n p g]) xs) [z]))=p.labels.map (Ref.value E L)++[value]
    rw [formed,past,List.map_append,keep,←elen]
    simp [Ref.value]

theorem decoded_run (n : ℕ) (gs : List Gate) (xs : List Bool) (z : Bool) (len : xs.length=n) :
    decoded (plan n gs) xs z=wf gs (xs++[z]) := by
  induction gs using List.reverseRecOn with
  | nil => exact initial_decoded n xs z len
  | append_singleton a g ih =>
    rw [plan_snoc,advance_decoded n _ g xs z len (plan_well n a),ih,wf_snoc]

theorem read_label (n : ℕ) (gs : List Gate) (xs : List Bool) (z : Bool) (i : ℕ) (len : xs.length=n) :
    let p:=plan n gs
    let E:=wf p.early xs
    let L:=runTagged p.late E [z]
    (p.labels.getD i .missing).value E L=(wf gs (xs++[z])).getD i false := by
  dsimp only
  rw [←decoded_run n gs xs z len]
  exact (lookup_map _ (plan n gs).labels i Ref.missing).symm

def emit (base absent : ℕ) (g : Tagged) : Gate := ⟨g.op,g.inputs.map (Ref.physical base absent)⟩
def base (n : ℕ) (p : Banks) := n+p.early.length
def absent (n : ℕ) (p : Banks) := base n p+1+p.late.length
def suffix (n : ℕ) (p : Banks) := p.late.map (emit (base n p) (absent n p))
def joined (n : ℕ) (p : Banks) (h : ℕ) : Circuit :=
  ⟨p.early++⟨.not,[h]⟩::suffix n p,0⟩
def output (n : ℕ) (p : Banks) (i : ℕ) :=
  (p.labels.getD i .missing).physical (base n p) (absent n p)
theorem read_physical (E L : List Bool) (bad : ℕ) (r : Ref) (safe : E.length+L.length≤bad)
    (ok : r.earlyOK E.length) :
    (E++L).getD (r.physical E.length bad) false=r.value E L := by
  cases r with
  | early j => exact List.getD_append _ _ _ _ ok
  | late j =>
    change (E++L).getD (E.length+j) false=L.getD j false
    rw [List.getD_append_right _ _ _ _ (by omega)]
    simp
  | missing => exact List.getD_eq_default _ _ (by simpa [Ref.physical] using safe)

theorem lower_run (gs : List Tagged) (E L : List Bool) (bad : ℕ)
    (space : E.length+L.length+gs.length≤bad)
    (legal : ∀ g∈gs, ∀ r∈g.inputs, r.earlyOK E.length) :
    wf (gs.map (emit E.length bad)) (E++L)=E++runTagged gs E L := by
  induction gs using List.reverseRecOn with
  | nil => simp [wf,runTagged]
  | append_singleton a g ih =>
    simp only [List.length_append,List.length_singleton] at space
    have before:=ih (by omega) (fun k hk => legal k (by simp [hk]))
    simp only [List.map_append,List.map_cons,List.map_nil,wf_snoc,tagged_snoc,before]
    have inputs : (emit E.length bad g).inputs.map (fun j => (E++runTagged a E L).getD j false)=
        g.inputs.map (Ref.value E (runTagged a E L)) := by
      simp only [emit,List.map_map,Function.comp_def]
      apply List.map_congr_left
      intro k hk
      exact read_physical E _ bad k (by rw [tagged_len]; omega) (legal g (by simp) k hk)
    rw [inputs]
    simp [emit,List.append_assoc]

theorem lookup_valid (n : ℕ) (gs : List Gate) (i : ℕ) (hi : i<n+1+gs.length) :
    let p:=plan n gs
    (p.labels.getD i .missing).valid (base n p) (1+p.late.length) := by
  dsimp only
  have bound : i<(plan n gs).labels.length := by rw [(sizes n gs).2]; exact hi
  rw [List.getD_eq_getElem _ _ bound]
  exact (plan_well n gs).1 _ (List.getElem_mem bound)
theorem lookup_early (n : ℕ) (gs : List Gate) (i : ℕ) :
    let p:=plan n gs
    (p.labels.getD i .missing).earlyOK (base n p) := by
  dsimp only
  by_cases ok : i<n+1+gs.length
  · exact valid_early (lookup_valid n gs i ok)
  · rw [List.getD_eq_default _ _ (by rw [(sizes n gs).2]; omega)]
    trivial
theorem hidden_is_early (n : ℕ) (gs : List Gate) (hidden : ℕ) (live : hidden<n+1+gs.length)
    (free : (depRun gs (List.replicate n false++[true])).getD hidden true=false) :
    ∃ k, (plan n gs).labels.getD hidden .missing=.early k ∧ k<base n (plan n gs) := by
  let p:=plan n gs
  have bound : hidden<p.labels.length := by simpa [p,(sizes n gs).2] using live
  have known : (p.labels.getD hidden .missing).lateFlag=false := by
    have eq := lookup_map Ref.lateFlag p.labels hidden .missing
    change (p.labels.map Ref.lateFlag).getD hidden false = _ at eq
    rw [←eq]
    have other : (p.labels.map Ref.lateFlag).getD hidden false=(p.labels.map Ref.lateFlag).getD hidden true := by
      rw [List.getD_eq_getElem _ _ (by simpa using bound),List.getD_eq_getElem _ _ (by simpa using bound)]
    rw [other,show p.labels.map Ref.lateFlag=_ from flags_match n gs]
    exact free
  have v := lookup_valid n gs hidden live
  change (p.labels.getD hidden .missing).valid (base n p) (1+p.late.length) at v
  change ∃ k, p.labels.getD hidden .missing=.early k ∧ k<base n p
  cases ref : p.labels.getD hidden .missing with
  | early k => rw [ref] at v; exact ⟨k,rfl,v⟩
  | late k => rw [ref] at known; contradiction
  | missing => rw [ref] at v; contradiction

theorem output_valid (n : ℕ) (gs : List Gate) (i h : ℕ) (valid : i<n+1+gs.length) :
    output n (plan n gs) i<n+(joined n (plan n gs) h).size := by
  let p:=plan n gs
  have ok:=lookup_valid n gs i valid
  change (p.labels.getD i .missing).valid (base n p) (1+p.late.length) at ok
  change (p.labels.getD i .missing).physical (base n p) (absent n p) <
      n+(p.early++⟨.not,[h]⟩::suffix n p).length
  cases ref : p.labels.getD i .missing with
  | early w => rw [ref] at ok; simp [Ref.physical,suffix]; change w<n+p.early.length at ok; omega
  | late w => rw [ref] at ok; simp [Ref.physical,suffix,base]; change w<1+p.late.length at ok; omega
  | missing => rw [ref] at ok; contradiction

theorem physical_read (n : ℕ) (gs : List Gate) (xs : List Bool) (len : xs.length=n) (h i : ℕ) :
    let p:=plan n gs
    let E:=wf p.early xs
    let z:= !(E.getD h false)
    PEqualNP.NotBracket.wireValue (joined n p h) xs (output n p i)=
      (wf gs (xs++[z])).getD i false := by
  dsimp only
  let p:=plan n gs
  let E:=wf p.early xs
  let z:= !(E.getD h false)
  have elen : E.length=base n p := by simp [E,wf_len,len,base]
  have compiled : wf (joined n p h).gates xs = E++runTagged p.late E [z] := by
    change wf (p.early++⟨.not,[h]⟩::suffix n p) xs=_
    have append (a b : List Gate) (v : List Bool) : wf (a++b) v=wf b (wf a v) := by
      simp [wf,List.foldl_append]
    rw [append]
    change wf (p.late.map (emit (base n p) (absent n p))) (E++[z])=_
    rw [←elen]
    apply lower_run
    · simp [absent,elen]
    · intro k hk r hr
      rw [elen]
      exact (plan_well n gs).2 k hk r hr
  change (wf (joined n p h).gates xs).getD (output n p i) false=_
  rw [compiled]
  change (E++runTagged p.late E [z]).getD ((p.labels.getD i .missing).physical (base n p) (absent n p)) false=_
  rw [←elen,read_physical]
  · exact read_label n gs xs z i len
  · simp [tagged_len,elen,absent,Nat.add_assoc]
  · rw [elen]
    exact lookup_early n gs i

abbrev Family (n m : ℕ) := Fin m → (Fin n → Bool) → Bool

def NormalForm (n m : ℕ) (f : Family n m) (s : ℕ) : Prop :=
  ∃ (a b : List Gate) (k : ℕ) (out : Fin m → ℕ),
    positive a ∧ positive b ∧ k<n+a.length ∧ a.length+b.length≤s ∧
    (∀ i, out i<n+a.length+1+b.length) ∧
    ∀ (i : Fin m) (x : Fin n → Bool),
      PEqualNP.NotBracket.wireValue ⟨a++⟨.not,[k]⟩::b,0⟩ (List.ofFn x) (out i)=f i x

theorem suffix_positive (n : ℕ) (p : Banks) (law : taggedLegal p.late) : positive (suffix n p) := by
  intro g hg
  obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hg
  simpa [emit] using law t ht

theorem bracket_normal (n m s : ℕ) (f : Family n m) (bracket : HasBracketCost n m f s) :
    NormalForm n m f s := by
  obtain ⟨G,h,br,C,outs,hidden,valid,sz,compute⟩:=bracket
  obtain ⟨ops,arity,visible,hiddenLive,free⟩:=valid
  let p:=plan n C.gates
  have lawful : positive C.gates := fun g hg => ⟨ops g hg,arity g hg⟩
  obtain ⟨k,idx,ready⟩:=hidden_is_early n C.gates hidden hiddenLive free
  change p.labels.getD hidden .missing=.early k at idx
  have hidden_value (x : Fin n → Bool) : (wf p.early (List.ofFn x)).getD k false=h x := by
    have read:=read_label n C.gates (List.ofFn x) false hidden (by simp)
    dsimp only at read
    change (p.labels.getD hidden .missing).value _ _ = _ at read
    rw [idx] at read
    exact read.trans (compute x false).2
  have legal := positive_banks n C.gates lawful
  refine ⟨p.early,suffix n p,k,fun i => output n p (outs i),legal.1,suffix_positive n p legal.2,ready,?_,?_,?_⟩
  · have length:= (sizes n C.gates).1
    change p.early.length+p.late.length=C.gates.length at length
    simpa [suffix,length,Circuit.size] using sz
  · intro i
    have hv:=output_valid n C.gates (outs i) k (visible i)
    change output n p _ < n+(p.early++⟨.not,[k]⟩::suffix n p).length at hv
    simp only [List.length_append,List.length_cons] at hv
    change output n p (outs i)<n+p.early.length+1+(suffix n p).length
    omega
  · intro i x
    have val:=physical_read n C.gates (List.ofFn x) (by simp) k (outs i)
    dsimp only at val
    change PEqualNP.NotBracket.wireValue (joined n p k) (List.ofFn x) (output n p (outs i))=
      (wf C.gates (List.ofFn x++[!((wf p.early (List.ofFn x)).getD k false)])).getD (outs i) false at val
    rw [hidden_value x] at val
    exact val.trans (((compute x (!(h x))).1 i).trans (br.2.2.2 i x))

theorem count_zero {a : List Gate} (law : positive a) : notCount ⟨a,0⟩=0 := by
  simp [notCount]
  intro g hg
  rcases (law g hg).1 with op | op <;> simp [op]
theorem count_joined (a b : List Gate) (k : ℕ) (ha : positive a) (hb : positive b) :
    notCount ⟨a++⟨.not,[k]⟩::b,0⟩=1 := by
  have total : notCount ⟨a++⟨.not,[k]⟩::b,0⟩=notCount ⟨a,0⟩+(notCount ⟨b,0⟩+1) := by
    simp [notCount,List.filter_append]
  rw [total,count_zero ha,count_zero hb]

theorem normal_one (n m s : ℕ) (f : Family n m) (normal : NormalForm n m f s) :
    HasOneNotCost n m f (s+1) := by
  obtain ⟨a,b,k,out,ha,hb,_,sz,live,computes⟩:=normal
  refine ⟨⟨a++⟨.not,[k]⟩::b,0⟩,out,?_,count_joined a b k ha hb,?_,?_,computes⟩
  · intro g hg
    change g∈a++⟨.not,[k]⟩::b at hg
    simp only [List.mem_append,List.mem_cons] at hg
    rcases hg with inside | rfl | after
    · exact ⟨(ha g inside).1.imp_right Or.inl,(ha g inside).2⟩
    · simp
    · exact ⟨(hb g after).1.imp_right Or.inl,(hb g after).2⟩
  · change (a++⟨.not,[k]⟩::b).length≤s+1
    simp only [List.length_append,List.length_cons]
    omega
  · intro i
    have small:=live i
    change out i<n+(a++⟨.not,[k]⟩::b).length
    simp only [List.length_append,List.length_cons]
    omega

end OneNotGlue

theorem OneNotGlue :
    ∀ (n m s : ℕ) (f : Fin m → (Fin n → Bool) → Bool),
      PEqualNP.NotBracket.HasBracketCost n m f s →
      PEqualNP.NotBracket.HasOneNotCost n m f (s + 1) ∧
      ∃ (a b : List PEqualNP.CircuitLowerBounds.Gate) (k : ℕ) (out : Fin m → ℕ),
        (∀ g ∈ a, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧
        (∀ g ∈ b, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧
        k < n + a.length ∧ a.length + b.length ≤ s ∧ (∀ i, out i < n + a.length + 1 + b.length) ∧
        ∀ (i : Fin m) (x : Fin n → Bool),
          PEqualNP.NotBracket.wireValue ⟨a ++ (⟨PEqualNP.CircuitLowerBounds.GateOp.not, [k]⟩ :: b), 0⟩
            (List.ofFn x) (out i) = f i x := by
  intro n m s f bracket
  have norm:=OneNotGlue.bracket_normal n m s f bracket
  exact ⟨OneNotGlue.normal_one n m s f norm,norm⟩

namespace AntitoneOneNot
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.NotBracket
open OneNotCut

def reversing {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  f (fun _ => false)=true ∧ f (fun _ => true)=false
def monoCost (n : ℕ) (f : (Fin n → Bool) → Bool) (t : ℕ) : Prop :=
  ∃ C : Circuit, Monotone2 C ∧ C.size≤t ∧ ∀ x, C.eval (List.ofFn x)=f x
theorem padded_le {n : ℕ} {x y : Fin n → Bool} {b d : Bool} (xy : x≤y) (bd : b≤d) :
    withZ x b≤withZ y d := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [withZ] using bd
  · simpa [withZ] using xy j

theorem rigid {n : ℕ} (G : (Fin (n+1) → Bool) → Bool) (h f : (Fin n → Bool) → Bool)
    (mon : Monotone G) (compute : ∀ x, G (withZ x (!(h x)))=f x) (ends : reversing f) :
    ∀ x b, G (withZ x b)=b := by
  intro x b
  cases b with
  | true =>
    let low : Fin n → Bool:=fun _ => false
    have order:=mon (padded_le (show low≤x from fun i => (bot_le : ⊥≤x i))
      (show (!(h low))≤true from le_top))
    rw [compute] at order
    have yes : f low=true:=ends.1
    rw [yes] at order
    exact le_antisymm le_top order
  | false =>
    let high : Fin n → Bool:=fun _ => true
    have order:=mon (padded_le (show x≤high from fun i => (le_top : x i≤⊤))
      (show false≤(!(h high)) from bot_le))
    rw [compute] at order
    have no : f high=false:=ends.2
    rw [no] at order
    exact le_antisymm order bot_le

theorem shared_predecessor (n m : ℕ) (f : Family n m) (C : Circuit) (out : Fin m → ℕ)
    (law : signed C.gates) (one : notCount C=1)
    (compute : ∀ (i : Fin m) (x : Fin n → Bool),
      PEqualNP.NotBracket.wireValue C (List.ofFn x) (out i)=f i x) :
    ∃ D : Circuit, Monotone2 D ∧ D.size+1≤C.size ∧
      ∀ i, reversing (f i) → ∀ x, D.eval (List.ofFn x)= !(f i x) := by
  obtain ⟨gs,d⟩:=C
  obtain ⟨a,g,b,shape,neg,pre,post⟩:=split_one gs one
  subst gs
  have ha : positive a := by
    intro k hk
    obtain ⟨op,sz⟩:=law k (by simp [hk])
    exact ⟨op.imp_right (fun alt => alt.resolve_right (pre _ hk)),sz⟩
  have hb : positive b := by
    intro k hk
    obtain ⟨op,sz⟩:=law k (by simp [hk])
    exact ⟨op.imp_right (fun alt => alt.resolve_right (post _ hk)),sz⟩
  let D : Circuit:=⟨a,port n a g⟩
  refine ⟨D,?_,?_,?_⟩
  · intro k hk
    obtain ⟨ops,sz⟩:=ha _ hk
    exact ⟨by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using ops,sz⟩
  · change a.length+1≤(a++g::b).length
    simp only [List.length_append,List.length_cons]
    omega
  · intro i ends x
    let h:=originalHidden n a g
    let mark:=afterMap n a.length (out i)
    let G:=fun y : Fin (n+1) → Bool => (wf (body n a b) (List.ofFn y)).getD mark false
    have plug (y : Fin n → Bool) : G (withZ y (!(h y)))=f i y := by
      unfold G
      rw [ofFn_withZ]
      exact (simulate n a b g neg y (out i)).trans (compute i y)
    have tag:=rigid G h (f i) (mono_wire (body_positive n ha hb) mark) plug ends x (!(h x))
    have flipped : f i x=!(h x) := (plug x).symm.trans tag
    change h x=!(f i x)
    simp only [flipped,Bool.not_not]

theorem mono_impossible (n : ℕ) (f : (Fin n → Bool) → Bool) (ends : reversing f)
    (C : Circuit) (law : signed C.gates) (compute : ∀ x, C.eval (List.ofFn x)=f x) :
    notCount C≠0 := by
  intro zero
  have noNot : ∀ g∈C.gates, g.op≠.not := by simpa [notCount] using zero
  have positive : positive C.gates := by
    intro g h
    have ops:=(law g h).1
    exact ⟨ops.imp_right (fun alt => alt.resolve_right (noNot g h)),(law g h).2⟩
  have mon : Monotone f := by
    intro x y le
    rw [←compute x,←compute y]
    exact mono_wire positive C.output le
  have order:=mon (show (fun _ : Fin n => false)≤(fun _ => true) from fun _ => bot_le)
  rw [ends.1,ends.2] at order
  exact (by decide : ¬true≤false) order

theorem size_iff (n s : ℕ) (f : (Fin n → Bool) → Bool) (ends : reversing f) :
    HasOneNotCost n 1 (fun _ => f) (s+1) ↔ monoCost n (fun x => !(f x)) s := by
  constructor
  · rintro ⟨C,out,ops,count,sz,_,compute⟩
    obtain ⟨D,pure,smaller,signal⟩:=shared_predecessor n 1 (fun _ => f) C out ops count compute
    exact ⟨D,pure,by omega,signal 0 ends⟩
  · rintro ⟨D,legal,sz,calcF⟩
    have pure : OneNotGlue.positive D.gates := by
      intro g hg
      obtain ⟨op,arity⟩:=legal g hg
      exact ⟨by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using op,arity⟩
    have kWithin : D.output<n+D.size := by
      by_contra large
      have bad:=calcF (fun _ => true)
      change (wf D.gates (List.ofFn (fun _ : Fin n => true))).getD D.output false=_ at bad
      change (wf D.gates (List.ofFn (fun _ : Fin n => true))).getD D.output false= !(f (fun _ => true)) at bad
      rw [List.getD_eq_default _ _ (by rw [wf_len,List.length_ofFn]; exact Nat.le_of_not_lt large),ends.2] at bad
      contradiction
    apply OneNotGlue.normal_one
    refine ⟨D.gates,[],D.output,fun _ => n+D.size,pure,by simp [OneNotGlue.positive],
      kWithin,by simpa [Circuit.size] using sz,fun _ => by simp [Circuit.size],?_⟩
    intro _ x
    change (wf (D.gates++[⟨.not,[D.output]⟩]) (List.ofFn x)).getD (n+D.size) false=f x
    rw [wf_snoc]
    have len : (wf D.gates (List.ofFn x)).length=n+D.size := by simp [wf_len,Circuit.size]
    rw [←len,getD_snoc_eq]
    change (!((wf D.gates (List.ofFn x)).getD D.output false))=f x
    change (!(D.eval (List.ofFn x)))=f x
    rw [calcF,Bool.not_not]

theorem identical (n m : ℕ) (f : Family n m) (s : ℕ) (one : HasOneNotCost n m f s) :
    ∀ i j, reversing (f i) → reversing (f j) → f i=f j := by
  obtain ⟨C,out,ops,count,_,_,compute⟩:=one
  obtain ⟨_,_,_,signal⟩:=shared_predecessor n m f C out ops count compute
  intro i j hi hj
  funext x
  have same:=(signal i hi x).symm.trans (signal j hj x)
  simpa using congrArg Bool.not same

theorem two_required (n s : ℕ) (f : (Fin n → Bool) → Bool) (ends : reversing f)
    (absent : ¬monoCost n (fun x => !(f x)) s)
    (C : Circuit) (law : signed C.gates) (sz : C.size≤s+1) (compute : ∀ x, C.eval (List.ofFn x)=f x) :
    2≤notCount C := by
  have z:=mono_impossible n f ends C law compute
  by_contra small
  have one : notCount C=1 := by omega
  obtain ⟨D,pure,cost,signal⟩:=shared_predecessor n 1 (fun _ => f) C (fun _ => C.output) law one (fun _ => compute)
  exact absent ⟨D,pure,by omega,signal 0 ends⟩

end AntitoneOneNot

theorem AntitoneOneNot :
    (∀ (n s : ℕ) (f : (Fin n → Bool) → Bool), f (fun _ => false) = true → f (fun _ => true) = false →
      (PEqualNP.NotBracket.HasOneNotCost n 1 (fun _ => f) (s + 1) ↔
        ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧
          ∀ x, C.eval (List.ofFn x) = !(f x))) ∧
    (∀ (n m s : ℕ) (f : Fin m → (Fin n → Bool) → Bool), PEqualNP.NotBracket.HasOneNotCost n m f s →
      ∀ i j, f i (fun _ => false) = true → f i (fun _ => true) = false →
        f j (fun _ => false) = true → f j (fun _ => true) = false → f i = f j) ∧
    (∀ (n s : ℕ) (f : (Fin n → Bool) → Bool), f (fun _ => false) = true → f (fun _ => true) = false →
      (¬∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 D ∧ D.size ≤ s ∧
          ∀ x, D.eval (List.ofFn x) = !(f x)) →
      ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
        (∀ g ∈ C.gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨
          g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → C.size ≤ s + 1 →
        (∀ x, C.eval (List.ofFn x) = f x) → 2 ≤ PEqualNP.NotBracket.notCount C) := by
  exact ⟨fun n s f lo hi => AntitoneOneNot.size_iff n s f ⟨lo,hi⟩,
    fun n m s f one i j a b c d => AntitoneOneNot.identical n m f s one i j ⟨a,b⟩ ⟨c,d⟩,
    fun n s f lo hi => AntitoneOneNot.two_required n s f ⟨lo,hi⟩⟩
namespace AntitoneFiveGateSecond.Pos

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def Run {α : Type} (inv : α → α) (meet join : α → α → α) (y : α) (t : ℕ) (ws : List α) : Prop :=
  ∀ P : ℕ → List α → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool), P s (inv a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      P s ((if c then meet a b else join a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {α : Type} {inv : α → α} {meet join : α → α → α} {y : α}

theorem Run.done : Run inv meet join y 0 [y] := fun _ d _ _ _ => d

theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : Run inv meet join y s xs) :
    Run inv meet join y s zs := fun P d q u b => q p (h P d q u b)

theorem Run.one {s a r} (save : Bool)
    (h : Run inv meet join y s (inv a :: kept save a r)) :
    Run inv meet join y (s + 1) (a :: r) := fun P d q u b => u save (h P d q u b)

theorem Run.two {s a b r} (c ka kb : Bool)
    (h : Run inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))) :
    Run inv meet join y (s + 1) (a :: b :: r) := fun P d q u v => v c ka kb (h P d q u v)

theorem Run.fold {P : ∀ t ws, Run inv meet join y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : Run inv meet join y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h : Run inv meet join y s (inv a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h : Run inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h))
    {t ws} (h : Run inv meet join y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : Run inv meet join y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k ⟨h', ih⟩ => ⟨Run.one k h', one k h' ih⟩)
    (fun c a b ⟨h', ih⟩ => ⟨Run.two c a b h', two c a b h' ih⟩)
  exact hex.elim fun _ hp => hp

end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by
  cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by
  cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem Run.map {α β : Type} (e : α → β) {inv : α → α} {meet join : α → α → α}
    {inv' : β → β} {meet' join' : β → β → β}
    (hi : ∀ a, e (inv a) = inv' (e a)) (hm : ∀ a b, e (meet a b) = meet' (e a) (e b))
    (hj : ∀ a b, e (join a b) = join' (e a) (e b))
    {y : α} {s : ℕ} {ws : List α} (h : Run inv meet join y s ws) :
    Run inv' meet' join' (e y) s (ws.map e) := by
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map e) ih
  | @one s a rest save _ ih =>
    have e1 : (inv a :: kept save a rest).map e
        = inv' (e a) :: kept save (e a) (rest.map e) := by
      simp [kept_map, hi]
    rw [e1] at ih
    exact Run.one save ih
  | @two s a b rest conj ka kb _ ih =>
    have e1 : ((if conj then meet a b else join a b) :: kept ka a (kept kb b rest)).map e
        = (if conj then meet' (e a) (e b) else join' (e a) (e b))
            :: kept ka (e a) (kept kb (e b) (rest.map e)) := by
      cases conj <;> simp [kept_map, hm, hj]
    rw [e1] at ih
    exact Run.two conj ka kb ih

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_nil (w : List Bool) : wiresFrom [] w = w := rfl

theorem wiresFrom_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    wiresFrom (g :: gs) w =
      wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl

theorem wiresFrom_append (gs₁ gs₂ : List Gate) (w : List Bool) :
    wiresFrom (gs₁ ++ gs₂) w = wiresFrom gs₂ (wiresFrom gs₁ w) :=
  List.foldl_append

theorem length_wiresFrom (gs : List Gate) : ∀ w : List Bool,
    (wiresFrom gs w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp [wiresFrom]
  | cons g gs ih =>
    intro w
    rw [wiresFrom_cons, ih]
    simp
    omega

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom]⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    exact ⟨[g.op.eval (g.inputs.map fun i => w.getD i false)] ++ t, by
      rw [wiresFrom_cons, ht, List.append_assoc]⟩

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht⟩ := wiresFrom_prefix gs w
  rw [ht]
  exact List.getD_append _ _ _ _ h

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

theorem split_at (gs : List Gate) (p : ℕ) (g : Gate) (hp : gs[p]? = some g) :
    ∃ pre post, gs = pre ++ g :: post ∧ pre.length = p := by
  have hlt : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
  have hgp : gs[p] = g := (List.getElem?_eq_some_iff.1 hp).2
  refine ⟨gs.take p, gs.drop (p + 1), ?_, by simp [hlt.le]⟩
  calc gs = gs.take p ++ gs.drop p := (List.take_append_drop p gs).symm
    _ = gs.take p ++ gs[p] :: gs.drop (p + 1) := by rw [List.drop_eq_getElem_cons hlt]
    _ = gs.take p ++ g :: gs.drop (p + 1) := by rw [hgp]

def val (gs : List Gate) (n : ℕ) (a : ℕ) : BFn n :=
  fun x => (wiresFrom gs (List.ofFn x)).getD a false

theorem val_input (gs : List Gate) (n : ℕ) (i : Fin n) : val gs n i = fun x => x i := by
  funext x
  unfold val
  rw [getD_wiresFrom _ _ _ (by simp)]
  simp

theorem val_gate (n : ℕ) (gs : List Gate) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (hlt : ∀ a ∈ g.inputs, a < n + p) (x : Fin n → Bool) :
    val gs n (n + p) x = g.op.eval (g.inputs.map fun a => val gs n a x) := by
  obtain ⟨pre, post, rfl, hlen⟩ := split_at gs p g hp
  unfold val
  have h1 : wiresFrom (pre ++ g :: post) (List.ofFn x) = wiresFrom post
      (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have hl : (wiresFrom pre (List.ofFn x)).length = n + p := by
    rw [length_wiresFrom]; simp [hlen]
  rw [h1, getD_wiresFrom _ _ _ (by simp [hl]), getD_snoc_len _ _ _ _ hl]
  congr 1
  apply List.map_congr_left
  intro a ha
  have hal := hlt a ha
  have e1 := getD_wiresFrom post (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) a
        (by simp [hl]; omega)
  rw [e1, List.getD_append _ _ _ _ (by omega)]

def SCleanGate (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ j ≠ k ∧ g.inputs = [j, k])

theorem SCleanGate.lt {m : ℕ} {g : Gate} (h : SCleanGate m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, _, hin⟩ <;> rw [hin] <;> simp_all

def SCleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → SCleanGate (n + p) g

def statVal (w : List Bool) : Sum Bool ℕ → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Sum Bool ℕ → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Sum Bool ℕ, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Sum Bool ℕ, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def simpNot (m : ℕ) : List (Sum Bool ℕ) → Option Gate × Sum Bool ℕ
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List (Sum Bool ℕ) → Option Gate × Sum Bool ℕ
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, if c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, if c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] =>
      if j = k then (none, Sum.inr j) else (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List (Sum Bool ℕ) → Option Gate × Sum Bool ℕ
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, if c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, if c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] =>
      if j = k then (none, Sum.inr j) else (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List (Sum Bool ℕ)) : Option Gate × Sum Bool ℕ :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List (Sum Bool ℕ))
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, SCleanGate m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    · simp [simpAnd] at hg
    · cases a <;> simp [simpAnd] at hg
    · cases a <;> cases b <;> simp only [simpAnd, Option.mem_def] at hg
      all_goals try contradiction
      rename_i j k
      by_cases hjk : j = k
      · simp [hjk] at hg
      · simp only [hjk, ite_false, Option.some.injEq] at hg
        subst hg
        exact Or.inr ⟨Or.inl rfl, j, k, hv (Sum.inr j) (by simp), hv (Sum.inr k) (by simp), hjk, rfl⟩
    · simp [simpAnd] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    · simp [simpOr] at hg
    · cases a <;> simp [simpOr] at hg
    · cases a <;> cases b <;> simp only [simpOr, Option.mem_def] at hg
      all_goals try contradiction
      rename_i j k
      by_cases hjk : j = k
      · simp [hjk] at hg
      · simp only [hjk, ite_false, Option.some.injEq] at hg
        subst hg
        exact Or.inr ⟨Or.inr rfl, j, k, hv (Sum.inr j) (by simp), hv (Sum.inr k) (by simp), hjk, rfl⟩
    · simp [simpOr] at hg
  · rcases ins with _ | ⟨a, l⟩
    · simp [simpNot] at hg
    · cases a <;> simp only [simpNot, Option.mem_def] at hg
      · contradiction
      · rename_i j
        cases hg
        exact Or.inl ⟨rfl, j, hv (Sum.inr j) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_sound (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List (Sum Bool ℕ)) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b
      · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
      · rename_i c j; cases c <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
      · rename_i j c; cases c <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
      · rename_i j k
        by_cases hjk : j = k
        · subst hjk
          simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
        · simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b
      · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
      · rename_i c j; cases c <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
      · rename_i j c; cases c <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
      · rename_i j k
        by_cases hjk : j = k
        · subst hjk
          simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
        · simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def simpStep (n : ℕ) (acc : List (Sum Bool ℕ) × List Gate) (g : Gate) :
    List (Sum Bool ℕ) × List Gate :=
  let r := simplify g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Sum.inl false))
  (acc.1 ++ [r.2], acc.2 ++ r.1.toList)

def simpPass (n : ℕ) (gs : List Gate) (acc : List (Sum Bool ℕ) × List Gate) :
    List (Sum Bool ℕ) × List Gate :=
  gs.foldl (simpStep n) acc

theorem simpPass_len (n : ℕ) (gs : List Gate) : ∀ acc : List (Sum Bool ℕ) × List Gate,
    (simpPass n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [simpPass]
  | cons g gs ih =>
    intro acc
    have h1 := ih (simpStep n acc g)
    have h2 : (simpStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [simpStep, List.length_append]
      cases (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 <;> simp
    have h3 : simpPass n (g :: gs) acc = simpPass n gs (simpStep n acc g) := rfl
    rw [h3, List.length_cons]
    omega

def SimpInv (n : ℕ) (x : List Bool) (w : List Bool) (acc : List (Sum Bool ℕ) × List Gate) : Prop :=
  acc.1.length = w.length ∧
  SCleanL n acc.2 ∧
  ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 x) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem simpPass_inv (n : ℕ) (x : List Bool) (hx : x.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List (Sum Bool ℕ) × List Gate),
      (∀ g ∈ gs,
        (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2) →
      SimpInv n x w acc →
      SimpInv n x (wiresFrom gs w) (simpPass n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (simpStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hcl, hi⟩ := h
    set w' := wiresFrom acc.2 x with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hx]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hvins : ∀ s ∈ ins, statValid (n + acc.2.length) s := by
      intro s hs
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
      exact (hi a).1
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by rw [lw']; exact hvins)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) x = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht⟩ := wiresFrom_prefix r.1.toList w'
    have hcl' : SCleanL n (acc.2 ++ r.1.toList) := by
      intro p g' hpg'
      cases hr1 : r.1 with
      | none =>
        rw [hr1] at hpg'
        simp only [Option.toList_none, List.append_nil] at hpg'
        exact hcl p g' hpg'
      | some g0 =>
        rw [hr1] at hpg'
        simp only [Option.toList_some] at hpg'
        by_cases hp : p < acc.2.length
        · rw [List.getElem?_append_left hp] at hpg'
          exact hcl p g' hpg'
        · have hpe : p = acc.2.length := by
            have := (List.getElem?_eq_some_iff.1 hpg').1
            simp at this
            omega
          subst hpe
          rw [List.getElem?_append_right le_rfl] at hpg'
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hpg'
          subst hpg'
          exact simplify_clean g.op (n + acc.2.length) ins hvins g0 (by simp [← hr, hr1])
    refine ⟨by simp [simpStep, hl], hcl', ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) x) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_len _ _ _ _ rfl, hl, getD_snoc_len _ _ _ _ rfl]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem exists_sclean {n : ℕ} (f : BFn n) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (s : ℕ)
    (h : HasCircuitSize n f s) :
    ∃ gs o, gs.length ≤ s ∧ SCleanL n gs ∧ o < n + gs.length ∧ ∀ x, val gs n o x = f x := by
  obtain ⟨C, hfan, hsz, hev⟩ := h
  have hok : ∀ g ∈ C.gates,
      (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    obtain ⟨hop, hlen⟩ := hfan g hg
    refine ⟨?_, hlen⟩
    rcases hop with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
  set init : List (Sum Bool ℕ) := List.ofFn fun i : Fin n => Sum.inr i.val
  set acc := simpPass n C.gates (init, [])
  have hinit : ∀ x : Fin n → Bool, SimpInv n (List.ofFn x) (List.ofFn x) (init, []) := by
    intro x
    refine ⟨by simp [init], by intro p g hg; simp at hg, ?_⟩
    intro i
    by_cases hi : i < n
    · simp [init, hi, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by simp [init]; omega),
          List.getD_eq_default _ _ (by simp; omega)]
      exact ⟨trivial, rfl⟩
  have hinv : ∀ x : Fin n → Bool,
      SimpInv n (List.ofFn x) (wiresFrom C.gates (List.ofFn x)) acc := fun x =>
    simpPass_inv n (List.ofFn x) (by simp) C.gates (List.ofFn x) (init, []) hok (hinit x)
  have hlen : acc.2.length ≤ s := by
    have := simpPass_len n C.gates (init, [])
    simp only [List.length_nil, zero_add] at this
    exact le_trans this hsz
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    have h1 := ((hinv y).2.2 C.output).2
    have h2 := ((hinv y').2.2 C.output).2
    rw [hst] at h1 h2
    have e1 : wiresFrom C.gates (List.ofFn y) = C.wires (List.ofFn y) := rfl
    have e2 : wiresFrom C.gates (List.ofFn y') = C.wires (List.ofFn y') := rfl
    rw [← hev y, ← hev y']
    show (C.wires (List.ofFn y)).getD C.output false = (C.wires (List.ofFn y')).getD C.output false
    rw [← e1, ← e2, ← h1, ← h2]
    rfl
  | inr o =>
    obtain ⟨y, _, _⟩ := hnc
    have ho : o < n + acc.2.length := by
      have hv := ((hinv y).2.2 C.output).1
      rw [hst] at hv
      exact hv
    refine ⟨acc.2, o, hlen, (hinv y).2.1, ho, ?_⟩
    intro x
    have hv := ((hinv x).2.2 C.output).2
    rw [hst] at hv
    have e1 : wiresFrom C.gates (List.ofFn x) = C.wires (List.ofFn x) := rfl
    rw [← hev x]
    show (wiresFrom acc.2 (List.ofFn x)).getD o false = (C.wires (List.ofFn x)).getD C.output false
    rw [← e1, ← hv]
    rfl

def redir (m a : ℕ) : ℕ := if m < a then a - 1 else a

theorem redir_lt {m b a : ℕ} (hm : m ≤ b) (ha : a < b + 1) (hne : a ≠ m) : redir m a < b := by
  unfold redir
  split <;> omega

theorem redir_inj {m a b : ℕ} (ha : a ≠ m) (hb : b ≠ m) (heq : redir m a = redir m b) :
    a = b := by
  unfold redir at heq
  split at heq <;> split at heq <;> omega

theorem getD_drop_wire (w₁ u : List Bool) (b : Bool) (a : ℕ) (hne : a ≠ w₁.length) :
    (w₁ ++ u).getD (redir w₁.length a) false = (w₁ ++ [b] ++ u).getD a false := by
  unfold redir
  by_cases hlt : w₁.length < a
  · simp only [hlt, ite_true]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega)]
    have hlen : (w₁ ++ [b]).length = w₁.length + 1 := by simp
    rw [List.getElem?_append_right (by omega), hlen]
    congr 2
    omega
  · simp only [hlt, ite_false]
    have ha : a < w₁.length := by omega
    rw [List.getD_append _ _ _ _ ha]
    rw [List.append_assoc, List.getD_append _ _ _ _ ha]

theorem wiresFrom_drop_dead (w₁ : List Bool) (b : Bool) (post : List Gate) :
    ∀ u : List Bool,
      (∀ g ∈ post, w₁.length ∉ g.inputs) →
      ∃ u',
        wiresFrom (post.map fun g => ⟨g.op, g.inputs.map (redir w₁.length)⟩) (w₁ ++ u) = w₁ ++ u' ∧
        wiresFrom post (w₁ ++ [b] ++ u) = w₁ ++ [b] ++ u' := by
  induction post with
  | nil => intro u _; exact ⟨u, rfl, rfl⟩
  | cons g gs ih =>
    intro u hdead
    have hg : w₁.length ∉ g.inputs := hdead g List.mem_cons_self
    have hmap : (g.inputs.map (redir w₁.length)).map (fun i => (w₁ ++ u).getD i false)
        = g.inputs.map (fun i => (w₁ ++ [b] ++ u).getD i false) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro a ha
      exact getD_drop_wire w₁ u b a (fun e => hg (e ▸ ha))
    set c := g.op.eval (g.inputs.map fun i => (w₁ ++ [b] ++ u).getD i false)
    obtain ⟨u', h1, h2⟩ := ih (u ++ [c]) (fun g' hg' => hdead g' (List.mem_cons_of_mem _ hg'))
    refine ⟨u', ?_, ?_⟩
    · simp only [List.map_cons, wiresFrom_cons, hmap]
      rw [List.append_assoc]
      exact h1
    · rw [wiresFrom_cons, List.append_assoc, List.append_assoc]
      rw [← List.append_assoc w₁ [b] (u ++ [c])]
      exact h2

theorem erase_dead (n : ℕ) (gs : List Gate) (o p : ℕ) (hcl : SCleanL n gs)
    (ho : o < n + gs.length) (hp : p < gs.length) (hne : n + p ≠ o)
    (hdead : ∀ (q : ℕ) (g : Gate), gs[q]? = some g → n + p ∉ g.inputs) :
    ∃ gs' o', gs'.length + 1 = gs.length ∧ SCleanL n gs' ∧ o' < n + gs'.length ∧
      ∀ x, val gs' n o' x = val gs n o x := by
  let gs' := gs.take p ++ (gs.drop (p + 1)).map fun g => ⟨g.op, g.inputs.map (redir (n + p))⟩
  let o' := redir (n + p) o
  have hlen' : gs'.length + 1 = gs.length := by
    simp [gs']
    omega
  have ho' : o' < n + gs'.length := redir_lt (by omega) (by omega) (Ne.symm hne)
  have hcl' : SCleanL n gs' := by
    intro q g hqg
    by_cases hqp : q < p
    · have h1 : gs'[q]? = gs[q]? := by
        simp only [gs']
        rw [List.getElem?_append_left (by simp; omega)]
        exact List.getElem?_take_of_lt hqp
      rw [h1] at hqg
      exact hcl q g hqg
    · have hlt' : q < gs'.length := (List.getElem?_eq_some_iff.1 hqg).1
      have hq1 : q + 1 < gs.length := by omega
      have h1 : gs'[q]? = ((gs.drop (p + 1)).map fun g => ⟨g.op, g.inputs.map (redir (n + p))⟩)[q - p]? := by
        simp only [gs']
        rw [List.getElem?_append_right (by simp; omega)]
        simp [Nat.min_eq_left (Nat.le_of_lt hp)]
      rw [h1, List.getElem?_map, List.getElem?_drop] at hqg
      have hidx : p + 1 + (q - p) = q + 1 := by omega
      rw [hidx] at hqg
      obtain ⟨g0, hg0, rfl⟩ := Option.map_eq_some_iff.1 hqg
      have hcl0 := hcl (q + 1) g0 hg0
      have hd0 := hdead (q + 1) g0 hg0
      rcases hcl0 with ⟨hop, j, hj, hin⟩ | ⟨hop, j, k, hj, hk, hjk, hin⟩
      · refine Or.inl ⟨hop, redir (n + p) j, ?_, by simp [hin]⟩
        exact redir_lt (by omega) (by omega) (fun e => hd0 (by rw [hin]; simp [e]))
      · refine Or.inr ⟨hop, redir (n + p) j, redir (n + p) k, ?_, ?_, ?_, by simp [hin]⟩
        · exact redir_lt (by omega) (by omega) (fun e => hd0 (by rw [hin]; simp [e]))
        · exact redir_lt (by omega) (by omega) (fun e => hd0 (by rw [hin]; simp [e]))
        · intro heq
          exact hjk (redir_inj (fun e => hd0 (by rw [hin]; simp [e]))
            (fun e => hd0 (by rw [hin]; simp [e])) heq)
  refine ⟨gs', o', hlen', hcl', ho', ?_⟩
  intro x
  unfold val
  have hsplit : gs = gs.take p ++ gs[p] :: gs.drop (p + 1) := by
    calc gs = gs.take p ++ gs.drop p := (List.take_append_drop p gs).symm
      _ = gs.take p ++ gs[p] :: gs.drop (p + 1) := by rw [List.drop_eq_getElem_cons hp]
  set w₁ := wiresFrom (gs.take p) (List.ofFn x)
  have lw₁ : w₁.length = n + p := by
    rw [length_wiresFrom]
    simp [Nat.min_eq_left (Nat.le_of_lt hp)]
  have hdead_post : ∀ g ∈ gs.drop (p + 1), w₁.length ∉ g.inputs := by
    intro g hg
    obtain ⟨k, hk, hgk⟩ := List.getElem_of_mem hg
    rw [List.getElem_drop] at hgk
    rw [lw₁]
    have hlt_k : p + 1 + k < gs.length := by simp at hk; omega
    exact hdead (p + 1 + k) g (by rw [List.getElem?_eq_getElem hlt_k, hgk])
  set b := gs[p].op.eval (gs[p].inputs.map fun i => w₁.getD i false)
  obtain ⟨u', hu1, hu2⟩ := wiresFrom_drop_dead w₁ b (gs.drop (p + 1)) [] hdead_post
  have heq1 : wiresFrom gs' (List.ofFn x) = w₁ ++ u' := by
    simp only [gs', wiresFrom_append]
    rw [← lw₁]
    simpa [w₁] using hu1
  have heq2 : wiresFrom gs (List.ofFn x) = w₁ ++ [b] ++ u' := by
    conv_lhs => rw [hsplit]
    rw [wiresFrom_append, wiresFrom_cons]
    simpa [w₁, b] using hu2
  rw [heq1, heq2]
  show (w₁ ++ u').getD (redir (n + p) o) false = (w₁ ++ [b] ++ u').getD o false
  rw [← lw₁]
  exact getD_drop_wire w₁ u' b o (by rw [lw₁]; exact Ne.symm hne)

def Live (gs : List Gate) (o p a : ℕ) : Prop :=
  a = o ∨ ∃ q, p ≤ q ∧ ∃ g, gs[q]? = some g ∧ a ∈ g.inputs

open Classical in
noncomputable def liveList (gs : List Gate) (n o p : ℕ) : List ℕ :=
  (List.range (n + p)).filter (fun a => decide (Live gs o p a))

theorem mem_liveList (gs : List Gate) (n o p a : ℕ) :
    a ∈ liveList gs n o p ↔ a < n + p ∧ Live gs o p a := by
  simp [liveList]

theorem nodup_liveList (gs : List Gate) (n o p : ℕ) : (liveList gs n o p).Nodup :=
  List.Nodup.filter _ List.nodup_range

abbrev invF {n : ℕ} : BFn n → BFn n := fun a x => !a x
abbrev meetF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x && b x
abbrev joinF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x || b x

theorem live_succ (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : SCleanL n gs)
    (hnd : ∀ p, p < gs.length → n + p = o ∨ ∃ (q : ℕ) (g : Gate), gs[q]? = some g ∧ n + p ∈ g.inputs)
    (p : ℕ) (g : Gate) (hg : gs[p]? = some g) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔
      a = n + p ∨ (a ∈ liveList gs n o p ∧ (a ∈ g.inputs → Live gs o (p + 1) a)) := by
  have hplt : p < gs.length := (List.getElem?_eq_some_iff.1 hg).1
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    by_cases ha : a = n + p
    · exact Or.inl ha
    · refine Or.inr ⟨⟨by omega, ?_⟩, fun _ => hl⟩
      rcases hl with h | ⟨q, hq, g', hg', hin⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, by omega, g', hg', hin⟩
  · rintro (rfl | ⟨⟨hlt, hl⟩, himp⟩)
    · refine ⟨by omega, ?_⟩
      rcases hnd p hplt with h | ⟨q, g', hg', hin⟩
      · exact Or.inl h
      · refine Or.inr ⟨q, ?_, g', hg', hin⟩
        have := (hcl q g' hg').lt _ hin
        omega
    · refine ⟨by omega, ?_⟩
      rcases hl with h | ⟨q, hq, g', hg', hin⟩
      · exact Or.inl h
      · by_cases hqp : q = p
        · subst hqp
          rw [hg] at hg'
          cases hg'
          exact himp hin
        · exact Or.inr ⟨q, by omega, g', hg', hin⟩

open Classical in
theorem run_live (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : SCleanL n gs) (ho : o < n + gs.length)
    (hnd : ∀ p, p < gs.length → n + p = o ∨ ∃ (q : ℕ) (g : Gate), gs[q]? = some g ∧ n + p ∈ g.inputs) :
    ∀ d p, p + d = gs.length →
      Run (invF (n := n)) meetF joinF (val gs n o) d ((liveList gs n o p).map (val gs n)) := by
  intro d
  induction d with
  | zero =>
    intro p hp
    have hperm : [o].Perm (liveList gs n o p) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_singleton o) (nodup_liveList _ _ _ _)).2 ?_
      intro a
      rw [mem_liveList, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨by omega, Or.inl rfl⟩
      · rintro ⟨_, h | ⟨q, hq, g', hg', _⟩⟩
        · exact h
        · have := (List.getElem?_eq_some_iff.1 hg').1
          omega
    exact Run.perm (hperm.map (val gs n)) Run.done
  | succ d ih =>
    intro p hp
    have hplt : p < gs.length := by omega
    obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hplt⟩
    have IH := ih (p + 1) (by omega)
    have hstep := live_succ n gs o hcl hnd p g hg
    have hin : ∀ a ∈ g.inputs, a ∈ liveList gs n o p := fun a ha =>
      (mem_liveList _ _ _ _ _).2 ⟨(hcl p g hg).lt a ha, Or.inr ⟨p, le_rfl, g, hg, ha⟩⟩
    have hnew : ∀ a ∈ liveList gs n o p, a ≠ n + p := fun a ha =>
      Nat.ne_of_lt ((mem_liveList _ _ _ _ _).1 ha).1
    have hvg := val_gate n gs p g hg (hcl p g hg).lt
    have hnd0 := nodup_liveList gs n o p
    rcases hcl p g hg with ⟨hop, j, hj, hinp⟩ | ⟨hop, j, k, hj, hk, hjk, hinp⟩
    · have hjm := hin j (by simp [hinp])
      have hp1 : (liveList gs n o p).Perm (j :: (liveList gs n o p).erase j) :=
        List.perm_cons_erase hjm
      have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
      have hp2 : (liveList gs n o (p + 1)).Perm
          ((n + p) :: kept (decide (Live gs o (p + 1) j)) j ((liveList gs n o p).erase j)) := by
        refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
        · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ hnr (by simp [hnd0.mem_erase_iff])⟩
          rw [mem_kept]
          rintro (⟨_, h⟩ | h)
          · exact hnew j hjm h.symm
          · exact hnew _ (List.mem_of_mem_erase h) rfl
        · intro a
          rw [hstep a, List.mem_cons, mem_kept, hnd0.mem_erase_iff]
          simp only [decide_eq_true_eq, hinp, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro (h | ⟨h1, h2⟩)
            · exact Or.inl h
            · by_cases haj : a = j
              · exact Or.inr (Or.inl ⟨haj ▸ h2 haj, haj⟩)
              · exact Or.inr (Or.inr ⟨haj, h1⟩)
          · rintro (h | ⟨h1, rfl⟩ | ⟨h1, h2⟩)
            · exact Or.inl h
            · exact Or.inr ⟨hjm, fun _ => h1⟩
            · exact Or.inr ⟨h2, fun h => absurd h h1⟩
      have hval : val gs n (n + p) = invF (val gs n j) := by
        funext x
        rw [hvg x, hop, hinp]
        simp [GateOp.eval, invF]
      have IH' := Run.perm (hp2.map (val gs n)) IH
      rw [List.map_cons, kept_map, hval] at IH'
      exact Run.perm (hp1.map (val gs n)).symm (Run.one _ IH')
    · have hjm := hin j (by simp [hinp])
      have hkm := hin k (by simp [hinp])
      have hke : k ∈ (liveList gs n o p).erase j :=
        (hnd0.mem_erase_iff).2 ⟨fun e => hjk e.symm, hkm⟩
      have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
      have hnr2 : (((liveList gs n o p).erase j).erase k).Nodup := hnr.erase k
      have hp1 : (liveList gs n o p).Perm
          (j :: k :: ((liveList gs n o p).erase j).erase k) :=
        (List.perm_cons_erase hjm).trans ((List.perm_cons_erase hke).cons j)
      have hmr : ∀ a, a ∈ ((liveList gs n o p).erase j).erase k ↔
          a ≠ k ∧ a ≠ j ∧ a ∈ liveList gs n o p := by
        intro a
        rw [hnr.mem_erase_iff, hnd0.mem_erase_iff]
      have hp2 : (liveList gs n o (p + 1)).Perm
          ((n + p) :: kept (decide (Live gs o (p + 1) j)) j
            (kept (decide (Live gs o (p + 1) k)) k
              (((liveList gs n o p).erase j).erase k))) := by
        refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
        · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ (nodup_kept _ _ _ hnr2 ?_) ?_⟩
          · rw [mem_kept, mem_kept]
            rintro (⟨_, h⟩ | ⟨_, h⟩ | h)
            · exact hnew j hjm h.symm
            · exact hnew k hkm h.symm
            · exact hnew _ ((hmr _).1 h).2.2 rfl
          · rw [hmr]; simp
          · rw [mem_kept, hmr]
            rintro (⟨_, h⟩ | h)
            · exact hjk h
            · exact h.2.1 rfl
        · intro a
          rw [hstep a, List.mem_cons, mem_kept, mem_kept, hmr a]
          simp only [decide_eq_true_eq, hinp, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro (h | ⟨h1, h2⟩)
            · exact Or.inl h
            · by_cases haj : a = j
              · exact Or.inr (Or.inl ⟨haj ▸ h2 (Or.inl haj), haj⟩)
              · by_cases hak : a = k
                · exact Or.inr (Or.inr (Or.inl ⟨hak ▸ h2 (Or.inr hak), hak⟩))
                · exact Or.inr (Or.inr (Or.inr ⟨hak, haj, h1⟩))
          · rintro (h | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩)
            · exact Or.inl h
            · exact Or.inr ⟨hjm, fun _ => h1⟩
            · exact Or.inr ⟨hkm, fun _ => h1⟩
            · exact Or.inr ⟨h3, fun h => by rcases h with h | h <;> contradiction⟩
      have IH' := Run.perm (hp2.map (val gs n)) IH
      have hval : val gs n (n + p) = (if decide (g.op = GateOp.and)
          then meetF (val gs n j) (val gs n k) else joinF (val gs n j) (val gs n k)) := by
        funext x
        rw [hvg x, hinp]
        rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval, meetF, joinF]
      rw [List.map_cons, kept_map, kept_map, hval] at IH'
      exact Run.perm (hp1.map (val gs n)).symm (Run.two _ _ _ IH')

open Classical in
theorem exists_run {n : ℕ} (f : BFn n) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (s : ℕ)
    (h : HasCircuitSize n f s) :
    ∃ s', s' ≤ s ∧ ∃ ws : List (BFn n),
      ws.Sublist (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)) ∧
      Run (invF (n := n)) meetF joinF f s' ws := by
  have hex : ∃ m, ∃ gs o, gs.length = m ∧ SCleanL n gs ∧ o < n + gs.length ∧ ∀ x, val gs n o x = f x := by
    obtain ⟨gs, o, hl, hcl, ho, hev⟩ := exists_sclean f hnc s h
    exact ⟨gs.length, gs, o, rfl, hcl, ho, hev⟩
  set m := Nat.find hex
  have hm_le : m ≤ s := by
    obtain ⟨gs, o, hl, hcl, ho, hev⟩ := exists_sclean f hnc s h
    exact le_trans (Nat.find_min' hex ⟨gs, o, rfl, hcl, ho, hev⟩) hl
  obtain ⟨gs, o, hlen, hcl, ho, hev⟩ := Nat.find_spec hex
  have hnd : ∀ p, p < gs.length → n + p = o ∨
      ∃ (q : ℕ) (g : Gate), gs[q]? = some g ∧ n + p ∈ g.inputs := by
    intro p hp
    by_contra! hbad
    obtain ⟨hne, hdead⟩ := hbad
    obtain ⟨gs', o', hlen', hcl', ho', hev'⟩ := erase_dead n gs o p hcl ho hp hne hdead
    have hlt : gs'.length < m := by omega
    exact Nat.find_min hex hlt ⟨gs', o', rfl, hcl', ho', fun x => (hev' x).trans (hev x)⟩
  refine ⟨gs.length, by omega, (liveList gs n o 0).map (val gs n), ?_, ?_⟩
  · have e : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i))
        = (List.range n).map (val gs n) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
        exact (val_input gs n ⟨i, by simpa using h1⟩).symm
    rw [e]
    exact (List.filter_sublist).map _
  · have hf : val gs n o = f := funext hev
    rw [← hf]
    exact run_live n gs o hcl ho hnd gs.length 0 (by omega)

theorem run_len {α inv meet join y s xs} (h : @Run α inv meet join y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save h ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb h ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

abbrev NatRun (m : Nat) := Run (· ^^^ m) (· &&& ·) (· ||| ·)

theorem run_bits {m y s xs} (h : NatRun m y s xs) (i j : Nat)
    (hm : m.testBit i = m.testBit j)
    (hw : ∀ w ∈ xs, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    intro w hmem
    cases save <;> simp only [Bool.false_eq_true, ite_false, ite_true, kept, List.mem_cons] at hmem
    · rcases hmem with rfl | hr
      · simp [ha, hm]
      · exact hw _ (by simp [hr])
    · rcases hmem with rfl | rfl | hr
      · simp [ha, hm]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hmem
    cases conj <;> cases ka <;> cases kb <;> simp only [Bool.false_eq_true,
      ite_false, ite_true, kept, List.mem_cons] at hmem <;>
      rcases hmem with rfl | hr <;> first | simp [ha, hb] | exact hw _ (by simp only [List.mem_cons]; tauto)

def diff (k w : Nat) : Nat := w ^^^ (w >>> k)

def cov (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diff k a ||| cov k t

theorem cov_bit (k i : Nat) (ws : List Nat) : (cov k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i ≠ a.testBit (k + i) := by
  induction ws with
  | nil => simp [cov]
  | cons a t ih =>
    simp only [cov, Nat.testBit_or, Bool.or_eq_true, ih, diff, Nat.testBit_xor,
      Nat.testBit_shiftRight, List.mem_cons]
    cases hx : a.testBit i <;> cases hy : a.testBit (k + i) <;> simp_all

def lo (k : Nat) := 2 ^ k - 1
def mask (k : Nat) := lo (k + k)
def goal (k : Nat) := lo k <<< k

theorem required {k s ws} (h : NatRun (mask k) (goal k) s ws) :
    (cov k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hm : (mask k).testBit i = (mask k).testBit (k + i) := by
      simp [mask, lo, Nat.testBit_two_pow_sub_one, show i < k + k by omega, show k + i < k + k by omega]
    have hy : (goal k).testBit i ≠ (goal k).testBit (k + i) := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (cov k ws).testBit i = true := by
      apply (cov_bit k i ws).2
      by_contra! hh
      exact hy (run_bits h i (k + i) hm hh)
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

def next (m : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := a ^^^ m
       f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra)))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then a &&& b else a ||| b
          f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
            (slack ≥ 2 && f (w :: a :: b :: r)))

theorem next_one {k a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s ((a ^^^ mask k) :: kept save a rest))
    (f : List Nat → Bool)
    (hf : ∀ ys, NatRun (mask k) (goal k) s ys → f ys = true) :
    next (mask k) (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true =>
    simp [kept] at ht hh
    have hsl2 : 2 ≤ s + 2 - ws.length := by omega
    simp [ht, hsl2]

theorem next_two_sorted {k a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool)
    (hf : ∀ ys, NatRun (mask k) (goal k) s ys → f ys = true) :
    next (mask k) (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right
  apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem next_two {k a b rest} {conj ka kb : Bool} {s ws}
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool)
    (hf : ∀ ys, NatRun (mask k) (goal k) s ys → f ys = true) :
    next (mask k) (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact next_two_sorted hab p h f hf
  · apply next_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p) _ f hf
    have he : (if conj then a &&& b else a ||| b) = (if conj then b &&& a else b ||| a) := by
      cases conj <;> simp [Nat.and_comm, Nat.or_comm]
    rw [he] at h
    apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]
    exact List.Perm.swap _ _ _

theorem zero_done {α inv meet join y t ws} (h : @Run α inv meet join y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

theorem next_complete {k t ws} (h : NatRun (mask k) (goal k) t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, NatRun (mask k) (goal k) s ys → f ys = true) →
      next (mask k) (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h ih => intro s he zs p f hf; cases he; exact next_one p h f hf
  | two conj ka kb h ih => intro s he zs p f hf; cases he; exact next_two p h f hf

def pt (n : ℕ) (v : ℕ) : Fin n → Bool := fun i => v.testBit i

def encL {n : ℕ} (a : BFn n) : List ℕ → ℕ
  | [] => 0
  | v :: t => Nat.bit (a (pt n v)) (encL a t)

theorem encL_testBit {n : ℕ} (a : BFn n) : ∀ (l : List ℕ) (j : ℕ),
    (encL a l).testBit j = (l.map fun v => a (pt n v)).getD j false
  | [], j => by simp [encL]
  | v :: t, 0 => by simp [encL]
  | v :: t, j + 1 => by simp [encL, Nat.testBit_bit_succ, encL_testBit a t j]

theorem encL_inv {n : ℕ} (a : BFn n) (l : List ℕ) :
    encL (invF a) l = encL a l ^^^ (2 ^ l.length - 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp [h]

theorem encL_and {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (meetF a b) l = encL a l &&& encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem encL_or {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (joinF a b) l = encL a l ||| encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

abbrev fG : BFn 5 := fun x : Fin 5 → Bool => Nat.testBit 0xe8a8e800 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)

def rowsG : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 11, 13, 14, 15, 19, 21, 23, 27, 29, 30, 31, 11, 13, 14, 15, 19, 21, 23, 27, 29, 30, 31, 11, 13, 14, 15, 19, 21, 23, 27, 29, 30, 31, 11, 13, 14, 15, 19, 21, 23, 27, 29, 30, 31, 11, 13, 14, 15, 19, 21, 23, 27, 29, 30, 31, 11, 13, 14, 15, 19, 21, 23, 27, 29, 30, 31, 11, 13, 14, 15, 19, 21, 23, 27, 29, 30, 31, 11, 13, 14, 15, 19, 21, 23, 27, 29, 30, 31, 11, 13, 14, 15, 19, 21, 23, 27, 29, 30, 31, 11, 13, 14, 15, 19, 21, 23, 27, 29, 30, 31, 11, 13, 14, 15, 19, 21, 23, 27, 29, 30, 31, 11, 13, 14, 15, 19, 21, 23, 27, 29, 30, 31, 11, 13, 14, 15, 19, 21, 23, 27, 29, 30, 31, 11, 13, 14, 15, 19, 21, 23, 27, 29, 30, 31, 11, 13, 14, 15, 19, 21, 23, 27, 29, 30, 31, 11, 13, 14, 15, 19, 21, 23, 27, 29, 30, 31, 11, 13, 14, 15, 19, 21, 23, 27, 29, 30, 31, 11, 13, 14, 15, 19, 21, 23, 27, 29, 30, 31, 11, 13, 14, 15, 19, 21, 23, 27, 29, 30, 31, 11, 13, 14, 15, 19, 21, 23, 27, 29, 30, 31, 11, 13, 14, 15, 19, 21, 23, 27, 29, 30, 31]

def xsG : List ℕ := [0x2fddfbbf77eefddfbbf77eefddfbbf77eefddfbbf77eefddfbbf77eefd800001ffc00000000003ff800000003ff800ffe003ff800ffe003ff800, 0x36eedddbbb776eedddbbb776eedddbbb776eedddbbb776eedddbbb776e800ffe000007ff001ffc00000001ffc00000fffffc00000fffffc00000, 0x3b776eedddbbb776eedddbbb776eedddbbb776eedddbbb776eedddbbb77ff000000007ffffe00000000ffe00000000fffffffffff00000000000, 0x3c7f8ff1fe3fc7f8ff1fe3fc7f8ff1fe3fc7f8ff1fe3fc7f8ff1fe3fc7fffffffffff80000000000000fffffffffff0000000000000000000000, 0x3f87f0fe1fc3f87f0fe1fc3f87f0fe1fc3f87f0fe1fc3f87f0fe1fc3f87ffffffffffffffffffffffff000000000000000000000000000000000]

theorem rowsG_len : rowsG.length = 462 := by decide +kernel

theorem enc_inputsG :
    (List.ofFn fun (i : Fin 5) => (fun x : Fin 5 → Bool => x i)).map (fun a => encL a rowsG)
      = xsG := by decide +kernel

theorem fG_eq (x : Fin 5 → Bool) : fG x =
    Nat.testBit 0xe8a8e800 ((if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) +
      (if x 3 then 8 else 0) + (if x 4 then 16 else 0)) := by
  simp [fG, Fin.sum_univ_five]

theorem enc_goalG : encL fG rowsG = goal 231 := by
  have h : ∀ l : List ℕ, encL fG l = encL (fun x : Fin 5 → Bool =>
      Nat.testBit 0xe8a8e800 ((if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) +
        (if x 3 then 8 else 0) + (if x 4 then 16 else 0))) l := by
    intro l
    congr 1
    funext x
    exact fG_eq x
  rw [h]
  decide +kernel

theorem maskG : mask 231 = 2 ^ rowsG.length - 1 := by rw [rowsG_len]; decide +kernel

def srch : ℕ → List ℕ → Bool
  | 0, ws => decide (ws = [goal 231])
  | s + 1, ws => decide (ws.length ≤ s + 2) && decide ((cov 231 ws &&& lo 231) = lo 231) &&
      next (mask 231) (s + 2 - ws.length) ws (srch s)

theorem srch_complete : ∀ (s : ℕ) (ws : List ℕ), NatRun (mask 231) (goal 231) s ws → srch s ws = true
  | 0, ws, h => by
    have e := zero_done h rfl
    simp [srch, e]
  | s + 1, ws, h => by
    have h1 := required h
    have h2 := run_len h
    have h3 := next_complete h s rfl ws (List.Perm.refl _) (srch s)
      (fun ys hy => srch_complete s ys hy)
    simp only [srch, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by omega, h1⟩, h3⟩

set_option maxRecDepth 100000 in
theorem noRunB : (List.range 7).all (fun s => xsG.sublists.all fun zs => !srch s zs) = true := by
  decide +kernel

theorem mainG : ¬ HasCircuitSize 5 fG 6 := by
  intro h
  obtain ⟨s', hs', ws, hsub, hrun⟩ :=
    exists_run fG ⟨fun _ => false, fun _ => true, by rw [fG_eq, fG_eq]; decide⟩ 6 h
  have hr : NatRun (mask 231) (encL fG rowsG) s' (ws.map fun a => encL a rowsG) :=
    Run.map (fun a : BFn 5 => encL a rowsG)
      (fun a => by rw [maskG]; exact encL_inv a rowsG)
      (fun a b => encL_and a b rowsG) (fun a b => encL_or a b rowsG) hrun
  rw [enc_goalG] at hr
  have hc := srch_complete _ _ hr
  have hmem : (ws.map fun a => encL a rowsG) ∈ xsG.sublists := by
    rw [List.mem_sublists, ← enc_inputsG]
    exact hsub.map _
  have hall := noRunB
  rw [List.all_eq_true] at hall
  have h1 := hall s' (List.mem_range.2 (by omega))
  rw [List.all_eq_true] at h1
  have h2 := h1 _ hmem
  rw [hc] at h2
  exact absurd h2 (by decide)

def circ : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [2, 3]⟩, ⟨GateOp.and, [1, 7]⟩,
    ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.and, [6, 9]⟩, ⟨GateOp.and, [5, 10]⟩], 11⟩

theorem circ_mono : Monotone2 circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem circ_bits : ∀ b0 b1 b2 b3 b4 : Bool, circ.eval [b0, b1, b2, b3, b4] =
    Nat.testBit 0xe8a8e800 ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
      (if b3 then 8 else 0) + (if b4 then 16 else 0)) := by
  decide

theorem circ_eval (x : Fin 5 → Bool) : circ.eval (List.ofFn x) = fG x := by
  rw [fG_eq]
  have e : List.ofFn x = [x 0, x 1, x 2, x 3, x 4] := rfl
  rw [e]
  exact circ_bits _ _ _ _ _

end AntitoneFiveGateSecond.Pos

namespace AntitoneFiveGateSecond.Free

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

set_option maxRecDepth 100000 in
theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

set_option maxRecDepth 100000 in
theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

set_option maxRecDepth 100000 in
theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

set_option maxRecDepth 100000 in
theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

abbrev W := BitVec 40
def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 20 := ((x >>> 20) ^^^ x).setWidth 20
def cuts (ws : List W) : BitVec 20 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 20) ++ (0 : BitVec 20)
def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

set_option maxRecDepth 100000 in
theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

set_option maxRecDepth 100000 in
theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 20) (w : W) : Prop :=
  w.getLsbD (20+i.val) ≠ w.getLsbD i.val

set_option maxRecDepth 100000 in
theorem ops_differs (i : Fin 20) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 20+i.val < 40 := by omega
  have hi' : i.val < 40 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

set_option maxRecDepth 100000 in
theorem cuts_spec (ws : List W) (i : Fin 20) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

set_option maxRecDepth 100000 in
theorem cuts_full {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 20)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

set_option maxRecDepth 100000 in
theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

set_option maxRecDepth 100000 in
theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

set_option maxRecDepth 100000 in
theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    let v := sep w ||| base
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => (ws == [goal] || ws == [~~~goal])
  | k + 1, extra, ws => (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (optimized k) a b r)

set_option maxRecDepth 100000 in
theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

set_option maxRecDepth 100000 in
theorem optimized_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps g n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
          dispatch extra (optimized k) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live basicOps g k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop hk (by omega) (by omega) (cuts_full hg hl)
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def search (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n+1) && (cuts ws == -1) && optimized n (n+1-ws.length) ws

set_option maxRecDepth 100000 in
theorem search_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (inputs : List W)
    (hn : inputs.Nodup) (h : build basicOps g n inputs.toFinset) : search n inputs = true := by
  classical
  obtain ⟨s,hs,hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps g n ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, cuts_full hg hl', optimized_complete hg n ws _ hnd (by omega : n+1-ws.length+ws.length=n+1) hl']⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

set_option maxRecDepth 100000 in
theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|⟨u,hu,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩)

set_option maxRecDepth 100000 in
theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

set_option maxRecDepth 100000 in
theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 100000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 40 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 40)
    rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases h : a = b
  · subst b
    rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb] <;>
      simp only [BitVec.and_self, BitVec.and_not_self, BitVec.not_and_self] <;>
      first | exact .inl const | exact .inl (.inr (.inr ⟨a,ha,.inl rfl⟩)) |
        exact .inl (.inr (.inr ⟨a,ha,.inr rfl⟩))
  have add (w : W) (hw : w ∈ basicOps a b) (z : W) (hz : z = w ∨ z = ~~~w) :
      reachable av z :=
    .inr ⟨a,ha,b,hb,h,w,hw,.inr (.inr ⟨w,Finset.mem_insert_self ..,hz⟩)⟩
  rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb]
  · exact add _ (by simp [basicOps,ops] : a &&& b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : a &&& ~~~b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : b &&& ~~~a ∈ basicOps a b) _ (.inl (BitVec.and_comm ..))
  · exact add _ (by simp [basicOps,ops] : a ||| b ∈ basicOps a b) _ (.inr BitVec.not_or.symm)

set_option maxRecDepth 100000 in
theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

private def bit (k : Fin 40) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

set_option maxRecDepth 100000 in
private theorem read_bit (w : List W) (i : ℕ) (k : Fin 40) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .not => ~~~(g.inputs.head?.map (fun i => w.getD i 0)).getD 0
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 100000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 40) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#40)[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      bit0,Bool.not_false]

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true
def binaryCost (gs : List Gate) := (gs.filter isBinary).length

set_option maxRecDepth 100000 in
theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 100000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) :
    if isBinary g then reachable av (action w g) else holds av (action w g) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl|rfl|rfl <;> simp only [isBinary,Bool.false_eq_true,ite_false,ite_true,
    action,List.head?_nil,List.head?_cons,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons,
    Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inr (.inl rfl)
    | exact .inl (available_read hw _)
    | exact holds_not (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 100000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k (~~~goal)) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ build basicOps t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = ~~~goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|⟨t,ht,eq|eq⟩
    · exact False.elim ((by decide : ~~~goal ≠ 0) zero)
    · exact False.elim ((by decide : ~~~goal ≠ ~~~0) ones)
    · exact ⟨t, .inr eq.symm, ht⟩
    · exact ⟨t, .inl (by simpa only [BitVec.not_not] using congrArg (fun w : W => ~~~w) eq.symm), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k (~~~goal) := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp))
    cases neg : isBinary g
    · simp only [neg,Bool.false_eq_true,ite_false] at stepClass
      simpa [binaryCost,neg] using cont av hw stepClass
    · simp only [neg,ite_true] at stepClass
      have len : binaryCost (g::gs) = binaryCost gs+1 := by simp [binaryCost,neg]
      rw [len]
      rcases stepClass with existing|⟨a,ha,b,hb,ne,new,op,rep⟩
      · obtain ⟨t,ht,run⟩ := cont av hw existing
        exact ⟨t,ht,Or.inl run⟩
      · obtain ⟨t,ht,run⟩ := cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep
        exact ⟨t,ht,Or.inr ⟨a,ha,b,hb,ne,new,op,run⟩⟩

def rows : List W := [BitVec.ofNat 40 (24029 * 2 ^ 25 + 28373247), BitVec.ofNat 40 (10922 * 2 ^ 25 + 22023936), BitVec.ofNat 40 (30583 * 2 ^ 25 + 15663119), BitVec.ofNat 40 (15291 * 2 ^ 25 + 25165808), BitVec.ofNat 40 (17476 * 2 ^ 25 + 9433088)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rejects : search 5 rows = false := by decide +kernel
theorem noSmall {t : W} (ht : t = goal ∨ t = ~~~goal) (k : ℕ) (low : k ≤ 5)
    (run : build basicOps t k rows.toFinset) : False := by
  have extend {u v : ℕ} (h : u≤v) (d : build basicOps t u rows.toFinset) : build basicOps t v rows.toFinset := by
    induction h with
    | refl => exact d
    | step _ ih => exact Or.inl ih
  exact Bool.noConfusion (rejects.symm.trans (search_complete ht 5 rows (by decide +kernel) (extend low run)))
def F (x : Fin 5 → Bool) : Bool := (391583743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem sample : ∀ k : Fin 40, F (fun i => (rows.getD i.val 0)[k.val]) = (~~~goal)[k.val] := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem bound (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 5 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = F x) :
    5 < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ rows, holds rows.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 40) :
      (gs.foldl step (rows.map (bit k))).getD o false = bit k (~~~goal) := by
    let x (i : Fin 5) : Bool := bit k (rows.getD i.val 0)
    have same : List.ofFn x = rows.map (bit k) := by
      apply List.ext_getElem
      · simp [rows]
      · intro i hi hj
        have hlt : i < rows.length := by simpa using hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs,o⟩ (rows.map (bit k)) = bit k (~~~goal)
    rw [← same, he]
    exact sample k
  obtain ⟨t, ht, run⟩ := compile gs o hg rows rows.toFinset init evaluate
  exact noSmall ht _ low run

end AntitoneFiveGateSecond.Free

namespace AntitoneFiveGateSecond
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.NotBracket
def witness : Circuit := ⟨[⟨.and,[0,1]⟩, ⟨.or,[5,2]⟩, ⟨.or,[0,1]⟩, ⟨.and,[0,4]⟩, ⟨.or,[8,3]⟩, ⟨.and,[7,6]⟩, ⟨.and,[10,9]⟩, ⟨.not,[11]⟩],12⟩

theorem attainable : HasCircuitSize 5 Free.F 8 := by
  refine ⟨witness,?_,by decide,?_⟩
  · simp [witness,FanInTwo]
  · decide +kernel
theorem noSmallComplement : ¬AntitoneOneNot.monoCost 5 (fun x => !(Free.F x)) 6 := by
  rintro ⟨D,mono,sz,ev⟩
  have matchTable : ∀ x : Fin 5 → Bool, (!(Free.F x)) = Pos.fG x := by decide +kernel
  apply Pos.mainG
  refine ⟨D,?_,sz,fun x => (ev x).trans (matchTable x)⟩
  intro g hg
  obtain ⟨op,arity⟩ := mono g hg
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at op ⊢
  exact ⟨op.elim Or.inl (fun e => Or.inr (Or.inl e)), arity⟩
theorem countGates (gs : List Gate) (fits : ∀ g∈gs, Free.legal g) :
    Free.binaryCost gs + notCount ⟨gs,0⟩ = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have rest := ih (fun k hk => fits k (List.mem_cons_of_mem g hk))
    obtain ⟨op,_⟩ := fits g List.mem_cons_self
    simp only [Free.binaryCost,notCount] at rest ⊢
    rcases op with o | o | o <;> simp [List.filter_cons,Free.isBinary,o] <;> omega
theorem minimal (s : ℕ) (circuit : HasCircuitSize 5 Free.F s) : 8 ≤ s := by
  obtain ⟨C,fan,size,eval⟩:=circuit
  have fits : ∀ g∈C.gates, Free.legal g := by
    intro g hg
    obtain ⟨op,arity⟩:=fan g hg
    exact ⟨by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using op,arity⟩
  have required:=Free.bound C.gates C.output fits eval
  by_contra! under
  have two:=AntitoneOneNot.two_required 5 6 Free.F
    ⟨by decide +kernel,by decide +kernel⟩ noSmallComplement C fits (by omega) eval
  have total : Free.binaryCost C.gates + notCount C = C.gates.length := countGates C.gates fits
  change C.gates.length ≤ s at size
  omega
end AntitoneFiveGateSecond

namespace Lift
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs {n : ℕ} : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom {n : ℕ} (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower_set (n : ℕ) (f : (Fin n → Bool) → Bool) (T : Finset (Fin n))
    (hdep : ∀ i ∈ T, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : T.card ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : T ⊆ S := by
    intro i hiT
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i hiT
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS] at hc
  have := Finset.card_le_card hall
  omega

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega

def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem gate_elim_one (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ s', s' + 1 ≤ s ∧ HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      statVal (wiresFrom acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
    have hlen : acc.2.length + 1 ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨acc.2.length, hlen, ⟨acc.2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

theorem simplify_const (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (b : Bool)
    (hand : op = GateOp.and → b = false) (hor : op = GateOp.or → b = true)
    (hc : Sum.inl b ∈ ins) : ∃ c, (simplify op m ins).2 = Sum.inl c := by
  rcases hop with rfl | rfl | rfl
  · have := hand rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpAnd]
  · have := hor rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨d, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem elimStep_none (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (c : Bool) (hc : acc.1.getD k (Sum.inl false) = Sum.inl c) :
    (elimStep n acc g).2.length = acc.2.length := by
  have hnone : (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
    apply simplify_count
    · exact hg.1.1
    · simpa using hg.1.2
    · intro h; simpa using hg.2 h
    · exact ⟨c, List.mem_map.2 ⟨k, hk, hc⟩⟩
  show (acc.2 ++ (simplify g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
  rw [hnone]; simp

def fixBit (g : Gate) : Bool :=
  match g.op with
  | GateOp.or => true
  | _ => false

theorem elimStep_const (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (hc : acc.1.getD k (Sum.inl false) = Sum.inl (fixBit g)) :
    ∃ c, (elimStep n acc g).1.getD acc.1.length (Sum.inl false) = Sum.inl c := by
  have e : (elimStep n acc g).1.getD acc.1.length (Sum.inl false)
      = (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2 := getD_snoc_eq _ _ _
  rw [e]
  apply simplify_const _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h => by simpa using hg.2 h)
    (fixBit g)
  · intro h; simp [fixBit, h]
  · intro h; simp [fixBit, h]
  · exact List.mem_map.2 ⟨k, hk, hc⟩

theorem suppsFrom_append {n : ℕ} (pre post : List Gate) (L : List (Finset (Fin n))) :
    suppsFrom (pre ++ post) L = suppsFrom post (suppsFrom pre L) := by
  simp [suppsFrom, List.foldl_append]

theorem length_suppsFrom {n : ℕ} (gs : List Gate) : ∀ L : List (Finset (Fin n)),
    (suppsFrom gs L).length = L.length + gs.length := by
  induction gs with
  | nil => intro L; rfl
  | cons g gs ih =>
    intro L
    have h : suppsFrom (g :: gs) L = suppsFrom gs (L ++ [gateSupp L g]) := rfl
    rw [h, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem supp_noreadD (n : ℕ) (D : ℕ → Prop) (gs : List Gate) :
    ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, ∀ a ∈ g.inputs, ¬ D a) → (∀ j : ℕ, ¬ D j → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, ¬ D j → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (hno g List.mem_cons_self a ha) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem two_saved (n : ℕ) (gs : List Gate) (hnok : ∀ g ∈ gs, NOk g) (o : ℕ)
    (hdep : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅)
    (hout : ∀ b c, (elim n gs (initStats n b, [])).1.getD o (Sum.inl false) ≠ Sum.inl c) :
    ∃ b, (elim n gs (initStats n b, [])).2.length + 2 ≤ gs.length := by
  have hon : o ≠ n := by
    intro e
    apply hout false false
    rw [e, elim_getD n n _ gs _ (by simp [initStats])]
    exact initStats_last n false
  by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
  swap
  · exfalso
    push Not at hread
    exact supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) o hon hdep
  obtain ⟨g, hg, hng⟩ := hread
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hg
  have hgn : NOk g := hnok g hg
  have hpren : ∀ g' ∈ pre, NOk g' := fun g' h => hnok g' (List.mem_append_left _ h)
  have hpostn : ∀ g' ∈ post, NOk g' :=
    fun g' h => hnok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hsplit : ∀ b, elim n (pre ++ g :: post) (initStats n b, [])
      = elim n post (elimStep n (elim n pre (initStats n b, [])) g) :=
    fun b => by rw [elim_append, elim_cons]
  have hAn : ∀ b, (elim n pre (initStats n b, [])).1.getD n (Sum.inl false) = Sum.inl b := by
    intro b
    rw [elim_getD n n _ pre _ (by simp [initStats])]
    exact initStats_last n b
  have hAl : ∀ b, (elim n pre (initStats n b, [])).1.length = n + 1 + pre.length := by
    intro b
    rw [elim_fst_len]
    simp [initStats]
  have hA2 : ∀ b, (elim n pre (initStats n b, [])).2.length ≤ 0 + pre.length :=
    fun b => elim_len n pre (initStats n b, [])
  have hB2 := fun b => elimStep_none n (elim n pre (initStats n b, [])) g hgn n hng b (hAn b)
  have hBl : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.length
      = n + 1 + pre.length + 1 := by
    intro b
    simp [elimStep, hAl b]
  have hBn : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.getD n (Sum.inl false)
      = Sum.inl b := by
    intro b
    show ((elim n pre (initStats n b, [])).1 ++ [_]).getD n _ = _
    rw [getD_snoc_ne _ _ _ _ (by rw [hAl b]; omega)]
    exact hAn b
  have hF := fun b => elim_len n post (elimStep n (elim n pre (initStats n b, [])) g)
  have hlen : (pre ++ g :: post).length = pre.length + post.length + 1 := by
    simp only [List.length_append, List.length_cons]; omega
  by_cases h1 : ∃ g' ∈ pre, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 : (elim n pre (initStats n false, [])).2.length + 1 ≤ 0 + pre.length :=
      elim_len_lt n n pre (initStats n false, []) hpren (by simp [initStats])
        ⟨false, initStats_last n false⟩ h1
    have := hF false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  by_cases h2 : ∃ g' ∈ post, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 := elim_len_lt n n post (elimStep n (elim n pre (initStats n false, [])) g) hpostn
      (by rw [hBl]; omega) ⟨false, hBn false⟩ h2
    have := hA2 false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  obtain ⟨c, hc⟩ := elimStep_const n (elim n pre (initStats n (fixBit g), [])) g hgn n hng
    (hAn (fixBit g))
  rw [hAl (fixBit g)] at hc
  refine ⟨fixBit g, ?_⟩
  by_cases h3 : ∃ g' ∈ post, (n + 1 + pre.length) ∈ g'.inputs
  · have a1 := elim_len_lt n (n + 1 + pre.length) post
      (elimStep n (elim n pre (initStats n (fixBit g), [])) g) hpostn
      (by rw [hBl]; omega) ⟨c, hc⟩ h3
    have := hA2 (fixBit g)
    have := hB2 (fixBit g)
    rw [hsplit, hlen]
    omega
  · exfalso
    have hom : o ≠ n + 1 + pre.length := by
      intro e
      apply hout (fixBit g) c
      rw [hsplit, e, elim_getD n _ _ post _ (by rw [hBl]; omega)]
      exact hc
    push Not at h1 h2 h3
    have hs : suppsFrom (pre ++ g :: post) (inputSupps (n + 1))
        = suppsFrom post (suppsFrom pre (inputSupps (n + 1))
          ++ [gateSupp (suppsFrom pre (inputSupps (n + 1))) g]) := by
      rw [suppsFrom_append]; rfl
    rw [hs] at hdep
    have hL := supp_noread n pre (inputSupps (n + 1)) h1 (inputSupps_noread n)
    have hLl : (suppsFrom pre (inputSupps (n + 1))).length = n + 1 + pre.length := by
      rw [length_suppsFrom]
      simp [inputSupps]
    refine supp_noreadD n (fun j => j = n ∨ j = n + 1 + pre.length) post _ ?_ ?_ o
      (by simp [hon, hom]) hdep
    · intro g' hg' a ha hD
      rcases hD with rfl | rfl
      · exact h2 g' hg' ha
      · exact h3 g' hg' ha
    · intro j hj
      have hj' : j ≠ n ∧ j ≠ n + 1 + pre.length := by
        constructor
        · exact fun e => hj (Or.inl e)
        · exact fun e => hj (Or.inr e)
      rw [getD_snoc_ne _ _ _ _ (by rw [hLl]; exact hj'.2)]
      exact hL j hj'.1

theorem gate_elim_two (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∀ b : Bool, ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hl : gs.length = C.gates.length := by simp [hgs]
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  have hinv : ∀ (b : Bool) (y : Fin n → Bool),
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool)))
        (elim n gs (initStats n b, [])) := by
    intro b y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ (b : Bool) (y : Fin n → Bool),
      statVal (wiresFrom (elim n gs (initStats n b, [])).2 (List.ofFn y))
        ((elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false)) = f (Fin.snoc y b) := by
    intro b y
    rw [((hinv b y).2 C.output).2, hevg]
  have hout : ∀ b c,
      (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) ≠ Sum.inl c := by
    intro b c hst
    obtain ⟨y, y', hne⟩ := hnc b
    apply hne
    rw [← hval b y, ← hval b y', hst]; rfl
  have hsupp : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD C.output ∅ := by
    by_contra hns
    obtain ⟨x, hx⟩ := hdep
    apply hx
    have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hevg, ← hevg]
    exact hag
  obtain ⟨b, hb⟩ := two_saved n gs hnok C.output hsupp hout
  cases hst : (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) with
  | inl c => exact absurd hst (hout b c)
  | inr j =>
    refine ⟨b, (elim n gs (initStats n b, [])).2.length, by omega,
      ⟨(elim n gs (initStats n b, [])).2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval b y
    rw [hst] at this
    exact this

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

end Lift

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target (x : Fin 7 → Bool) : Bool := (7141831886187675910370568889897547647 : ℕ).testBit (tableIndex x)
def permutation (i : Fin 7) : Fin 7 := ([0, 4, 1, 2, 6, 5, 3] : List (Fin 7)).getD i.val 0
def renamed (x : Fin 7 → Bool) := target (x ∘ permutation)
def six (x : Fin 6 → Bool) := renamed (Fin.snoc x true)
def row (n a : ℕ) (i : Fin n) : Bool := a.testBit i.val
def witnessSeven : Circuit := ⟨[⟨.and, [4,5]⟩, ⟨.and, [7,6]⟩, ⟨.and, [0,2]⟩, ⟨.or, [9,3]⟩, ⟨.or, [0,2]⟩, ⟨.and, [0,1]⟩, ⟨.or, [12,8]⟩, ⟨.and, [11,10]⟩, ⟨.and, [14,13]⟩, ⟨.not, [15]⟩], 16⟩
theorem upper : HasCircuitSize 7 target 10 := by
  exact ⟨witnessSeven, by simp [witnessSeven,FanInTwo], by decide, by decide +kernel⟩
theorem lower (s : ℕ) (build : HasCircuitSize 7 target s) : 10 ≤ s := by
  have renamedBuild : HasCircuitSize 7 renamed s := Lift.relabel_size permutation target s build
  obtain ⟨t, ht, sixBuild⟩ := Lift.gate_elim_one 6 renamed true s
    ⟨row 7 43, by decide +kernel⟩ ⟨row 6 19, row 6 0, by decide +kernel⟩ renamedBuild
  change HasCircuitSize 6 six t at sixBuild
  obtain ⟨u, hu, fiveBuild⟩ := Lift.gate_elim_one 5 six true t
    ⟨row 6 11, by decide +kernel⟩ ⟨row 5 11, row 5 0, by decide +kernel⟩ sixBuild
  have agree : ∀ x : Fin 5 → Bool, six (Fin.snoc x true) = AntitoneFiveGateSecond.Free.F x := by decide +kernel
  rw [show (fun x => six (Fin.snoc x true)) = AntitoneFiveGateSecond.Free.F from funext agree] at fiveBuild
  have floor := AntitoneFiveGateSecond.minimal u fiveBuild
  omega
end PEqualNP.Outside.V_meta_96229__k10

open PEqualNP.Outside.V_meta_96229__k10 in
theorem PEqualNP.Outside.V_meta_96229__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (7141831886187675910370568889897547647 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (7141831886187675910370568889897547647 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨upper, lower⟩
