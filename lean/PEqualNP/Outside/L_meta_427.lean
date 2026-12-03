import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_427_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
def W (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = W C.gates x := rfl

theorem W_concat (gs : List Gate) (g : Gate) (x : List Bool) :
    W (gs ++ [g]) x = W gs x ++ [g.op.eval (g.inputs.map fun i => (W gs x).getD i false)] := by
  simp [W, List.foldl_append]

theorem W_length (gs : List Gate) (x : List Bool) : (W gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [W]
  | append_singleton gs g ih => rw [W_concat]; simp [ih]; omega

theorem W_prefix (A B : List Gate) (x : List Bool) : ∃ T, W (A ++ B) x = W A x ++ T := by
  induction B using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton B g ih =>
    obtain ⟨T, hT⟩ := ih
    refine ⟨T ++ [g.op.eval (g.inputs.map fun i => (W (A ++ B) x).getD i false)], ?_⟩
    rw [← List.append_assoc, W_concat, hT, List.append_assoc]

theorem W_getD_prefix (A B : List Gate) (x : List Bool) (i : Nat) (hi : i < x.length + A.length) :
    (W (A ++ B) x).getD i false = (W A x).getD i false := by
  obtain ⟨T, hT⟩ := W_prefix A B x
  have h : i < (W A x).length := by rw [W_length]; exact hi
  rw [hT, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem W_input (A : List Gate) (x : List Bool) (i : Nat) (hi : i < x.length) :
    (W A x).getD i false = x.getD i false := by
  have := W_getD_prefix [] A x i (by simpa using hi)
  simpa [W] using this

theorem W_last (A : List Gate) (g : Gate) (x : List Bool) :
    (W (A ++ [g]) x).getD (x.length + A.length) false =
      g.op.eval (g.inputs.map fun i => (W A x).getD i false) := by
  rw [W_concat, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [W_length]), W_length]
  simp

theorem W_beyond (A : List Gate) (x : List Bool) (i : Nat) (hi : x.length + A.length ≤ i) :
    (W A x).getD i false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [W_length]; exact hi)]
  rfl

theorem ofFn_getD {n : Nat} (x : Fin n → Bool) (j : Nat) :
    (List.ofFn x).getD j false = if h : j < n then x ⟨j, h⟩ else false := by
  by_cases h : j < n
  · simp [h, List.getD_eq_getElem?_getD]
  · simp [h, List.getD_eq_getElem?_getD]

theorem wrap {n s : ℕ} (p q : Fin n) (g : (Fin n → Bool) → Bool)
    (a b : GateOp) (ha : a = .and ∨ a = .or) (hb : b = .and ∨ b = .or)
    (h : HasCircuitSize n g s) :
    HasCircuitSize n (fun x => b.eval [!(x p), a.eval [x q, g x]]) (s+3) := by
  obtain ⟨C,hC,hs,he⟩ := h
  let k := n+C.size
  let g₁ := Gate.mk a [q.val,C.output]
  let g₂ := Gate.mk .not [p.val]
  let g₃ := Gate.mk b [k+1,k]
  let A := C.gates ++ [g₁]
  let B := A ++ [g₂]
  refine ⟨⟨B++[g₃],k+2⟩,?_,?_,?_⟩
  · intro t ht
    change t ∈ ((C.gates ++ [g₁]) ++ [g₂]) ++ [g₃] at ht
    simp only [List.mem_append,List.mem_singleton] at ht
    rcases ht with ((ht | rfl) | rfl) | rfl
    · exact hC t ht
    · rcases ha with rfl | rfl <;> simp [g₁]
    · simp [g₂]
    · rcases hb with rfl | rfl <;> simp [g₃]
  · change (B++[g₃]).length ≤ s+3
    simpa [B,A,Circuit.size] using Nat.add_le_add_right hs 3
  · intro x
    let l := List.ofFn x
    have hl : l.length = n := List.length_ofFn
    have hq : (W C.gates l).getD q.val false = x q := by
      rw [W_input _ _ _ (by rw [hl]; exact q.isLt), ofFn_getD]; simp
    have hp : (W A l).getD p.val false = x p := by
      rw [W_input _ _ _ (by rw [hl]; exact p.isLt), ofFn_getD]; simp
    have h1 := W_last C.gates g₁ l
    have h2 := W_last A g₂ l
    have h3 := W_last B g₃ l
    have he_x : (W C.gates l).getD C.output false = g x := he x
    simp only [hl, A, B, List.length_append, List.length_singleton] at h1 h2 h3
    change (W A l).getD k false = _ at h1
    change (W B l).getD (k+1) false = _ at h2
    have h3' : (W (B++[g₃]) l).getD (k+2) false = g₃.op.eval (g₃.inputs.map fun i => (W B l).getD i false) := by
      convert h3 using 2; simp [k,Circuit.size,Nat.add_assoc]
    change (W (B++[g₃]) l).getD (k+2) false = _
    rw [h3']
    have hBA : (W B l).getD k false = (W A l).getD k false :=
      W_getD_prefix _ _ _ _ (by simp [k,A,hl,Circuit.size])
    change b.eval [(W B l).getD (k+1) false,(W B l).getD k false] = _
    rw [h2,hBA,h1]
    change b.eval [!((W A l).getD p.val false), a.eval [(W C.gates l).getD q.val false,(W C.gates l).getD C.output false]] = _
    rw [hp,hq,he_x]

theorem upper {n s : ℕ} (p q : Fin n) (g : (Fin n → Bool) → Bool)
    (h : HasCircuitSize n g s) :
    HasCircuitSize n (fun x => (!(x p)) && (x q || g x)) (s+3) := by
  simpa [GateOp.eval] using wrap p q g .or .and (Or.inr rfl) (Or.inl rfl) h

abbrev X (n : ℕ) := Fin n → Bool
abbrev F (n : ℕ) := X n → Bool

def Base {n : ℕ} (f : F n) : Prop := (∃ b, f = fun _ => b) ∨ ∃ i : Fin n, f = fun x => x i

def legal (op : GateOp) := op = .and ∨ op = .or ∨ op = .not

def applyGate {n : ℕ} (op : GateOp) (l : List (F n)) : F n := fun x => op.eval (l.map fun f => f x)

def Can {n : ℕ} (A : F n → Prop) (f : F n) : ℕ → Prop
  | 0 => A f
  | s+1 => A f ∨ ∃ op l, legal op ∧ (l.length ≤ 2 ∧ (op = .not → l.length ≤ 1)) ∧ (∀ v ∈ l, A v) ∧
      Can (fun v => A v ∨ v = applyGate op l) f s

theorem fromWires {n : ℕ} (gs : List Gate) (A : F n → Prop) (w : X n → List Bool)
    (hc : ∀ g ∈ gs, legal g.op ∧ g.inputs.length ≤ 2)
    (hA : ∀ i, A (fun x => (w x).getD i false)) (hw : ∃ m, ∀ x, (w x).length = m) (o : ℕ) :
    Can A (fun x => (W gs (w x)).getD o false) gs.length := by
  classical
  induction gs generalizing w A with
  | nil => exact hA o
  | cons g gs ih =>
    obtain ⟨m,hm⟩ := hw
    let ins := if g.op = .not then g.inputs.take 1 else g.inputs
    let l := ins.map fun i (x : X n) => (w x).getD i false
    let w' := fun x => w x ++ [applyGate g.op l x]
    have h (x) : W (g :: gs) (w x) = W gs (w' x) := by
      by_cases ho : g.op = .not
      · cases e : g.inputs <;> simp [W,w',l,ins,applyGate,ho,GateOp.eval,e]
      · simp [W,w',l,ins,applyGate,Function.comp_def,ho]
    simp only [h,List.length_cons]
    apply Or.inr
    refine ⟨g.op,l,(hc g (by simp)).1,by have hh := (hc g (by simp)).2; by_cases ho : g.op = .not <;> simp [l,ins,ho,hh],?_,?_⟩
    · intro v hv
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
      exact hA i
    · apply ih (A := fun v => A v ∨ v = applyGate g.op l) (w := w') (fun t ht => hc t (by simp [ht])) _ ⟨m+1,by simp [w',hm]⟩
      intro i
      by_cases hi : i = m
      · right
        subst i
        funext x
        simp [w',List.getD_eq_getElem?_getD,hm]
      · left
        convert hA i using 1
        funext x
        by_cases lt : i < m
        · simp [w',List.getD_eq_getElem?_getD,List.getElem?_append_left (by rw [hm]; exact lt : i < (w x).length)]
        · have h₁ : (w' x).length ≤ i := by simp [w',hm]; omega
          have h₂ : (w x).length ≤ i := by rw [hm]; omega
          simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_none h₁,List.getElem?_eq_none h₂]

theorem fromCircuit {n : ℕ} (C : Circuit) (h : FanInTwo C) :
    Can Base (fun x : X n => C.eval (List.ofFn x)) C.size := by
  apply fromWires C.gates Base List.ofFn (fun g hg => ⟨(h g hg).1,(h g hg).2⟩) _ ⟨n,by simp⟩
  intro i
  by_cases hi : i < n
  · exact Or.inr ⟨⟨i,hi⟩,funext (fun x => by simp [hi])⟩
  · exact Or.inl ⟨false,funext (fun x => by simp [hi])⟩

def Available {n : ℕ} (gs : List Gate) (f : F n) := (∃ b, f = fun _ => b) ∨
  ∃ i, i < n+gs.length ∧ ∀ x, (W gs (List.ofFn x)).getD i false = f x

theorem collapse {n : ℕ} (A : F n → Prop) (hC : ∀ b, A (fun _ => b))
    (op : GateOp) (ho : legal op) (l : List (F n)) (hl : l.length ≤ 2 ∧ (op = .not → l.length ≤ 1))
    (hA : ∀ f ∈ l, A f) (he : ∃ b, (fun _ => b) ∈ l) : A (applyGate op l) := by
  obtain ⟨b,hb⟩ := he
  match l with
  | [] => simp at hb
  | [u] =>
    simp only [List.mem_singleton] at hb
    subst u
    exact hC (op.eval [b])
  | [u,v] =>
    have hu := hA u (by simp)
    have hv := hA v (by simp)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    have hn : op ≠ .not := by intro h; have := hl.2 h; simp at this
    rcases hb with e | e <;> first | subst u | subst v
    all_goals rcases ho with rfl | rfl | rfl <;> cases b
    all_goals first | contradiction | (unfold applyGate; simp [GateOp.eval]; first | exact hC _ | assumption)
  | _::_::_::_ => simp at hl

theorem realize {n : ℕ} (gs : List Gate) (op : GateOp) (l : List (F n))
    (hgs : FanInTwo ⟨gs,0⟩) (ho : legal op) (hl : l.length ≤ 2 ∧ (op = .not → l.length ≤ 1))
    (hw : ∀ v ∈ l, Available gs v) : ∃ gs' : List Gate, gs'.length ≤ gs.length+1 ∧ FanInTwo ⟨gs',0⟩ ∧
      (∀ v : F n, Available gs v → Available gs' v) ∧ Available gs' (applyGate op l) := by
  classical
  by_cases he : ∃ b, (fun _ => b) ∈ l
  · exact ⟨gs,by omega,hgs,fun _ h => h,collapse _ (fun b => Or.inl ⟨b,rfl⟩) op ho l hl hw he⟩
  · have wire (v : {v // v ∈ l}) : ∃ i, i < n+gs.length ∧ ∀ x, (W gs (List.ofFn x)).getD i false = v.val x := by
      rcases hw v.val v.property with ⟨b,h⟩ | h
      · exact False.elim (he ⟨b,h ▸ v.property⟩)
      · exact h
    let g := Gate.mk op (l.attach.map fun v => (wire v).choose)
    refine ⟨gs++[g],by simp,?_,?_,?_⟩
    · intro u hu
      change u ∈ gs++[g] at hu
      rcases List.mem_append.mp hu with hu | hu
      · exact hgs u hu
      · obtain rfl := List.mem_singleton.mp hu
        exact ⟨ho,by simpa [g] using hl.1⟩
    · rintro v (h | ⟨i,hi,h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i,by simp; omega,fun x => (W_getD_prefix gs [g] (List.ofFn x) i (by simpa using hi)).trans (h x)⟩
    · refine Or.inr ⟨n+gs.length,by simp,?_⟩
      intro x
      have h := W_last gs g (List.ofFn x)
      simp only [List.length_ofFn] at h
      rw [h]
      unfold applyGate
      congr 1
      change (l.attach.map _).map _ = _
      rw [List.map_map, ← List.attach_map_val (l := l) (f := fun v : F n => v x)]
      apply List.map_congr_left
      intro v _
      exact (wire v).choose_spec.2 x

theorem compileCan {n : ℕ} (s : ℕ) (A : F n → Prop) (f : F n) (gs : List Gate)
    (h : Can A f s) (hgs : FanInTwo ⟨gs,0⟩) (hA : ∀ v, A v → Available gs v) :
    ∃ T : List Gate, T.length ≤ gs.length+s ∧ FanInTwo ⟨T,0⟩ ∧ Available T f := by
  induction s generalizing gs A with
  | zero => exact ⟨gs,by omega,hgs,hA _ h⟩
  | succ s ih =>
    rcases h with hf | ⟨op,l,ho,hl,hm,hr⟩
    · exact ⟨gs,by omega,hgs,hA _ hf⟩
    · obtain ⟨B,lb,hb,pres,hv⟩ := realize gs op l hgs ho hl (fun v h => hA v (hm v h))
      obtain ⟨T,lt,ht,hout⟩ := ih _ B hr hb (fun v h => h.elim (fun e => pres v (hA v e)) (fun e => e ▸ hv))
      exact ⟨T,by omega,ht,hout⟩

theorem equivCan {n : ℕ} (f : F n) (s : ℕ) (nc : ∃ x y, f x ≠ f y) :
    Can Base f s → HasCircuitSize n f s := by
  intro h
  have base : ∀ v : F n, Base v → Available [] v := by
    rintro v (h | ⟨i,rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i.val,by simp,fun x => by simp [W]⟩
  obtain ⟨T,lt,hT,(⟨b,hb⟩ | ⟨i,_,ev⟩)⟩ := compileCan s _ f [] h (by simp [FanInTwo]) base
  · obtain ⟨x,y,he⟩ := nc
    simp [hb] at he
  · exact ⟨⟨T,i⟩,hT,by simpa [Circuit.size] using lt,ev⟩

theorem fixed {n : ℕ} {g : F n} {p : Fin n}
    (h : ∀ x, g (Function.update x p (!(x p))) = g x) (x : X n) (b : Bool) :
    g (Function.update x p b) = g x := by
  by_cases eq : b = x p
  · simp [eq]
  · have he : b = !(x p) := by cases b <;> cases hv : x p <;> simp_all
    exact he ▸ h x

theorem bits {n : ℕ} {g : F n} (h : ∃ x y, g x ≠ g y) :
    (∃ x, g x = true) ∧ ∃ y, g y = false := by
  obtain ⟨x,y,d⟩ := h
  cases hx : g x <;> cases hy : g y <;> simp_all <;> grind

abbrev Fn (α : Type) := α → Bool

def bin (p : Bool) {α : Type} (a b : Fn α) : Fn α :=
  fun x => if p then a x && b x else a x || b x

def Op {α : Type} (S : Set (Fn α)) (v : Fn α) : Prop :=
  (∃ a ∈ S, v = fun x => !(a x)) ∨ ∃ p a, a ∈ S ∧ ∃ b ∈ S, v = bin p a b

theorem op_mono {α : Type} {S T : Set (Fn α)} (h : S ⊆ T) {v} (hv : Op S v) : Op T v := by
  rcases hv with ⟨a,ha,rfl⟩ | ⟨p,a,ha,b,hb,rfl⟩
  · exact Or.inl ⟨a,h ha,rfl⟩
  · exact Or.inr ⟨p,a,h ha,b,h hb,rfl⟩

def Der {α : Type} (S : Set (Fn α)) (f : Fn α) : Nat → Prop
  | 0 => f ∈ S
  | k+1 => f ∈ S ∨ ∃ v, Op S v ∧ Der (insert v S) f k

theorem direct {α} {S : Set (Fn α)} {v} (h : v ∈ S) (k) : Der S v k := by
  cases k
  exact h
  exact Or.inl h

theorem extendD {α} {S T : Set (Fn α)} {f k l} (h : Der S f k) (st : S ⊆ T) (kl : k ≤ l) : Der T f l := by
  induction k generalizing S T l with
  | zero => exact direct (st h) _
  | succ k ih =>
    rcases h with hf | ⟨v,op,tail⟩
    · exact direct (st hf) _
    · cases l with
      | zero => omega
      | succ l => exact Or.inr ⟨v,op_mono st op,ih tail (Set.insert_subset_insert st) (by omega)⟩

def imageF {α β : Type} (r : β → α) (S : Set (Fn α)) : Set (Fn β) := (fun v => v ∘ r) '' S

theorem transport {α β : Type} (R : α → β → Prop) {S : Set (Fn α)} {T : Set (Fn β)} {f k}
    (h : Der S f k) (m : ∀ v ∈ S, ∃ w ∈ T, ∀ x y, R x y → v x = w y) :
    ∃ g, Der T g k ∧ ∀ x y, R x y → f x = g y := by
  induction k generalizing S T with
  | zero =>
    obtain ⟨g,hg,e⟩ := m f h
    exact ⟨g,hg,e⟩
  | succ k ih =>
    rcases h with hf | ⟨v,op,tail⟩
    · obtain ⟨g,hg,e⟩ := m f hf
      exact ⟨g,Or.inl hg,e⟩
    · have step : ∃ w, Op T w ∧ ∀ x y, R x y → v x = w y := by
        rcases op with ⟨a,ha,rfl⟩ | ⟨p,a,ha,b,hb,rfl⟩
        · obtain ⟨a',ha',ea⟩ := m _ ha
          exact ⟨_,Or.inl ⟨_,ha',rfl⟩,fun x y h => congrArg Bool.not (ea x y h)⟩
        · obtain ⟨a',ha',ea⟩ := m _ ha
          obtain ⟨b',hb',eb⟩ := m _ hb
          exact ⟨_,Or.inr ⟨p,_,ha',_,hb',rfl⟩,fun x y h => by simp [bin,ea x y h,eb x y h]⟩
      obtain ⟨w,hw,ew⟩ := step
      obtain ⟨g,hg,e⟩ := ih tail (T := insert w T) (by
        rintro t (rfl | ht)
        · exact ⟨_,Set.mem_insert ..,ew⟩
        · obtain ⟨u,hu,e⟩ := m _ ht
          exact ⟨_,Set.mem_insert_of_mem _ hu,e⟩)
      exact ⟨g,Or.inr ⟨_,hw,hg⟩,e⟩

theorem depends {α} {S : Set (Fn α)} {f k} (h : Der S f k) {x y} (a : ∀ v ∈ S, v x = v y) : f x = f y := by
  induction k generalizing S with
  | zero => exact a _ h
  | succ k ih =>
    rcases h with hf | ⟨v,op,ht⟩
    · exact a _ hf
    · apply ih ht
      rintro w (rfl | hw)
      · rcases op with ⟨u,hu,rfl⟩ | ⟨p,u,hu,t,ht',rfl⟩
        · simp [a _ hu]
        · simp only [bin,a _ hu,a _ ht']
      · exact a _ hw

theorem projectD {α β} (r : β → α) {S T f k} (h : Der S f k)
    (m : imageF r S ⊆ T) : Der T (f ∘ r) k := by
  obtain ⟨g,hg,e⟩ := transport (fun x y => x = r y) h (T := T) (by
    intro v hv
    exact ⟨_,m ⟨v,hv,rfl⟩,by rintro x y rfl; rfl⟩)
  exact (show f ∘ r = g from funext (fun y => e _ y rfl)) ▸ hg

theorem blend {α} (p c : Bool) (v : Fn α) :
    bin p (fun _ => c) v = v ∨ ∃ b, bin p (fun _ => c) v = fun _ => b := by
  cases p <;> cases c
  · left; funext x; simp [bin]
  · right; exact ⟨true,by funext x; simp [bin]⟩
  · right; exact ⟨false,by funext x; simp [bin]⟩
  · left; funext x; simp [bin]

theorem swapBin {α} (p : Bool) (a b : Fn α) : bin p a b = bin p b a := by
  funext x
  cases p <;> simp [bin,Bool.and_comm,Bool.or_comm]

theorem categorize {α β} (r : β → α) (S E : Set (Fn α)) (cs : ∀ b : Bool, (fun _ => b) ∈ S)
    (ce : ∀ e ∈ E, ∃ b, e ∘ r = fun _ => b) {v} (hv : Op (S ∪ E) v) :
    Op S v ∨ (v ∘ r ∈ imageF r S ∧ ((∃ b, v ∘ r = fun _ => b) ∨ ∃ e ∈ E, Op (insert e S) v)) := by
  have con (b : Bool) : (fun _ : β => b) ∈ imageF r S := ⟨_,cs b,rfl⟩
  have mixed (p : Bool) (a b : Fn α) (ha : a ∈ E) (hb : b ∈ S) :
      bin p a b ∘ r ∈ imageF r S ∧ ∃ e ∈ E, Op (insert e S) (bin p a b) := by
    refine ⟨?_,a,ha,Or.inr ⟨p,a,Set.mem_insert ..,b,Set.mem_insert_of_mem _ hb,rfl⟩⟩
    obtain ⟨c,hc⟩ := ce a ha
    change bin p (a ∘ r) (b ∘ r) ∈ _
    rw [hc]
    rcases blend p c (b ∘ r) with eq | ⟨d,eq⟩ <;> rw [eq]
    exact ⟨b,hb,rfl⟩
    exact con d
  rcases hv with ⟨a,(ha | ha),rfl⟩ | ⟨p,a,(ha | ha),b,(hb | hb),rfl⟩
  · exact Or.inl (Or.inl ⟨_,ha,rfl⟩)
  · obtain ⟨c,hc⟩ := ce a ha
    have eq : (fun x => !a x) ∘ r = fun _ => !c := by funext x; exact congrArg Bool.not (congrFun hc x)
    exact Or.inr ⟨eq ▸ con _,Or.inl ⟨_,eq⟩⟩
  · exact Or.inl (Or.inr ⟨p,a,ha,b,hb,rfl⟩)
  · rw [swapBin p a b]
    exact Or.inr ⟨(mixed p b a hb ha).1,Or.inr (mixed p b a hb ha).2⟩
  · exact Or.inr ⟨(mixed p a b ha hb).1,Or.inr (mixed p a b ha hb).2⟩
  · obtain ⟨c,hc⟩ := ce a ha
    obtain ⟨d,hd⟩ := ce b hb
    have eq : bin p a b ∘ r = fun _ => if p then c && d else c || d := by
      change bin p (a ∘ r) (b ∘ r) = _
      rw [hc,hd]; rfl
    exact Or.inr ⟨eq ▸ con _,Or.inl ⟨_,eq⟩⟩

theorem imIns {α β} (r : β → α) (v : Fn α) (S) :
    imageF r (insert v S) = insert (v ∘ r) (imageF r S) := Set.image_insert_eq

theorem imOp {α β} (r : β → α) {S : Set (Fn α)} {v} (h : Op S v) : Op (imageF r S) (v ∘ r) := by
  rcases h with ⟨a,ha,rfl⟩ | ⟨p,a,ha,b,hb,rfl⟩
  · exact Or.inl ⟨_,⟨_,ha,rfl⟩,rfl⟩
  · exact Or.inr ⟨p,_,⟨_,ha,rfl⟩,_,⟨_,hb,rfl⟩,rfl⟩

theorem cutOne {α β} (r : β → α) (E : Set (Fn α)) (ce : ∀ e ∈ E, ∃ b, e ∘ r = fun _ => b)
    {S f k} (cs : ∀ b : Bool, (fun _ => b) ∈ S) (nc : ¬ ∃ b, f ∘ r = fun _ => b)
    (h : Der (S ∪ E) f k) :
    Der S f k ∨ ∃ l, l+1 ≤ k ∧ Der (imageF r S) (f ∘ r) l := by
  induction k generalizing S with
  | zero =>
    rcases h with hf | hf
    exact Or.inl hf
    exact (nc (ce f hf)).elim
  | succ k ih =>
    rcases h with (hf | hf) | ⟨v,op,ht⟩
    · exact Or.inl (Or.inl hf)
    · exact (nc (ce f hf)).elim
    · rcases categorize r S E cs ce op with ord | ⟨hv,_⟩
      · rw [← Set.insert_union] at ht
        rcases ih (fun b => Set.mem_insert_of_mem _ (cs b)) ht with rr | ⟨l,hl,rr⟩
        · exact Or.inl (Or.inr ⟨v,ord,rr⟩)
        · rw [imIns] at rr
          exact Or.inr ⟨l+1,by omega,Or.inr ⟨_,imOp r ord,rr⟩⟩
      · refine Or.inr ⟨k,by omega,projectD r ht ?_⟩
        rintro _ ⟨w,(rfl | hw | hw),rfl⟩
        · exact hv
        · exact ⟨_,hw,rfl⟩
        · obtain ⟨b,eq⟩ := ce w hw
          exact ⟨_,cs b,eq.symm⟩

theorem cutTwo {α β} (r : β → α) (E : Set (Fn α)) (ne : E.Nonempty) (ce : ∀ e ∈ E, ∃ b, e ∘ r = fun _ => b)
    {S f k} (cs : ∀ b : Bool, (fun _ => b) ∈ S) (nc : ¬ ∃ b, f ∘ r = fun _ => b)
    (h : Der (S ∪ E) f k) :
    (∃ e ∈ E, Der (insert e S) f k) ∨ ∃ l, l+2 ≤ k ∧ Der (imageF r S) (f ∘ r) l := by
  obtain ⟨e,he⟩ := ne
  induction k generalizing S with
  | zero =>
    rcases h with hf | hf
    exact Or.inl ⟨_,he,Set.mem_insert_of_mem _ hf⟩
    exact (nc (ce f hf)).elim
  | succ k ih =>
    rcases h with (hf | hf) | ⟨v,op,ht⟩
    · exact Or.inl ⟨_,he,Or.inl (Set.mem_insert_of_mem _ hf)⟩
    · exact (nc (ce f hf)).elim
    · rcases categorize r S E cs ce op with ord | ⟨hv,hv'⟩
      · rw [← Set.insert_union] at ht
        rcases ih (fun b => Set.mem_insert_of_mem _ (cs b)) ht with ⟨a,ha,rr⟩ | ⟨l,hl,rr⟩
        · rw [Set.insert_comm] at rr
          exact Or.inl ⟨a,ha,Or.inr ⟨v,op_mono (Set.subset_insert ..) ord,rr⟩⟩
        · rw [imIns] at rr
          exact Or.inr ⟨l+1,by omega,Or.inr ⟨_,imOp r ord,rr⟩⟩
      · rcases hv' with pure | ⟨a,ha,hop⟩
        · have ht' : Der (S ∪ insert v E) f k := by simpa [Set.union_insert] using ht
          rcases cutOne r (insert v E) (by rintro w (rfl | hw); exact pure; exact ce w hw) cs nc ht' with rr | ⟨l,hl,rr⟩
          · exact Or.inl ⟨e,he,extendD rr (Set.subset_insert ..) (by omega)⟩
          · exact Or.inr ⟨l,by omega,rr⟩
        · rw [← Set.insert_union] at ht
          rcases cutOne r E ce (fun b => Set.mem_insert_of_mem _ (cs b)) nc ht with rr | ⟨l,hl,rr⟩
          · exact Or.inl ⟨a,ha,Or.inr ⟨v,hop,extendD rr (Set.insert_subset_insert (Set.subset_insert ..)) (by omega)⟩⟩
          · rw [imIns,Set.insert_eq_of_mem hv] at rr
            exact Or.inr ⟨l,by omega,rr⟩

abbrev World (α : Type) := α × Bool × Bool
def raw {α : Type} (i : Bool) : Fn (World α) := fun z => if i then z.2.1 else z.2.2
def modes {α : Type} : Set (Fn (World α)) := Set.range raw
def old {α : Type} (S : Set (Fn α)) : Set (Fn (World α)) := imageF Prod.fst S
def hold {α : Type} (t : Bool) (x : α) : World α := (x,t,t)
def spec (t p q a : Bool) : Bool := if p = t then (if q = t then a else !t) else t

def Fits {α : Type} (D : α → Prop) (t : Bool) (g : Fn α) (f : Fn (World α)) :=
  ∀ x, D x → ∀ p q, f (x,p,q) = spec t p q (g x)

def Varies {α : Type} (D : α → Prop) (g : Fn α) := ∀ b : Bool, ∃ x, D x ∧ g x = b

def SimpleWire {α : Type} (v : Fn (World α)) := (∃ i : Bool, ∀ x p q p' q',
    raw i (x,p,q) = raw i (x,p',q') → v (x,p,q) = v (x,p',q')) ∨
    ∃ u : Bool × Bool → Bool, ∀ x p q, v (x,p,q) = u (p,q)

theorem singleBad {α} {D : α → Prop} {g f t v k S} (var : Varies D g) (fits : Fits D t g f)
    (one : SimpleWire v) (h : Der (insert v (old S)) f k) : False := by
  have sep (x : α) (dx : D x) (p q p' q' : Bool) (e : v (x,p,q) = v (x,p',q')) :
      spec t p q (g x) = spec t p' q' (g x) := by
    rw [← fits x dx,← fits x dx]
    apply depends h
    rintro w (rfl | ⟨w,hw,rfl⟩)
    exact e
    rfl
  obtain ⟨x,dx,hx⟩ := var t
  obtain ⟨y,dy,hy⟩ := var (!t)
  rcases one with ⟨i,hi⟩ | ⟨u,hu⟩
  · cases i
    · have eq := sep x dx (!t) (!t) t (!t) (hi _ _ _ _ _ rfl)
      cases t <;> simp [spec] at eq
    · have eq := sep x dx t t t (!t) (hi _ _ _ _ _ rfl)
      cases t <;> simp_all [spec]
  · have a : u (!t,!t) ≠ u (t,!t) := by
      intro e
      have eq := sep x dx (!t) (!t) t (!t) (by simp only [hu,e])
      cases t <;> simp [spec] at eq
    have b : u (t,t) ≠ u (t,!t) := by
      intro e
      have eq := sep x dx t t t (!t) (by simp only [hu,e])
      cases t <;> simp_all [spec]
    have c : u (!t,!t) ≠ u (t,t) := by
      intro e
      have eq := sep y dy (!t) (!t) t t (by simp only [hu,e])
      cases t <;> simp_all [spec]
    exact (by decide : ∀ a b c : Bool, a ≠ b → c ≠ b → a ≠ c → False) _ _ _ a b c

theorem rawSimple {α} (i : Bool) : SimpleWire (@raw α i) := Or.inl ⟨i,fun _ _ _ _ _ e => e⟩

theorem mixedSimple {α} (op i : Bool) (a : Fn α) :
    SimpleWire (bin op (raw i) (a ∘ Prod.fst)) := by
  refine Or.inl ⟨i,?_⟩
  intro x p q p' q' e
  simp only [bin,Function.comp_apply,e]

theorem firstKind {α} (S : Set (Fn α)) (t : Bool) {v} (h : Op (old S ∪ modes) v) :
    Op (old S) v ∨ ((∃ b, v ∘ hold t = fun _ => b) ∧ SimpleWire v) ∨
    ∃ i a, a ∈ S ∧ v = bin t (raw i) (a ∘ Prod.fst) := by
  have mix (j i : Bool) (a : Fn α) (ha : a ∈ S) :
      ((∃ b, bin j (raw i) (a ∘ Prod.fst) ∘ hold t = fun _ => b) ∧ SimpleWire (bin j (raw i) (a ∘ Prod.fst))) ∨
      ∃ l b, b ∈ S ∧ bin j (raw i) (a ∘ Prod.fst) = bin t (raw l) (b ∘ Prod.fst) := by
    by_cases e : j = t
    · exact Or.inr ⟨i,a,ha,e ▸ rfl⟩
    · refine Or.inl ⟨⟨t,?_⟩,mixedSimple ..⟩
      funext x
      cases j <;> cases t <;> simp_all [bin,hold,raw]
  rcases h with ⟨a,(ha | ⟨i,rfl⟩),rfl⟩ | ⟨j,a,(ha | ⟨i,rfl⟩),b,(hb | ⟨l,rfl⟩),rfl⟩
  · exact Or.inl (Or.inl ⟨_,ha,rfl⟩)
  · exact Or.inr (Or.inl ⟨⟨!t,by funext x; cases i <;> rfl⟩,Or.inr ⟨fun z => !(if i then z.1 else z.2),fun _ _ _ => rfl⟩⟩)
  · exact Or.inl (Or.inr ⟨j,_,ha,_,hb,rfl⟩)
  · obtain ⟨a,ha,rfl⟩ := ha
    rw [swapBin]
    exact Or.inr (mix j l a ha)
  · obtain ⟨b,hb,rfl⟩ := hb
    exact Or.inr (mix j i b hb)
  · refine Or.inr (Or.inl ⟨⟨t,?_⟩,Or.inr ⟨fun z => bin j (raw i) (raw l) ((),z),fun _ _ _ => rfl⟩⟩)
    funext x
    cases j <;> cases t <;> simp [bin,raw,hold]

theorem imOld {α} (S : Set (Fn α)) (t : Bool) : imageF (hold t) (old S) = S := by
  ext a
  constructor
  · rintro ⟨_,⟨b,hb,rfl⟩,rfl⟩
    exact hb
  · intro h
    exact ⟨_,⟨a,h,rfl⟩,rfl⟩

theorem rawPin {α} (t : Bool) (e : Fn (World α)) (he : e ∈ modes) : ∃ b, e ∘ hold t = fun _ => b := by
  obtain ⟨i,rfl⟩ := he
  exact ⟨t,by cases i <;> rfl⟩

theorem mixedPin {α} (t i : Bool) (a : Fn α) :
    bin t (raw i) (a ∘ Prod.fst) ∘ hold t = a := by
  funext x
  cases t <;> simp [bin,raw,hold]

theorem smallMix {α} {D : α → Prop} {g f t k S} (var : Varies D g) (fits : Fits D t g f)
    (i j : Bool) (a : Fn α)
    (h : Der (insert (raw j) (insert (bin t (raw i) (a ∘ Prod.fst)) (old S))) f k) : 2 ≤ k := by
  by_contra hk
  let T := insert (raw j) (insert (bin t (raw i) (a ∘ Prod.fst)) (old S))
  have one := extendD h (T := T) (fun _ e => e) (show k ≤ 1 by omega)
  have simple (w) (hw : w ∈ T) : SimpleWire w := by
    rcases hw with rfl | rfl | ⟨b,hb,rfl⟩
    exact rawSimple j
    exact mixedSimple .. 
    exact Or.inl ⟨false,fun _ _ _ _ _ _ => rfl⟩
  obtain ⟨x,dx,_⟩ := var t
  have mono (w) (hw : w ∈ T) : w (x,false,!t) ≤ w (x,true,!t) := by
    rcases hw with rfl | rfl | ⟨b,hb,rfl⟩
    · cases j <;> simp [raw]
    · cases i <;> cases t <;> cases eq : a x <;> simp [raw,bin,eq]
    · exact le_rfl
  have base (hf : f ∈ T) := singleBad (S := S) var fits (simple f hf) (k := 0) (Set.mem_insert ..)
  rcases one with hf | ⟨w,op,ht⟩
  · exact base hf
  · change f ∈ insert w T at ht
    rcases ht with rfl | hf
    · rcases op with ⟨b,hb,rfl⟩ | ⟨j',b,hb,c,hc,rfl⟩
      · exact singleBad (S := S) var fits (simple b hb) (k := 1)
          (Or.inr ⟨_,Or.inl ⟨b,Set.mem_insert ..,rfl⟩,Set.mem_insert ..⟩)
      · have u := mono b hb
        have v := mono c hc
        have imp : bin j' b c (x,false,!t) ≤ bin j' b c (x,true,!t) := by
          exact (by decide : ∀ p b c d e : Bool, b ≤ d → c ≤ e →
            (if p then b && c else b || c) ≤ (if p then d && e else d || e)) _ _ _ _ _ u v
        rw [fits x dx,fits x dx] at imp
        cases t <;> simp [spec] at imp <;> exact (by decide : ¬ true ≤ false) imp
    · exact base hf

theorem appendOp {α} {S : Set (Fn α)} {f k} (h : Der S f k) (op : Bool) {a} (ha : a ∈ S) :
    Der S (bin op a f) (k+1) := by
  induction k generalizing S with
  | zero => exact Or.inr ⟨_,Or.inr ⟨op,a,ha,f,h,rfl⟩,Set.mem_insert ..⟩
  | succ k ih =>
    rcases h with hf | ⟨v,hv,ht⟩
    · exact Or.inr ⟨_,Or.inr ⟨op,a,ha,f,hf,rfl⟩,Or.inl (Set.mem_insert ..)⟩
    · exact Or.inr ⟨v,hv,ih ht (Set.mem_insert_of_mem _ ha)⟩

theorem outputOld {α} {D : α → Prop} {g f t} (var : Varies D g) (fits : Fits D t g f)
    {S} (h : f ∈ old S ∪ modes) : False := by
  rcases h with h | ⟨i,rfl⟩
  · exact singleBad var fits (rawSimple false) (k := 0) (Set.mem_insert_of_mem _ h)
  · exact singleBad (S := S) var fits (rawSimple i) (k := 0) (Set.mem_insert ..)

theorem neutralOff {α} {D : α → Prop} {g f t k S} (fits : Fits D t g f)
    (i j : Bool) (ne : j ≠ i) (a : Fn α)
    (h : Der (insert (raw j) (insert (bin t (raw i) (a ∘ Prod.fst)) (old S))) f k)
    (x : α) (dx : D x) (hx : a x ≠ t) : g x = !t := by
  by_contra bad
  have gx : g x = t := by cases e : g x <;> cases t <;> simp_all
  let z : World α := (x,t,!t)
  let w : World α := if i then (x,!t,!t) else (x,t,t)
  have e : f z = f w := by
    apply depends h
    rintro b (rfl | rfl | ⟨b,hb,rfl⟩)
    · cases i <;> cases j <;> simp_all [raw,z,w]
    · cases t <;> cases i <;> cases ex : a x <;> simp_all [z,w,bin,raw]
    · cases i <;> rfl
  cases i <;> cases t <;> simp [z,w,fits x dx,spec,gx] at e

theorem cutThree {α} (t : Bool) (D : α → Prop) (g : Fn α) (f : Fn (World α))
    (var : Varies D g) (fits : Fits D t g f) {S k} (cs : ∀ b : Bool, (fun _ => b) ∈ S)
    (h : Der (old S ∪ modes) f k) :
    ∃ l u, l+3 ≤ k ∧ Der S u l ∧ ∀ x, D x → u x = g x := by
  classical
  have nc : ¬ ∃ b, f ∘ hold t = fun _ => b := by
    rintro ⟨b,hb⟩
    obtain ⟨x,dx,hx⟩ := var (!b)
    have eq := congrFun hb x
    change f (x,t,t) = b at eq
    simp [fits x dx,spec,hx] at eq
  induction k generalizing S D f with
  | zero => exact (outputOld var fits h).elim
  | succ k ih =>
    rcases h with hf | ⟨v,op,ht⟩
    · exact (outputOld var fits hf).elim
    · have co (b : Bool) : (fun _ => b) ∈ old S := ⟨_,cs b,rfl⟩
      have fin (l) (hl : l+2 ≤ k) (rr : Der S (f ∘ hold t) l) :
          ∃ l u, l+3 ≤ k+1 ∧ Der S u l ∧ ∀ x, D x → u x = g x := by
        exact ⟨l,_,by omega,rr,fun x dx => by simpa [hold,spec] using fits x dx t t⟩
      rcases firstKind S t op with ord | ⟨cv,sv⟩ | ⟨i,a,ha,rfl⟩
      · let b := v ∘ hold t
        have hb : Op S b := by simpa only [imOld] using imOp (hold t) ord
        have eq : b ∘ Prod.fst = v := by
          rcases ord with ⟨_,⟨a,_,rfl⟩,rfl⟩ | ⟨j,_,⟨a,_,rfl⟩,_,⟨c,_,rfl⟩,rfl⟩ <;> rfl
        have ht' : Der (old (insert b S) ∪ modes) f k := by
          simpa only [old,imIns,eq,Set.insert_union] using ht
        obtain ⟨l,u,hl,rr,eu⟩ := ih D f var fits (fun c => Set.mem_insert_of_mem _ (cs c)) ht' nc
        exact ⟨l+1,u,by omega,Or.inr ⟨b,hb,rr⟩,eu⟩
      · have ht' : Der (old S ∪ insert v modes) f k := by simpa [Set.union_insert] using ht
        rcases cutTwo (hold t) (insert v modes) ⟨v,Set.mem_insert ..⟩
          (by rintro w (rfl | hw); exact cv; exact rawPin t _ hw) co nc ht' with ⟨w,hw,rr⟩ | ⟨l,hl,rr⟩
        · rcases hw with rfl | ⟨i,rfl⟩
          exact (singleBad var fits sv rr).elim
          exact (singleBad var fits (rawSimple i) rr).elim
        · exact fin l hl (by simpa only [imOld] using rr)
      · let v := bin t (raw i) (a ∘ Prod.fst)
        have ht' : Der ((insert v (old S)) ∪ modes) f k := by simpa only [Set.insert_union] using ht
        rcases cutTwo (hold t) modes ⟨_,⟨false,rfl⟩⟩ (rawPin t) (fun b => Set.mem_insert_of_mem _ (co b))
          nc ht' with ⟨_,⟨j,rfl⟩,rr⟩ | ⟨l,hl,rr⟩
        · by_cases ji : j = i
          · subst j
            rw [Set.insert_comm] at rr
            exact (singleBad var fits (rawSimple i) (k := k+1) (Or.inr ⟨v,Or.inr
              ⟨t,_,Set.mem_insert ..,_,Set.mem_insert_of_mem _ ⟨_,ha,rfl⟩,rfl⟩,rr⟩)).elim
          have off := neutralOff fits i j ji a rr
          let D' := fun x => D x ∧ a x = t
          by_cases varies : Varies D' g
          · obtain ⟨f',hr,er⟩ := transport (fun (x y : World α) => x = y ∧ D' x.1) rr
              (T := old S ∪ modes) (by
                rintro w (rfl | rfl | hw)
                · exact ⟨_,Or.inr ⟨j,rfl⟩,fun _ _ e => congrArg _ e.1⟩
                · refine ⟨_,Or.inr ⟨i,rfl⟩,?_⟩
                  rintro x _ ⟨rfl,_,ex⟩
                  change bin t (raw i) (a ∘ Prod.fst) x = raw i x
                  cases t <;> simp_all [bin]
                · exact ⟨_,Or.inl hw,fun _ _ e => congrArg _ e.1⟩)
            have ff : Fits D' t g f' := fun x dx p q => (er _ _ ⟨rfl,dx⟩).symm.trans (fits x dx.1 p q)
            have nc' : ¬ ∃ b, f' ∘ hold t = fun _ => b := by
              rintro ⟨b,hb⟩
              obtain ⟨x,dx,hx⟩ := varies (!b)
              have eq := congrFun hb x
              change f' (x,t,t) = b at eq
              simp [ff x dx,spec,hx] at eq
            obtain ⟨l,u,hl,hr',eu⟩ := ih D' f' varies ff cs hr nc'
            refine ⟨l+1,_,by omega,appendOp hr' t ha,?_⟩
            intro x dx
            by_cases good : a x = t
            · have ex := eu x ⟨dx,good⟩
              cases t <;> simp_all [bin]
            · have ex := off x dx good
              cases t <;> cases e : a x <;> simp_all [bin]
          · have bound := smallMix var fits i j a rr
            refine ⟨0,a,by omega,ha,?_⟩
            intro x dx
            by_cases good : a x = t
            · obtain ⟨z,dz,gz⟩ := var t
              have az : a z = t := by
                by_contra bad
                have eq := off z dz bad
                cases t <;> simp_all
              by_contra bad
              apply varies
              intro c
              by_cases e : c = t
              · exact ⟨z,⟨dz,az⟩,gz.trans e.symm⟩
              · exact ⟨x,⟨dx,good⟩,by cases c <;> cases t <;> cases h : g x <;> simp_all⟩
            · have eq := off x dx good
              cases t <;> cases e : a x <;> simp_all
        · exact fin l hl (by simpa only [v,imIns,mixedPin,imOld,Set.insert_eq_of_mem ha] using rr)

def atWire {α : Type} (w : α → List Bool) (i : ℕ) : Fn α :=
  fun x => (w x).getD i false

theorem gate_step {α : Type} (w : α → List Bool) (S : Set (Fn α))
    (hc : ∀ b : Bool, (fun _ => b) ∈ S) (hw : ∀ i, atWire w i ∈ S) (g : Gate)
    (hop : g.op ∈ ({GateOp.and, .or, .not} : Set GateOp)) (hlen : g.inputs.length ≤ 2) :
    Op S (fun x => g.op.eval (g.inputs.map (fun i => (w x).getD i false))) := by
  obtain ⟨op,ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  change op = _ ∨ op = _ ∨ op = _ at hop
  change ins.length ≤ 2 at hlen
  have same (a : Fn α) (ha : a ∈ S) : Op S a :=
    Or.inr ⟨true,a,ha,a,ha,by funext x; simp [bin]⟩
  rcases ins with _ | ⟨i,_ | ⟨j,_ | ⟨t,l⟩⟩⟩
  · rcases hop with rfl | rfl | rfl <;> apply same <;> exact hc _
  · rcases hop with rfl | rfl | rfl
    · apply same; convert hw i using 1; funext x; simp [GateOp.eval, atWire]
    · apply same; convert hw i using 1; funext x; simp [GateOp.eval, atWire]
    · exact Or.inl ⟨_,hw i,rfl⟩
  · rcases hop with rfl | rfl | rfl
    · exact Or.inr ⟨true,_,hw i,_,hw j,by funext x; simp [bin, GateOp.eval, atWire]⟩
    · exact Or.inr ⟨false,_,hw i,_,hw j,by funext x; simp [bin, GateOp.eval, atWire]⟩
    · exact Or.inl ⟨_,hw i,rfl⟩
  · simp at hlen

def execute (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun v g => v ++ [g.op.eval (g.inputs.map fun i => v.getD i false)]) w

theorem simulate {α : Type} (gs : List Gate) (hgs : FanInTwo ⟨gs,0⟩)
    (w : α → List Bool) (d : ℕ) (hl : ∀ x, (w x).length = d)
    (S : Set (Fn α)) (f : Fn α) (hc : ∀ b : Bool, (fun _ => b) ∈ S)
    (hw : ∀ i, atWire w i ∈ S)
    (ho : f ∈ Set.range (atWire (fun x => execute gs (w x)))) :
    Der S f gs.length := by
  induction gs generalizing w d S with
  | nil =>
    obtain ⟨i,rfl⟩ := ho
    exact hw i
  | cons g gs ih =>
    let v : Fn α := fun x => g.op.eval (g.inputs.map fun i => (w x).getD i false)
    let w' := fun x => w x ++ [v x]
    have h := hgs g (by simp)
    refine Or.inr ⟨v,gate_step w S hc hw g h.1 h.2,ih (fun t ht => hgs t (List.mem_cons_of_mem _ ht))
      w' (d+1) (fun x => by simp [w',hl]) _ (fun b => Set.mem_insert_of_mem _ (hc b)) ?_ ho⟩
    intro i
    by_cases he : i = d
    · subst i
      left
      funext x
      simp [atWire,w',List.getD_eq_getElem?_getD,hl]
    · right
      convert hw i using 1
      funext x
      by_cases hi : i < d
      · simp [atWire,w',List.getD_eq_getElem?_getD,List.getElem?_append,hl,hi]
      · have hi' : d < i := by omega
        simp [atWire,w',List.getD_eq_getElem?_getD,List.getElem?_eq_none (by simp [w',hl]; omega : (w' x).length ≤ i),hl,hi]

def initial (n : Nat) : Set (Fn (X n)) := {v | Base v}

theorem origDer {n s} {f : F n} (h : HasCircuitSize n f s) : Der (initial n) f s := by
  obtain ⟨C,hf,hl,ev⟩ := h
  apply extendD (k := C.size) (S := initial n) _ (fun _ e => e) hl
  apply simulate C.gates hf List.ofFn n (by simp) (initial n) f (fun b => Or.inl ⟨b,rfl⟩)
  · intro i
    by_cases hi : i < n
    · exact Or.inr ⟨⟨i,hi⟩,funext (fun x => by simp [atWire,hi])⟩
    · exact Or.inl ⟨false,funext (fun x => by simp [atWire,hi])⟩
  · exact ⟨C.output,funext ev⟩

theorem toCan {n} {S : Set (F n)} {f k} (h : Der S f k) : Can (fun v => v ∈ S) f k := by
  induction k generalizing S with
  | zero => exact h
  | succ k ih =>
    rcases h with hf | ⟨v,hv,ht⟩
    · exact Or.inl hf
    · have step (op l) (hop : legal op) (hl : l.length ≤ 2 ∧ (op = .not → l.length ≤ 1))
          (hm : ∀ w ∈ l, w ∈ S) (eq : applyGate op l = v) : Can (fun v => v ∈ S) f (k+1) := by
        refine Or.inr ⟨op,l,hop,hl,hm,ih (S := {w | w ∈ S ∨ w = applyGate op l}) (extendD ht ?_ (by rfl))⟩
        rintro w (rfl | hw)
        exact Or.inr eq.symm
        exact Or.inl hw
      rcases hv with ⟨a,ha,rfl⟩ | ⟨p,a,ha,b,hb,rfl⟩
      · exact step .not [a] (Or.inr (Or.inr rfl)) (by simp) (by simpa) rfl
      · cases p
        · exact step .or [a,b] (Or.inr (Or.inl rfl)) (by simp) (by simp [ha,hb])
            (by funext x; simp [applyGate,GateOp.eval,bin])
        · exact step .and [a,b] (Or.inl rfl) (by simp) (by simp [ha,hb])
            (by funext x; simp [applyGate,GateOp.eval,bin])

theorem recover {n s} (t : Bool) (p q : Fin n) (g : F n) (pq : p ≠ q)
    (nc : ∃ x y, g x ≠ g y) (hp : ∀ x, g (Function.update x p (!(x p))) = g x)
    (hq : ∀ x, g (Function.update x q (!(x q))) = g x)
    (h : HasCircuitSize n (fun x => spec t (x p) (x q) (g x)) (s+3)) : HasCircuitSize n g s := by
  let r : World (X n) → X n := fun z => Function.update (Function.update z.1 p z.2.1) q z.2.2
  let f : Fn (World (X n)) := (fun x => spec t (x p) (x q) (g x)) ∘ r
  have hr : Der (old (initial n) ∪ modes) f (s+3) := by
    apply projectD r (origDer h)
    rintro _ ⟨_,(⟨b,rfl⟩ | ⟨i,rfl⟩),rfl⟩
    · exact Or.inl ⟨_,Or.inl ⟨b,rfl⟩,rfl⟩
    · by_cases ip : i = p
      · subst i
        exact Or.inr ⟨true,funext (fun z => by simp [r,raw,pq])⟩
      by_cases iq : i = q
      · subst i
        exact Or.inr ⟨false,funext (fun z => by simp [r,raw])⟩
      · exact Or.inl ⟨_,Or.inr ⟨i,rfl⟩,funext (fun z => by simp [r,ip,iq])⟩
  have var : Varies (fun _ => True) g := by
    obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := bits nc
    rintro (_ | _)
    exact ⟨y,trivial,hy⟩
    exact ⟨x,trivial,hx⟩
  have ff : Fits (fun _ => True) t g f := by
    intro x _ a b
    simp [f,r,pq,fixed hp,fixed hq]
  obtain ⟨l,u,hl,rr,eu⟩ := cutThree t _ g f var ff (fun b => Or.inl ⟨b,rfl⟩) hr
  have eq : u = g := funext (fun x => eu x trivial)
  subst u
  exact equivCan g s nc (toCan (extendD rr (fun _ e => e) (by omega)))

end PEqualNP.Outside.L_meta_427_aux

theorem PEqualNP.Outside.L_meta_427 :
∀ (n : ℕ) (p q : Fin n) (g : (Fin n → Bool) → Bool) (s : ℕ), p ≠ q → (∃ x x' : Fin n → Bool, g x ≠ g x') → (∀ x : Fin n → Bool, g (Function.update x p (!(x p))) = g x) → (∀ x : Fin n → Bool, g (Function.update x q (!(x q))) = g x) → (PEqualNP.MetaComplexity.HasCircuitSize n (fun x : Fin n → Bool => (!(x p)) && (x q || g x)) (s + 3) ↔ PEqualNP.MetaComplexity.HasCircuitSize n g s) := by
  intro n p q g s pq nc hp hq
  constructor
  · intro h
    apply PEqualNP.Outside.L_meta_427_aux.recover false p q g pq nc hp hq
    convert h using 2
    rename_i x
    cases x p <;> cases x q <;> simp [PEqualNP.Outside.L_meta_427_aux.spec]
  · exact PEqualNP.Outside.L_meta_427_aux.upper p q g
