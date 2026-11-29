import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_61143_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open Classical
def run (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = run C.gates x := rfl

theorem run_append (a b : List Gate) (w : List Bool) : run (a ++ b) w = run b (run a w) := by
  unfold run; rw [List.foldl_append]

theorem run_nil (w : List Bool) : run [] w = w := rfl

theorem run_singleton (g : Gate) (w : List Bool) :
    run [g] w = w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)] := rfl

theorem run_prefix (gs : List Gate) :
    ∀ w : List Bool, ∃ t, run gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [run]⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, ?_⟩
    · rw [show g :: gs = [g] ++ gs from rfl, run_append, run_singleton, ht]; simp
    · simp [hl]

theorem run_length (gs : List Gate) (w : List Bool) : (run gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := run_prefix gs w
  rw [ht, List.length_append, hl]

theorem getD_run (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (run gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := run_prefix gs w
  rw [ht]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem getD_snoc_length (l : List Bool) (a : Bool) : (l ++ [a]).getD l.length false = a := by
  simp

theorem eval_or2 (a b : Bool) : GateOp.eval GateOp.or [a, b] = (a || b) := by
  cases a <;> cases b <;> rfl

theorem eval_and2 (a b : Bool) : GateOp.eval GateOp.and [a, b] = (a && b) := by
  cases a <;> cases b <;> rfl

variable {X J : Type} {n : Nat}

structure Net (n : Nat) where
  gates : List Gate
  fan : FanInTwo ⟨gates,0⟩
  back : ∀ j (hj : j < gates.length), ∀ i ∈ gates[j].inputs, i < n+j

def empty (n : Nat) : Net n := ⟨[],by simp [FanInTwo],by simp⟩

def Net.cost (p : Net n) := NotBracket.notCount ⟨p.gates,0⟩

def Net.has (p : Net n) (raw : X → List Bool) (f : X → Bool) :=
  ∃ i, i < n+p.gates.length ∧ ∀ x, (run p.gates (raw x)).getD i false = f x

def Grow (raw : X → List Bool) (p q : Net n) (size neg : Nat) : Prop :=
  (∀ f, p.has raw f → q.has raw f) ∧ q.gates.length ≤ p.gates.length+size ∧ q.cost=p.cost+neg

theorem start (raw : X → List Bool) (p : Net n) : Grow raw p p 0 0 := by simp [Grow]

theorem chain {raw : X → List Bool} {p q r : Net n} {a b c d : Nat}
    (pq : Grow raw p q a b) (qr : Grow raw q r c d) : Grow raw p r (a+c) (b+d) :=
  ⟨fun f h => qr.1 f (pq.1 f h),by have := pq.2.1; have := qr.2.1; omega,
    by rw [qr.2.2,pq.2.2,Nat.add_assoc]⟩

theorem allowance {raw : X → List Bool} {p q : Net n} {a b c : Nat}
    (grow : Grow raw p q a b) (le : a≤c) : Grow raw p q c b :=
  ⟨grow.1,grow.2.1.trans (Nat.add_le_add_left le _),grow.2.2⟩

private def extend (p : Net n) (g : Gate)
    (ops : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (ok : ∀ i ∈ g.inputs, i < n+p.gates.length) : Net n where
  gates := p.gates++[g]
  fan := by
    intro v hv
    rcases List.mem_append.mp hv with old | last
    · exact p.fan v old
    · exact (List.mem_singleton.mp last) ▸ ops
  back := by
    intro j hj i hi
    by_cases h : j < p.gates.length
    · rw [List.getElem_append_left h] at hi
      exact p.back j h i hi
    · have len : j=p.gates.length := by simp at hj; omega
      subst j
      simp at hi
      exact ok i hi

private theorem emit {raw : X → List Bool} (width : ∀ x, (raw x).length=n)
    (p : Net n) (g : Gate)
    (ops : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (ok : ∀ i ∈ g.inputs, i < n+p.gates.length) :
    ∃ q, Grow raw p q 1 (if g.op=.not then 1 else 0) ∧
      q.has raw (fun x => g.op.eval (g.inputs.map (fun i => (run p.gates (raw x)).getD i false))) := by
  let q := extend p g ops ok
  have len (x : X) : (run p.gates (raw x)).length=n+p.gates.length := by rw [run_length,width]
  refine ⟨q,⟨?_,by simp [q,extend],?_⟩,n+p.gates.length,by simp [q,extend],?_⟩
  · rintro f ⟨i,hi,read⟩
    refine ⟨i,by simp [q,extend]; omega,?_⟩
    intro x
    change (run (p.gates++[g]) (raw x)).getD i false = _
    rw [run_append,run_singleton,List.getD_append _ _ _ _ ((len x).symm ▸ hi),read]
  · unfold Net.cost NotBracket.notCount
    simp only [q,extend,List.filter_append,List.length_append]
    split <;> simp_all
  · intro x
    change (run (p.gates++[g]) (raw x)).getD (n+p.gates.length) false = _
    rw [run_append,run_singleton,←len x]; simp

theorem binary {raw : X → List Bool} (width : ∀ x, (raw x).length=n)
    (p : Net n) (a b : X → Bool) (ha : p.has raw a) (hb : p.has raw b) (isAnd : Bool) :
    ∃ q, Grow raw p q 1 0 ∧ q.has raw (fun x => if isAnd then a x && b x else a x || b x) := by
  obtain ⟨i,hi,readI⟩ := ha
  obtain ⟨j,hj,readJ⟩ := hb
  let g : Gate := ⟨if isAnd then .and else .or,[i,j]⟩
  obtain ⟨q,grow,w⟩ := emit width p g (by cases isAnd <;> simp [g]) (by simp [g,hi,hj])
  refine ⟨q,by cases isAnd <;> simpa [g] using grow,?_⟩
  convert w using 2 with x
  cases isAnd <;> simp only [g,Bool.false_eq_true,ite_false,ite_true,List.map_cons,List.map_nil,
    eval_and2,eval_or2, readI,readJ] <;> rfl

theorem invert {raw : X → List Bool} (width : ∀ x, (raw x).length=n)
    (p : Net n) (a : X → Bool) (ha : p.has raw a) :
    ∃ q, Grow raw p q 1 1 ∧ q.has raw (fun x => !(a x)) := by
  obtain ⟨i,hi,readI⟩ := ha
  let g : Gate := ⟨.not,[i]⟩
  obtain ⟨q,grow,w⟩ := emit width p g (by simp [g]) (by simp [g,hi])
  refine ⟨q,by simpa [g] using grow,?_⟩
  convert w using 2 with x
  change (!(a x)) = (!((run p.gates (raw x)).getD i false))
  rw [readI]

theorem anyList {raw : X → List Bool} (width : ∀ x, (raw x).length=n) (p : Net n)
    (zero : p.has raw (fun _ => false)) (l : List J) (f : J → X → Bool)
    (known : ∀ i ∈ l, p.has raw (f i)) :
    ∃ q, Grow raw p q l.length 0 ∧ q.has raw (fun x => l.any (fun j => f j x)) := by
  induction l with
  | nil => exact ⟨p,start _ _,zero⟩
  | cons j l ih =>
    obtain ⟨q,gq,old⟩ := ih (fun i hi => known i (by simp [hi]))
    obtain ⟨r,gr,ans⟩ := binary width q _ _ (gq.1 _ (known j (by simp))) old false
    exact ⟨r,chain gq gr,by simpa [List.any_cons] using ans⟩

theorem batch {raw : X → List Bool} (p : Net n) (l : List J) (f : J → X → Bool) (s z : Nat)
    (build : ∀ j ∈ l, ∀ q : Net n, (∀ a, p.has raw a → q.has raw a) →
      ∃ r, Grow raw q r s z ∧ r.has raw (f j)) :
    ∃ r, Grow raw p r (l.length*s) (l.length*z) ∧ ∀ j ∈ l, r.has raw (f j) := by
  induction l with
  | nil => exact ⟨p,by simpa using start raw p,by simp⟩
  | cons j l ih =>
    obtain ⟨q,gq,old⟩ := ih (fun i hi => build i (by simp [hi]))
    obtain ⟨r,gr,ans⟩ := build j (by simp) q gq.1
    refine ⟨r,by simpa [Nat.succ_mul] using chain gq gr,?_⟩
    intro i mem
    rcases List.mem_cons.mp mem with rfl | h
    · exact ans
    · exact gr.1 _ (old i h)

theorem Net.readsBack (p : Net n) : ReadsBack n ⟨p.gates,0⟩ := by
  intro j hj i hi
  exact p.back j hj i (by simpa [gateAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj] using hi)

open Classical
variable {X : Type} {n : Nat} {rawX : X → List Bool}
noncomputable def Has (p : Net n) (f : X → Prop) := p.has rawX (fun x => decide (f x))
lemma hcong {p : Net n} {f g : X → Prop} (h : Has (rawX:=rawX) p f) (eq : ∀ x, f x ↔ g x) : Has (rawX:=rawX) p g := by
  have : f = g := funext fun x => propext (eq x)
  exact this ▸ h

lemma both (width : ∀ x, (rawX x).length = n) (p : Net n) {f g : X → Prop} (a : Has (rawX:=rawX) p f) (b : Has (rawX:=rawX) p g) : ∃ q, Grow rawX p q 1 0 ∧ Has (rawX:=rawX) q (fun x => f x ∧ g x) := by
  simpa [Has] using binary width p _ _ a b true
lemma either (width : ∀ x, (rawX x).length = n) (p : Net n) {f g : X → Prop} (a : Has (rawX:=rawX) p f) (b : Has (rawX:=rawX) p g) : ∃ q, Grow rawX p q 1 0 ∧ Has (rawX:=rawX) q (fun x => f x ∨ g x) := by
  simpa [Has] using binary width p _ _ a b false
lemma opposite (width : ∀ x, (rawX x).length = n) (p : Net n) {f : X → Prop} (a : Has (rawX:=rawX) p f) : ∃ q, Grow rawX p q 1 1 ∧ Has (rawX:=rawX) q (fun x => ¬f x) := by
  simpa [Has] using invert width p _ a
lemma many (p : Net n) (l s : Nat) (f : Nat → X → Prop)
    (build : ∀ j < l, ∀ q : Net n, (∀ a, p.has rawX a → q.has rawX a) → ∃ u, Grow rawX q u s 0 ∧ Has (rawX:=rawX) u (f j)) :
    ∃ q, Grow rawX p q (l*s) 0 ∧ ∀ j < l, Has (rawX:=rawX) q (f j) := by
  simpa [Has] using batch (raw:=rawX) p (List.range l) (fun j x => decide (f j x)) s 0 (by simpa [Has] using build)

lemma inverseCount (width : ∀ x, (rawX x).length = n) (r k : Nat) (fits : k < 2^r) (c : X → Nat) (cap : ∀ x, c x ≤ k) (p : Net n)
    (one : Has (rawX:=rawX) p (fun _ => True)) (zero : Has (rawX:=rawX) p (fun _ => False)) (src : ∀ j, Has (rawX:=rawX) p (fun x => j ≤ c x)) :
    ∃ q z, Grow rawX p q (6*k) z ∧ z ≤ r ∧ ∀ j, Has (rawX:=rawX) q (fun x => c x < j) := by
  induction r generalizing k c p with
  | zero =>
    have hk : k = 0 := by simpa using fits
    subst k
    refine ⟨p,0,by simpa using start rawX p,le_rfl,?_⟩
    intro j
    by_cases hj : j=0
    · exact hcong zero fun x => by simp [hj]
    · exact hcong one fun x => by have hc := cap x; simp only [true_iff]; exact Nat.lt_of_le_of_lt hc (by omega)
  | succ r ih =>
    by_cases hk : k = 0
    · subst k
      refine ⟨p,0,by simpa using start rawX p,by omega,?_⟩
      intro j
      by_cases hj : j=0
      · exact hcong zero fun x => by simp [hj]
      · exact hcong one fun x => by have hc := cap x; simp only [true_iff]; exact Nat.lt_of_le_of_lt hc (by omega)
    let b := k/2+1
    let a := k/2
    let d := fun x => if c x < b then c x else c x-b
    obtain ⟨p1,g1,neg⟩ := opposite width p (src b)
    obtain ⟨p2,g2,small⟩ := many p1 a 2 (fun j x => j+1 ≤ d x) (by
      intro j hj q keep
      obtain ⟨u,gu,h⟩ := both width q (keep _ (g1.1 _ (src (j+1)))) (keep _ neg)
      obtain ⟨v,gv,h'⟩ := either width u h (gu.1 _ (keep _ (g1.1 _ (src (b+j+1)))))
      refine ⟨v,chain gu gv,hcong h' fun x => ?_⟩
      dsimp [d]; split <;> omega)
    have da (x) : d x ≤ a := by have := cap x; dsimp [d,b,a]; split <;> omega
    have ab : a < 2^r := by rw [pow_succ] at fits; dsimp [a]; omega
    have old := chain g1 g2
    obtain ⟨p3,z,g3,hz,inv⟩ := ih a ab d da p2 (old.1 _ one) (old.1 _ zero) (by
      intro j
      cases j with
      | zero => exact hcong (old.1 _ one) fun x => by simp
      | succ j =>
        by_cases hj : j < a
        · exact small j hj
        · exact hcong (old.1 _ zero) fun x => by have hc := da x; simp only [false_iff]; omega)
    obtain ⟨q,g4,hs⟩ := many p3 k 1 (fun j x => c x < j+1) (by
      intro j hj u keep
      have nh := keep _ (g3.1 _ (g2.1 _ neg))
      by_cases h : j+1 ≤ b
      · obtain ⟨v,gv,hv⟩ := both width u nh (keep _ (inv (j+1)))
        refine ⟨v,gv,hcong hv fun x => ?_⟩
        dsimp [d]; split <;> omega
      · obtain ⟨v,gv,hv⟩ := either width u nh (keep _ (inv (j+1-b)))
        refine ⟨v,gv,hcong hv fun x => ?_⟩
        dsimp [d]; split <;> omega)
    have allg := chain (chain old g3) g4
    refine ⟨q,_,allowance allg ?_,by omega,?_⟩
    · dsimp [a]; omega
    intro j
    cases j with
    | zero => exact hcong (allg.1 _ zero) fun x => by simp
    | succ j =>
      by_cases hj : j < k
      · exact hs j hj
      · exact hcong (allg.1 _ one) fun x => by have hc := cap x; simp only [true_iff]; exact Nat.lt_of_le_of_lt hc (by omega)

lemma sparsify (width : ∀ x, (rawX x).length = n) {J : Type} (r k : Nat) (fits : k < 2^r) (f : J → X → Bool) (l : List J)
    (a : X → Nat) (cap : ∀ x, a x + (l.countP (fun i => f i x)) ≤ k) (p : Net n)
    (one : Has (rawX:=rawX) p (fun _ => True)) (zero : Has (rawX:=rawX) p (fun _ => False)) (src : ∀ j, Has (rawX:=rawX) p (fun x => j ≤ a x))
    (inputs : ∀ i ∈ l, Has (rawX:=rawX) p (fun x => f i x = true)) :
    ∃ q z, Grow rawX p q (6*k+l.length*(6*(k+1))) z ∧ z ≤ r ∧
      (∀ j, Has (rawX:=rawX) q (fun x => a x < j)) ∧ ∀ i ∈ l, Has (rawX:=rawX) q (fun x => f i x = false) := by
  induction l generalizing a p with
  | nil =>
    obtain ⟨q,z,g,h,t⟩ := inverseCount width r k fits a (by simpa using cap) p one zero src
    exact ⟨q,z,by simpa using g,h,t,by simp⟩
  | cons i l ih =>
    let b := fun x => a x + (f i x).toNat
    have hb (x) : b x + l.countP (fun j => f j x) ≤ k := by
      have := cap x
      cases hi : f i x <;> simpa [List.countP_cons,b,hi,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using this
    have fi := inputs i (by simp)
    obtain ⟨u,gu,up⟩ := many p k 2 (fun j x => j+1 ≤ b x) (by
      intro j hj q keep
      obtain ⟨v,gv,hv⟩ := both width q (keep _ fi) (keep _ (src j))
      obtain ⟨v',gv',hv'⟩ := either width v hv (gv.1 _ (keep _ (src (j+1))))
      refine ⟨v',chain gv gv',hcong hv' fun x => ?_⟩
      cases hx : f i x <;> simp [b,hx] <;> omega)
    obtain ⟨v,z,gv,hz,inv,comp⟩ := ih b hb u (gu.1 _ one) (gu.1 _ zero) (by
      intro j
      cases j with
      | zero => exact hcong (gu.1 _ one) fun x => by simp
      | succ j =>
        by_cases hj : j<k
        · exact up j hj
        · exact hcong (gu.1 _ zero) fun x => by simp only [false_iff]; have := hb x; omega)
      (fun j hj => gu.1 _ (inputs j (by simp [hj])))
    let h := chain gu gv
    obtain ⟨w,gw,down⟩ := many v k 2 (fun j x => a x < j+1) (by
      intro j _ q keep
      obtain ⟨v',g',t'⟩ := both width q (keep _ (h.1 _ fi)) (keep _ (inv (j+2)))
      obtain ⟨v'',g'',t''⟩ := either width v' t' (g'.1 _ (keep _ (inv (j+1))))
      refine ⟨v'',chain g' g'',hcong t'' fun x => ?_⟩
      cases hx : f i x <;> simp [b,hx] <;> omega)
    obtain ⟨w',gw',layers⟩ := many w (k+1) 1 (fun j x => j ≤ a x ∧ b x < j+1) (by
      intro j _ q keep
      exact both width q (keep _ (gw.1 _ (h.1 _ (src j)))) (keep _ (gw.1 _ (inv (j+1)))))
    obtain ⟨q,gq,last⟩ := anyList width w' (gw'.1 _ (gw.1 _ (h.1 _ (by simpa [Has] using zero)))) (List.range (k+1))
      (fun j x => decide (j ≤ a x ∧ b x < j+1)) (by simpa [Has] using layers)
    have G := chain (chain (chain h gw) gw') gq
    refine ⟨q,z,?_,hz,?_,?_⟩
    · apply allowance (by simpa [h] using G)
      simp only [List.length_cons,List.length_range]; nlinarith
    · intro j
      by_cases hj : j = 0
      · exact hcong (G.1 _ zero) fun x => by simp [hj]
      by_cases hj' : j ≤ k
      · have := down (j-1) (by omega)
        rw [show j-1+1=j by omega] at this
        exact gq.1 _ (gw'.1 _ this)
      · exact hcong (G.1 _ one) fun x => by simp only [true_iff]; have := cap x; omega
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · obtain ⟨v0,vh,read⟩ := last
        refine ⟨v0,vh,fun x => ?_⟩
        rw [read,Bool.eq_iff_iff]
        simp only [List.any_eq_true,List.mem_range,decide_eq_true_eq]
        cases hx : f t x <;> simp [b,hx]
        · exact ⟨a x,by have := cap x; omega,le_rfl,le_rfl⟩
      · exact gq.1 _ (gw'.1 _ (gw.1 _ (comp t ht)))

lemma hbothcong {p : Net n} {f g : X → Prop} (d : Has (rawX:=rawX) p f ∧ Has (rawX:=rawX) p (fun x => ¬f x)) (e : ∀ x, f x ↔ g x) : Has (rawX:=rawX) p g ∧ Has (rawX:=rawX) p (fun x => ¬g x) := ⟨hcong d.1 e, hcong d.2 fun x => not_congr (e x)⟩

lemma sweep (width : ∀ x, (rawX x).length = n) {m v : Nat} (tag : Fin m → Fin v) (bit : Fin m → X → Prop) (l : List (Fin m)) (p : Net n)
    (sorted : l.Pairwise (· < ·)) (one : Has (rawX:=rawX) p (fun _ => True)) (zero : Has (rawX:=rawX) p (fun _ => False))
    (inp : ∀ i, Has (rawX:=rawX) p (bit i) ∧ Has (rawX:=rawX) p (fun x => ¬bit i x)) :
    ∃ q, Grow rawX p q (l.length*2) 0 ∧
      (∀ j, let F := fun x => ∃ s ∈ l, tag s = j ∧ bit s x
            Has (rawX:=rawX) q F ∧ Has (rawX:=rawX) q (fun x => ¬F x)) ∧
      ∀ t ∈ l, let F := fun x => ∃ s ∈ l, t ≤ s ∧ tag s = tag t ∧ bit s x
               Has (rawX:=rawX) q F ∧ Has (rawX:=rawX) q (fun x => ¬F x) := by
  induction l with
  | nil =>
    refine ⟨p,by simpa using start rawX p,fun j => ?_,by simp⟩
    exact ⟨hcong zero fun x => by simp,hcong one fun x => by simp⟩
  | cons a l ih =>
    obtain ⟨lt,sd⟩ := List.pairwise_cons.mp sorted
    obtain ⟨q,gq,dict,out⟩ := ih sd
    have B := dict (tag a)
    obtain ⟨u,gu,yes⟩ := either width q (gq.1 _ (inp a).1) B.1
    obtain ⟨w,gw,no⟩ := both width u (gu.1 _ (gq.1 _ (inp a).2)) (gu.1 _ B.2)
    have old := chain gu gw
    let F := fun x => bit a x ∨ ∃ s ∈ l, tag s = tag a ∧ bit s x
    have data : Has (rawX:=rawX) w F ∧ Has (rawX:=rawX) w (fun x => ¬ F x) := ⟨gw.1 _ yes,hcong no fun x => by exact not_or.symm⟩
    refine ⟨w,by simpa [Nat.add_mul] using chain gq old,?_,?_⟩
    · intro j
      by_cases hj : tag a = j
      · subst j; exact hbothcong data fun x => by simp [F]
      · exact hbothcong ⟨old.1 _ (dict j).1,old.1 _ (dict j).2⟩ fun x => by simp [hj]
    · intro t ht
      rcases List.mem_cons.mp ht with eq | ht
      · subst t
        apply hbothcong data
        intro x
        change (_ ∨ _) ↔ ∃ s ∈ a :: l, a ≤ s ∧ tag s = tag a ∧ bit s x
        constructor
        · rintro (ha | ⟨s,hs,eq,bit'⟩)
          · exact ⟨a,List.mem_cons_self,le_rfl,rfl,ha⟩
          · exact ⟨s,List.mem_cons_of_mem _ hs,(lt s hs).le,eq,bit'⟩
        · rintro ⟨s,hs,_,eq,bit'⟩
          rcases List.mem_cons.mp hs with rfl | hs
          · exact Or.inl bit'
          · exact Or.inr ⟨s,hs,eq,bit'⟩
      · exact hbothcong ⟨old.1 _ (out t ht).1,old.1 _ (out t ht).2⟩ fun x => by simp [not_le.mpr (lt t ht)]

end PEqualNP.Outside.L_meta_61143_aux
namespace PEqualNP.Outside.L_meta_61143_aux
open PEqualNP.CircuitLowerBounds

private def rankRun (gs : List Gate) (w : List Bool) := gs.foldl
  (fun a g => a ++ [g.op.eval (g.inputs.map fun i => a.getD i false)]) w

private def tick (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def code : List Gate → List Bool → List Bool
  | [], _ => []
  | g::gs, w =>
    let a := tick w g
    match g.op with
    | .not => (g.op.eval (g.inputs.map fun i => w.getD i false)) :: code gs a
    | _ => code gs a

private def mark (g : Gate) : Bool := match g.op with | .not => true | _ => false

private theorem code_len (gs : List Gate) (w : List Bool) :
    (code gs w).length = (gs.filter mark).length := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    cases h : g.op <;> simp [code,h,mark,List.filter_cons,ih]

private def ordered (x y : List Bool) :=
  x.length=y.length ∧ ∀ i, x.getD i false=true → y.getD i false=true

private theorem extend_order {x y : List Bool} (w : ordered x y) {a b : Bool}
    (ab : a=true → b=true) : ordered (x++[a]) (y++[b]) := by
  refine ⟨by simp [w.1],?_⟩
  intro i
  by_cases before : i < x.length
  · rw [List.getD_append _ _ _ _ before,List.getD_append _ _ _ _ (w.1 ▸ before)]
    exact w.2 i
  · rw [List.getD_append_right _ _ _ _ (by omega),List.getD_append_right _ _ _ _ (by rw [←w.1]; omega),←w.1]
    cases i-x.length <;> simpa using ab <;> simp

private theorem output_order {gs : List Gate}
    (ops : ∀ g∈gs, g.op = .and ∨ g.op = .or ∨ g.op = .not)
    {x y : List Bool} (w : ordered x y) (same : code gs x=code gs y) :
    ordered (rankRun gs x) (rankRun gs y) := by
  induction gs generalizing x y with
  | nil => exact w
  | cons g gs ih =>
    have rest (a) (ha : a∈gs) := ops a (List.mem_cons_of_mem _ ha)
    change ordered (rankRun gs (tick x g)) (rankRun gs (tick y g))
    have casesG := ops g (List.mem_cons_self ..)
    rcases casesG with h|h|h
    · apply ih rest (extend_order w ?_) (by simpa only [code,tick,h] using same)
      simp only [h,GateOp.eval,List.all_eq_true,List.mem_map,forall_exists_index,and_imp]
      intro all z i hi ei
      subst z
      exact w.2 i (all _ _ hi rfl)
    · apply ih rest (extend_order w ?_) (by simpa only [code,tick,h] using same)
      simp only [h,GateOp.eval,List.any_eq_true,List.mem_map]
      rintro ⟨z,⟨i,hi,rfl⟩,yes⟩
      exact ⟨_,⟨i,hi,rfl⟩,w.2 i yes⟩
    · simp only [code,h,List.cons.injEq] at same
      apply ih rest (extend_order w ?_) same.2
      rw [h]
      exact fun e => same.1.symm.trans e

private theorem input_order {n : Nat} {x y : Fin n → Bool} (xy : ∀ i, x i=true → y i=true) :
    ordered (List.ofFn x ++ [false,true]) (List.ofFn y ++ [false,true]) := by
  refine ⟨by simp,?_⟩
  intro i
  by_cases h : i<n
  · rw [List.getD_append _ _ _ _ (by simpa),List.getD_append _ _ _ _ (by simpa)]
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,h] using xy ⟨i,h⟩
  · rw [List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt h),
        List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt h)]
    simp
private def driverNumber : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 0 else 2^bs.length) + driverNumber bs

private theorem driver_bound (l : List Bool) : driverNumber l < 2^l.length := by
  induction l with
  | nil => decide
  | cons b bs ih => cases b <;> simp [driverNumber,pow_succ] <;> omega

private theorem driver_injective {a b : List Bool} (len : a.length=b.length)
    (num : driverNumber a=driverNumber b) : a=b := by
  induction a generalizing b with
  | nil => simpa using len.symm
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      have sz : xs.length=ys.length := by simpa using len
      have h₁ := driver_bound xs
      have h₂ := driver_bound ys
      rw [sz] at h₁
      cases x <;> cases y <;> simp [driverNumber,sz] at num ⊢ <;> first | exact ih sz num | omega

private theorem driver_mono (gs : List Gate) (ops : ∀ g∈gs, g.op=.and ∨ g.op=.or ∨ g.op=.not)
    {a b : List Bool} (ab : ordered a b) :
    driverNumber (code gs a) ≤ driverNumber (code gs b) := by
  induction gs generalizing a b with
  | nil => rfl
  | cons g gs ih =>
    have tailops := fun h (hh : h∈gs) => ops h (by simp [hh])
    have oneops : ∀ u ∈ [g], u.op=.and ∨ u.op=.or ∨ u.op=.not := by
      simpa using ops g (by simp)
    have growth (same : code [g] a=code [g] b) : ordered (tick a g) (tick b g) :=
      output_order oneops ab same
    rcases ops g (by simp) with eq|eq|eq
    · simp only [code,eq]
      exact ih tailops (growth (by simp [code,eq]))
    · simp only [code,eq]
      exact ih tailops (growth (by simp [code,eq]))
    · let out (w : List Bool) := g.op.eval (g.inputs.map fun i => w.getD i false)
      have anti : out b=true → out a=true := by
        cases inp : g.inputs with
        | nil => simp [out,eq,inp,GateOp.eval]
        | cons i more =>
          simp only [out,eq,inp,GateOp.eval,List.map_cons,List.headD_cons,Bool.not_eq_true']
          intro bz
          cases az : a.getD i false
          · rfl
          · have := ab.2 i az
            simp_all
      have len : (code gs (tick a g)).length=(code gs (tick b g)).length := by simp [code_len]
      change driverNumber (code (g::gs) a) ≤ driverNumber (code (g::gs) b)
      simp only [code,eq]
      rw [←eq]
      change driverNumber (out a :: code gs (tick a g)) ≤ driverNumber (out b :: code gs (tick b g))
      by_cases same : out a=out b
      · have next : ordered (tick a g) (tick b g) := extend_order ab (by change out a=true → out b=true; rw [same]; exact id)
        simpa only [driverNumber,same,len,Nat.add_le_add_iff_left] using
          Nat.add_le_add_left (ih tailops next) (if out b then 0 else 2^(code gs (tick b g)).length)
      · have zero : out b=false := by cases hb : out b <;> simp_all
        have one : out a=true := by cases ha : out a <;> simp_all
        have bound := driver_bound (code gs (tick a g))
        rw [len] at bound
        simp only [driverNumber,one,zero,Bool.false_eq_true,if_false,if_true,Nat.zero_add]
        omega

theorem circuit_rank {n : Nat} (C : Circuit) (fan : PEqualNP.MetaComplexity.FanInTwo C) :
    ∃ h : (Fin n → Bool) → Nat, Monotone h ∧ (∀ x, h x < 2^PEqualNP.NotBracket.notCount C) ∧
      ∀ x y, x ≤ y → h x = h y → ∀ w,
        (C.wires (List.ofFn x ++ [false,true])).getD w false=true →
        (C.wires (List.ofFn y ++ [false,true])).getD w false=true := by
  let raw (x : Fin n → Bool) := List.ofFn x ++ [false,true]
  let h (x : Fin n → Bool) := driverNumber (code C.gates (raw x))
  have ops (g : Gate) (mem : g ∈ C.gates) := (fan g mem).1
  have order {x y : Fin n → Bool} (xy : x ≤ y) : ordered (raw x) (raw y) := by
    apply input_order
    intro i hi
    have v := xy i
    rw [hi] at v
    exact le_antisymm (by cases y i <;> decide) v
  have size : (C.gates.filter mark).length = PEqualNP.NotBracket.notCount C := by
    unfold PEqualNP.NotBracket.notCount
    congr 1
    apply List.filter_congr
    intro g _
    cases eq : g.op <;> simp [mark,eq]
  refine ⟨h,fun x y xy => driver_mono _ ops (order xy),?_,?_⟩
  · intro x
    simpa only [h,code_len,size] using driver_bound (code C.gates (raw x))
  · intro x y xy eq w
    have same : code C.gates (raw x)=code C.gates (raw y) := driver_injective (by simp [code_len]) eq
    exact (output_order ops (order xy) same).2 w

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.NotBracket

def legal {m n} (E : Fin m → Fin 3 → Fin n) (S : Finset (Fin m)) := ∀ i j, (S.filter (fun r => E r i = j)).card ≤ 1

def bits {m} (S : Finset (Fin m)) := fun i : Fin m => decide (i ∈ S)

def raw {m} (S : Finset (Fin m)) := List.ofFn (bits S) ++ [false,true]

def hit {m n} (E : Fin m → Fin 3 → Fin n) (S : Finset (Fin m)) (i : Fin 3) (r : Fin m) := ∃ s ∈ S, r ≤ s ∧ E s i = E r i

lemma lower {m n} (E : Fin m → Fin 3 → Fin n) (A : Finset (Fin m)) (ha : legal E A)
    (C : Circuit) (fan : FanInTwo C) (t : Fin m → Nat)
    (ht : ∀ S, legal E S → ∀ r, (C.wires (raw S)).getD (t r) false = true ↔ ¬hit E S 0 r) :
    A.card < 2 ^ notCount C := by
  obtain ⟨h,hm,hb,hw⟩ := circuit_rank (n := m) C fan
  have subleg {U : Finset (Fin m)} (hu : U ⊆ A) : legal E U := fun i j =>
    le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hu)) (ha i j)
  have main (S : Finset (Fin m)) (hs : S ⊆ A) : S.card ≤ h (bits S) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S haS ih =>
      have sub : S ⊆ A := (Finset.subset_insert a S).trans hs
      have old := ih sub
      have le : bits S ≤ bits (insert a S) := by
        intro i
        by_cases hi : i ∈ S <;> simp [bits, hi]
      have rise : h (bits S) < h (bits (insert a S)) := by
        apply lt_of_le_of_ne (hm le)
        intro eq
        have miss : ¬hit E S 0 a := by
          rintro ⟨s,hs',_,he⟩
          have eq' := Finset.card_le_one.mp (ha 0 (E a 0)) s (Finset.mem_filter.mpr ⟨sub hs',he⟩) a (Finset.mem_filter.mpr ⟨hs (Finset.mem_insert_self _ _),rfl⟩)
          exact haS (eq' ▸ hs')
        have oldv := (ht S (subleg sub) a).mpr miss
        have newv := hw _ _ le eq (t a) oldv
        exact (ht _ (subleg hs) a).mp newv ⟨a,Finset.mem_insert_self _ _,le_rfl,rfl⟩
      rw [Finset.card_insert_of_notMem haS]
      omega
  exact lt_of_le_of_lt (main A (by rfl)) (hb _)

end PEqualNP.Outside.L_meta_61143_aux

namespace PEqualNP.Outside.L_meta_61143_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.NotBracket

def Works {n m} (E : Fin m → Fin 3 → Fin n) (C : Circuit) :=
  FanInTwo C ∧ ReadsBack (m+2) C ∧ C.output < m+2+C.size ∧ ∃ tap : Fin 3 → Fin m → Bool → Fin (m+2+C.size),
    ∀ S, legal E S → ∀ i r (d : Bool), (C.wires (raw S)).getD (tap i r d).val false = true ↔ if d then ¬hit E S i r else hit E S i r

lemma upper {n m k r} (E : Fin m → Fin 3 → Fin n) (cap : ∀ S, legal E S → S.card ≤ k) (fits : k < 2^r) :
    ∃ C, Works E C ∧ notCount C ≤ r ∧ C.size ≤ 16*(m+1)*(k+1) := by
  classical
  let X := {S : Finset (Fin m) // legal E S}
  let xraw := fun S : X => raw S.val
  let P := empty (m+2)
  let F := fun (i : Fin m) (S : X) => i ∈ S.val
  let one : Has (rawX:=xraw) P (fun _ => True) := by
    refine ⟨m+1,by simp [P,empty],fun S => ?_⟩
    simp [P,empty,run,xraw,raw,List.getD_eq_getElem?_getD,List.getElem?_append_right]
  let zero : Has (rawX:=xraw) P (fun _ => False) := by
    refine ⟨m,by simp [P,empty],fun S => ?_⟩
    simp [P,empty,run,xraw,raw,List.getD_eq_getElem?_getD,List.getElem?_append_right]
  have width (S : X) : (xraw S).length = m+2 := by simp [xraw,raw]
  have input (i : Fin m) : Has (rawX:=xraw) P (F i) := by
    refine ⟨i.val,by have := i.isLt; omega,fun S => ?_⟩
    simp [P,empty,run,xraw,raw,bits,F,List.getD_eq_getElem?_getD,List.getElem?_append_left,i.isLt]
  let u := (Finset.univ : Finset (Fin m)).sort
  have allmem (i : Fin m) : i ∈ u := by simp [u]
  have len : u.length = m := by simp [u]
  let f := fun (i : Fin m) (S : X) => decide (F i S)
  obtain ⟨q,z,g,hz,_,inv⟩ := sparsify width r k fits f u (fun _ => 0) (by
    intro S
    have eq := List.Nodup.card_eq_countP (P:=fun i => i ∈ S.val) (Finset.sort_nodup (Finset.univ : Finset (Fin m)) (· ≤ ·))
    have he : u.toFinset.filter (fun i => i ∈ S.val) = S.val := by ext i; simp [allmem]
    change 0+u.countP (fun i => decide (i ∈ S.val)) ≤ k
    have ee : (u.toFinset.filter (fun i => i ∈ S.val)).card = u.countP (fun i => decide (i ∈ S.val)) := eq
    rw [zero_add,← ee,he]; exact cap _ S.property) P one zero (by
      intro j; by_cases e : j=0
      · exact hcong one fun x => by simp [e]
      · exact hcong zero fun x => by simp [e]) (fun i _ => hcong (input i) fun x => by simp [f])
  have runLane (p : Net (m+2)) (keep : ∀ a, q.has xraw a → p.has xraw a) (i : Fin 3) :
      ∃ v, Grow xraw p v (m*2) 0 ∧ ∀ t, let Z := fun S : X => hit E S.val i t;
                                         Has (rawX:=xraw) v Z ∧ Has (rawX:=xraw) v (fun S => ¬ Z S) := by
    obtain ⟨v,gv,_,out⟩ := sweep width (fun t => E t i) F u p (Finset.sortedLT_sort _).pairwise
      (keep _ (g.1 _ one)) (keep _ (g.1 _ zero)) (fun t => ⟨keep _ (g.1 _ (input t)),
        keep _ (hcong (inv t (allmem t)) fun S => by simp [f])⟩)
    refine ⟨v,by simpa only [len] using gv,fun t => hbothcong (out t (allmem t)) fun S => ?_⟩
    simp only [allmem,true_and,exists_prop,hit,F]; grind
  obtain ⟨q0,g0,t0⟩ := runLane q (fun _ a => a) 0
  obtain ⟨q1,g1,t1⟩ := runLane q0 g0.1 1
  obtain ⟨q2,g2,t2⟩ := runLane q1 (chain g0 g1).1 2
  let C : Circuit := ⟨q2.gates,0⟩
  have taps (i : Fin 3) (t : Fin m) (d : Bool) : Has (rawX:=xraw) q2 (fun S => if d then ¬hit E S.val i t else hit E S.val i t) := by
    fin_cases i <;> cases d
    · exact g2.1 _ (g1.1 _ (t0 t).1)
    · exact g2.1 _ (g1.1 _ (t0 t).2)
    · exact g2.1 _ (t1 t).1
    · exact g2.1 _ (t1 t).2
    · exact (t2 t).1
    · exact (t2 t).2
  choose wire bound val using taps
  have full := chain (chain (chain g g0) g1) g2
  refine ⟨C,⟨q2.fan,q2.readsBack,by dsimp [C]; omega,fun i t d => ⟨wire i t d,bound i t d⟩,?_⟩,?_,?_⟩
  · intro S hs i t d
    change (run q2.gates (xraw ⟨S,hs⟩)).getD _ false = true ↔ _
    rw [val i t d ⟨S,hs⟩]; exact @decide_eq_true_iff _ (Classical.propDecidable _)
  · change q2.cost ≤ r
    have eq : q2.cost = z := by simpa [P,empty,Net.cost,notCount] using full.2.2
    rw [eq]; exact hz
  · change q2.gates.length ≤ _
    have sz := full.2.1
    simp only [P,empty,List.length_nil,zero_add,len] at sz
    nlinarith

end PEqualNP.Outside.L_meta_61143_aux

open PEqualNP.Outside.L_meta_61143_aux in
theorem PEqualNP.Outside.L_meta_61143 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n m : Nat) (E : Fin m → Fin 3 → Fin n), Function.Injective E →
  let legal := fun (S : Finset (Fin m)) => ∀ i j, (S.filter (fun r => E r i = j)).card ≤ 1
  ∀ k : Nat, (∃ S, legal S ∧ S.card = k) → (∀ S, legal S → S.card ≤ k) →
    let b := m+2
    let z := fun (S : Finset (Fin m)) => List.ofFn (fun r : Fin m => decide (r ∈ S)) ++ [false,true]
    let works := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
      PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack b C ∧
      C.output < b+C.size ∧ ∃ tap : Fin 3 → Fin m → Bool → Fin (b+C.size),
        ∀ S, legal S → ∀ i r side,
          ((C.wires (z S)).getD (tap i r side).val false = true ↔
            if side then ¬∃ s ∈ S, r ≤ s ∧ E s i = E r i
            else ∃ s ∈ S, r ≤ s ∧ E s i = E r i)
    ∀ r : Nat, ((∃ C, works C ∧ PEqualNP.NotBracket.notCount C ≤ r) ↔ k < 2^r) ∧
      (k < 2^r → ∃ C, works C ∧ PEqualNP.NotBracket.notCount C ≤ r ∧
        C.size ≤ 16*(m+1)*(k+1)))  := by
  intro n m E _
  dsimp only
  intro k ex cap r
  have cap2 : ∀ S, legal E S → S.card ≤ k := by unfold legal; convert cap using 0 <;> congr!
  have up := upper (k:=k) (r:=r) E cap2
  suffices hh : ((∃ C, Works E C ∧ PEqualNP.NotBracket.notCount C ≤ r) ↔ k < 2^r) ∧ (k < 2^r → ∃ C, Works E C ∧ PEqualNP.NotBracket.notCount C ≤ r ∧ C.size ≤ 16*(m+1)*(k+1)) by
    unfold Works raw bits hit legal at hh
    convert hh using 0 <;> congr!
  refine ⟨⟨?_,fun h => ?_⟩,up⟩
  · rintro ⟨C,h,b⟩
    obtain ⟨A,ha,hk⟩ := ex
    obtain ⟨fan,_,_,tap,ht⟩ := h
    have ha2 : legal E A := by unfold legal; convert ha using 0 <;> congr!
    have low := lower E A ha2 C fan (fun t => (tap 0 t true).val) (fun S hs t => ht S hs 0 t true)
    exact hk ▸ low.trans_le (Nat.pow_le_pow_right (by decide) b)
  · obtain ⟨C,hc,hr,_⟩ := up h
    exact ⟨C,hc,hr⟩
