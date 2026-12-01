import PEqualNP.Library.NotProfileComposition
import PEqualNP.MetaComplexity.Helpers.LowMergeWires
import PEqualNP.MetaComplexity.Helpers.OneNotRelabel

namespace NotProfileFirstDrop

open PEqualNP PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers PEqualNP.MetaComplexity.OneNot
open NotProfileComposition

attribute [local instance] lineDegreeGateOpDecEq

private def count (gs : List Gate) := (gs.filter fun g => decide (g.op = GateOp.not)).length

private theorem count_append (p q : List Gate) : count (p ++ q) = count p + count q := by
  simp [count]

private theorem count_copy (gs : List Gate) (r : ℕ → ℕ) :
    count (gs.map (on1_relabel r)) = count gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    by_cases h : g.op = .not <;> simp [count,on1_relabel,h] at ih ⊢ <;> omega

private theorem ok_copy {gs : List Gate} (ok : ∀ g ∈ gs, Ok g) (r : ℕ → ℕ) :
    ∀ g ∈ gs.map (on1_relabel r), Ok g := by
  intro g hg
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
  simpa [Ok,on1_relabel] using ok j hj

private def med (a b c : Bool) := (a && b) || ((a || b) && c)

private theorem med_mono : ∀ a b c d e f : Bool, a ≤ d → b ≤ e → c ≤ f →
    med a b c ≤ med d e f := by decide

private theorem med_switch : ∀ a b c d : Bool, (b = !a → c = d) →
    med a b c = med a b d := by decide

/-- A missing wire must remain missing while the four final gates are appended. -/
private def safe (l i : ℕ) := if i < l then i else l+4

private theorem read_safe (w tail : List Bool) (h : tail.length ≤ 4) (i : ℕ) :
    (w ++ tail).getD (safe w.length i) false = w.getD i false := by
  unfold safe
  split_ifs with hi
  · exact List.getD_append _ _ _ _ hi
  · rw [List.getD_eq_default _ _ (by simp; omega),List.getD_eq_default _ _ (by omega)]

private def guards (l a b c : ℕ) : List Gate :=
  [⟨.and,[safe l a,safe l b]⟩, ⟨.or,[safe l a,safe l b]⟩,
   ⟨.and,[l+1,safe l c]⟩, ⟨.or,[l,l+2]⟩]

private theorem guard_eval (w : List Bool) (a b c : ℕ) :
    (wiresFrom (guards w.length a b c) w).getD (w.length+3) false =
      med (w.getD a false) (w.getD b false) (w.getD c false) := by
  have first (i : ℕ) : w.getD (safe w.length i) false = w.getD i false := by
    simpa using read_safe w [] (by decide) i
  simp only [guards,on1_wiresFrom_cons,on1_wiresFrom_nil, GateOp.eval,List.map_cons,
    List.map_nil,List.all_cons,List.all_nil,List.any_cons,List.any_nil,id_eq,
    Bool.and_true,Bool.or_false,List.append_assoc, List.singleton_append, first]
  have one (x : Bool) (i : ℕ) := read_safe w [x] (by simp) i
  have two (x y : Bool) (i : ℕ) := read_safe w [x,y] (by simp) i
  have nth (t : List Bool) (i : ℕ) :
      (w ++ t).getD (w.length+i) false = t.getD i false := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (show w.length ≤ w.length+i by omega), Nat.add_sub_cancel_left]
  have atZero (t : List Bool) := nth t 0
  simp only [Nat.add_zero] at atZero
  simp only [List.cons_append,List.nil_append,one,two,nth,atZero,
    List.getD_cons_succ,List.getD_cons_zero,med]

private theorem guard_ok (l a b c : ℕ) : ∀ g ∈ guards l a b c, Ok g := by
  simp [guards,Ok]

private theorem guard_count (l a b c : ℕ) : count (guards l a b c) = 0 := by
  simp [guards,count]

private def drive {n : ℕ} (pre : List Gate) (d : ℕ) (x : Fin n → Bool) :=
  (wiresFrom pre (List.ofFn x)).getD d false

private theorem drive_mono {n : ℕ} (pre : List Gate) (d : ℕ)
    (ok : ∀ g ∈ pre, Ok g) (pos : ∀ g ∈ pre, g.op ≠ .not) :
    Monotone (drive (n := n) pre d) := by
  have mono : IsMonotoneCircuit (⟨pre,d⟩ : Circuit) := by
    intro g hg
    rcases (ok g hg).1 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (pos g hg h).elim
  intro x y hxy
  apply Bool.le_iff_imp.mpr
  apply LowMergeProof.wires_mono ⟨pre,d⟩ mono _ _ (by simp) _ d
  intro j hj
  by_cases e : j < n
  · simpa [e] using Bool.le_iff_imp.mp (hxy ⟨j,e⟩) (by simpa [e] using hj)
  · simp [e] at hj

private def liftRule {n : ℕ} (f g : Rule n) : Rule (n+1) :=
  fun y => med (g (Fin.tail y)) (y 0) (f (Fin.tail y))

private theorem lift_mono {n : ℕ} {f g : Rule n} (hf : Monotone f) (hg : Monotone g) :
    Monotone (liftRule f g) := by
  intro x y h
  have tails : Fin.tail x ≤ Fin.tail y := fun i => h i.succ
  exact med_mono _ _ _ _ _ _ (hg tails) (h 0) (hf tails)

private theorem lift_diag {n : ℕ} (f g : Rule n) (x : Fin n → Bool) :
    liftRule f g (Fin.cons (!(g x)) x) = f x := by
  simp only [liftRule,Fin.tail_cons,Fin.cons_zero]
  cases g x <;> cases f x <;> rfl

/-- Insert the monotone prefix and its inverter before a circuit on one more input. -/
private theorem restore {n u allowance : ℕ} {f : Rule n} {D : Rule (n+1)}
    (pre : List Gate) (d : ℕ)
    (ok : ∀ g ∈ pre, Ok g) (hp : count pre = 0)
    (H : Budget D allowance u) (agree : ∀ x, D (Fin.cons (!(drive pre d x)) x) = f x) :
    Budget f (allowance+1) (u+pre.length+1) := by
  obtain ⟨C,okC,hn,hs,ev⟩ := H
  let k := n + pre.length
  let neg : Gate := ⟨.not,[d]⟩
  let r (i : ℕ) := if i = 0 then k else if i ≤ n then i-1 else i+pre.length
  let R : Circuit := ⟨pre ++ neg :: C.gates.map (on1_relabel r),r C.output⟩
  refine ⟨R,?_,?_,?_,?_⟩
  · intro g hg
    change g ∈ pre ++ neg :: _ at hg
    rcases List.mem_append.mp hg with old | tail
    · exact ok _ old
    · rcases List.mem_cons.mp tail with rfl | later
      · simp [neg,Ok]
      · exact ok_copy okC r _ later
  · change count (pre ++ neg :: C.gates.map (on1_relabel r)) ≤ allowance+1
    change count C.gates ≤ allowance at hn
    rw [count_append,hp, Nat.zero_add]
    have s : count (neg :: C.gates.map (on1_relabel r)) =
        count (C.gates.map (on1_relabel r))+1 := by simp [neg,count]
    rw [s,count_copy]
    omega
  · change (pre ++ neg :: C.gates.map _).length ≤ _
    change C.gates.length ≤ u at hs
    simp; omega
  · intro x
    let xs := List.ofFn x
    let z := !(drive pre d x)
    let old := z :: xs
    let p := wiresFrom pre xs
    have lp : p.length = k := by simp [p,xs,k,length_wiresFrom]
    have len : xs.length = n := by simp [xs]
    have q := on1_relabel_sim r C.gates (p ++ [z]) old
    have replay : (wiresFrom (C.gates.map (on1_relabel r)) (p ++ [z])).getD (r C.output) false =
        C.eval old := by
      apply q
      · intro i hi
        cases i with
        | zero => simp [r,old,←lp,getD_snoc_eq]
        | succ j =>
          have hj : j < n := by simpa [old,xs] using hi
          have hjp : j < p.length := by rw [lp]; dsimp [k]; omega
          simp only [r,Nat.succ_ne_zero,if_false,if_pos (show j+1 ≤ n by omega),
            Nat.succ_sub_one,old,List.getD_cons_succ]
          rw [List.getD_append _ _ _ _ hjp]
          exact on1_getD_wires_input ⟨pre,d⟩ x j hj
            |>.trans (on1_getD_ofFn x j hj).symm
      · intro i hi; left
        simp only [old,List.length_cons,len] at hi
        simp only [List.length_append,List.length_singleton,lp,r,k]
        split_ifs <;> omega
      · intro j _; simp only [old,List.length_cons,len,List.length_append,List.length_singleton,lp,k,r,List.length_nil]; split_ifs <;> omega
      · intro i hi
        simp only [old,List.length_cons,len] at hi
        simp only [r,List.length_append,List.length_singleton,lp,k]
        split_ifs <;> omega
    have out := ev (Fin.cons z x)
    rw [List.ofFn_succ] at out
    simp only [Fin.cons_zero,Fin.cons_succ,Function.comp_def] at out
    change (wiresFrom (pre ++ neg :: C.gates.map _) xs).getD _ false = _
    rw [wiresFrom_append,on1_wiresFrom_cons]
    exact replay.trans (out.trans (agree x))

theorem attachInverter {n u p : ℕ} {f g : Rule n} {D : Rule (n+1)}
    (source : Budget g 0 p) (decoder : Budget D 0 u)
    (agree : ∀ x, D (Fin.cons (!(g x)) x) = f x) : Budget f 1 (u+p+1) := by
  obtain ⟨C,ok,hn,hs,ev⟩ := source
  obtain ⟨E,valid,negs,sz,rep⟩ := restore (f := f) C.gates C.output ok (Nat.eq_zero_of_le_zero hn)
    decoder (fun x => by rw [show drive C.gates C.output x = g x from ev x]; exact agree x)
  exact ⟨E,valid,negs,sz.trans (by change C.gates.length ≤ p at hs; omega),rep⟩

private theorem front_wires (gs : List Gate) (w : List Bool) (z : Bool) :
    wiresFrom (gs.map (on1_relabel Nat.succ)) (z :: w) = z :: wiresFrom gs w := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons,on1_wiresFrom_cons,on1_relabel,List.map_map,Function.comp_def,
      List.getD_cons_succ,List.cons_append]
    exact ih _

private def flagGates (pre post : List Gate) : List Gate :=
  pre.map (on1_relabel Nat.succ) ++ (⟨.or,[0]⟩ : Gate) :: post.map (on1_relabel Nat.succ)

private theorem flagRead (pre post : List Gate) (ins : List ℕ) (out : ℕ)
    (xs : List Bool) (z : Bool)
    (hz : z = !((wiresFrom pre xs).getD (ins.headD (xs.length + pre.length)) false)) :
    (wiresFrom (flagGates pre post) (z :: xs)).getD (out+1) false =
      (⟨pre ++ (⟨.not,ins⟩ : Gate) :: post,out⟩ : Circuit).eval xs := by
  let p := wiresFrom pre xs
  have value : GateOp.not.eval (ins.map fun i => p.getD i false) = z := by
    rw [hz]
    cases ins with
    | nil =>
      have missing := List.getD_eq_default (wiresFrom pre xs) false (length_wiresFrom pre xs).le
      simp only [GateOp.eval,List.map_nil,List.headD_nil,missing]
    | cons => rfl
  have run : wiresFrom (flagGates pre post) (z :: xs) =
      z :: wiresFrom (pre ++ (⟨.not,ins⟩ : Gate) :: post) xs := by
    rw [flagGates,wiresFrom_append,front_wires,wiresFrom_append,on1_wiresFrom_cons,on1_wiresFrom_cons]
    change wiresFrom (post.map (on1_relabel Nat.succ))
        ((z :: p) ++ [GateOp.or.eval ([0].map fun i => (z :: p).getD i false)]) =
      z :: wiresFrom post (p ++ [GateOp.not.eval (ins.map fun i => p.getD i false)])
    rw [value]
    simpa [GateOp.eval] using front_wires post (p ++ [z]) z
  rw [run]
  rfl

/-- Replace the earliest inverter by a wire from the new input. The four final
    gates make the output monotone on both values of that input. -/
private theorem forward {n : ℕ} (pre post : List Gate) (ins : List ℕ) (out : ℕ)
    (f : Rule n) (ev : ∀ x, (⟨pre ++ (⟨.not,ins⟩ : Gate) :: post,out⟩ : Circuit).eval
        (List.ofFn x) = f x)
    (hp : ∀ g ∈ pre, Ok g) (hq : ∀ g ∈ post, Ok g) :
    Budget (liftRule f (drive pre (ins.headD (n+pre.length)))) (count pre + count post)
      (pre.length + 1 + post.length + 4) := by
  let d := ins.headD (n+pre.length)
  let pass : Gate := ⟨.or,[0]⟩
  let shiftedPre := pre.map (on1_relabel Nat.succ)
  let shiftedPost := post.map (on1_relabel Nat.succ)
  let gates := shiftedPre ++ pass :: shiftedPost
  let l := n+1+gates.length
  let a := if d < n+pre.length then d+1 else l
  let C : Circuit := ⟨gates ++ guards l a 0 (out+1),l+3⟩
  refine ⟨C,?_,?_,?_,?_⟩
  · intro j hj
    change j ∈ (shiftedPre ++ pass :: shiftedPost) ++ guards _ _ _ _ at hj
    rcases List.mem_append.mp hj with base | last
    · rcases List.mem_append.mp base with h | h
      · exact ok_copy hp _ _ h
      · rcases List.mem_cons.mp h with rfl | h
        · simp [pass,Ok]
        · exact ok_copy hq _ _ h
    · exact guard_ok _ _ _ _ _ last
  · change count ((shiftedPre ++ pass :: shiftedPost) ++ guards _ _ _ _) ≤ _
    rw [count_append,guard_count,count_append]
    have cp : count (pass :: shiftedPost) = count shiftedPost := by simp [pass,count]
    rw [cp,count_copy,count_copy]; omega
  · simp [C,Circuit.size,gates,shiftedPre,shiftedPost,guards]; omega
  · intro y
    let x := Fin.tail y
    let z := y 0
    let xs := List.ofFn x
    let p := wiresFrom pre xs
    let b := p.getD d false
    let W := wiresFrom gates (z :: xs)
    have inps : List.ofFn y = z :: xs := List.ofFn_succ
    have plen : p.length = n+pre.length := by simp [p,xs,length_wiresFrom]
    have wlen : W.length = l := by simp [W,l,length_wiresFrom,xs]
    have base : W = wiresFrom (pass :: shiftedPost) (z :: p) := by
      change wiresFrom (shiftedPre ++ _) _ = _
      rw [wiresFrom_append,front_wires]
    have az : W.getD a false = b := by
      dsimp only [a]
      split_ifs with live
      · rw [base]
        apply (getD_wiresFrom _ (z :: p) _ (by simpa [plen] using live)).trans
        rfl
      · rw [List.getD_eq_default _ _ (by omega)]
        exact (List.getD_eq_default p _ (by omega)).symm
    have wz : W.getD 0 false = z := by
      exact (getD_wiresFrom gates (z :: xs) 0 (by simp)).trans rfl
    have fixed : z = !b → W.getD (out+1) false = f x := by
      intro eq
      refine (flagRead pre post ins out xs z ?_).trans (ev x)
      simpa [xs,b,d,p] using eq
    change (wiresFrom (gates ++ guards l a 0 (out+1)) (List.ofFn y)).getD (l+3) false = _
    rw [inps,wiresFrom_append]
    change (wiresFrom (guards l a 0 (out+1)) W).getD (l+3) false = _
    rw [←wlen, guard_eval,az,wz]
    exact med_switch _ _ _ _ fixed

private theorem first (gs : List Gate) :
    (∀ g ∈ gs, g.op ≠ .not) ∨ ∃ p ins q, gs = p ++ (⟨.not,ins⟩ : Gate) :: q ∧
      ∀ g ∈ p, g.op ≠ .not := by
  induction gs with
  | nil => exact .inl (by simp)
  | cons g gs ih =>
    by_cases hn : g.op = .not
    · obtain ⟨op,ins⟩ := g
      change op = .not at hn
      subst op
      exact .inr ⟨[],ins,gs,rfl,by simp⟩
    · rcases ih with pos | ⟨p,ins,q,rfl,pos⟩
      · exact .inl (by simpa using And.intro hn pos)
      · exact .inr ⟨g :: p,ins,q,rfl,by simpa using And.intro hn pos⟩

private theorem no_count {gs : List Gate} (h : ∀ g ∈ gs, g.op ≠ .not) : count gs = 0 := by
  unfold count
  rw [List.filter_eq_nil_iff.mpr (by intro g hg; simp [h g hg])]
  rfl

/-- Expose the sole inverter as a fresh input. Keeping a one-input OR at the
cut preserves the old wire numbers after shifting all original wires by one. -/
theorem exposeOne {n : ℕ} (pre post : List Gate) (ins : List ℕ) (out : ℕ)
    (ok : FanInTwo (⟨pre ++ (⟨.not,ins⟩ : Gate) :: post,out⟩ : Circuit))
    (pos : ∀ g ∈ pre ++ post, g.op ≠ .not) :
    let g := fun x : Fin n → Bool =>
      (⟨pre,ins.headD (n+pre.length)⟩ : Circuit).eval (List.ofFn x)
    Monotone g ∧ ∃ D : Rule (n+1), Budget D 0 (pre.length+1+post.length) ∧
      ∀ x, (⟨pre ++ (⟨.not,ins⟩ : Gate) :: post,out⟩ : Circuit).eval (List.ofFn x) =
        D (Fin.cons (!(g x)) x) := by
  let C : Circuit := ⟨flagGates pre post,out+1⟩
  have hp : ∀ g ∈ pre, Ok g := fun g hg => ok g (List.mem_append_left _ hg)
  have hq : ∀ g ∈ post, Ok g := fun g hg => ok g (List.mem_append_right _ (.tail _ hg))
  refine ⟨drive_mono pre _ hp (fun g hg => pos g (List.mem_append_left _ hg)),
    (fun y => C.eval (List.ofFn y)),⟨C,?_,?_,?_,fun _ => rfl⟩,?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with l | r
    · exact ok_copy hp _ g l
    · rcases List.mem_cons.mp r with rfl | r
      · simp [Ok]
      · exact ok_copy hq _ g r
  · apply (no_count _).le
    intro g hg
    change g ∈ flagGates pre post at hg
    rcases List.mem_append.mp hg with l | r
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp l
      exact pos v (List.mem_append_left _ hv)
    · rcases List.mem_cons.mp r with rfl | r
      · decide
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp r
        exact pos v (List.mem_append_right _ hv)
  · simp [C,Circuit.size,flagGates]; omega
  · intro x
    have input (z : Bool) : List.ofFn (Fin.cons z x) = z :: List.ofFn x := by
      rw [List.ofFn_succ]; rfl
    dsimp only
    rw [input]
    symm
    apply flagRead
    simp [Circuit.eval, wires_eq]

/-- Adding a fresh input removes the earliest NOT. Restoring its driver adds
one NOT to any circuit for the extension. The prefix and inverter together
cost at most the original size bound. -/
theorem stepWithBudget {n r s : ℕ} (f : Rule n) (hf : Monotone f) (hb : Budget f (r+1) s) :
    Budget f 0 s ∨ ∃ H : Rule (n+1), Monotone H ∧ Budget H r (s+4) ∧
      ∀ k u, Budget H k u → Budget f (k+1) (u+s) := by
  obtain ⟨⟨gs,out⟩,ok,hn,hs,ev⟩ := hb
  rcases first gs with allpos | ⟨pre,ins,post,rfl,pos⟩
  · exact .inl ⟨⟨gs,out⟩,ok,(no_count allpos).le,hs,ev⟩
  have hp : ∀ g ∈ pre, Ok g := fun g hg => ok g (List.mem_append_left _ hg)
  have hq : ∀ g ∈ post, Ok g := fun g hg => ok g (List.mem_append_right _ (.tail _ hg))
  have p0 := no_count pos
  let d := ins.headD (n+pre.length)
  refine .inr ⟨liftRule f (drive pre d),lift_mono hf (drive_mono pre d hp pos),?_,?_⟩
  · obtain ⟨C,valid,nc,sz,he⟩ := forward pre post ins out f ev hp hq
    refine ⟨C,valid,?_,?_,he⟩
    · change count (pre ++ (⟨.not,ins⟩ : Gate) :: post) ≤ r+1 at hn
      rw [count_append,p0] at hn
      have h : count ((⟨.not,ins⟩ : Gate) :: post) = count post+1 := by simp [count]
      omega
    · change (pre ++ _ :: post).length ≤ s at hs
      simp at hs
      omega
  · intro k u hu
    obtain ⟨C,v,kc,sz,e⟩ := restore pre d hp p0 hu (lift_diag f _)
    refine ⟨C,v,kc,?_,e⟩
    change (pre ++ _ :: post).length ≤ s at hs
    simp at hs
    omega

theorem step {n r s : ℕ} (f : Rule n) (hf : Monotone f) (hb : Budget f (r+1) s) :
    Budget f 0 s ∨ ∃ H : Rule (n+1), Monotone H ∧ Budget H r (s+4) ∧
      ∀ u, Budget H 0 u → Budget f 1 (u+s+1) := by
  obtain done | ⟨H,hm,cheap,back⟩ := stepWithBudget f hf hb
  · exact Or.inl done
  refine Or.inr ⟨H,hm,cheap,fun u hu => ?_⟩
  obtain ⟨C,v,k,sz,e⟩ := back 0 u hu
  exact ⟨C,v,k,sz.trans (Nat.le_succ _),e⟩

/-- If every candidate rule could replace its first NOT at cost at most a factor q,
iterating the four-gate extension would give the forbidden monotone circuit. -/
theorem firstDrop (n r s q : ℕ) (f : Rule n) (hq : 0 < q) (hf : Monotone f)
    (small : Budget f r s) (hard : ¬ Budget f 0 ((2*q)^r * (s+4*r+1))) :
    ∃ (m u : ℕ) (h : Rule m), n ≤ m ∧ m < n+r ∧ Monotone h ∧
      Budget h 1 u ∧ ¬ Budget h 0 (q*u) := by
  induction r generalizing n s with
  | zero => exact (hard (by
      obtain ⟨C,v,k,sz,e⟩ := small
      exact ⟨C,v,k,by simpa using sz.trans (Nat.le_succ s),e⟩)).elim
  | succ r ih =>
    let T := s+4*(r+1)+1
    let A := (2*q)^r * T
    have p1 : 1 ≤ (2*q)^r := Nat.one_le_pow _ _ (by omega)
    have ta : T ≤ A := by
      change T ≤ _ * T
      simpa using Nat.mul_le_mul_right T p1
    have bound : (2*q)^(r+1) * (s+4*(r+1)+1) = 2*q*A := by
      dsimp [A,T]; rw [pow_succ]; ring
    have sc : s ≤ (2*q)^(r+1) * (s+4*(r+1)+1) := by
      rw [bound]
      have := Nat.mul_le_mul_right A (show 1 ≤ 2*q by omega)
      dsimp [T] at ta; simp only [one_mul] at this; omega
    have widen {m k a b : ℕ} {F : Rule m} (h : Budget F k a) (le : a ≤ b) :
        Budget F k b := by
      obtain ⟨C,v,kc,sz,e⟩ := h
      exact ⟨C,v,kc,sz.trans le,e⟩
    obtain done | ⟨H,hm,cheap,restoreH⟩ := step f hf small
    · exact (hard (widen done sc)).elim
    by_cases next : Budget H 0 A
    · let u := A+s+1
      refine ⟨n,u,f,le_rfl,by omega,hf,restoreH A next,fun impossible => hard (widen impossible ?_)⟩
      rw [bound]
      have us : u ≤ 2*A := by dsimp [u,T] at *; omega
      calc q*u ≤ q*(2*A) := Nat.mul_le_mul_left q us
           _ = 2*q*A := by ring
    · have same : (2*q)^r * ((s+4)+4*r+1) = A := by congr 1 <;> dsimp [A,T] <;> ring
      obtain ⟨m,u,h,lo,hi,hm,one,zero⟩ := ih (n+1) (s+4) H hm cheap (by rwa [same])
      exact ⟨m,u,h,by omega,by omega,hm,one,zero⟩

end NotProfileFirstDrop
