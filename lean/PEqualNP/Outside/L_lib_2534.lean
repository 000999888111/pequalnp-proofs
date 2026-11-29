import PEqualNP.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fintype

namespace PEqualNP.Outside.L_lib_2534

namespace Reach

variable {A : Type*}

def squares (r : A → A → Prop) : ℕ → A → A → Prop
  | 0, x, y => r x y
  | k + 1, x, y => ∃ z, squares r k x z ∧ squares r k z y

theorem squares_sound (r : A → A → Prop) (k : ℕ) {x y : A} (h : squares r k x y) :
    Relation.ReflTransGen r x y := by
  induction k generalizing x y with
  | zero => exact .single h
  | succ k ih =>
    obtain ⟨z, left, right⟩ := h
    exact (ih left).trans (ih right)

private theorem walk_square {r : A → A → Prop} (ref : ∀ x, r x x)
    {G : SimpleGraph A} (adj : ∀ ⦃x y⦄, G.Adj x y → r x y)
    (k : ℕ) {x y : A} (p : G.Walk x y) (len : p.length ≤ 2 ^ k) :
    squares r k x y := by
  induction k generalizing x y with
  | zero =>
    cases p with
    | nil => exact ref _
    | cons h p =>
      cases p with
      | nil => exact adj h
      | cons h' q => simp at len
  | succ k ih =>
    have length : p.length ≤ 2 ^ k + 2 ^ k := by
      simpa [pow_succ, Nat.mul_two] using len
    refine ⟨p.getVert (2 ^ k), ih (p.take (2 ^ k)) ?_, ih (p.drop (2 ^ k)) ?_⟩
    · rw [SimpleGraph.Walk.take_length]
      exact inf_le_left
    · rw [SimpleGraph.Walk.drop_length]
      omega

theorem squares_iff [Fintype A] (r : A → A → Prop) (ref : ∀ x, r x x) (sym : ∀ ⦃x y⦄, r x y → r y x)
    {k : ℕ} (bound : Fintype.card A ≤ 2 ^ k) (x y : A) :
    squares r k x y ↔ Relation.ReflTransGen r x y := by
  constructor
  · exact squares_sound r k
  · intro h
    let G : SimpleGraph A := {
      Adj := fun a b => r a b ∧ a ≠ b
      symm := ⟨fun _ _ e => ⟨sym e.1, e.2.symm⟩⟩
      loopless := ⟨fun _ e => e.2 rfl⟩ }
    have path : G.Reachable x y := by
      classical
      induction h with
      | refl => exact SimpleGraph.Reachable.rfl
      | @tail z w _ step ih =>
        by_cases e : z = w
        · exact e ▸ ih
        · have edge : G.Adj z w := ⟨step, e⟩
          exact ih.trans edge.reachable
    obtain ⟨walk⟩ := path
    classical
    have short := walk.bypass_isPath.length_lt_natCard
    rw [Nat.card_eq_fintype_card] at short
    exact walk_square ref (by intro a b e; exact e.1) k walk.bypass (short.le.trans bound)

end Reach

namespace Budgets

def H (n : ℕ) : ℕ := Nat.log2 (n+1)+1

theorem lt_power (n : ℕ) : n < 2 ^ H n := by
  unfold H
  rw [Nat.log2_eq_log_two]
  exact (Nat.lt_succ_self n).trans (Nat.lt_pow_succ_log_self (by decide) (n+1))

theorem finiteLog (n r : ℕ) (hn : 0 < n) (hr : 0 < r) :
    Nat.log2 (n^r)+1 ≤ r*H n := by
  rw [Nat.log2_eq_log_two, ← Nat.lt_iff_add_one_le]
  apply Nat.log_lt_of_lt_pow (Nat.ne_of_gt (pow_pos hn _))
  rw [Nat.mul_comm r, pow_mul]
  exact Nat.pow_lt_pow_left (lt_power n) (Nat.ne_of_gt hr)

theorem pairs (n : ℕ) : n*n ≤ 2^(2*H n) := by
  rw [two_mul, pow_add]
  exact Nat.mul_le_mul (lt_power n).le (lt_power n).le

theorem size (n : ℕ) :
    2+8*n^3+14*n^4+(2*H n)*(6*n^6)+6*n^4+n^3 ≤ 100*(n+1)^7 := by
  have small : H n ≤ n+1 := by
    unfold H
    rw [Nat.log2_eq_log_two]
    exact Nat.log_lt_self 2 (Nat.succ_ne_zero _)
  calc
    _ ≤ 2+8*n^3+14*n^4+(2*(n+1))*(6*n^6)+6*n^4+n^3 := by gcongr
    _ ≤ _ := by
      ring_nf
      omega

theorem depth (n : ℕ) :
    ((1+H n+3)+(2*H n)*(2*H n+1)+1+3*H n)+1 ≤ 32*(H n)^2 := by
  have pos : 1 ≤ H n := Nat.succ_pos _
  have sq : H n ≤ H n ^ 2 := by
    rw [pow_two]
    simpa only [one_mul] using Nat.mul_le_mul_right (H n) pos
  ring_nf
  omega

end Budgets

namespace Proof2534

abbrev S (n : ℕ) := Fin n
abbrev Perms (n : ℕ) := Fin 2 → Equiv.Perm (S n)
abbrev Pair (n : ℕ) := S n × S n

def Transition {n} (w : Perms n) (x y : S n) :=
  ∃ j, w j x=y ∨ w j y=x

def Transitive {n} (w : Perms n) :=
  ∀ x y, Relation.ReflTransGen (Transition w) x y

def Commutes {n} (w : Perms n) (g : Equiv.Perm (S n)) :=
  ∀ j x, g (w j x)=w j (g x)

def PairStep {n} (w : Perms n) (x y : Pair n) :=
  ∃ j, (w j x.1=y.1 ∧ w j x.2=y.2) ∨ (w j y.1=x.1 ∧ w j y.2=x.2)

def PairBase {n} (w : Perms n) (x y : Pair n) := x=y ∨ PairStep w x y

abbrev Orbit {n} (w : Perms n) := Relation.ReflTransGen (PairBase w)

def Functional {n} (w : Perms n) (root y : S n) :=
  ∀ u v v', Orbit w (root,y) (u,v) → Orbit w (root,y) (u,v') → v=v'

theorem pairBase_symmetric {n} (w : Perms n) : ∀ x y, PairBase w x y → PairBase w y x := by
  rintro x y (h|⟨j,h|h⟩)
  · exact Or.inl h.symm
  · exact Or.inr ⟨j,Or.inr h⟩
  · exact Or.inr ⟨j,Or.inl h⟩

theorem pairBase_refl {n} (w : Perms n) : ∀ x, PairBase w x x :=
  fun _ => Or.inl rfl

theorem lift_first {n} {w : Perms n} {a b : S n} (h : Relation.ReflTransGen (Transition w) a b)
    (y : S n) : ∃ v, Orbit w (a,y) (b,v) := by
  induction h with
  | refl => exact ⟨y,.refl⟩
  | @tail b c h e ih =>
    obtain ⟨v,p⟩ := ih
    rcases e with ⟨j,e|e⟩
    · exact ⟨w j v,p.tail (Or.inr ⟨j,Or.inl ⟨e,rfl⟩⟩)⟩
    · exact ⟨(w j).symm v,p.tail (Or.inr ⟨j,Or.inr ⟨e,(w j).apply_symm_apply v⟩⟩)⟩

theorem orbit_swap {n} {w : Perms n} {a b : Pair n} (h : Orbit w a b) :
    Orbit w a.swap b.swap := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    apply ih.tail
    rcases e with h|⟨j,h|h⟩
    · exact Or.inl (congrArg Prod.swap h)
    · exact Or.inr ⟨j,Or.inl ⟨h.2,h.1⟩⟩
    · exact Or.inr ⟨j,Or.inr ⟨h.2,h.1⟩⟩

theorem lift_second {n} {w : Perms n} {a b : S n} (h : Relation.ReflTransGen (Transition w) a b)
    (x : S n) : ∃ u, Orbit w (x,a) (u,b) := by
  obtain ⟨u,h⟩ := lift_first h x
  exact ⟨u,orbit_swap h⟩

theorem tracks {n} {w : Perms n} {g : Equiv.Perm (S n)} (comm : Commutes w g)
    {root y : S n} (start : g root=y) {p : Pair n} (h : Orbit w (root,y) p) : g p.1=p.2 := by
  induction h with
  | refl => exact start
  | @tail a b _ e ih =>
    rcases e with h|⟨j,h|h⟩
    · rwa [←h]
    · rw [←h.1,comm,ih,h.2]
    · apply (w j).injective
      rw [←comm,h.1,ih,h.2]

theorem orbit_automorphism {n} {w : Perms n} (tr : Transitive w) (root y u v : S n) :
    (Orbit w (root,y) (u,v) ∧ Functional w root y) ↔
      ∃ g : Equiv.Perm (S n), Commutes w g ∧ g root=y ∧ g u=v := by
  classical
  constructor
  · rintro ⟨atUV,unique⟩
    let f (a : S n) : S n := Classical.choose (lift_first (tr root a) y)
    have hf (a : S n) : Orbit w (root,y) (a,f a) := Classical.choose_spec (lift_first (tr root a) y)
    have surj : Function.Surjective f := by
      intro b
      obtain ⟨a,ha⟩ := lift_second (tr y b) root
      exact ⟨a,unique a (f a) b (hf a) ha⟩
    let g : Equiv.Perm (S n) := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr surj,surj⟩
    refine ⟨g,?_,unique root (f root) y (hf root) .refl,unique u (f u) v (hf u) atUV⟩
    intro j a
    exact unique (w j a) (f (w j a)) (w j (f a)) (hf (w j a))
      ((hf a).tail (Or.inr ⟨j,Or.inl ⟨rfl,rfl⟩⟩))
  · rintro ⟨g,comm,hr,hv⟩
    refine ⟨?_,fun a b c p q => (tracks comm hr p).symm.trans (tracks comm hr q)⟩
    obtain ⟨v',r⟩ := lift_first (tr root u) y
    have h : v'=v := (tracks comm hr r).symm.trans hv
    simpa only [h] using r

end Proof2534

namespace Proof2534
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

abbrev BitFn (n : Nat) := (Fin n → Bool) → Bool

structure Bank (n : Nat) where
  gates : List Gate
  mono : Monotone2 ⟨gates,0⟩
  back : ReadsBack n ⟨gates,0⟩

namespace Bank
variable {n : Nat}

def val (B : Bank n) (i : Nat) (x : Fin n → Bool) : Bool :=
  ((⟨B.gates,0⟩ : Circuit).wires (List.ofFn x)).getD i false

def dep (B : Bank n) (i : Nat) : Nat := (⟨B.gates,i⟩ : Circuit).depth n

def Has (B : Bank n) (d : Nat) (f : BitFn n) : Prop :=
  ∃ i < n + B.gates.length, B.dep i ≤ d ∧ ∀ x, B.val i x = f x

def Ext (B D : Bank n) : Prop := ∀ {d f}, B.Has d f → D.Has d f

def Grow (B : Bank n) (cost : Nat) (p : Bank n → Prop) : Prop :=
  ∃ D, B.Ext D ∧ D.gates.length ≤ B.gates.length + cost ∧ p D

def empty (n : Nat) : Bank n := ⟨[],by simp [Monotone2],by simp [ReadsBack]⟩

lemma input (i : Fin n) : (empty n).Has 0 (fun x => x i) := by
  refine ⟨i,i.isLt,?_,?_⟩
  · simp [dep,empty,Circuit.depth,Circuit.depths,List.getD_eq_getElem?_getD,i.isLt]
  · intro x
    simp [val,empty,Circuit.wires,List.getD_eq_getElem?_getD,i.isLt]

lemma Has.raise {B : Bank n} {a b f} (h : B.Has a f) (le : a≤b) : B.Has b f := by
  obtain ⟨i,h,d,e⟩:=h
  exact ⟨i,h,d.trans le,e⟩

lemma Grow.pure (B : Bank n) {p : Bank n → Prop} (h : p B) : B.Grow 0 p :=
  ⟨B,fun h => h,by omega,h⟩

lemma Grow.weaken {B : Bank n} {p q : Bank n → Prop} {a b : Nat} (h : B.Grow a p)
    (hab : a ≤ b) (hpq : ∀ D, p D → q D) : B.Grow b q := by
  obtain ⟨D,e,c,t⟩ := h
  exact ⟨D,e,by omega,hpq D t⟩

lemma Grow.bind {B : Bank n} {p q : Bank n → Prop} {a b : Nat} (h : B.Grow a p)
    (f : ∀ D, B.Ext D → p D → D.Grow b q) : B.Grow (a+b) q := by
  obtain ⟨D,e,c,t⟩ := h
  obtain ⟨E,e',c',t'⟩ := f D e t
  exact ⟨E,fun h => e' (e h),by omega,t'⟩

private lemma wireLen (gs : List Gate) (x : List Bool) :
    ((⟨gs,0⟩ : Circuit).wires x).length = x.length+gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih =>
    simp [Circuit.wires,List.foldl_append] at ih ⊢
    omega

private lemma depthLen (gs : List Gate) (n : Nat) :
    ((⟨gs,0⟩ : Circuit).depths n).length = n+gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.depths]
  | append_singleton gs g ih =>
    simp [Circuit.depths,List.foldl_append] at ih ⊢
    omega

private lemma gate (B : Bank n) (g : Gate) (d : Nat)
    (ok : g.op ∈ ({GateOp.and, .or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (back : ∀ i ∈ g.inputs, i < n+B.gates.length)
    (bound : (g.inputs.map B.dep).foldr max 0 ≤ d) :
    B.Grow 1 (fun D => D.Has (d+1) (fun x => g.op.eval (g.inputs.map fun i => B.val i x))) := by
  let D : Bank n :=
    { gates := B.gates ++ [g]
      mono := by
        intro g' h
        change g' ∈ B.gates ++ [g] at h
        rcases List.mem_append.mp h with h|h
        · exact B.mono g' h
        · simpa using (show g' = g from List.mem_singleton.mp h) ▸ ok
      back := by
        intro j hj w hw
        change j < (B.gates ++ [g]).length at hj
        change w ∈ ((B.gates ++ [g]).getD j _).inputs at hw
        by_cases h : j < B.gates.length
        · rw [List.getD_append _ _ _ _ h] at hw
          exact B.back j h w hw
        · have he : j = B.gates.length := by simp at hj; omega
          subst j
          simp at hw
          exact back w hw }
  have hv (x : Fin n → Bool) :
      ((⟨D.gates,0⟩ : Circuit).wires (List.ofFn x)) =
        ((⟨B.gates,0⟩ : Circuit).wires (List.ofFn x)) ++
        [g.op.eval (g.inputs.map fun i => B.val i x)] := by
    simp [D,val,Circuit.wires,List.foldl_append]
  have hd : ((⟨D.gates,0⟩ : Circuit).depths n) =
      ((⟨B.gates,0⟩ : Circuit).depths n) ++ [(g.inputs.map B.dep).foldr max 0+1] := by
    simp [D,Circuit.depths,List.foldl_append]
    rfl
  have hl (x : Fin n → Bool) :
      ((⟨B.gates,0⟩ : Circuit).wires (List.ofFn x)).length = n+B.gates.length := by
    simp [wireLen]
  have dh := depthLen B.gates n
  have depthAt (C : Bank n) (i : Nat) : C.dep i = ((⟨C.gates,0⟩ : Circuit).depths n).getD i 0 := rfl
  refine ⟨D,?_,by simp [D],n+B.gates.length,by simp [D],?_,?_⟩
  · intro dz f hf
    obtain ⟨i,hi,dd,he⟩ := hf
    refine ⟨i,by simp [D]; omega,?_,?_⟩
    · rwa [depthAt,hd,List.getD_append _ _ _ _ (by omega)]
    · intro x
      unfold val
      rw [hv,List.getD_append _ _ _ _ (by rw [hl]; exact hi)]
      exact he x
  · rw [depthAt,hd,←dh]
    simpa [List.getD_eq_getElem?_getD] using Nat.succ_le_succ bound
  · intro x
    unfold val
    rw [hv,← hl x]
    simp [val,List.getD_eq_getElem?_getD]

lemma const (B : Bank n) (b : Bool) : B.Grow 1 (fun D => D.Has 1 (fun _ => b)) := by
  cases b with
  | false => simpa [GateOp.eval] using B.gate ⟨.or,[]⟩ 0 (by simp) (by simp) (by simp)
  | true => simpa [GateOp.eval] using B.gate ⟨.and,[]⟩ 0 (by simp) (by simp) (by simp)

lemma meet {B : Bank n} {d} {f g : BitFn n} (a : B.Has d f) (b : B.Has d g) :
    B.Grow 1 (fun D => D.Has (d+1) (fun x => f x && g x)) := by
  obtain ⟨i,hi,di,he⟩ := a
  obtain ⟨j,hj,dj,hf⟩ := b
  simpa [GateOp.eval,he,hf] using B.gate ⟨.and,[i,j]⟩ d (by simp) (by simp [hi,hj]) (by simp [di,dj])

lemma join {B : Bank n} {d} {f g : BitFn n} (a : B.Has d f) (b : B.Has d g) :
    B.Grow 1 (fun D => D.Has (d+1) (fun x => f x || g x)) := by
  obtain ⟨i,hi,di,he⟩ := a
  obtain ⟨j,hj,dj,hf⟩ := b
  simpa [GateOp.eval,he,hf] using B.gate ⟨.or,[i,j]⟩ d (by simp) (by simp [hi,hj]) (by simp [di,dj])

lemma collectList {α : Type} (B : Bank n) (l : List α) (cost : Nat) (P : α → Bank n → Prop)
    (mono : ∀ {B D : Bank n}, B.Ext D → ∀ i,P i B → P i D)
    (emit : ∀ D : Bank n, B.Ext D → ∀ i ∈ l, D.Grow cost (P i)) :
    B.Grow (l.length*cost) (fun D => ∀ i ∈ l, P i D) := by
  induction l with
  | nil => simpa using (Grow.pure B (p:=fun D => ∀ i ∈ ([] : List α), P i D) (by simp))
  | cons a l ih =>
    have t := ih (fun D e i hi => emit D e i (by simp [hi]))
    have out := t.bind (b:=cost) (q:=fun E => ∀ i ∈ a::l, P i E) (by
      intro D e haveL
      obtain ⟨E,e',c',ha⟩ := emit D e a (by simp)
      refine ⟨E,e',c',?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | h
      · exact ha
      · exact mono e' i (haveL i h))
    simpa [Nat.succ_mul] using out

lemma collectFin (B : Bank n) (m cost : Nat) (P : Fin m → Bank n → Prop)
    (mono : ∀ {B D : Bank n}, B.Ext D → ∀ i,P i B → P i D)
    (emit : ∀ D : Bank n, B.Ext D → ∀ i, D.Grow cost (P i)) :
    B.Grow (m*cost) (fun D => ∀ i, P i D) := by
  simpa using B.collectList (List.finRange m) cost P mono (fun D e i _ => emit D e i)

end Bank
end Proof2534

namespace Proof2534

abbrev Dual (I : ℕ) := BitFn I × BitFn I

def dConst {I} (b : Bool) : Dual I := (fun _ => b,fun _ => !b)
def dFlip {I} (a : Dual I) : Dual I := (a.2,a.1)
def dAnd {I} (a b : Dual I) : Dual I :=
  (fun x => a.1 x && b.1 x, fun x => a.2 x || b.2 x)
def dOr {I} (a b : Dual I) : Dual I :=
  (fun x => a.1 x || b.1 x, fun x => a.2 x && b.2 x)

noncomputable def dAny {I} {α : Type} (f : α → Dual I) : Dual I := by
  classical
  exact (fun x => decide (∃ i, (f i).1 x=true),fun x => decide (∀ i, (f i).2 x=true))

def Holds {I} (x : Fin I → Bool) (a : Dual I) (P : Prop) : Prop :=
  (a.1 x=true ↔ P) ∧ (a.2 x=true ↔ ¬P)

lemma holds_congr {I P Q} {x : Fin I → Bool} {a : Dual I} (h : Holds x a P) (e : P ↔ Q) :
    Holds x a Q := ⟨h.1.trans e,h.2.trans (not_congr e)⟩

lemma holds_true {I} (x : Fin I → Bool) : Holds x (dConst true) True := by
  simp [Holds,dConst]

lemma holds_false {I} (x : Fin I → Bool) : Holds x (dConst false) False := by
  simp [Holds,dConst]

lemma holds_flip {I P} {x : Fin I → Bool} {a : Dual I} (h : Holds x a P) : Holds x (dFlip a) (¬P) := by
  classical
  exact ⟨h.2,h.1.trans not_not.symm⟩

lemma holds_and {I P Q} {x : Fin I → Bool} {a b : Dual I} (ha : Holds x a P) (hb : Holds x b Q) :
    Holds x (dAnd a b) (P ∧ Q) := by
  classical
  simp only [Holds,dAnd,Bool.and_eq_true,Bool.or_eq_true,ha.1,ha.2,hb.1,hb.2]
  tauto

lemma holds_or {I P Q} {x : Fin I → Bool} {a b : Dual I} (ha : Holds x a P) (hb : Holds x b Q) :
    Holds x (dOr a b) (P ∨ Q) := by
  classical
  simp only [Holds,dOr,Bool.and_eq_true,Bool.or_eq_true,ha.1,ha.2,hb.1,hb.2]
  tauto

lemma holds_any {I} {α : Type} {x : Fin I → Bool} {f : α → Dual I} {P : α → Prop}
    (h : ∀ i, Holds x (f i) (P i)) : Holds x (dAny f) (∃ i, P i) := by
  classical
  simp only [Holds,dAny,decide_eq_true_eq]
  exact ⟨exists_congr (fun i => (h i).1), (forall_congr' (fun i => (h i).2)).trans not_exists.symm⟩

namespace Bank

def HasDual {I} (B : Bank I) (d : ℕ) (a : Dual I) := B.Has d a.1 ∧ B.Has d a.2

lemma HasDual.raise {I d e} {B : Bank I} {a : Dual I} (h : B.HasDual d a) (le : d≤e) :
    B.HasDual e a := ⟨h.1.raise le,h.2.raise le⟩

lemma HasDual.lift {I d} {B D : Bank I} {a : Dual I} (h : B.HasDual d a) (e : B.Ext D) :
    D.HasDual d a := ⟨e h.1,e h.2⟩

lemma HasDual.flip {I d} {B : Bank I} {a : Dual I} (h : B.HasDual d a) :
    B.HasDual d (dFlip a) := ⟨h.2,h.1⟩

lemma dualConst {I} (B : Bank I) : B.Grow 2 (fun F => F.HasDual 1 (dConst false)) := by
  obtain ⟨D,e,c,h⟩ := B.const false
  obtain ⟨F,e',c',h'⟩ := D.const true
  exact ⟨F,fun z => e' (e z),by omega,⟨e' h,h'⟩⟩

lemma dualAnd {I d} {B : Bank I} {a b : Dual I} (ha : B.HasDual d a) (hb : B.HasDual d b) :
    B.Grow 2 (fun F => F.HasDual (d+1) (dAnd a b)) := by
  obtain ⟨D,e,c,h⟩ := Bank.meet ha.1 hb.1
  obtain ⟨F,e',c',h'⟩ := Bank.join (e ha.2) (e hb.2)
  exact ⟨F,fun z => e' (e z),by omega,⟨e' h,h'⟩⟩

lemma dualOr {I d} {B : Bank I} {a b : Dual I} (ha : B.HasDual d a) (hb : B.HasDual d b) :
    B.Grow 2 (fun F => F.HasDual (d+1) (dOr a b)) := by
  refine (dualAnd ha.flip hb.flip).weaken (by rfl) (fun F h => ?_)
  exact h.flip

lemma collectType {I} (B : Bank I) (α : Type) [Fintype α] (cost : ℕ) (P : α → Bank I → Prop)
    (mono : ∀ {B D : Bank I}, B.Ext D → ∀ i,P i B → P i D)
    (emit : ∀ D : Bank I, B.Ext D → ∀ i, D.Grow cost (P i)) :
    B.Grow (Fintype.card α*cost) (fun D => ∀ i, P i D) := by
  classical
  simpa using B.collectList (Finset.univ : Finset α).toList cost P mono (fun D e i _ => emit D e i)

private def left {h} (i : Fin (2^h)) : Fin (2^(h+1)) :=
  ⟨i.val, by rw [pow_succ]; omega⟩

private def right {h} (i : Fin (2^h)) : Fin (2^(h+1)) :=
  ⟨2^h+i.val, by rw [pow_succ]; omega⟩

private lemma covered {h} (i : Fin (2^(h+1))) :
    (∃ j, left j=i) ∨ (∃ j, right j=i) := by
  by_cases hi : i.val<2^h
  · exact Or.inl ⟨⟨i.val,hi⟩,Fin.ext rfl⟩
  · have lt : i.val < 2^h * 2 := i.isLt.trans_eq (pow_succ 2 h)
    refine Or.inr ⟨⟨i.val-2^h,by omega⟩,Fin.ext ?_⟩
    change 2^h+(i.val-2^h)=i.val
    omega

private lemma split_any {I h} (f : Fin (2^(h+1)) → Dual I) :
    dOr (dAny (fun i => f (left i))) (dAny (fun i => f (right i))) = dAny f := by
  apply Prod.ext
  · funext x
    apply Bool.eq_iff_iff.mpr
    simp only [dOr,dAny,Bool.or_eq_true,decide_eq_true_eq]
    constructor
    · rintro (⟨i,hi⟩|⟨i,hi⟩) <;> exact ⟨_,hi⟩
    · rintro ⟨i,hi⟩
      rcases covered i with ⟨j,rfl⟩|⟨j,rfl⟩
      · exact Or.inl ⟨j,hi⟩
      · exact Or.inr ⟨j,hi⟩
  · funext x
    apply Bool.eq_iff_iff.mpr
    simp only [dOr,dAny,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · intro both i
      rcases covered i with ⟨j,rfl⟩|⟨j,rfl⟩
      · exact both.1 j
      · exact both.2 j
    · intro all
      exact ⟨fun i => all (left i),fun i => all (right i)⟩

lemma anyPower {I h d} (B : Bank I) (f : Fin (2^h) → Dual I)
    (hf : ∀ i, B.HasDual d (f i)) :
    B.Grow (2*(2^h-1)) (fun E => E.HasDual (d+h) (dAny f)) := by
  induction h generalizing B with
  | zero =>
    have he : dAny f = f ⟨0,by decide⟩ := by
      apply Prod.ext
      · funext x
        apply Bool.eq_iff_iff.mpr
        simp [dAny,Fin.exists_fin_one]
      · funext x
        apply Bool.eq_iff_iff.mpr
        simp [dAny,Fin.forall_fin_one]
    simpa [he] using Bank.Grow.pure B (hf ⟨0,by decide⟩)
  | succ h ih =>
    obtain ⟨L,extL,cL,hl⟩ := ih B (fun i => f (left i)) (fun i => hf _)
    obtain ⟨R,extR,cR,hr⟩ := ih L (fun i => f (right i)) (fun i => (hf _).lift extL)
    obtain ⟨F,extF,cF,hf'⟩ := dualOr (hl.lift extR) hr
    have hpow : 0<2^h := by positivity
    refine ⟨F,fun h => extF (extR (extL h)),?_,?_⟩
    · rw [pow_succ]; omega
    · simpa only [Nat.add_assoc,split_any] using hf'

private noncomputable def pad {I} {α : Type} [Fintype α] (f : α → Dual I)
    (i : Fin (2^(Nat.log2 (Fintype.card α)+1))) : Dual I :=
  if h : i.val<Fintype.card α then f ((Fintype.equivFin α).symm ⟨i.val,h⟩) else dConst false

private lemma pad_spec {I} {α : Type} [Fintype α] (f : α → Dual I) : dAny (pad f) = dAny f := by
  classical
  have all (i) : (∃ a, pad f i=f a) ∨ pad f i=dConst false := by
    unfold pad
    split
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr rfl
  have every (a : α) : ∃ i, pad f i=f a := by
    let j := Fintype.equivFin α a
    let i : Fin (2^(Nat.log2 (Fintype.card α)+1)) := ⟨j.val,j.isLt.trans Nat.lt_log2_self⟩
    refine ⟨i,?_⟩
    have hi : i.val<Fintype.card α := j.isLt
    rw [pad,dite_eq_left hi]
    change f ((Fintype.equivFin α).symm j)=f a
    simp only [j, Equiv.symm_apply_apply]
  apply Prod.ext
  · funext x
    apply Bool.eq_iff_iff.mpr
    simp only [dAny,decide_eq_true_eq]
    constructor
    · rintro ⟨i,hi⟩
      rcases all i with ⟨a,ha⟩|hf
      · exact ⟨a,ha ▸ hi⟩
      · simp [hf,dConst] at hi
    · rintro ⟨a,ha⟩
      obtain ⟨i,hi⟩ := every a
      exact ⟨i,hi.symm ▸ ha⟩
  · funext x
    apply Bool.eq_iff_iff.mpr
    simp only [dAny,decide_eq_true_eq]
    constructor
    · intro h a
      obtain ⟨i,hi⟩ := every a
      exact hi ▸ h i
    · intro h i
      rcases all i with ⟨a,ha⟩|hf
      · exact ha.symm ▸ h a
      · simp [hf,dConst]

lemma dualAny {I d} {α : Type} [Fintype α] [Nonempty α] (B : Bank I) (f : α → Dual I)
    (falseRail : B.HasDual d (dConst false)) (hf : ∀ i, B.HasDual d (f i)) :
    B.Grow (4*Fintype.card α)
      (fun E => E.HasDual (d+(Nat.log2 (Fintype.card α)+1)) (dAny f)) := by
  classical
  have hpad (i) : B.HasDual d (pad f i) := by unfold pad; split; exacts [hf _,falseRail]
  have p := Nat.log2_self_le (Nat.ne_of_gt (Fintype.card_pos (α:=α)))
  exact (anyPower B (pad f) hpad).weaken (by rw [pow_succ]; omega)
    (fun E h => by simpa only [pad_spec] using h)

end Bank

inductive Expr (α : Type) where
  | atom (a : α)
  | and (l r : Expr α)
  | or (l r : Expr α)

namespace Expr

def depth {α} : Expr α → ℕ
  | .atom _ => 0
  | .and l r | .or l r => max l.depth r.depth + 1

def size {α} : Expr α → ℕ
  | .atom _ => 0
  | .and l r | .or l r => l.size + r.size + 1

def dualEval {I α} (inlet : α → Dual I) : Expr α → Dual I
  | .atom a => inlet a
  | .and l r => dAnd (l.dualEval inlet) (r.dualEval inlet)
  | .or l r => dOr (l.dualEval inlet) (r.dualEval inlet)

def relEval {α} (inlet : α → Prop) : Expr α → Prop
  | .atom a => inlet a
  | .and l r => l.relEval inlet ∧ r.relEval inlet
  | .or l r => l.relEval inlet ∨ r.relEval inlet

lemma eval_holds {I α} {x : Fin I → Bool} {f : α → Dual I} {P : α → Prop}
    (h : ∀ a, Holds x (f a) (P a)) (t : Expr α) :
    Holds x (t.dualEval f) (t.relEval P) := by
  induction t with
  | atom a => exact h a
  | and l r hl hr => exact holds_and hl hr
  | or l r hl hr => exact holds_or hl hr

lemma grow {I α d} (B : Bank I) (f : α → Dual I) (hf : ∀ a, B.HasDual d (f a)) (t : Expr α) :
    B.Grow (2*t.size) (fun E => E.HasDual (d+t.depth) (t.dualEval f)) := by
  induction t generalizing B with
  | atom a => simpa [size,depth,dualEval] using Bank.Grow.pure B (hf a)
  | and l r il ir =>
    obtain ⟨L,eL,cL,hl⟩ := il B hf
    obtain ⟨R,eR,cR,hr⟩ := ir L (fun a => (hf a).lift eL)
    have hl' := (hl.lift eR).raise (Nat.add_le_add_left (le_max_left l.depth r.depth) d)
    have hr' := hr.raise (Nat.add_le_add_left (le_max_right l.depth r.depth) d)
    obtain ⟨F,eF,cF,h⟩ := Bank.dualAnd hl' hr'
    exact ⟨F,fun h => eF (eR (eL h)),by simp only [size]; omega,
      by simpa only [depth,dualEval,Nat.add_assoc] using h⟩
  | or l r il ir =>
    obtain ⟨L,eL,cL,hl⟩ := il B hf
    obtain ⟨R,eR,cR,hr⟩ := ir L (fun a => (hf a).lift eL)
    have hl' := (hl.lift eR).raise (Nat.add_le_add_left (le_max_left l.depth r.depth) d)
    have hr' := hr.raise (Nat.add_le_add_left (le_max_right l.depth r.depth) d)
    obtain ⟨F,eF,cF,h⟩ := Bank.dualOr hl' hr'
    exact ⟨F,fun h => eF (eR (eL h)),by simp only [size]; omega,
      by simpa only [depth,dualEval,Nat.add_assoc] using h⟩

end Expr
end Proof2534

namespace Proof2534

open PEqualNP.Outside.L_lib_2534

abbrev Input (n : ℕ) := 2*(n*n)
abbrev Atom (n : ℕ) := Fin 2 × Pair n
abbrev Triple (n : ℕ) := Fin n × (Fin n × Fin n)

def address {n} (a : Atom n) : Fin (Input n) :=
  finProdFinEquiv (a.1,finProdFinEquiv a.2)

def encode {n} (w : Perms n) (i : Fin (Input n)) : Bool :=
  let (j,k) := (finProdFinEquiv (m:=2) (n:=n*n)).symm i
  let (x,y) := (finProdFinEquiv (m:=n) (n:=n)).symm k
  decide (w j x=y)

lemma encode_address {n} (w : Perms n) (a : Atom n) :
    encode w (address a)=decide (w a.1 a.2.1=a.2.2) := by
  simp [encode,address]

def bits {n} (w : Perms n) :=
  (List.ofFn (fun j : Fin 2 => (List.ofFn
    (fun x : Fin n => List.ofFn (fun y : Fin n => decide (w j x=y)))).flatten)).flatten

lemma encode_bits {n} (w : Perms n) : List.ofFn (encode w)=bits w := by
  unfold bits
  rw [List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext j
  rw [List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext x
  apply congrArg List.ofFn
  funext y
  rw [←encode_address w (j,x,y)]
  congr 1
  apply Fin.ext
  simp [address, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

def raw {n} (a : Atom n) : BitFn (Input n) := fun x => x (address a)

def alternate {n} (a : Atom n) (t : S n) : Dual (Input n) :=
  if t=a.2.2 then dConst false else (raw (a.1,a.2.1,t),fun _ => true)

noncomputable def literal {n} (a : Atom n) : Dual (Input n) :=
  (raw a,(dAny (alternate a)).1)

lemma literal_holds {n} (w : Perms n) (a : Atom n) :
    Holds (encode w) (literal a) (w a.1 a.2.1=a.2.2) := by
  classical
  have choice (t : S n) : (alternate a t).1 (encode w)=true ↔ t≠a.2.2 ∧ w a.1 a.2.1=t := by
    by_cases h : t=a.2.2 <;> simp [alternate,h,dConst,raw,encode_address]
  constructor
  · simp [literal,raw,encode_address]
  · simp only [literal,dAny,decide_eq_true_eq]
    rw [exists_congr choice]
    exact ⟨fun ⟨t,ne,eq⟩ e => ne (eq.symm.trans e),fun ne => ⟨_,ne,rfl⟩⟩

def moveExpr {n} (j : Fin 2) (a b : Pair n) : Expr (Atom n) :=
  .or (.and (.atom (j,a.1,b.1)) (.atom (j,a.2,b.2)))
      (.and (.atom (j,b.1,a.1)) (.atom (j,b.2,a.2)))

def adjacentExpr {n} (a b : Pair n) : Expr (Atom n) :=
  .or (moveExpr 0 a b) (moveExpr 1 a b)

noncomputable def edge {n} (a b : Pair n) : Dual (Input n) :=
  if a=b then dConst true else (adjacentExpr a b).dualEval literal

lemma edge_holds {n} (w : Perms n) (a b : Pair n) :
    Holds (encode w) (edge a b) (PairBase w a b) := by
  classical
  by_cases h : a=b
  · rw [edge,ite_eq_left h]
    exact holds_congr (holds_true _) (by simp [PairBase,h])
  · rw [edge,ite_eq_right h]
    apply holds_congr (Expr.eval_holds (literal_holds w) (adjacentExpr a b))
    simp only [PairBase,h, false_or, PairStep, Fin.exists_fin_two, adjacentExpr,moveExpr,Expr.relEval]

noncomputable def power {n} : ℕ → Pair n → Pair n → Dual (Input n)
  | 0, a, b => edge a b
  | k+1, a, b => dAny (fun t : Pair n => dAnd (power k a t) (power k t b))

lemma power_holds {n} (w : Perms n) (k : ℕ) (a b : Pair n) :
    Holds (encode w) (power k a b) (Reach.squares (PairBase w) k a b) := by
  induction k generalizing a b with
  | zero => exact edge_holds w a b
  | succ k ih => exact holds_any (fun t => holds_and (ih a t) (ih t b))

lemma power_orbit {n} (w : Perms n) {k : ℕ} (limit : Fintype.card (Pair n) ≤ 2^k) (a b : Pair n) :
    Holds (encode w) (power k a b) (Orbit w a b) :=
  holds_congr (power_holds w k a b) (Reach.squares_iff _ (pairBase_refl w)
    (fun {x y} h => pairBase_symmetric w x y h) limit a b)

noncomputable def badRow {n} (k : ℕ) (root y : S n) (t : Triple n) : Dual (Input n) :=
  if t.2.1=t.2.2 then dConst false else
    dAnd (power k (root,y) (t.1,t.2.1)) (power k (root,y) (t.1,t.2.2))

noncomputable def goodRoot {n} (k : ℕ) (root y : S n) : Dual (Input n) :=
  dFlip (dAny (badRow k root y))

noncomputable def result {n} (k : ℕ) (root y u v : S n) : Dual (Input n) :=
  dAnd (power k (root,y) (u,v)) (goodRoot k root y)

lemma bad_holds {n} (w : Perms n) {k : ℕ} (limit : Fintype.card (Pair n) ≤ 2^k)
    (root y : S n) (t : Triple n) :
    Holds (encode w) (badRow k root y t)
      (t.2.1≠t.2.2 ∧ Orbit w (root,y) (t.1,t.2.1) ∧ Orbit w (root,y) (t.1,t.2.2)) := by
  classical
  by_cases h : t.2.1=t.2.2
  · rw [badRow,ite_eq_left h]
    exact holds_congr (holds_false _) (by simp [h])
  · rw [badRow,ite_eq_right h]
    refine holds_congr (holds_and (power_orbit w limit _ _) (power_orbit w limit _ _)) ?_
    simp [h]

lemma good_holds {n} (w : Perms n) {k : ℕ} (limit : Fintype.card (Pair n) ≤ 2^k) (root y : S n) :
    Holds (encode w) (goodRoot k root y) (Functional w root y) := by
  classical
  apply holds_congr (holds_flip (holds_any (bad_holds w limit root y)))
  constructor
  · intro no u v v' one two
    by_contra ne
    exact no ⟨(u,v,v'),ne,one,two⟩
  · rintro f ⟨⟨u,v,v'⟩,ne,one,two⟩
    exact ne (f u v v' one two)

lemma result_holds {n} (w : Perms n) (tr : Transitive w) {k : ℕ} (limit : Fintype.card (Pair n) ≤ 2^k)
    (root y u v : S n) :
    Holds (encode w) (result k root y u v)
      (∃ g : Equiv.Perm (S n), Commutes w g ∧ g root=y ∧ g u=v) :=
  holds_congr (holds_and (power_orbit w limit _ _) (good_holds w limit _ _)) (orbit_automorphism tr root y u v)

end Proof2534

namespace Proof2534

lemma growLiterals {n d} [Nonempty (Fin n)] (B : Bank (Input n))
    (input : (Bank.empty (Input n)).Ext B) (zero : B.HasDual 1 (dConst false))
    (width : Nat.log2 n+1≤d) :
    B.Grow (8*n^3) (fun F => ∀ a, F.HasDual (1+d) (literal a)) := by
  let P (a : Atom n) (F : Bank (Input n)) := F.HasDual (1+d) (literal a)
  have all := B.collectType (Atom n) (4*n) P (fun e _ h => h.lift e) (by
    intro D e a
    have df := zero.lift e
    have alt (t : Fin n) : D.HasDual 1 (alternate a t) := by
      by_cases q : t=a.2.2
      · simpa only [alternate,ite_eq_left q] using df
      · rw [alternate,ite_eq_right q]
        exact ⟨(e (input (Bank.input _))).raise (by decide),df.2⟩
    obtain ⟨F,ext,c,h⟩ := D.dualAny (alternate a) df alt
    refine ⟨F,ext,by simpa only [Fintype.card_fin] using c,?_⟩
    exact ⟨(ext (e (input (Bank.input _)))).raise (by omega),
      h.1.raise (by simpa only [Fintype.card_fin] using Nat.add_le_add_left width 1)⟩)
  refine all.weaken (le_of_eq ?_) (fun D h => h)
  simp [Fintype.card_prod]
  ring

lemma growEdges {n d} (B : Bank (Input n))
    (zero : B.HasDual d (dConst false)) (lit : ∀ a, B.HasDual d (literal a)) :
    B.Grow (14*n^4) (fun F => ∀ a b, F.HasDual (d+3) (edge a b)) := by
  let P (t : Pair n × Pair n) (F : Bank (Input n)) := F.HasDual (d+3) (edge t.1 t.2)
  have all := B.collectType (Pair n × Pair n) 14 P (fun e _ h => h.lift e) (by
    intro D e t
    change D.Grow 14 (fun F => F.HasDual (d+3) (edge t.1 t.2))
    by_cases h : t.1=t.2
    · rw [edge,ite_eq_left h]
      exact (Bank.Grow.pure D ((zero.lift e).flip.raise (by omega))).weaken (by decide) (fun _ q => q)
    · rw [edge,ite_eq_right h]
      exact Expr.grow D literal (fun a => (lit a).lift e) (adjacentExpr t.1 t.2))
  refine all.weaken (le_of_eq ?_) (fun _ h a b => h (a,b))
  simp [Fintype.card_prod]
  ring

lemma growSquare {n d k q} [Nonempty (Fin n)] (B : Bank (Input n))
    (zero : B.HasDual d (dConst false)) (mat : ∀ a b, B.HasDual d (power k a b))
    (width : Nat.log2 (n^2)+1≤q) :
    B.Grow (6*n^6) (fun F => ∀ a b, F.HasDual (d+(q+1)) (power (k+1) a b)) := by
  let P (t : Pair n × Pair n) (F : Bank (Input n)) :=
    F.HasDual (d+(q+1)) (power (k+1) t.1 t.2)
  have card : Fintype.card (Pair n) = n^2 := by simp [Fintype.card_prod,pow_two]
  have all := B.collectType (Pair n × Pair n) (6*n^2) P (fun e _ h => h.lift e) (by
    intro D e t
    let term (z : Pair n) := dAnd (power k t.1 z) (power k z t.2)
    have parts := D.collectType (Pair n) 2 (fun z F => F.HasDual (d+1) (term z))
      (fun f _ h => h.lift f) (fun F f z =>
        Bank.dualAnd ((mat t.1 z).lift e |>.lift f) ((mat z t.2).lift e |>.lift f))
    obtain ⟨G,eG,cG,hG⟩ := parts
    have const := ((zero.lift e).lift eG).raise (Nat.le_succ d)
    obtain ⟨F,eF,cF,hF⟩ := G.dualAny term const hG
    refine ⟨F,fun h => eF (eG h),?_,?_⟩
    · rw [card] at cG cF
      omega
    · have le : d+1+(Nat.log2 (Fintype.card (Pair n))+1) ≤ d+(q+1) := by rw [card]; omega
      exact hF.raise le)
  refine all.weaken (le_of_eq ?_) (fun _ h a b => h (a,b))
  simp only [Fintype.card_prod,card]
  ring

lemma growPowers {n d q} [Nonempty (Fin n)] (B : Bank (Input n))
    (zero : B.HasDual d (dConst false)) (edges : ∀ a b, B.HasDual d (edge a b))
    (width : Nat.log2 (n^2)+1≤q) (steps : ℕ) :
    B.Grow (steps*(6*n^6)) (fun F => ∀ a b, F.HasDual (d+steps*(q+1)) (power steps a b)) := by
  induction steps with
  | zero =>
    simpa only [Nat.zero_mul,Nat.add_zero,power] using Bank.Grow.pure B edges
  | succ k ih =>
    obtain ⟨D,e,c,mat⟩ := ih
    have df := (zero.lift e).raise (show d≤d+k*(q+1) by omega)
    obtain ⟨F,eF,cF,hF⟩ := growSquare D df mat width
    refine ⟨F,fun h => eF (e h),?_,?_⟩
    · rw [Nat.succ_mul]; omega
    · intro a b
      simpa only [Nat.succ_mul,Nat.add_assoc] using hF a b

lemma growGood {n d k q} [Nonempty (Fin n)] (root : S n) (B : Bank (Input n))
    (zero : B.HasDual d (dConst false)) (mat : ∀ a b, B.HasDual d (power k a b))
    (width : Nat.log2 (n^3)+1≤q) :
    B.Grow (6*n^4) (fun F => ∀ y, F.HasDual (d+1+q) (goodRoot k root y)) := by
  let P (y : S n) (F : Bank (Input n)) := F.HasDual (d+1+q) (goodRoot k root y)
  have card : Fintype.card (Triple n) = n^3 := by simp [Fintype.card_prod,pow_succ,Nat.mul_comm]
  have all := B.collectType (S n) (6*n^3) P (fun e _ h => h.lift e) (by
    intro D e y
    have parts := D.collectType (Triple n) 2 (fun t F => F.HasDual (d+1) (badRow k root y t))
      (fun f _ h => h.lift f) (by
        intro F f t
        by_cases h : t.2.1=t.2.2
        · rw [badRow,ite_eq_left h]
          exact (Bank.Grow.pure F (((zero.lift e).lift f).raise (Nat.le_succ d))).weaken
            (by decide) (fun _ hr => hr)
        · rw [badRow,ite_eq_right h]
          exact Bank.dualAnd ((mat (root,y) (t.1,t.2.1)).lift e |>.lift f)
            ((mat (root,y) (t.1,t.2.2)).lift e |>.lift f))
    obtain ⟨G,eG,cG,hG⟩ := parts
    have const := ((zero.lift e).lift eG).raise (Nat.le_succ d)
    obtain ⟨F,eF,cF,hF⟩ := G.dualAny (badRow k root y) const hG
    refine ⟨F,fun h => eF (eG h),?_,?_⟩
    · rw [card] at cG cF
      omega
    · have le : d+1+(Nat.log2 (Fintype.card (Triple n))+1) ≤ d+1+q := by rw [card]; omega
      exact hF.flip.raise le)
  refine all.weaken (le_of_eq ?_) (fun D h => h)
  simp only [Fintype.card_fin]
  ring

lemma growOutputs {n d e k} (root : S n) (B : Bank (Input n))
    (mat : ∀ a b, B.HasDual d (power k a b)) (good : ∀ y, B.HasDual e (goodRoot k root y))
    (bound : d≤e) :
    B.Grow (n^3) (fun F => ∀ y u v, F.Has (e+1) (result k root y u v).1) := by
  let P (t : Triple n) (F : Bank (Input n)) := F.Has (e+1) (result k root t.1 t.2.1 t.2.2).1
  have all := B.collectType (Triple n) 1 P (fun f _ h => f h) (by
    intro D f t
    exact Bank.meet ((f (mat (root,t.1) t.2).1).raise bound) (f (good t.1).1))
  refine all.weaken (le_of_eq ?_) (fun _ h y u v => h (y,u,v))
  simp [Fintype.card_prod,pow_succ,Nat.mul_comm]

end Proof2534

end PEqualNP.Outside.L_lib_2534

open PEqualNP.Outside.L_lib_2534

theorem PEqualNP.Outside.L_lib_2534 : (∀ (n : Nat) (root : Fin n),
  let S := Fin n
  let P := Fin 2 → Equiv.Perm S
  let bits := fun w : P => (List.ofFn (fun j : Fin 2 =>
    (List.ofFn (fun x : S => List.ofFn (fun y : S => decide (w j x = y)))).flatten)).flatten
  let trans := fun w : P => ∀ x y, Relation.ReflTransGen
    (fun u v => ∃ j, w j u = v ∨ w j v = u) x y
  let comm := fun (w : P) (g : Equiv.Perm S) => ∀ j x, g (w j x) = w j (g x)
  ∃ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : S → S → S → Nat),
    PEqualNP.NotPremium.MonoBasis2 gates ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*n*n) ⟨gates, 0⟩ ∧
    gates.length ≤ 100*(n+1)^7 ∧
    (∀ y u v, out y u v < 2*n*n + gates.length ∧
      (PEqualNP.CircuitLowerBounds.Circuit.depth ⟨gates, out y u v⟩ (2*n*n))
        ≤ 32*(Nat.log2 (n+1)+1)^2) ∧
    ∀ w : P, trans w → ∀ y u v,
      (PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out y u v⟩ (bits w) = true ↔
        ∃ g : Equiv.Perm S, comm w g ∧ g root = y ∧ g u = v)) := by
  intro n root S P bits trans comm
  classical
  open Proof2534 PEqualNP.CircuitLowerBounds PEqualNP.Outside.L_lib_2534 in
  exact by
    let _ : Nonempty (Fin n) := ⟨root⟩
    have pos : 0<n := Nat.zero_lt_of_lt root.isLt
    let q := 2*Budgets.H n
    let d₁ := 1+Budgets.H n+3
    let d₂ := d₁+q*(q+1)
    let d₃ := d₂+1+3*Budgets.H n
    have width₁ : Nat.log2 n+1≤Budgets.H n := by
      simpa using Budgets.finiteLog n 1 pos (by decide)
    have width₂ : Nat.log2 (n^2)+1≤q := Budgets.finiteLog n 2 pos (by decide)
    have width₃ : Nat.log2 (n^3)+1≤3*Budgets.H n := Budgets.finiteLog n 3 pos (by decide)
    let start := Bank.empty (Input n)
    obtain ⟨B₁,e₁,c₁,h₁⟩ := Bank.dualConst start
    obtain ⟨B₂,e₂,c₂,lits⟩ := growLiterals B₁ e₁ h₁ width₁
    have z₂ := (h₁.lift e₂).raise (show 1≤1+Budgets.H n by omega)
    obtain ⟨B₃,e₃,c₃,edges⟩ := growEdges B₂ z₂ lits
    have z₃ : B₃.HasDual d₁ (dConst false) :=
      (z₂.lift e₃).raise (show 1+Budgets.H n≤d₁ by dsimp [d₁]; omega)
    obtain ⟨B₄,e₄,c₄,mat⟩ := growPowers B₃ z₃ edges width₂ q
    have z₄ : B₄.HasDual d₂ (dConst false) :=
      (z₃.lift e₄).raise (show d₁≤d₂ by dsimp [d₂]; omega)
    obtain ⟨B₅,e₅,c₅,good⟩ := growGood root B₄ z₄ mat width₃
    obtain ⟨B₆,_,c₆,outBank⟩ := growOutputs root B₅ (fun a b => (mat a b).lift e₅) good
      (show d₂≤d₃ by dsimp [d₃]; omega)
    let out (y u v : Fin n) := Classical.choose (outBank y u v)
    have spec (y u v : Fin n) :
        out y u v < Input n + B₆.gates.length ∧ B₆.dep (out y u v) ≤ d₃+1 ∧
        ∀ a, B₆.val (out y u v) a = (result q root y u v).1 a :=
      Classical.choose_spec (outBank y u v)
    have startSize : start.gates.length=0 := rfl
    have cost : B₆.gates.length ≤ 2+8*n^3+14*n^4+q*(6*n^6)+6*n^4+n^3 := by omega
    have mono : PEqualNP.NotPremium.MonoBasis2 B₆.gates := by
      simpa [PEqualNP.MetaComplexity.Monotone2,PEqualNP.NotPremium.MonoBasis2] using B₆.mono
    refine ⟨B₆.gates,out,mono,?_,cost.trans (Budgets.size n),?_,?_⟩
    · simpa only [Input,Nat.mul_assoc] using B₆.back
    · intro y u v
      obtain ⟨ok,dep,_⟩ := spec y u v
      exact ⟨by simpa only [Input,Nat.mul_assoc] using ok,
        by simpa only [Bank.dep,Input,Nat.mul_assoc,Budgets.H] using dep.trans (Budgets.depth n)⟩
    · intro w tr y u v
      change (⟨B₆.gates,out y u v⟩ : Circuit).eval (Proof2534.bits w) = true ↔
        ∃ g : Equiv.Perm (Fin n), Commutes w g ∧ g root=y ∧ g u=v
      rw [←encode_bits w]
      change B₆.val (out y u v) (encode w) = true ↔ _
      rw [(spec y u v).2.2]
      have limit : Fintype.card (Pair n) ≤ 2^q := by
        simpa only [Fintype.card_prod,Fintype.card_fin] using Budgets.pairs n
      exact (result_holds w tr limit root y u v).1
