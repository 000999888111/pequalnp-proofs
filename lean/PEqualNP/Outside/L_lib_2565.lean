import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2565_aux
namespace RootBank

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

open RootBank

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

end RootBank

open RootBank

theorem rootBankTheorem : (∀ (n : Nat) (root : Fin n),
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
  open Proof2534 PEqualNP.CircuitLowerBounds PEqualNP.Outside.L_lib_2565_aux.RootBank in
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
end PEqualNP.Outside.L_lib_2565_aux

namespace PEqualNP.Outside.L_lib_2565_aux

open Finset
open scoped Classical
noncomputable section

abbrev Pair (n : Nat) := Equiv.Perm (Fin n) × Equiv.Perm (Fin n)

abbrev isPiece {n : Nat} (w : Pair n) : Prop :=
  ∀ x y : Fin n, Relation.ReflTransGen
    (fun v z => w.1 v = z ∨ w.1 z = v ∨ w.2 v = z ∨ w.2 z = v) x y

def symSet {n : Nat} (w : Pair n) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun g : Equiv.Perm (Fin n) =>
    ∀ x, g (w.1 x) = w.1 (g x) ∧ g (w.2 x) = w.2 (g x))

abbrev abelSet {n : Nat} (F : Finset (Equiv.Perm (Fin n))) : Prop :=
  ∀ g ∈ F, ∀ h ∈ F, g * h = h * g

def torsionCard {n : Nat} (F : Finset (Equiv.Perm (Fin n))) (p e : Nat) : Nat :=
  (F.filter (fun g => g ^ (p ^ e) = 1)).card

def goodSet {n : Nat} (w z : Pair n) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun f : Equiv.Perm (Fin n) =>
    ∀ b ∈ symSet z, ∃ a ∈ symSet w, ∀ x, b (f x) = f (a x))

def orbitSet {n : Nat} (w z : Pair n) (f : Equiv.Perm (Fin n)) :
    Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun v : Equiv.Perm (Fin n) =>
    ∃ a ∈ symSet w, ∃ b ∈ symSet z, ∀ x, v (a x) = b (f x))

def countVal {n : Nat} (w z : Pair n) : Nat :=
  ((goodSet w z).image (orbitSet w z)).card

lemma perm_apply_inv {α : Type*} (a : Equiv.Perm α) (x : α) : a (a⁻¹ x) = x :=
  Equiv.apply_symm_apply a x

lemma perm_inv_apply {α : Type*} (a : Equiv.Perm α) (x : α) : a⁻¹ (a x) = x :=
  Equiv.symm_apply_apply a x

lemma one_mem_symSet {n : Nat} (w : Pair n) : (1 : Equiv.Perm (Fin n)) ∈ symSet w := by
  simp [symSet]

lemma mul_mem_symSet {n : Nat} {w : Pair n} {a b : Equiv.Perm (Fin n)}
    (ha : a ∈ symSet w) (hb : b ∈ symSet w) : a * b ∈ symSet w := by
  simp only [symSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
  intro x
  exact ⟨by simp [Equiv.Perm.mul_apply, (hb x).1, (ha _).1],
         by simp [Equiv.Perm.mul_apply, (hb x).2, (ha _).2]⟩

lemma inv_mem_symSet {n : Nat} {w : Pair n} {a : Equiv.Perm (Fin n)}
    (ha : a ∈ symSet w) : a⁻¹ ∈ symSet w := by
  simp only [symSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  intro x
  constructor
  · apply a.injective; rw [perm_apply_inv, (ha (a⁻¹ x)).1, perm_apply_inv]
  · apply a.injective; rw [perm_apply_inv, (ha (a⁻¹ x)).2, perm_apply_inv]

lemma sym_card_pos {n : Nat} (w : Pair n) : 0 < (symSet w).card :=
  Finset.card_pos.mpr ⟨1, one_mem_symSet w⟩

lemma sym_free_of_piece {n : Nat} {w : Pair n} (hw : isPiece w)
    {g : Equiv.Perm (Fin n)} (hg : g ∈ symSet w) {x0 : Fin n} (hfix : g x0 = x0) :
    g = 1 := by
  have hcomm := (Finset.mem_filter.mp hg).2
  refine Equiv.ext (fun y => ?_)
  change g y = y
  have hreach := hw x0 y
  induction hreach with
  | refl => exact hfix
  | tail _ hstep ih =>
    rcases hstep with h1 | h1 | h2 | h2
    · rw [← h1, (hcomm _).1, ih]
    · apply w.1.injective; rw [← (hcomm _).1, h1, ih]
    · rw [← h2, (hcomm _).2, ih]
    · apply w.2.injective; rw [← (hcomm _).2, h2, ih]

def symSubgroup {n : Nat} (w : Pair n) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := (symSet w : Set (Equiv.Perm (Fin n)))
  one_mem' := one_mem_symSet w
  mul_mem' ha hb := mul_mem_symSet ha hb
  inv_mem' ha := inv_mem_symSet ha

instance symSubgroupFintype {n : Nat} (w : Pair n) : Fintype (symSubgroup w) :=
  Finset.Subtype.fintype (symSet w)

lemma card_symSubgroup {n : Nat} (w : Pair n) :
    Fintype.card (symSubgroup w) = (symSet w).card := by
  change Fintype.card {g // g ∈ symSet w} = (symSet w).card
  exact Fintype.card_coe (symSet w)

lemma free_hom_orbit_decomp {n : Nat} {K : Type*} [Fintype K] [DecidableEq K] [Group K]
    (ρ : K →* Equiv.Perm (Fin n)) (hfree : ∀ g x, ρ g x = x → g = 1) :
    Fintype.card K ∣ n ∧
    ∃ e : Fin (n / Fintype.card K) × K ≃ Fin n,
      ∀ r g1 g2, ρ g1 (e (r, g2)) = e (r, g1 * g2) := by
  classical
  have hKpos : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨1⟩
  let orb : Fin n → Finset (Fin n) := fun k => (Finset.univ : Finset K).image (fun g => ρ g k)
  have horb_card : ∀ k : Fin n, (orb k).card = Fintype.card K := by
    intro k
    have hinj : Function.Injective (fun g : K => ρ g k) := by
      intro g1 g2 hEq
      dsimp only at hEq
      have hfix : ρ (g2⁻¹ * g1) k = k := by
        rw [map_mul, map_inv, Equiv.Perm.mul_apply, hEq, perm_inv_apply]
      have h12 : g2⁻¹ * g1 = 1 := hfree _ _ hfix
      have := congrArg (g2 * ·) h12
      simpa [← mul_assoc] using this
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have horb_self : ∀ k, k ∈ orb k := fun k =>
    Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, by simp⟩
  have horb_eq : ∀ k1 k2, k2 ∈ orb k1 → orb k2 = orb k1 := by
    intro k1 k2 hk2
    obtain ⟨g0, _, rfl⟩ := Finset.mem_image.mp hk2
    ext y
    simp only [orb, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨g, rfl⟩; exact ⟨g * g0, by simp [map_mul, Equiv.Perm.mul_apply]⟩
    · rintro ⟨g, rfl⟩; exact ⟨g * g0⁻¹, by simp [map_mul, Equiv.Perm.mul_apply]⟩
  let orbs : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).image orb
  have huniv_eq : (Finset.univ : Finset (Fin n)) = orbs.biUnion id := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_biUnion, id_eq, true_iff]
    exact ⟨orb k, Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩, horb_self k⟩
  have hpw : (orbs : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro O1 hO1 O2 hO2 hne
    simp only [Finset.mem_coe, orbs, Finset.mem_image, Finset.mem_univ, true_and] at hO1 hO2
    obtain ⟨k1, rfl⟩ := hO1
    obtain ⟨k2, rfl⟩ := hO2
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    exact hne ((horb_eq k1 y hy1).symm.trans (horb_eq k2 y hy2))
  have horbs_card : orbs.card * Fintype.card K = n := by
    calc orbs.card * Fintype.card K
        = ∑ O ∈ orbs, Fintype.card K := by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ O ∈ orbs, O.card := by
          refine Finset.sum_congr rfl (fun O hO => ?_)
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hO
          exact (horb_card k).symm
      _ = (orbs.biUnion id).card := (Finset.card_biUnion hpw).symm
      _ = n := by rw [← huniv_eq, Finset.card_univ, Fintype.card_fin]
  have hdvd : Fintype.card K ∣ n := ⟨orbs.card, by linarith⟩
  have hq : orbs.card = n / Fintype.card K := by
    have h1 := Nat.mul_div_cancel orbs.card hKpos
    rw [horbs_card] at h1
    exact h1.symm
  let idx : Fin (n / Fintype.card K) ≃ {O // O ∈ orbs} :=
    (Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hq]))
  have hrep : ∀ r : Fin (n / Fintype.card K), ∃ k : Fin n, orb k = (idx r).1 := fun r => by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (idx r).2
    exact ⟨k, hk⟩
  choose reps hrep_orb using hrep
  let eFun : Fin (n / Fintype.card K) × K → Fin n := fun p => ρ p.2 (reps p.1)
  have hbij : Function.Bijective eFun := by
    refine (Fintype.bijective_iff_injective_and_card eFun).mpr ⟨?_, ?_⟩
    · intro ⟨r1, g1⟩ ⟨r2, g2⟩ hEq
      have hm1 : ρ g1 (reps r1) ∈ orb (reps r1) :=
        Finset.mem_image.mpr ⟨g1, Finset.mem_univ g1, rfl⟩
      have hm2 : ρ g2 (reps r2) ∈ orb (reps r2) :=
        Finset.mem_image.mpr ⟨g2, Finset.mem_univ g2, rfl⟩
      have horbeq : orb (reps r1) = orb (reps r2) := by
        have h1 := horb_eq (reps r1) _ hm1
        have h2 := horb_eq (reps r2) _ hm2
        rw [show ρ g1 (reps r1) = ρ g2 (reps r2) from hEq] at h1
        exact h1.symm.trans h2
      rw [hrep_orb, hrep_orb] at horbeq
      have hr : r1 = r2 := idx.injective (Subtype.ext horbeq)
      subst hr
      have hfix : ρ (g2⁻¹ * g1) (reps r1) = reps r1 := by
        rw [map_mul, map_inv, Equiv.Perm.mul_apply, show ρ g1 (reps r1) = ρ g2 (reps r1) from hEq, perm_inv_apply]
      have h12 : g2⁻¹ * g1 = 1 := hfree _ _ hfix
      have hg : g1 = g2 := by
        have := congrArg (g2 * ·) h12
        simpa [← mul_assoc] using this
      exact Prod.ext rfl hg
    · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.div_mul_cancel hdvd]
  refine ⟨hdvd, Equiv.ofBijective eFun hbij, ?_⟩
  intro r g1 g2
  change ρ g1 (ρ g2 (reps r)) = ρ (g1 * g2) (reps r)
  rw [map_mul, Equiv.Perm.mul_apply]

lemma card_equivariant_perms {q : Nat} {K : Type*} [Fintype K] [DecidableEq K] [Group K] :
    ((Finset.univ : Finset (Equiv.Perm (Fin q × K))).filter
      (fun τ => ∀ (b : K) (r : Fin q) (g : K),
        τ (r, b * g) = ((τ (r, g)).1, b * (τ (r, g)).2))).card =
    Fintype.card K ^ q * q.factorial := by
  classical
  have hRHS : Fintype.card K ^ q * q.factorial =
      (Finset.univ : Finset (Equiv.Perm (Fin q) × (Fin q → K))).card := by
    simp [Fintype.card_perm, Fintype.card_fin, mul_comm]
  rw [hRHS]
  refine Finset.card_bij
    (fun τ hτ =>
      let πFun : Fin q → Fin q := fun r => (τ (r, 1)).1
      let hπ : Function.Bijective πFun := by
        refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
        intro r1 r2 h12
        have heq := (Finset.mem_filter.mp hτ).2 ((τ (r2, 1)).2 * (τ (r1, 1)).2⁻¹) r1 1
        rw [mul_one] at heq
        have hEq2 : τ (r1, (τ (r2, 1)).2 * (τ (r1, 1)).2⁻¹) = τ (r2, 1) := by
          rw [heq]
          apply Prod.ext
          · exact h12
          · group
        exact congrArg Prod.fst (τ.injective hEq2)
      (Equiv.ofBijective πFun hπ, fun r => (τ (r, 1)).2))
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro τ1 hτ1 τ2 hτ2 hEq
    have h1 : ∀ r, (τ1 (r, 1)).1 = (τ2 (r, 1)).1 := fun r =>
      congrArg (fun p : Equiv.Perm (Fin q) × (Fin q → K) => p.1 r) hEq
    have h2 : ∀ r, (τ1 (r, 1)).2 = (τ2 (r, 1)).2 := fun r =>
      congrArg (fun p : Equiv.Perm (Fin q) × (Fin q → K) => p.2 r) hEq
    refine Equiv.ext (fun ⟨r, g⟩ => ?_)
    have ht1 := (Finset.mem_filter.mp hτ1).2 g r 1
    have ht2 := (Finset.mem_filter.mp hτ2).2 g r 1
    rw [mul_one] at ht1 ht2
    rw [ht1, ht2, h1 r, h2 r]
  · intro ⟨π, c⟩ _
    let τ : Equiv.Perm (Fin q × K) :=
      { toFun := fun p => (π p.1, p.2 * c p.1)
        invFun := fun p => (π.symm p.1, p.2 * (c (π.symm p.1))⁻¹)
        left_inv := fun ⟨r, g⟩ => Prod.ext (π.symm_apply_apply r) (by simp [mul_assoc])
        right_inv := fun ⟨r, g⟩ => Prod.ext (π.apply_symm_apply r) (by simp [mul_assoc]) }
    refine ⟨τ, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro b r g
      exact Prod.ext rfl (mul_assoc b g (c r))
    · refine Prod.ext (Equiv.ext (fun r => rfl)) (funext (fun r => by simp [τ]))

def mulEmb {n : Nat} (w z : Pair n) : Finset (symSubgroup z → symSubgroup w) :=
  Finset.univ.filter (fun φ => Function.Injective φ ∧ ∀ x y, φ (x * y) = φ x * φ y)

lemma mem_mulEmb {n : Nat} {w z : Pair n} {φ : symSubgroup z → symSubgroup w} :
    φ ∈ mulEmb w z ↔ Function.Injective φ ∧ ∀ x y, φ (x * y) = φ x * φ y := by
  simp [mulEmb]

lemma countVal_mul_card_abel {n : Nat} {w z : Pair n}
    (hw : isPiece w) (hz : isPiece z) (habelA : abelSet (symSet w)) :
    countVal w z * (symSet w).card =
      (mulEmb w z).card * (symSet z).card ^ (n / (symSet z).card) * (n / (symSet z).card).factorial := by
  classical
  have horb_coset : ∀ f ∈ goodSet w z, orbitSet w z f = (symSet w).image (fun a => f * a) := by
    intro f hf
    have hfb := (Finset.mem_filter.mp hf).2
    ext v
    simp only [orbitSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, b, hb, hv⟩
      obtain ⟨a0, ha0, hbf⟩ := hfb b hb
      refine ⟨a0 * a⁻¹, mul_mem_symSet ha0 (inv_mem_symSet ha), ?_⟩
      refine Equiv.ext (fun x => ?_)
      have h1 := hv (a⁻¹ x)
      rw [perm_apply_inv] at h1
      rw [h1, hbf (a⁻¹ x)]
      simp [Equiv.Perm.mul_apply]
    · rintro ⟨a, ha, rfl⟩
      refine ⟨a⁻¹, inv_mem_symSet ha, 1, one_mem_symSet z, fun x => ?_⟩
      simp [Equiv.Perm.mul_apply]
  have horb_good : ∀ f ∈ goodSet w z, ∀ v ∈ orbitSet w z f, v ∈ goodSet w z := by
    intro f hf v hv
    rw [horb_coset f hf] at hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    intro b hb
    obtain ⟨a0, ha0, hbf⟩ := hf b hb
    refine ⟨a0, ha0, fun x => ?_⟩
    simp only [Equiv.Perm.mul_apply, hbf]
    exact congrArg f (Equiv.congr_fun (habelA a0 ha0 a ha) x)
  have horb_eq : ∀ f ∈ goodSet w z, ∀ v ∈ orbitSet w z f, orbitSet w z v = orbitSet w z f := by
    intro f hf v hv
    have hvgood := horb_good f hf v hv
    rw [horb_coset f hf] at hv
    obtain ⟨a0, ha0, rfl⟩ := Finset.mem_image.mp hv
    rw [horb_coset _ hvgood, horb_coset f hf]
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨a0 * a, mul_mem_symSet ha0 ha, by group⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨a0⁻¹ * a, mul_mem_symSet (inv_mem_symSet ha0) ha, by group⟩
  have hgood_part : goodSet w z = ((goodSet w z).image (orbitSet w z)).biUnion id := by
    ext f
    simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · intro hf
      refine ⟨orbitSet w z f, ⟨f, hf, rfl⟩, ?_⟩
      rw [horb_coset f hf]
      exact Finset.mem_image.mpr ⟨1, one_mem_symSet w, mul_one f⟩
    · rintro ⟨O, ⟨f0, hf0, rfl⟩, hfO⟩
      exact horb_good f0 hf0 f hfO
  have hpw : (((goodSet w z).image (orbitSet w z) : Finset (Finset (Equiv.Perm (Fin n)))) :
      Set (Finset (Equiv.Perm (Fin n)))).PairwiseDisjoint id := by
    intro O1 hO1 O2 hO2 hne
    simp only [Finset.mem_coe, Finset.mem_image] at hO1 hO2
    obtain ⟨f1, hf1, rfl⟩ := hO1
    obtain ⟨f2, hf2, rfl⟩ := hO2
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact hne ((horb_eq f1 hf1 v hv1).symm.trans (horb_eq f2 hf2 v hv2))
  have hLHS : countVal w z * (symSet w).card = (goodSet w z).card := by
    unfold countVal
    calc ((goodSet w z).image (orbitSet w z)).card * (symSet w).card
        = ∑ O ∈ (goodSet w z).image (orbitSet w z), (symSet w).card := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ O ∈ (goodSet w z).image (orbitSet w z), O.card := by
          refine Finset.sum_congr rfl (fun O hO => ?_)
          obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hO
          rw [horb_coset f hf, Finset.card_image_of_injective _ (fun a1 a2 h => mul_left_cancel h)]
      _ = (((goodSet w z).image (orbitSet w z)).biUnion id).card := (Finset.card_biUnion hpw).symm
      _ = (goodSet w z).card := by rw [← hgood_part]
  rw [hLHS, mul_assoc]
  have hphi_ex : ∀ f ∈ goodSet w z, ∃ φ ∈ mulEmb w z, ∀ b : symSubgroup z, (φ b).1 = f⁻¹ * b.1 * f := by
    intro f hf
    have hfb := (Finset.mem_filter.mp hf).2
    have hmemA : ∀ b : symSubgroup z, f⁻¹ * b.1 * f ∈ symSet w := by
      intro b
      obtain ⟨a, ha, hab⟩ := hfb b.1 b.2
      have hEq : f⁻¹ * b.1 * f = a := Equiv.ext (fun x => by
        simp only [Equiv.Perm.mul_apply, hab, perm_inv_apply])
      rwa [hEq]
    let φ : symSubgroup z → symSubgroup w := fun b => ⟨f⁻¹ * b.1 * f, hmemA b⟩
    have hinj : Function.Injective φ := fun b1 b2 h =>
      Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val h)))
    have hmul : ∀ x y, φ (x * y) = φ x * φ y := fun b1 b2 => Subtype.ext (by
      dsimp only [φ]; simp only [Subgroup.coe_mul]; group)
    exact ⟨φ, mem_mulEmb.mpr ⟨hinj, hmul⟩, fun _ => rfl⟩
  let toEmb : Equiv.Perm (Fin n) → (symSubgroup z → symSubgroup w) := fun f =>
    if hf : f ∈ goodSet w z then (hphi_ex f hf).choose else fun _ => 1
  have hmaps : ∀ f ∈ goodSet w z, toEmb f ∈ mulEmb w z := fun f hf => by
    dsimp only [toEmb]; split_ifs; exact (hphi_ex f hf).choose_spec.1
  have htoEmb_eq : ∀ f (hf : f ∈ goodSet w z) (b : symSubgroup z),
      (toEmb f b).1 = f⁻¹ * b.1 * f := fun f hf b => by
    dsimp only [toEmb]; split_ifs; exact (hphi_ex f hf).choose_spec.2 b
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ φ ∈ mulEmb w z,
      ((goodSet w z).filter (fun f => toEmb f = φ)).card =
        (symSet z).card ^ (n / (symSet z).card) * (n / (symSet z).card).factorial := by
    intro φ hφ
    obtain ⟨hφ_inj, hφ_mul⟩ := mem_mulEmb.mp hφ
    have hφ_one : φ 1 = 1 := by
      have h1 := hφ_mul 1 1
      rw [mul_one] at h1
      exact mul_left_cancel (a := φ 1) (by rw [mul_one]; exact h1.symm)
    let ρ1 : symSubgroup z →* Equiv.Perm (Fin n) :=
      { toFun := fun b => (φ b).1
        map_one' := by rw [hφ_one]; rfl
        map_mul' := fun b1 b2 => by rw [hφ_mul]; rfl }
    let ρ2 : symSubgroup z →* Equiv.Perm (Fin n) := (symSubgroup z).subtype
    have hρ1_free : ∀ b x, ρ1 b x = x → b = 1 := fun b x hfix => by
      have h1 : (φ b).1 = 1 := sym_free_of_piece hw (φ b).2 hfix
      exact hφ_inj (Subtype.ext (h1.trans (congrArg Subtype.val hφ_one).symm))
    have hρ2_free : ∀ b x, ρ2 b x = x → b = 1 := fun b x hfix =>
      Subtype.ext (sym_free_of_piece hz b.2 hfix)
    letI : DecidableEq (symSubgroup z) := Classical.decEq _
    obtain ⟨_, e1, he1⟩ := free_hom_orbit_decomp ρ1 hρ1_free
    obtain ⟨_, e2, he2⟩ := free_hom_orbit_decomp ρ2 hρ2_free
    let Eqi : Finset (Equiv.Perm (Fin (n / Fintype.card (symSubgroup z)) × symSubgroup z)) :=
      Finset.univ.filter (fun τ => ∀ (b : symSubgroup z) r g,
        τ (r, b * g) = ((τ (r, g)).1, b * (τ (r, g)).2))
    have hRHS_eq : (symSet z).card ^ (n / (symSet z).card) * (n / (symSet z).card).factorial = Eqi.card := by
      rw [← card_symSubgroup z]
      exact (card_equivariant_perms).symm
    rw [hRHS_eq]
    have hchar : ∀ f : Equiv.Perm (Fin n),
        (f ∈ goodSet w z ∧ toEmb f = φ) ↔
        (∀ (b : symSubgroup z) (x : Fin n), b.1 (f x) = f ((φ b).1 x)) := by
      intro f
      constructor
      · rintro ⟨hf, rfl⟩ b x
        have h2 := Equiv.congr_fun (htoEmb_eq f hf b) x
        simp only [Equiv.Perm.mul_apply] at h2
        rw [h2, perm_apply_inv]
      · intro hcomm
        have hfg : f ∈ goodSet w z := by
          simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and]
          exact fun b hb => ⟨(φ ⟨b, hb⟩).1, (φ ⟨b, hb⟩).2, fun x => hcomm ⟨b, hb⟩ x⟩
        refine ⟨hfg, funext (fun b => Subtype.ext ?_)⟩
        rw [htoEmb_eq f hfg b]
        refine Equiv.ext (fun x => ?_)
        simp only [Equiv.Perm.mul_apply, hcomm b x, perm_inv_apply]
    refine Finset.card_bij (fun f _ => e1.trans (f.trans e2.symm)) ?_ ?_ ?_
    · intro f hf
      have hcomm := (hchar f).mp (Finset.mem_filter.mp hf)
      simp only [Eqi, Finset.mem_filter, Finset.mem_univ, true_and]
      intro b r g
      apply e2.injective
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
      rw [← he2, Equiv.apply_symm_apply, ← he1]
      exact (hcomm b (e1 (r, g))).symm
    · intro f1 _ f2 _ hEq
      refine Equiv.ext (fun x => ?_)
      have h1 := Equiv.congr_fun hEq (e1.symm x)
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at h1
      exact e2.symm.injective h1
    · intro τ hτ
      let f : Equiv.Perm (Fin n) := e1.symm.trans (τ.trans e2)
      have hcomm : ∀ (b : symSubgroup z) (x : Fin n), b.1 (f x) = f ((φ b).1 x) := by
        intro b x
        set p := e1.symm x
        have hx : x = e1 p := (e1.apply_symm_apply x).symm
        have hτb := (Finset.mem_filter.mp hτ).2 b p.1 p.2
        have hL : b.1 (f x) = e2 ((τ p).1, b * (τ p).2) := by
          change ρ2 b (e2 (τ (e1.symm x))) = _
          rw [he2]
        have hR : f ((φ b).1 x) = e2 (τ (p.1, b * p.2)) := by
          change e2 (τ (e1.symm (ρ1 b x))) = _
          rw [hx, he1 p.1 b p.2, Equiv.symm_apply_apply]
        rw [hL, hR, hτb]
      refine ⟨f, Finset.mem_filter.mpr ((hchar f).mpr hcomm), Equiv.ext (fun p => ?_)⟩
      simp [f]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

lemma countVal_eq_of_mulEquiv {n : Nat} {w v z : Pair n}
    (hw : isPiece w) (hv : isPiece v) (hz : isPiece z)
    (habelW : abelSet (symSet w)) (habelV : abelSet (symSet v))
    (e : symSubgroup w ≃* symSubgroup v) :
    countVal w z = countVal v z := by
  have hcard : (symSet w).card = (symSet v).card := by
    rw [← card_symSubgroup w, ← card_symSubgroup v]
    exact Fintype.card_congr e.toEquiv
  have hEmb : (mulEmb w z).card = (mulEmb v z).card := by
    refine Finset.card_bij (fun φ _ x => e (φ x)) ?_ ?_ ?_
    · intro φ hφ
      obtain ⟨hinj, hmul⟩ := mem_mulEmb.mp hφ
      exact mem_mulEmb.mpr ⟨e.injective.comp hinj, fun x y => by rw [hmul, map_mul]⟩
    · intro φ1 _ φ2 _ hEq
      funext x; exact e.injective (congrFun hEq x)
    · intro ψ hψ
      obtain ⟨hinj, hmul⟩ := mem_mulEmb.mp hψ
      refine ⟨fun x => e.symm (ψ x),
        mem_mulEmb.mpr ⟨e.symm.injective.comp hinj, fun x y => by rw [hmul, map_mul]⟩,
        funext (fun x => by simp)⟩
  have h1 := countVal_mul_card_abel hw hz habelW
  have h2 := countVal_mul_card_abel hv hz habelV
  rw [hcard, hEmb] at h1
  exact Nat.eq_of_mul_eq_mul_right (sym_card_pos v) (h1.trans h2.symm)

def addTorsion (G : Type) [Fintype G] [AddCommGroup G] (p e : Nat) : Finset G :=
  Finset.univ.filter (fun x : G => (p ^ e) • x = 0)

lemma mem_addTorsion {G : Type} [Fintype G] [AddCommGroup G] {p e : Nat} {x : G} :
    x ∈ addTorsion G p e ↔ (p ^ e) • x = 0 := by
  simp [addTorsion]

lemma addTorsion_card_congr {G1 G2 : Type}
    [Fintype G1] [Fintype G2] [AddCommGroup G1] [AddCommGroup G2]
    (e : G1 ≃+ G2) (p k : Nat) :
    (addTorsion G1 p k).card = (addTorsion G2 p k).card := by
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx; rw [mem_addTorsion] at hx ⊢; rw [← map_nsmul, hx, map_zero]
  · intro x1 _ x2 _ h; exact e.injective h
  · intro y hy; rw [mem_addTorsion] at hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [mem_addTorsion, ← map_nsmul, hy, map_zero]

lemma coprime_nsmul_eq_zero {G : Type*} [AddCommGroup G]
    {M1 M2 : Nat} (hcop : Nat.Coprime M1 M2) {x : G}
    (h1 : M1 • x = 0) (h2 : M2 • x = 0) : x = 0 := by
  have hbez : (1 : Int) = (M1 : Int) * Nat.gcdA M1 M2 + (M2 : Int) * Nat.gcdB M1 M2 := by
    have h := Nat.gcd_eq_gcd_ab M1 M2
    rw [hcop.gcd_eq_one] at h; exact_mod_cast h
  have h1z : (M1 : Int) • x = 0 := by simpa using h1
  have h2z : (M2 : Int) • x = 0 := by simpa using h2
  calc x = (1 : Int) • x := (one_zsmul x).symm
    _ = ((M1 : Int) * Nat.gcdA M1 M2 + (M2 : Int) * Nat.gcdB M1 M2) • x := by rw [← hbez]
    _ = Nat.gcdA M1 M2 • ((M1 : Int) • x) + Nat.gcdB M1 M2 • ((M2 : Int) • x) := by
        rw [add_zsmul, mul_comm (M1 : Int), mul_zsmul, mul_comm (M2 : Int), mul_zsmul]
    _ = 0 := by rw [h1z, h2z, smul_zero, smul_zero, add_zero]

def nsmulKernel (G : Type*) [AddCommGroup G] (M : Nat) : AddSubgroup G :=
  { carrier := {x : G | M • x = 0}, zero_mem' := smul_zero M, add_mem' := fun ha hb => by change M • (_ + _) = 0; rw [smul_add, ha, hb, add_zero], neg_mem' := fun ha => by change M • (-_) = 0; rw [smul_neg, ha, neg_zero] }

lemma coprime_split_equiv {G : Type*} [AddCommGroup G]
    {M1 M2 : Nat} (hcop : Nat.Coprime M1 M2) (hkill : ∀ x : G, (M1 * M2) • x = 0) :
    Nonempty (G ≃+ nsmulKernel G M1 × nsmulKernel G M2) := by
  let u : Int := Nat.gcdA M1 M2
  let v : Int := Nat.gcdB M1 M2
  have hbez : (M1 : Int) * u + (M2 : Int) * v = 1 := by
    have h := Nat.gcd_eq_gcd_ab M1 M2
    rw [hcop.gcd_eq_one] at h; exact_mod_cast h.symm
  have hkz : ∀ x : G, ((M1 : Int) * (M2 : Int)) • x = 0 := fun x => by
    have := hkill x; exact_mod_cast this
  have hm1 : ∀ x : G, M1 • ((v * (M2 : Int)) • x) = 0 := fun x => by
    rw [← natCast_zsmul, ← mul_zsmul]
    have hmul : (M1 : Int) * (v * (M2 : Int)) = v * ((M1 : Int) * (M2 : Int)) := by ring
    rw [hmul, mul_zsmul, hkz, smul_zero]
  have hm2 : ∀ x : G, M2 • ((u * (M1 : Int)) • x) = 0 := fun x => by
    rw [← natCast_zsmul, ← mul_zsmul]
    have hmul : (M2 : Int) * (u * (M1 : Int)) = u * ((M1 : Int) * (M2 : Int)) := by ring
    rw [hmul, mul_zsmul, hkz, smul_zero]
  refine ⟨{
    toFun := fun x => (⟨(v * (M2 : Int)) • x, hm1 x⟩, ⟨(u * (M1 : Int)) • x, hm2 x⟩)
    invFun := fun p => p.1.1 + p.2.1
    left_inv := fun x => by
      dsimp only; rw [← add_zsmul]
      have h1 : v * (M2 : Int) + u * (M1 : Int) = 1 := by linarith
      rw [h1, one_zsmul]
    right_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => by
      have haz : (M1 : Int) • a = 0 := by rw [natCast_zsmul]; exact ha
      have hbz : (M2 : Int) • b = 0 := by rw [natCast_zsmul]; exact hb
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · dsimp only
        have hterm : (v * (M2 : Int)) • b = 0 := by rw [mul_zsmul, hbz, smul_zero]
        rw [smul_add, hterm, add_zero]
        have h1 : v * (M2 : Int) = 1 - u * (M1 : Int) := by linarith
        rw [h1, sub_zsmul, one_zsmul, mul_zsmul, haz, smul_zero]; simp
      · dsimp only
        have hterm : (u * (M1 : Int)) • a = 0 := by rw [mul_zsmul, haz, smul_zero]
        rw [smul_add, hterm, zero_add]
        have h1 : u * (M1 : Int) = 1 - v * (M2 : Int) := by linarith
        rw [h1, sub_zsmul, one_zsmul, mul_zsmul, hbz, smul_zero]; simp
    map_add' := fun x y => Prod.ext (Subtype.ext (smul_add _ x y)) (Subtype.ext (smul_add _ x y)) }⟩

lemma addTorsion_prod_coprime {G1 G2 : Type}
    [Fintype G1] [Fintype G2] [AddCommGroup G1] [AddCommGroup G2]
    {p e M2 : Nat} (hcop : Nat.Coprime (p ^ e) M2) (hG2 : ∀ y : G2, M2 • y = 0) :
    (addTorsion (G1 × G2) p e).card = (addTorsion G1 p e).card := by
  refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
  · intro ⟨x, y⟩ hxy
    simp only [mem_addTorsion, Prod.smul_mk, Prod.mk_eq_zero] at hxy ⊢; exact hxy.1
  · intro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 hEq
    simp only [mem_addTorsion, Prod.smul_mk, Prod.mk_eq_zero] at h1 h2
    have hy1 : y1 = 0 := coprime_nsmul_eq_zero hcop h1.2 (hG2 y1)
    have hy2 : y2 = 0 := coprime_nsmul_eq_zero hcop h2.2 (hG2 y2)
    exact Prod.ext hEq (hy1.trans hy2.symm)
  · intro x hx
    rw [mem_addTorsion] at hx
    refine ⟨(x, 0), ?_, rfl⟩
    simp only [mem_addTorsion, Prod.smul_mk, smul_zero, Prod.mk_eq_zero]
    exact ⟨hx, trivial⟩

lemma pgroup_split_max_order {P : Type} [Fintype P] [AddCommGroup P]
    {p E : Nat} (hp : p.Prime) (hkill : ∀ x : P, (p ^ E) • x = 0)
    (hcard : 1 < Fintype.card P) :
    ∃ (e : Nat) (K : AddSubgroup P), 1 ≤ e ∧ e ≤ E ∧
      (∀ x : K, (p ^ e) • x = 0) ∧
      Fintype.card K < Fintype.card P ∧
      Nonempty (P ≃+ ZMod (p ^ e) × K) := by
  classical
  obtain ⟨x, _, hxmax⟩ := Finset.exists_max_image (Finset.univ : Finset P) addOrderOf Finset.univ_nonempty
  have hxdvd : addOrderOf x ∣ p ^ E := addOrderOf_dvd_of_nsmul_eq_zero (hkill x)
  obtain ⟨e, heE, hxe⟩ := (Nat.dvd_prime_pow hp).mp hxdvd
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have he1 : 1 ≤ e := by
    by_contra h0
    have he0 : e = 0 := by omega
    rw [he0, pow_zero] at hxe
    have hall0 : ∀ y : P, y = 0 := by
      intro y
      have hy := hxmax y (Finset.mem_univ y)
      rw [hxe] at hy
      have hypos : 0 < addOrderOf y :=
        Nat.pos_of_ne_zero (fun h0' => by
          have hd := addOrderOf_dvd_of_nsmul_eq_zero (hkill y)
          rw [h0', zero_dvd_iff] at hd
          exact (ne_of_gt (pow_pos hp.pos E)) hd)
      have hy1 : addOrderOf y = 1 := by omega
      have h := addOrderOf_nsmul_eq_zero y
      rwa [hy1, one_nsmul] at h
    have hle1 : Fintype.card P ≤ 1 := by
      have : (Finset.univ : Finset P) ⊆ {0} := fun y _ => Finset.mem_singleton.mpr (hall0 y)
      simpa using Finset.card_le_card this
    omega
  have hkill_e : ∀ y : P, (p ^ e) • y = 0 := by
    intro y
    have hydvd : addOrderOf y ∣ p ^ E := addOrderOf_dvd_of_nsmul_eq_zero (hkill y)
    obtain ⟨s, _, hys⟩ := (Nat.dvd_prime_pow hp).mp hydvd
    have hle : p ^ s ≤ p ^ e := by rw [← hys, ← hxe]; exact hxmax y (Finset.mem_univ y)
    have hse : s ≤ e := (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
    have hdv : addOrderOf y ∣ p ^ e := by rw [hys]; exact Nat.pow_dvd_pow p hse
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hdv
  let isSub : Finset P → Prop := fun K =>
    0 ∈ K ∧ (∀ a ∈ K, ∀ b ∈ K, a + b ∈ K) ∧ (∀ a ∈ K, -a ∈ K)
  let disjX : Finset P → Prop := fun K => ∀ a ∈ K, ∀ r : Nat, a = r • x → a = 0
  let Cands : Finset (Finset P) := Finset.univ.filter (fun K => isSub K ∧ disjX K)
  have h0mem : ({0} : Finset P) ∈ Cands := by
    simp only [Cands, isSub, disjX, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨by simp, fun a ha b hb => by simp_all, fun a ha => by simp_all⟩,
      fun a ha _ _ => by simpa using ha⟩
  obtain ⟨K, hKmem, hKmax⟩ := Finset.exists_max_image Cands Finset.card ⟨{0}, h0mem⟩
  obtain ⟨⟨hK0, hKadd, hKneg⟩, hKdisj⟩ := (Finset.mem_filter.mp hKmem).2
  have hKnsmul : ∀ (m : Nat) {a : P}, a ∈ K → m • a ∈ K := by
    intro m a ha
    induction m with
    | zero => simpa using hK0
    | succ m ih => rw [succ_nsmul]; exact hKadd _ ih _ ha
  let Ksub : AddSubgroup P :=
    { carrier := (K : Set P), zero_mem' := hK0, add_mem' := fun ha hb => hKadd _ ha _ hb, neg_mem' := fun ha => hKneg _ ha }
  have hspan : ∀ z : P, ∃ k ∈ K, ∃ r : Nat, z = k + r • x := by
    by_contra hnot
    push Not at hnot
    obtain ⟨z0, hz0⟩ := hnot
    have hpow_in : ∃ s : Nat, ∃ k ∈ K, ∃ r : Nat, (p ^ s) • z0 = k + r • x :=
      ⟨e, 0, hK0, 0, by rw [hkill_e z0, zero_nsmul, add_zero]⟩
    let s := Nat.find hpow_in
    have hs_spec : ∃ k ∈ K, ∃ r : Nat, (p ^ s) • z0 = k + r • x := Nat.find_spec hpow_in
    have hs_pos : 0 < s := by
      by_contra h0
      have hs0 : s = 0 := by omega
      rw [hs0, pow_zero, one_nsmul] at hs_spec
      obtain ⟨k, hk, r, hr⟩ := hs_spec
      exact hz0 k hk r hr
    let y : P := (p ^ (s - 1)) • z0
    have hy_not : ∀ k ∈ K, ∀ r : Nat, y ≠ k + r • x := fun k hk r heq =>
      Nat.find_min hpow_in (by omega : s - 1 < s) ⟨k, hk, r, heq⟩
    have hyp_in : ∃ k ∈ K, ∃ r : Nat, p • y = k + r • x := by
      have h1 : p • y = (p ^ s) • z0 := by
        dsimp only [y]; rw [← mul_nsmul', ← pow_succ', Nat.sub_add_cancel hs_pos]
      rw [h1]; exact hs_spec
    obtain ⟨k0, hk0, r0, hr0⟩ := hyp_in
    have hp_dvd_r0 : p ∣ r0 := by
      have h1 : (p ^ (e - 1)) • (p • y) = 0 := by
        rw [← mul_nsmul', ← pow_succ, Nat.sub_add_cancel he1]; exact hkill_e y
      rw [hr0, smul_add, ← mul_nsmul'] at h1
      have hkx : (p ^ (e - 1) * r0) • x = -((p ^ (e - 1)) • k0) := eq_neg_of_add_eq_zero_right h1
      have hmem : (p ^ (e - 1) * r0) • x ∈ K := by rw [hkx]; exact hKneg _ (hKnsmul _ hk0)
      have hzero : (p ^ (e - 1) * r0) • x = 0 := hKdisj _ hmem _ rfl
      have hdv : p ^ e ∣ p ^ (e - 1) * r0 := by rw [← hxe]; exact addOrderOf_dvd_of_nsmul_eq_zero hzero
      have hpe_eq : p ^ e = p ^ (e - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel he1]
      rw [hpe_eq] at hdv
      exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos (e - 1))).mp hdv
    obtain ⟨u, rfl⟩ := hp_dvd_r0
    let w : P := y - u • x
    have hpw : p • w = k0 := by
      change p • (y - u • x) = k0
      rw [smul_sub, hr0, ← mul_nsmul', add_sub_cancel_right]
    have hw_notK : w ∉ K := fun hwK => hy_not w hwK u (by dsimp only [w]; abel)
    let K' : Finset P := (K ×ˢ (Finset.univ : Finset (Fin p))).image (fun ka => ka.1 + ka.2.val • w)
    have hK_sub_K' : K ⊆ K' := fun a ha =>
      Finset.mem_image.mpr ⟨(a, ⟨0, hp.pos⟩), Finset.mem_product.mpr ⟨ha, Finset.mem_univ _⟩, by simp⟩
    have hw_mem_K' : w ∈ K' :=
      Finset.mem_image.mpr ⟨(0, ⟨1, hp.one_lt⟩), Finset.mem_product.mpr ⟨hK0, Finset.mem_univ _⟩, by simp⟩
    have hK'_sub : isSub K' := by
      refine ⟨hK_sub_K' hK0, ?_, ?_⟩
      · intro x1 hx1 x2 hx2
        obtain ⟨⟨a1, c1⟩, h1, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨⟨a2, c2⟩, h2, rfl⟩ := Finset.mem_image.mp hx2
        have ha1 : a1 ∈ K := (Finset.mem_product.mp h1).1
        have ha2 : a2 ∈ K := (Finset.mem_product.mp h2).1
        by_cases hlt : c1.val + c2.val < p
        · refine Finset.mem_image.mpr ⟨(a1 + a2, ⟨c1.val + c2.val, hlt⟩),
            Finset.mem_product.mpr ⟨hKadd _ ha1 _ ha2, Finset.mem_univ _⟩, ?_⟩
          dsimp only; rw [add_nsmul]; abel
        · refine Finset.mem_image.mpr ⟨(a1 + a2 + k0, ⟨c1.val + c2.val - p, by omega⟩),
            Finset.mem_product.mpr ⟨hKadd _ (hKadd _ ha1 _ ha2) _ hk0, Finset.mem_univ _⟩, ?_⟩
          dsimp only
          have hsum : (c1.val + c2.val) • w = p • w + (c1.val + c2.val - p) • w := by
            rw [← add_nsmul, Nat.add_sub_cancel' (by omega)]
          rw [← hpw]
          calc a1 + a2 + p • w + (c1.val + c2.val - p) • w
              = a1 + a2 + (p • w + (c1.val + c2.val - p) • w) := by abel
            _ = a1 + a2 + (c1.val + c2.val) • w := by rw [← hsum]
            _ = a1 + c1.val • w + (a2 + c2.val • w) := by rw [add_nsmul]; abel
      · intro x1 hx1
        obtain ⟨⟨a1, c1⟩, h1, rfl⟩ := Finset.mem_image.mp hx1
        have ha1 : a1 ∈ K := (Finset.mem_product.mp h1).1
        by_cases hc0 : c1.val = 0
        · rw [hc0, zero_nsmul, add_zero]; exact hK_sub_K' (hKneg _ ha1)
        · refine Finset.mem_image.mpr ⟨(-a1 - k0, ⟨p - c1.val, by omega⟩),
            Finset.mem_product.mpr ⟨by rw [sub_eq_add_neg]; exact hKadd _ (hKneg _ ha1) _ (hKneg _ hk0),
              Finset.mem_univ _⟩, ?_⟩
          dsimp only; rw [← hpw]
          have hsum : c1.val • w + (p - c1.val) • w = p • w := by
            rw [← add_nsmul, Nat.add_sub_cancel' (le_of_lt c1.isLt)]
          rw [eq_sub_of_add_eq' hsum]; abel
    have hK'_disj : disjX K' := by
      intro z hz b hzb
      obtain ⟨⟨a1, c1⟩, h1, rfl⟩ := Finset.mem_image.mp hz
      have ha1 : a1 ∈ K := (Finset.mem_product.mp h1).1
      by_cases hc0 : c1.val = 0
      · rw [hc0, zero_nsmul, add_zero] at hzb ⊢; exact hKdisj a1 ha1 b hzb
      · exfalso
        have hcop : Nat.Coprime c1.val p :=
          (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) c1.isLt)).symm
        have hbez : (1 : Int) = (c1.val : Int) * Nat.gcdA c1.val p + (p : Int) * Nat.gcdB c1.val p := by
          have h := Nat.gcd_eq_gcd_ab c1.val p; rw [hcop.gcd_eq_one] at h; exact_mod_cast h
        let c_inv : Nat := ((Nat.gcdA c1.val p) % (p : Int)).toNat
        have hcinv_mod : (c1.val * c_inv) % p = 1 := by
          have hp0 : (0 : Int) < (p : Int) := by exact_mod_cast hp.pos
          have hm0 : 0 ≤ (Nat.gcdA c1.val p) % (p : Int) := Int.emod_nonneg _ (ne_of_gt hp0)
          have h1 : (((c1.val * c_inv : Nat) : Int)) % (p : Int) = 1 % (p : Int) := by
            push_cast
            have hci : (c_inv : Int) = (Nat.gcdA c1.val p) % (p : Int) := Int.toNat_of_nonneg hm0
            rw [hci]
            have h2 : (c1.val : Int) * (Nat.gcdA c1.val p % (p : Int)) % (p : Int) =
                ((c1.val : Int) * Nat.gcdA c1.val p) % (p : Int) := by
              rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
            rw [h2]
            have h3 : (c1.val : Int) * Nat.gcdA c1.val p = 1 - (p : Int) * Nat.gcdB c1.val p := by linarith
            rw [h3]
            exact Int.modEq_iff_dvd.mpr ⟨Nat.gcdB c1.val p, by ring⟩
          have h1' : (((c1.val * c_inv) % p : Nat) : Int) = ((1 % p : Nat) : Int) := by
            simpa [Int.natCast_emod] using h1
          have h2' : (c1.val * c_inv) % p = 1 % p := Int.ofNat.inj h1'
          rwa [Nat.mod_eq_of_lt hp.one_lt] at h2'
        let t := (c1.val * c_inv) / p
        have hmul_eq : c1.val * c_inv = t * p + 1 := by
          have := Nat.div_add_mod (c1.val * c_inv) p
          rw [hcinv_mod, mul_comm p t] at this; exact this.symm
        have hcw : c1.val • w = b • x - a1 := eq_sub_of_add_eq' hzb
        have hw_expr : w = (-(c_inv • a1) - t • k0) + (c_inv * b) • x := by
          have h1 : (c1.val * c_inv) • w = c_inv • (c1.val • w) := by rw [mul_comm, mul_nsmul']
          rw [hmul_eq, add_nsmul, one_nsmul, mul_nsmul', hpw, hcw, smul_sub, ← mul_nsmul'] at h1
          have h2 : w = (c_inv * b) • x - c_inv • a1 - t • k0 := eq_sub_of_add_eq' h1
          rw [h2]; abel
        have hk_mem : -(c_inv • a1) - t • k0 ∈ K := by
          rw [sub_eq_add_neg]; exact hKadd _ (hKneg _ (hKnsmul _ ha1)) _ (hKneg _ (hKnsmul _ hk0))
        have hy_eq : y = (-(c_inv • a1) - t • k0) + (c_inv * b + u) • x := by
          have : y = w + u • x := by dsimp only [w]; abel
          rw [this, hw_expr, add_nsmul]; abel
        exact hy_not _ hk_mem (c_inv * b + u) hy_eq
    have hK'_mem : K' ∈ Cands := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK'_sub, hK'_disj⟩
    have hle := hKmax K' hK'_mem
    have hlt : K.card < K'.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hK_sub_K', fun heq => hw_notK (heq ▸ hw_mem_K')⟩)
    omega
  haveI : NeZero (p ^ e) := ⟨ne_of_gt hpe_pos⟩
  let toP : ZMod (p ^ e) × Ksub → P := fun p => p.1.val • x + p.2.1
  have htoP_add : ∀ a b : ZMod (p ^ e) × Ksub, toP (a + b) = toP a + toP b := by
    intro ⟨r1, k1⟩ ⟨r2, k2⟩
    dsimp only [toP]
    have hmod : (r1 + r2).val = (r1.val + r2.val) % (p ^ e) := ZMod.val_add r1 r2
    have hsmul : (r1 + r2).val • x = (r1.val + r2.val) • x := by
      rw [hmod]
      have hdm := Nat.div_add_mod (r1.val + r2.val) (p ^ e)
      conv_rhs => rw [← hdm]
      rw [add_nsmul, mul_comm (p ^ e), mul_nsmul', hkill_e x, smul_zero, zero_add]
    change (r1 + r2).val • x + (k1.1 + k2.1) = (r1.val • x + k1.1) + (r2.val • x + k2.1)
    rw [hsmul, add_nsmul]; abel
  have htoP_bij : Function.Bijective toP := by
    constructor
    · intro ⟨r1, k1⟩ ⟨r2, k2⟩ hEq
      dsimp only [toP] at hEq
      have hdiff : (r1.val + (p ^ e - r2.val)) • x = k2.1 - k1.1 := by
        have h1 : (p ^ e) • x = 0 := hkill_e x
        have h2 : (r1.val + (p ^ e - r2.val)) • x + r2.val • x = r1.val • x := by
          rw [← add_nsmul]
          have h3 : r1.val + (p ^ e - r2.val) + r2.val = r1.val + p ^ e := by
            have := r2.val_lt; omega
          rw [h3, add_nsmul, h1, add_zero]
        have h4 : r1.val • x - r2.val • x = k2.1 - k1.1 := by
          have := congrArg (· - r2.val • x - k1.1) hEq
          simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
        rw [eq_sub_of_add_eq h2, h4]
      have hmemK : k2.1 - k1.1 ∈ K := by rw [sub_eq_add_neg]; exact hKadd _ k2.2 _ (hKneg _ k1.2)
      have hz0 : k2.1 - k1.1 = 0 := hKdisj _ hmemK _ hdiff.symm
      have hkEq : k1 = k2 := Subtype.ext (sub_eq_zero.mp hz0).symm
      have hr0 : (r1.val + (p ^ e - r2.val)) • x = 0 := hdiff.trans hz0
      have hdvd : p ^ e ∣ r1.val + (p ^ e - r2.val) := by
        have hdvd0 : addOrderOf x ∣ r1.val + (p ^ e - r2.val) := addOrderOf_dvd_of_nsmul_eq_zero hr0
        rwa [hxe] at hdvd0
      have hrEq : r1 = r2 := by
        apply ZMod.val_injective
        have h1 := r1.val_lt; have h2 := r2.val_lt
        obtain ⟨t, ht⟩ := hdvd
        have ht1 : t = 1 := by
          rcases Nat.lt_trichotomy t 1 with hlt | heq | hgt
          · have : t = 0 := by omega
            rw [this, mul_zero] at ht; omega
          · exact heq
          · have : p ^ e * 2 ≤ p ^ e * t := Nat.mul_le_mul_left _ (by omega)
            omega
        rw [ht1, mul_one] at ht; omega
      exact Prod.ext hrEq hkEq
    · intro z
      obtain ⟨k, hk, r, rfl⟩ := hspan z
      refine ⟨((r : ZMod (p ^ e)), ⟨k, hk⟩), ?_⟩
      dsimp only [toP]
      have hval : ((r : ZMod (p ^ e))).val = r % p ^ e := by rw [ZMod.val_natCast]
      rw [hval]
      have hsmul : (r % p ^ e) • x = r • x := by
        have hdm := Nat.div_add_mod r (p ^ e)
        conv_rhs => rw [← hdm]
        rw [add_nsmul, mul_comm (p ^ e), mul_nsmul', hkill_e x, smul_zero, zero_add]
      rw [hsmul, add_comm]
  let toPHom : ZMod (p ^ e) × Ksub →+ P :=
    { toFun := toP, map_zero' := by dsimp [toP]; simp, map_add' := htoP_add }
  let equiv : P ≃+ ZMod (p ^ e) × Ksub := (AddEquiv.ofBijective toPHom htoP_bij).symm
  have hcardK : Fintype.card Ksub < Fintype.card P := by
    have h1 : Fintype.card P = Fintype.card (ZMod (p ^ e) × Ksub) := Fintype.card_congr equiv.toEquiv
    rw [Fintype.card_prod, ZMod.card] at h1
    have hpe2 : 2 ≤ p ^ e := by
      calc 2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he1
    have hKpos : 0 < Fintype.card Ksub := Fintype.card_pos_iff.mpr ⟨0⟩
    nlinarith
  refine ⟨e, Ksub, he1, heE, fun y => Subtype.ext (hkill_e y.1), hcardK, ⟨equiv⟩⟩

lemma pgroup_cyclic_decomp {p E : Nat} (hp : p.Prime) :
    ∀ m : Nat, ∀ (P : Type) [Fintype P] [AddCommGroup P],
      Fintype.card P ≤ m → (∀ x : P, (p ^ E) • x = 0) →
      ∃ (M : Nat) (L : Fin M → Nat),
        (∀ k, 1 ≤ L k ∧ L k ≤ E) ∧
        (∀ i j : Fin M, i ≤ j → L j ≤ L i) ∧
        Nonempty (P ≃+ ((k : Fin M) → ZMod (p ^ L k))) := by
  intro m
  induction m with
  | zero =>
    intro P _ _ hcard _
    have hpos : 0 < Fintype.card P := Fintype.card_pos_iff.mpr ⟨0⟩
    omega
  | succ m ih =>
    intro P _ _ hcard hkill
    by_cases h1 : Fintype.card P ≤ 1
    · refine ⟨0, Fin.elim0, fun k => Fin.elim0 k, fun i => Fin.elim0 i, ⟨?_⟩⟩
      haveI : Subsingleton P := Fintype.card_le_one_iff_subsingleton.mp h1
      exact { toFun := fun _ k => Fin.elim0 k
              invFun := fun _ => 0
              left_inv := fun _ => Subsingleton.elim _ _
              right_inv := fun f => funext (fun k => Fin.elim0 k)
              map_add' := fun _ _ => funext (fun k => Fin.elim0 k) }
    · have hgt1 : 1 < Fintype.card P := by omega
      obtain ⟨e, K, he1, heE, hKkill, hKlt, ⟨eq1⟩⟩ := pgroup_split_max_order hp hkill hgt1
      have hKle : Fintype.card K ≤ m := by omega
      have hKkillE : ∀ x : K, (p ^ E) • x = 0 := fun x => by
        obtain ⟨t, ht⟩ := Nat.pow_dvd_pow p heE
        rw [ht, mul_comm, mul_nsmul', hKkill x, smul_zero]
      obtain ⟨M', L', hL'bnd, hL'dec, ⟨eqK⟩⟩ := ih K hKle hKkillE
      have hL'le_e : ∀ k : Fin M', L' k ≤ e := by
        intro k; by_contra hgt
        have hlt : e < L' k := by omega
        haveI : NeZero (p ^ L' k) := ⟨ne_of_gt (pow_pos hp.pos _)⟩
        let f : (j : Fin M') → ZMod (p ^ L' j) := fun j => if h : j = k then h ▸ (1 : ZMod (p ^ L' k)) else 0
        have h0 : (p ^ e) • f = 0 := by
          have := map_nsmul eqK (p ^ e) (eqK.symm f)
          rw [hKkill, map_zero, AddEquiv.apply_symm_apply] at this; exact this.symm
        have hk0 : (p ^ e) • f k = 0 := congrFun h0 k
        have hfk : f k = 1 := by simp [f]
        rw [hfk, nsmul_one] at hk0
        have hval : ((p ^ e : Nat) : ZMod (p ^ L' k)).val = 0 := by rw [hk0, ZMod.val_zero]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right hp.one_lt hlt)] at hval
        have := pow_pos hp.pos e; omega
      let L : Fin (M' + 1) → Nat := Fin.cons e L'
      have hLbnd : ∀ k, 1 ≤ L k ∧ L k ≤ E := fun k => Fin.cases ⟨he1, heE⟩ (fun j => hL'bnd j) k
      have hLdec : ∀ i j : Fin (M' + 1), i ≤ j → L j ≤ L i := by
        intro i j hij; revert hij
        refine Fin.cases ?_ (fun i' => ?_) i
        · intro _; refine Fin.cases (le_refl e) (fun j' => hL'le_e j') j
        · refine Fin.cases (fun h => absurd h (by simp)) (fun j' h => hL'dec i' j' (Fin.succ_le_succ_iff.mp h)) j
      let eqCons : ZMod (p ^ e) × ((k : Fin M') → ZMod (p ^ L' k)) ≃+ ((k : Fin (M' + 1)) → ZMod (p ^ L k)) :=
        { toFun := fun q k => Fin.cases (motive := fun k => ZMod (p ^ L k)) q.1 q.2 k
          invFun := fun f => (f 0, fun j => f j.succ)
          left_inv := fun ⟨a, b⟩ => Prod.ext rfl (funext (fun _ => rfl))
          right_inv := fun f => funext (fun k => Fin.cases rfl (fun _ => rfl) k)
          map_add' := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => funext (fun k => Fin.cases rfl (fun _ => rfl) k) }
      let eqProd : ZMod (p ^ e) × K ≃+ ZMod (p ^ e) × ((k : Fin M') → ZMod (p ^ L' k)) :=
        AddEquiv.prodCongr (AddEquiv.refl _) eqK
      exact ⟨M' + 1, L, hLbnd, hLdec, ⟨eq1.trans (eqProd.trans eqCons)⟩⟩

lemma card_addTorsion_zmod {p a e : Nat} [NeZero p] (hp : p.Prime) :
    (addTorsion (ZMod (p ^ a)) p e).card = p ^ min e a := by
  classical
  haveI : NeZero (p ^ a) := ⟨ne_of_gt (pow_pos hp.pos a)⟩
  unfold addTorsion
  have hmem : ∀ x : ZMod (p ^ a), (p ^ e) • x = 0 ↔ p ^ (a - e) ∣ x.val := by
    intro x
    have h1 : (p ^ e) • x = ((p ^ e * x.val : Nat) : ZMod (p ^ a)) := by
      rw [nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [h1, ZMod.natCast_eq_zero_iff]
    by_cases hle : e ≤ a
    · have hpa : p ^ a = p ^ e * p ^ (a - e) := by rw [← pow_add, Nat.add_sub_cancel' hle]
      generalize x.val = v
      rw [hpa, Nat.mul_dvd_mul_iff_left (pow_pos hp.pos e)]
    · have hae : a - e = 0 := by omega
      rw [hae, pow_zero]; simp only [one_dvd, iff_true]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow p (by omega)) _
  have hbi : ((Finset.univ : Finset (ZMod (p ^ a))).filter (fun x => (p ^ e) • x = 0)).card =
      (Finset.univ : Finset (Fin (p ^ min e a))).card := by
    refine Finset.card_bij
      (fun x hx => ⟨x.val / p ^ (a - e), by
        have hlt : x.val < p ^ a := x.val_lt
        rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _), ← pow_add]
        have hsum : min e a + (a - e) = a := by omega
        rw [hsum]; exact hlt⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro x1 hx1 x2 hx2 hEq
      have hd1 : p ^ (a - e) ∣ x1.val := (hmem x1).mp (Finset.mem_filter.mp hx1).2
      have hd2 : p ^ (a - e) ∣ x2.val := (hmem x2).mp (Finset.mem_filter.mp hx2).2
      have hq : x1.val / p ^ (a - e) = x2.val / p ^ (a - e) := congrArg Fin.val hEq
      apply ZMod.val_injective
      rw [← Nat.div_mul_cancel hd1, ← Nat.div_mul_cancel hd2, hq]
    · intro k _
      have hlt : k.val * p ^ (a - e) < p ^ a := by
        have h1 : k.val * p ^ (a - e) < p ^ min e a * p ^ (a - e) :=
          Nat.mul_lt_mul_of_pos_right k.isLt (pow_pos hp.pos _)
        rw [← pow_add] at h1
        have hsum : min e a + (a - e) = a := by omega
        rwa [hsum] at h1
      refine ⟨((k.val * p ^ (a - e) : Nat) : ZMod (p ^ a)), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; exact dvd_mul_left _ _
      · apply Fin.ext; dsimp only
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel _ (pow_pos hp.pos _)]
  simpa using hbi

lemma card_addTorsion_pi_zmod {p M : Nat} [NeZero p] (hp : p.Prime) (L : Fin M → Nat) (e : Nat) :
    (addTorsion ((k : Fin M) → ZMod (p ^ L k)) p e).card = p ^ (∑ k : Fin M, min e (L k)) := by
  classical
  have h1 : addTorsion ((k : Fin M) → ZMod (p ^ L k)) p e =
      Fintype.piFinset (fun k => addTorsion (ZMod (p ^ L k)) p e) := by
    ext f
    simp only [addTorsion, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h k => congrFun h k, fun h => funext h⟩
  rw [h1, Fintype.card_piFinset]
  calc ∏ k : Fin M, (addTorsion (ZMod (p ^ L k)) p e).card
      = ∏ k : Fin M, p ^ min e (L k) := Finset.prod_congr rfl (fun k _ => card_addTorsion_zmod hp)
    _ = p ^ ∑ k : Fin M, min e (L k) := Finset.prod_pow_eq_pow_sum _ _ _

lemma prod_primeFactors_pow_eq_self {N : Nat} (hN : 0 < N) :
    ∏ p ∈ N.primeFactors, p ^ N.factorization p = N :=
  by
  rw [← Nat.prod_factorization_eq_prod_primeFactors]
  exact Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hN)
lemma pgroup_iso_of_torsion_eq {p E : Nat} (hp : p.Prime)
    {P Q : Type} [Fintype P] [Fintype Q] [AddCommGroup P] [AddCommGroup Q]
    (hPk : ∀ x : P, (p ^ E) • x = 0) (hQk : ∀ x : Q, (p ^ E) • x = 0)
    (htor : ∀ e : Nat, (addTorsion P p e).card = (addTorsion Q p e).card) :
    Nonempty (P ≃+ Q) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨M1, L1, hL1b, hL1d, ⟨e1⟩⟩ := pgroup_cyclic_decomp hp (Fintype.card P) P (le_refl _) hPk
  obtain ⟨M2, L2, hL2b, hL2d, ⟨e2⟩⟩ := pgroup_cyclic_decomp hp (Fintype.card Q) Q (le_refl _) hQk
  have hsum : ∀ e : Nat, ∑ k : Fin M1, min e (L1 k) = ∑ k : Fin M2, min e (L2 k) := fun e => by
    have h1 : (addTorsion P p e).card = p ^ (∑ k : Fin M1, min e (L1 k)) :=
      (addTorsion_card_congr e1 p e).trans (card_addTorsion_pi_zmod hp L1 e)
    have h2 : (addTorsion Q p e).card = p ^ (∑ k : Fin M2, min e (L2 k)) :=
      (addTorsion_card_congr e2 p e).trans (card_addTorsion_pi_zmod hp L2 e)
    have hp_eq : p ^ (∑ k : Fin M1, min e (L1 k)) = p ^ (∑ k : Fin M2, min e (L2 k)) :=
      h1.symm.trans ((htor e).trans h2)
    exact Nat.pow_right_injective hp.two_le hp_eq
  have hcnt : ∀ (M : Nat) (L : Fin M → Nat) (e : Nat), 1 ≤ e →
      ∑ k : Fin M, min e (L k) =
        (∑ k : Fin M, min (e - 1) (L k)) + ((Finset.univ : Finset (Fin M)).filter (fun k => e ≤ L k)).card := by
    intro M L e he
    have hpt : ∀ k : Fin M, min e (L k) = min (e - 1) (L k) + if e ≤ L k then 1 else 0 := fun k => by
      by_cases h : e ≤ L k <;> simp [h] <;> omega
    rw [Finset.sum_congr rfl (fun k _ => hpt k), Finset.sum_add_distrib, Finset.sum_boole]
    simp
  have hmu : ∀ e : Nat, 1 ≤ e →
      ((Finset.univ : Finset (Fin M1)).filter (fun k => e ≤ L1 k)).card =
      ((Finset.univ : Finset (Fin M2)).filter (fun k => e ≤ L2 k)).card := fun e he => by
    have h1 := hcnt M1 L1 e he
    have h2 := hcnt M2 L2 e he
    have hs1 := hsum e
    have hs0 := hsum (e - 1)
    omega
  have hM : M1 = M2 := by
    have h1 := hmu 1 (le_refl 1)
    have hf1 : (Finset.univ : Finset (Fin M1)).filter (fun k => 1 ≤ L1 k) = Finset.univ := by
      ext k; simp [(hL1b k).1]
    have hf2 : (Finset.univ : Finset (Fin M2)).filter (fun k => 1 ≤ L2 k) = Finset.univ := by
      ext k; simp [(hL2b k).1]
    rw [hf1, hf2, Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at h1
    exact h1
  subst hM
  have hinit : ∀ (L : Fin M1 → Nat), (∀ i j : Fin M1, i ≤ j → L j ≤ L i) →
      ∀ (t : Nat) (k : Fin M1), t ≤ L k ↔ k.val < ((Finset.univ : Finset (Fin M1)).filter (fun j => t ≤ L j)).card := by
    intro L hLd t k
    set s := (Finset.univ : Finset (Fin M1)).filter (fun j => t ≤ L j)
    have hdown : ∀ a b : Fin M1, a ≤ b → b ∈ s → a ∈ s := fun a b hab hb =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hb).2 (hLd a b hab)⟩
    constructor
    · intro hk
      have hsub : (Finset.univ : Finset (Fin M1)).filter (fun j => j ≤ k) ⊆ s :=
        fun j hj => hdown j k (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
      have hc := Finset.card_le_card hsub
      have hcard_le : ((Finset.univ : Finset (Fin M1)).filter (fun j => j ≤ k)).card = k.val + 1 := by
        have hbi : ((Finset.univ : Finset (Fin M1)).filter (fun j => j ≤ k)).card =
            (Finset.univ : Finset (Fin (k.val + 1))).card := by
          refine Finset.card_bij (fun j hj => ⟨j.val, by have : j.val ≤ k.val := (Finset.mem_filter.mp hj).2; omega⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa [Fin.ext_iff] using h)) ?_
          intro a _
          refine ⟨⟨a.val, by have := a.isLt; have := k.isLt; omega⟩, ?_, Fin.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          change a.val ≤ k.val; omega
        simpa using hbi
      omega
    · intro hklt
      by_contra hnot
      have hsub : s ⊆ (Finset.univ : Finset (Fin M1)).filter (fun j => j < k) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hge
        exact hnot (Finset.mem_filter.mp (hdown k j (not_lt.mp hge) hj)).2
      have hc := Finset.card_le_card hsub
      have hcard_lt : ((Finset.univ : Finset (Fin M1)).filter (fun j => j < k)).card = k.val := by
        have hbi : ((Finset.univ : Finset (Fin M1)).filter (fun j => j < k)).card =
            (Finset.univ : Finset (Fin k.val)).card := by
          refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa [Fin.ext_iff] using h)) ?_
          intro a _
          refine ⟨⟨a.val, lt_trans a.isLt k.isLt⟩, ?_, Fin.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact a.isLt
        simpa using hbi
      omega
  have hLeq : L1 = L2 := by
    funext k
    have hiff : ∀ t : Nat, 1 ≤ t → (t ≤ L1 k ↔ t ≤ L2 k) := fun t ht => by
      rw [hinit L1 hL1d t k, hinit L2 hL2d t k, hmu t ht]
    have h1 : L1 k ≤ L2 k := (hiff (L1 k) (hL1b k).1).mp (le_refl _)
    have h2 : L2 k ≤ L1 k := (hiff (L2 k) (hL2b k).1).mpr (le_refl _)
    omega
  subst hLeq
  exact ⟨e1.trans e2.symm⟩

lemma abelian_iso_of_torsion_eq {N : Nat} (hN : 0 < N)
    {P Q : Type} [Fintype P] [Fintype Q] [AddCommGroup P] [AddCommGroup Q]
    (hPdvd : Fintype.card P ∣ N) (hQdvd : Fintype.card Q ∣ N)
    (htor : ∀ p ∈ N.primeFactors, ∀ e : Nat, (addTorsion P p e).card = (addTorsion Q p e).card) :
    Nonempty (P ≃+ Q) := by
  have hPkN : ∀ x : P, N • x = 0 := fun x => by
    obtain ⟨t, ht⟩ := hPdvd; rw [ht, mul_comm, mul_nsmul', card_nsmul_eq_zero, smul_zero]
  have hQkN : ∀ x : Q, N • x = 0 := fun x => by
    obtain ⟨t, ht⟩ := hQdvd; rw [ht, mul_comm, mul_nsmul', card_nsmul_eq_zero, smul_zero]
  have hmain : ∀ S : Finset Nat, (∀ p ∈ S, p.Prime) →
      ∀ (P' Q' : Type) [Fintype P'] [Fintype Q'] [AddCommGroup P'] [AddCommGroup Q'],
      (∀ x : P', (∏ p ∈ S, p ^ N.factorization p) • x = 0) →
      (∀ x : Q', (∏ p ∈ S, p ^ N.factorization p) • x = 0) →
      (∀ p ∈ S, ∀ e : Nat, (addTorsion P' p e).card = (addTorsion Q' p e).card) →
      Nonempty (P' ≃+ Q') := by
    intro S
    induction S using Finset.cons_induction with
    | empty =>
      intro _ P' Q' _ _ _ _ hP1 hQ1 _
      simp only [Finset.prod_empty, one_nsmul] at hP1 hQ1
      haveI : Subsingleton P' := ⟨fun a b => (hP1 a).trans (hP1 b).symm⟩
      haveI : Subsingleton Q' := ⟨fun a b => (hQ1 a).trans (hQ1 b).symm⟩
      exact ⟨{ toFun := fun _ => 0, invFun := fun _ => 0,
               left_inv := fun _ => Subsingleton.elim _ _,
               right_inv := fun _ => Subsingleton.elim _ _,
               map_add' := fun _ _ => Subsingleton.elim _ _ }⟩
    | cons p S hpS ih =>
      intro hprimes P' Q' _ _ _ _ hPk hQk ht
      have hp : p.Prime := hprimes p (Finset.mem_cons_self p S)
      have hS_primes : ∀ q ∈ S, q.Prime := fun q hq => hprimes q (Finset.mem_cons_of_mem hq)
      set M1 := p ^ N.factorization p
      set M2 := ∏ q ∈ S, q ^ N.factorization q
      have hcop : Nat.Coprime M1 M2 := by
        refine Nat.Coprime.pow_left _ (Nat.Coprime.prod_right (fun q hq => ?_))
        exact Nat.Coprime.pow_right _ ((Nat.coprime_primes hp (hS_primes q hq)).mpr (fun h => hpS (h ▸ hq)))
      rw [Finset.prod_cons] at hPk hQk
      obtain ⟨eP⟩ := coprime_split_equiv hcop hPk
      obtain ⟨eQ⟩ := coprime_split_equiv hcop hQk
      set P1 := nsmulKernel P' M1
      set P2 := nsmulKernel P' M2
      set Q1 := nsmulKernel Q' M1
      set Q2 := nsmulKernel Q' M2
      have hP1k : ∀ x : P1, M1 • x = 0 := fun x => Subtype.ext x.2
      have hP2k : ∀ x : P2, M2 • x = 0 := fun x => Subtype.ext x.2
      have hQ1k : ∀ x : Q1, M1 • x = 0 := fun x => Subtype.ext x.2
      have hQ2k : ∀ x : Q2, M2 • x = 0 := fun x => Subtype.ext x.2
      have h1tor : ∀ e : Nat, (addTorsion P1 p e).card = (addTorsion Q1 p e).card := fun e => by
        have hcop_pe : Nat.Coprime (p ^ e) M2 := by
          refine Nat.Coprime.pow_left _ (Nat.Coprime.prod_right (fun q hq => ?_))
          exact Nat.Coprime.pow_right _ ((Nat.coprime_primes hp (hS_primes q hq)).mpr (fun h => hpS (h ▸ hq)))
        have hL : (addTorsion P' p e).card = (addTorsion P1 p e).card :=
          (addTorsion_card_congr eP p e).trans (addTorsion_prod_coprime hcop_pe hP2k)
        have hR : (addTorsion Q' p e).card = (addTorsion Q1 p e).card :=
          (addTorsion_card_congr eQ p e).trans (addTorsion_prod_coprime hcop_pe hQ2k)
        exact hL.symm.trans ((ht p (Finset.mem_cons_self p S) e).trans hR)
      have h2tor : ∀ q ∈ S, ∀ e : Nat, (addTorsion P2 q e).card = (addTorsion Q2 q e).card := fun q hq e => by
        have hcop_qe : Nat.Coprime (q ^ e) M1 :=
          Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _
            ((Nat.coprime_primes (hS_primes q hq) hp).mpr (fun h => hpS (h ▸ hq))))
        have hL : (addTorsion P' q e).card = (addTorsion P2 q e).card :=
          ((addTorsion_card_congr eP q e).trans
            (addTorsion_card_congr (AddEquiv.prodComm (M := P1) (N := P2)) q e)).trans
            (addTorsion_prod_coprime hcop_qe hP1k)
        have hR : (addTorsion Q' q e).card = (addTorsion Q2 q e).card :=
          ((addTorsion_card_congr eQ q e).trans
            (addTorsion_card_congr (AddEquiv.prodComm (M := Q1) (N := Q2)) q e)).trans
            (addTorsion_prod_coprime hcop_qe hQ1k)
        exact hL.symm.trans ((ht q (Finset.mem_cons_of_mem hq) e).trans hR)
      obtain ⟨iso1⟩ := pgroup_iso_of_torsion_eq hp hP1k hQ1k h1tor
      obtain ⟨iso2⟩ := ih hS_primes P2 Q2 hP2k hQ2k h2tor
      exact ⟨eP.trans ((AddEquiv.prodCongr iso1 iso2).trans eQ.symm)⟩
  have hprodN := prod_primeFactors_pow_eq_self hN
  exact hmain N.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) P Q
    (by rwa [hprodN]) (by rwa [hprodN]) htor


end
end PEqualNP.Outside.L_lib_2565_aux

open Finset
namespace PEqualNP.Outside.L_lib_2565_aux.GroupPortCode

def radix (s i : Nat) := (s + i + 1) / (i+1)

theorem radix_pos {s i : Nat} : 0 < radix s i := by
  apply Nat.div_pos <;> omega

theorem radix_product (s : Nat) :
    (∏ i ∈ range s, radix s i) ≤ 2^(2*s) := by
  have step : (∏ i ∈ range s, (i+1) * radix s i) ≤ ∏ i ∈ range s, (s+1+i) := by
    apply prod_le_prod
    intro i hi
    unfold radix
    simpa only [Nat.mul_comm (i+1), show s+i+1 = s+1+i by omega] using
      Nat.div_mul_le_self (s+i+1) (i+1)
  rw [prod_mul_distrib, prod_range_add_one_eq_factorial, ← Nat.ascFactorial_eq_prod_range,
     Nat.ascFactorial_eq_factorial_mul_choose] at step
  have h := Nat.le_of_mul_le_mul_left step (Nat.factorial_pos s)
  simpa [two_mul] using h.trans (Nat.choose_le_two_pow (s+s) s)

def mass {s : Nat} (v : Fin s → Nat) : Nat := ∑ i, (i.val+1)*v i

lemma quot_budget {s : Nat} (v : Fin s → Nat) (h : mass v ≤ s*s) :
    (∑ i, v i / radix s i.val) ≤ s := by
  cases s with
  | zero => simp
  | succ t =>
    have component (i : Fin (t+1)) :
        (t+1) * (v i / radix (t+1) i.val) ≤ (i.val+1)*v i := by
      have rem := Nat.mod_lt (t+1+i.val+1) (show 0 < i.val+1 by omega)
      have div := Nat.div_add_mod (t+1+i.val+1) (i.val+1)
      have mult : t+1 ≤ (i.val+1) * radix (t+1) i.val := by unfold radix; omega
      calc
        _ ≤ ((i.val+1)*radix (t+1) i.val) * (v i / radix (t+1) i.val) :=
          Nat.mul_le_mul_right _ mult
        _ ≤ (i.val+1)*v i := by
          rw [Nat.mul_assoc]
          exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
    have bound := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => component i)
    have big : (t+1) * (∑ i, v i / radix (t+1) i.val) ≤ (t+1)*(t+1) := by
      rw [Finset.mul_sum]
      exact bound.trans h
    exact Nat.le_of_mul_le_mul_left big (by omega)

def quotas {s : Nat} (q : Fin s → Nat) (h : (∑ i, q i) ≤ s) : Sym (Option (Fin s)) s :=
  ⟨(∑ i, Multiset.replicate (q i) (some i)) + Multiset.replicate (s-∑ i, q i) none, by
    simp [Multiset.card_sum, Nat.add_sub_of_le h]⟩

lemma quotas_read {s : Nat} (q : Fin s → Nat) (h : (∑ i, q i) ≤ s) (j : Fin s) :
    (quotas q h).val.count (some j) = q j := by
  simp [quotas, Multiset.count_sum', Multiset.count_replicate]

def boundedCode {s : Nat} (v : {v : Fin s → Nat // mass v ≤ s*s}) :
    Sym (Option (Fin s)) s × ((i : Fin s) → Fin (radix s i.val)) :=
  (quotas (fun i => v.val i / radix s i.val) (quot_budget v.val v.property),
    fun i => ⟨v.val i % radix s i.val, Nat.mod_lt _ radix_pos⟩)

lemma boundedCode_injective {s : Nat} : Function.Injective (@boundedCode s) := by
  intro v w h
  apply Subtype.ext
  funext i
  have hq := congrArg (fun p : Sym (Option (Fin s)) s × ((j : Fin s) → Fin (radix s j.val)) =>
    p.1.val.count (some i)) h
  have hr := congrArg (fun p : Sym (Option (Fin s)) s × ((j : Fin s) → Fin (radix s j.val)) =>
    (p.2 i).val) h
  simp only [boundedCode, quotas_read] at hq hr
  have eqv := Nat.div_add_mod (v.val i) (radix s i.val)
  have eqw := Nat.div_add_mod (w.val i) (radix s i.val)
  rw [hq, hr] at eqv
  omega

theorem bounded_encode (s : Nat) :
    Nonempty ({v : Fin s → Nat // mass v ≤ s*s} ↪ Fin (2^(4*s))) := by
  classical
  let B := Sym (Option (Fin s)) s × ((i : Fin s) → Fin (radix s i.val))
  have bc : Fintype.card B ≤ 2^(4*s) := by
    rw [show Fintype.card B = Fintype.card (Sym (Option (Fin s)) s) *
          Fintype.card ((i : Fin s) → Fin (radix s i.val)) from Fintype.card_prod _ _]
    rw [Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_fin, Fintype.card_pi]
    simp only [Fintype.card_fin]
    rw [Fin.prod_univ_eq_prod_range (radix s) s]
    have left : (s+1+s-1).choose s ≤ 2^(2*s) := by
      rw [show s+1+s-1=2*s by omega]
      exact Nat.choose_le_two_pow _ _
    have both := Nat.mul_le_mul left (radix_product s)
    rwa [← pow_add, show 2*s+2*s=4*s by omega] at both
  exact ⟨(⟨boundedCode, boundedCode_injective⟩ : _ ↪ B).trans
    ((Fintype.equivFin B).toEmbedding.trans (Fin.castLEEmb bc))⟩

def counts (s : Nat) (A : Multiset Nat) : Fin s → Nat := fun i => A.count (i.val+1)

lemma counts_mass (s : Nat) (A : Multiset Nat) (h : ∀ x ∈ A, 0 < x ∧ x ≤ s) :
    mass (counts s A) = A.sum := by
  induction A using Multiset.induction_on with
  | empty => simp [mass, counts]
  | cons a A ih =>
    obtain ⟨ha, hs⟩ := h a (Multiset.mem_cons_self _ _)
    let j : Fin s := ⟨a-1, by omega⟩
    have hj : j.val+1 = a := by dsimp [j]; omega
    have upd (i : Fin s) : counts s (a ::ₘ A) i = counts s A i + (if i=j then 1 else 0) := by
      by_cases e : i=j
      · subst i; simp [counts,hj]
      · have ne : i.val+1 ≠ a := by
          intro same
          apply e
          apply Fin.ext
          omega
        simp [counts, Multiset.count_cons_of_ne ne, e]
    have old := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    simp only [mass, upd, Nat.mul_add, Finset.sum_add_distrib, Multiset.sum_cons] at old ⊢
    rw [old]
    simp [mul_ite, hj, Nat.add_comm]

lemma counts_injective {s : Nat} {A B : Multiset Nat}
    (ha : ∀ x ∈ A, 0 < x ∧ x ≤ s) (hb : ∀ x ∈ B, 0 < x ∧ x ≤ s)
    (h : counts s A = counts s B) : A = B := by
  apply Multiset.ext.mpr
  intro i
  by_cases hi : 0 < i ∧ i ≤ s
  · let j : Fin s := ⟨i-1, by omega⟩
    have hj : j.val+1=i := by dsimp [j]; omega
    simpa [counts,hj] using congrFun h j
  · have na : i ∉ A := fun mem => hi (ha _ mem)
    have nb : i ∉ B := fun mem => hi (hb _ mem)
    simp [Multiset.count_eq_zero.mpr na, Multiset.count_eq_zero.mpr nb]

def diagram (A : Multiset Nat) (h : ∀ x ∈ A, 0 < x) := YoungDiagram.ofPartition
  (⟨A, fun {x} hx => h x hx, rfl⟩ : Nat.Partition A.sum)

lemma diagram_rows {A : Multiset Nat} {h} : ((diagram A h).rowLens : Multiset Nat) = A := by
  simp [diagram]

lemma diagram_rows_injective {D E : YoungDiagram} (h : (D.rowLens : Multiset Nat) = E.rowLens) :
    D = E := by
  have hs : D.card = E.card := by
    have v := congrArg Multiset.sum h
    simpa [YoungDiagram.sum_rowLens_eq_card] using v
  have he : D.toPartition rfl = E.toPartition hs.symm := by
    ext1
    exact h
  have ee := congrArg YoungDiagram.ofPartition he
  simpa using ee

def conjug (A : Multiset Nat) (h : ∀ x ∈ A, 0 < x) : Multiset Nat :=
  (diagram A h).transpose.rowLens

lemma conjug_bounds {A : Multiset Nat} {h} : ∀ x ∈ conjug A h, 0 < x ∧ x ≤ A.card := by
  intro x hx
  change x ∈ (diagram A h).transpose.rowLens at hx
  refine ⟨YoungDiagram.pos_of_mem_rowLens _ _ hx, ?_⟩
  rw [YoungDiagram.rowLens, List.mem_map] at hx
  obtain ⟨i, _, e⟩ := hx
  rw [← e, YoungDiagram.rowLen_transpose]
  have hlen := (diagram A h).colLen_anti 0 i (Nat.zero_le _)
  have eq := congrArg Multiset.card (@diagram_rows A h)
  have eq' : (diagram A h).rowLens.length = A.card := by simpa using eq
  simpa [← YoungDiagram.length_rowLens, eq'] using hlen

lemma conjug_sum {A : Multiset Nat} {h} : (conjug A h).sum = A.sum := by
  simp [conjug, diagram, YoungDiagram.sum_rowLens_eq_card]

lemma conjug_injective {A B : Multiset Nat} {ha hb} (h : conjug A ha = conjug B hb) : A = B := by
  have e := (YoungDiagram.transpose_eq_iff).mp (diagram_rows_injective h)
  rw [← @diagram_rows A ha, ← @diagram_rows B hb, e]

abbrev DiagramsUpTo (k : Nat) := {A : Multiset Nat // (∀ x ∈ A, 0 < x) ∧ A.sum ≤ k}

lemma card_mul_le_sum {s} (A : Multiset Nat) (h : ∀ i ∈ A, s ≤ i) : A.card*s ≤ A.sum := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih =>
    have h1 := h a (Multiset.mem_cons_self _ _)
    have h2 := ih (fun i hi => h i (Multiset.mem_cons_of_mem hi))
    simp only [Multiset.card_cons, Multiset.sum_cons, Nat.add_mul, Nat.one_mul]
    omega

def splitCounts (s : Nat) (A : Multiset Nat) (pos : ∀ a ∈ A, 0 < a) :
    (Fin s → Nat) × (Fin s → Nat) :=
  let little := A.filter (fun a => a ≤ s)
  let large := A.filter (fun a => ¬ a ≤ s)
  let hh : ∀ a ∈ large, 0 < a := fun a ha => pos a (Multiset.mem_filter.mp ha).1
  (counts s little, counts s (conjug large hh))

lemma split_bounds {s k} (A : DiagramsUpTo k) (hs : k < s*s) :
    mass (splitCounts s A.val A.property.1).1 ≤ s*s ∧
    mass (splitCounts s A.val A.property.1).2 ≤ s*s := by
  let L := A.val.filter (fun a => a ≤ s)
  let H := A.val.filter (fun a => ¬ a ≤ s)
  have hpos : ∀ a ∈ H, 0 < a := fun a ha => A.property.1 a (Multiset.mem_filter.mp ha).1
  have decomp : L + H = A.val := Multiset.filter_add_not _ _
  have le_sum : L.sum + H.sum ≤ k := by
    rw [← Multiset.sum_add, decomp]
    exact A.property.2
  have cardCost := card_mul_le_sum (s := s) H (fun a ha => Nat.le_of_lt (Nat.lt_of_not_ge (Multiset.mem_filter.mp ha).2))
  have small_card : H.card ≤ s := by
    by_contra! big
    have hh := Nat.mul_le_mul_right s (Nat.le_of_lt big)
    omega
  constructor
  · change mass (counts s L) ≤ _
    rw [counts_mass _ _ (fun a ha => ⟨A.property.1 _ (Multiset.mem_filter.mp ha).1,(Multiset.mem_filter.mp ha).2⟩)]
    change L.sum ≤ s*s
    omega
  · change mass (counts s (conjug H hpos)) ≤ _
    rw [counts_mass _ _ (fun a ha => ⟨(conjug_bounds a ha).1,(conjug_bounds a ha).2.trans small_card⟩),conjug_sum]
    omega

lemma split_injective {s k} (hs : k < s*s) (A B : DiagramsUpTo k)
    (e : splitCounts s A.val A.property.1 = splitCounts s B.val B.property.1) : A = B := by
  let little (v : DiagramsUpTo k) := v.val.filter (fun i => i ≤ s)
  let large (v : DiagramsUpTo k) := v.val.filter (fun i => ¬ i ≤ s)
  have pos (v : DiagramsUpTo k) : ∀ i ∈ large v, 0 < i := fun i hi => v.property.1 i (Multiset.mem_filter.mp hi).1
  have small (v : DiagramsUpTo k) : ∀ i ∈ little v, 0 < i ∧ i ≤ s := fun i hi =>
    ⟨v.property.1 i (Multiset.mem_filter.mp hi).1,(Multiset.mem_filter.mp hi).2⟩
  have largeCard (v : DiagramsUpTo k) : (large v).card ≤ s := by
    have decomp : little v + large v = v.val := Multiset.filter_add_not _ _
    have hh := congrArg Multiset.sum decomp
    rw [Multiset.sum_add] at hh
    have sz := v.property.2
    have h := card_mul_le_sum (s := s) (large v) (fun a ha => Nat.le_of_lt (Nat.lt_of_not_ge (Multiset.mem_filter.mp ha).2))
    by_contra! big
    have hh' := Nat.mul_le_mul_right s (Nat.le_of_lt big)
    omega
  have largeBound (v : DiagramsUpTo k) : ∀ i ∈ conjug (large v) (pos v), 0 < i ∧ i ≤ s := fun i hi =>
    ⟨(conjug_bounds i hi).1,(conjug_bounds i hi).2.trans (largeCard v)⟩
  have left : little A = little B := counts_injective (small A) (small B) (congrArg Prod.fst e)
  have right : large A = large B := conjug_injective (counts_injective (largeBound A) (largeBound B) (congrArg Prod.snd e))
  apply Subtype.ext
  calc
    A.val = little A + large A := (Multiset.filter_add_not _ _).symm
    _ = little B + large B := by rw [left,right]
    _ = B.val := Multiset.filter_add_not _ _

theorem encode_profiles (k : Nat) (hk : 0 < k) :
    Nonempty (DiagramsUpTo k ↪ Fin (2^(16*k.sqrt))) := by
  classical
  let s := k.sqrt+1
  have hs : k < s*s := Nat.lt_succ_sqrt k
  obtain ⟨enc⟩ := bounded_encode s
  let pair (A : DiagramsUpTo k) : Fin (2^(4*s)) × Fin (2^(4*s)) :=
    (enc ⟨_,(split_bounds A hs).1⟩,enc ⟨_,(split_bounds A hs).2⟩)
  have inj : Function.Injective pair := by
    intro A B h
    apply split_injective hs A B
    apply Prod.ext
    · exact congrArg Subtype.val (enc.injective (congrArg Prod.fst h))
    · exact congrArg Subtype.val (enc.injective (congrArg Prod.snd h))
  have pos : 1 ≤ k.sqrt := Nat.le_sqrt.mpr (by omega)
  have fit : 2^(4*s)*2^(4*s) ≤ 2^(16*k.sqrt) := by
    rw [←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    dsimp [s]
    omega
  exact ⟨(⟨pair,inj⟩ : DiagramsUpTo k ↪ _).trans (finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb fit))⟩

end PEqualNP.Outside.L_lib_2565_aux.GroupPortCode

namespace PEqualNP.Outside.L_lib_2565_aux
open Finset GroupPortCode
open scoped Classical
noncomputable section

def torValue (p e : Nat) (D : Multiset Nat) : Nat :=
  p ^ (D.map (min e)).sum

lemma torsion_diagram {N : Nat} (hN : 0 < N)
    {A : Type} [Fintype A] [AddCommGroup A] (hAdvd : Fintype.card A ∣ N)
    {p : Nat} (hpN : p ∈ N.primeFactors) :
    ∃ D : DiagramsUpTo (N.factorization p),
      ∀ e : Nat, (addTorsion A p e).card = torValue p e D.val := by
  have hp := Nat.prime_of_mem_primeFactors hpN
  haveI : NeZero p := ⟨hp.ne_zero⟩
  set m := N.factorization p
  set M1 := p ^ m
  set M2 := N / M1
  have hM1dvd : M1 ∣ N := Nat.ordProj_dvd N p
  have hNsplit : M1 * M2 = N := Nat.mul_div_cancel' hM1dvd
  have hcop : Nat.Coprime M1 M2 := by
    refine Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.mpr ?_)
    intro hpdvd
    have hsucc : p ^ (m + 1) ∣ N := by
      rw [← hNsplit, pow_succ]
      exact mul_dvd_mul_left M1 hpdvd
    have hle := (hp.pow_dvd_iff_le_factorization (ne_of_gt hN)).mp hsucc
    omega
  have hAkill : ∀ x : A, (M1 * M2) • x = 0 := fun x => by
    rw [hNsplit]
    obtain ⟨t, ht⟩ := hAdvd; rw [ht, mul_comm, mul_nsmul', card_nsmul_eq_zero, smul_zero]
  obtain ⟨eA⟩ := coprime_split_equiv hcop hAkill
  set A1 := nsmulKernel A M1
  set A2 := nsmulKernel A M2
  have hA1k : ∀ x : A1, (p ^ m) • x = 0 := fun x => Subtype.ext x.2
  have hA2k : ∀ x : A2, M2 • x = 0 := fun x => Subtype.ext x.2
  obtain ⟨M, L, hLb, hLd, ⟨e1⟩⟩ := pgroup_cyclic_decomp hp (Fintype.card A1) A1 (le_refl _) hA1k
  let s : Nat → Nat := fun e => ∑ k : Fin M, min e (L k)
  have htor : ∀ e : Nat, (addTorsion A p e).card = p ^ (s e) := fun e => by
    have hcop_pe : Nat.Coprime (p ^ e) M2 := Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.mpr (by
      intro hpdvd
      have hsucc : p ^ (m + 1) ∣ N := by rw [← hNsplit, pow_succ]; exact mul_dvd_mul_left M1 hpdvd
      have hle := (hp.pow_dvd_iff_le_factorization (ne_of_gt hN)).mp hsucc
      omega))
    calc (addTorsion A p e).card
        = (addTorsion (A1 × A2) p e).card := addTorsion_card_congr eA p e
      _ = (addTorsion A1 p e).card := addTorsion_prod_coprime hcop_pe hA2k
      _ = (addTorsion ((k : Fin M) → ZMod (p ^ L k)) p e).card := addTorsion_card_congr e1 p e
      _ = p ^ (s e) := card_addTorsion_pi_zmod hp L e
  have hcardA1 : Fintype.card A1 = p ^ (s m) := by
    have h1 : Fintype.card A1 = (addTorsion A1 p m).card := by
      have hall : addTorsion A1 p m = Finset.univ := by
        ext x; simp [addTorsion, hA1k x]
      rw [hall, Finset.card_univ]
    rw [h1, addTorsion_card_congr e1 p m, card_addTorsion_pi_zmod hp L m]

  have div : Fintype.card A1 ∣ N := (by simpa only [Nat.card_eq_fintype_card] using AddSubgroup.card_addSubgroup_dvd_card A1 : Fintype.card A1 ∣ Fintype.card A).trans hAdvd
  rw [hcardA1] at div
  have weight := (hp.pow_dvd_iff_le_factorization hN.ne').mp div
  let D := (Finset.univ : Finset (Fin M)).val.map L
  have Dpos : ∀ x ∈ D, 0 < x := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hx
    exact (hLb j).1
  have Dsum : D.sum = s m := by
    dsimp [D,s]
    exact Finset.sum_congr rfl (fun j _ => (Nat.min_eq_right (hLb j).2).symm)
  refine ⟨⟨D,Dpos,Dsum ▸ weight⟩,?_⟩
  intro e
  rw [htor]
  unfold torValue
  dsimp only [D,s]
  rw [Multiset.map_map, Finset.sum_map_val]
  rfl

abbrev Primes (n : Nat) := {p // p ∈ n.primeFactors}
abbrev Axis (n : Nat) := (p : Primes n) → DiagramsUpTo (n.factorization p)
def width0 (n : Nat) := 16 * ∑ p ∈ n.primeFactors, (n.factorization p).sqrt

lemma axis_embed {n : Nat} (hn : 0 < n) :
    Nonempty (Axis n ↪ Fin (2^width0 n)) := by
  classical
  have enc (p : Primes n) := encode_profiles (n.factorization p)
    ((Nat.prime_of_mem_primeFactors p.property).factorization_pos_of_dvd hn.ne'
      (Nat.dvd_of_mem_primeFactors p.property))
  let F (p : Primes n) := Fin (2^(16*(n.factorization p).sqrt))
  let en : Axis n ↪ ((p : Primes n) → F p) :=
    ⟨fun A p => (enc p).some (A p), fun A B h => funext (fun p => (enc p).some.injective (congrFun h p))⟩
  have card : Fintype.card ((p : Primes n) → F p) = 2^width0 n := by
    rw [Fintype.card_pi]
    simp only [F,Fintype.card_fin]
    rw [Finset.prod_pow_eq_pow_sum, ←Finset.mul_sum, width0]
    congr 2
    exact Finset.sum_attach n.primeFactors (fun p => (n.factorization p).sqrt)
  exact ⟨en.trans ((Fintype.equivFinOfCardEq card).toEmbedding)⟩

lemma pow_width {n : Nat} (hn : 0<n) : 2^(width0 n) ≤ n^16 := by
  have small (a : Nat) : a.sqrt ≤ a := Nat.sqrt_le_self a
  have h : 2^(∑ p ∈ n.primeFactors, (n.factorization p).sqrt) ≤ n := by
    calc
     _ ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      conv_lhs => rw [←Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_le_prod
      intro p hp
      have le := (Nat.prime_of_mem_primeFactors hp).two_le
      exact (Nat.pow_le_pow_right (by decide) (small _)).trans (Nat.pow_le_pow_left le _)
     _ = n := prod_primeFactors_pow_eq_self hn
  rw [width0,Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left h _

lemma torValue_trunc {k} (D : DiagramsUpTo k) (p e : Nat) :
    torValue p e D.val = torValue p (min e k) D.val := by
  unfold torValue
  congr 2
  apply Multiset.map_congr rfl
  intro i hi
  have le : i ≤ k := by
    obtain ⟨u, hu⟩ := Multiset.exists_cons_of_mem hi
    have h := D.property.2
    rw [hu,Multiset.sum_cons] at h
    omega
  omega

lemma sym_torsions {n} (positive : 0<n) {w : Pair n} (hw : isPiece w) (hab : abelSet (symSet w)) :
    ∃ D : Axis n, ∀ (p : Primes n) e, torsionCard (symSet w) p e = torValue p e (D p).val := by
  classical
  letI : CommGroup (symSubgroup w) := { mul_comm := fun a b => Subtype.ext (hab a.1 a.2 b.1 b.2) }
  have dvd : Fintype.card (Additive (symSubgroup w)) ∣ n := by
    rw [(Fintype.card_of_bijective Additive.ofMul.bijective).symm]
    exact (free_hom_orbit_decomp (symSubgroup w).subtype
      (fun a x hfix => Subtype.ext (sym_free_of_piece hw a.2 hfix))).1
  have transfer (p e : Nat) : (addTorsion (Additive (symSubgroup w)) p e).card = torsionCard (symSet w) p e := by
    unfold addTorsion torsionCard
    refine Finset.card_bij (fun x _ => (Additive.toMul x).1) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨(Additive.toMul x).2, ?_⟩
      exact congrArg Subtype.val (by simpa using congrArg Additive.toMul hx)
    · intro x1 _ x2 _ h; exact Additive.toMul.injective (Subtype.ext h)
    · intro g hg
      obtain ⟨hgW, hgpow⟩ := Finset.mem_filter.mp hg
      refine ⟨Additive.ofMul ⟨g, hgW⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply Additive.toMul.injective; exact Subtype.ext (by simpa using hgpow)
  have oneP (p : Primes n) := torsion_diagram positive dvd p.property
  refine ⟨fun p => (oneP p).choose, fun p e => ?_⟩
  exact (transfer p e).symm.trans ((oneP p).choose_spec e)

end
end PEqualNP.Outside.L_lib_2565_aux

namespace PEqualNP.Outside.L_lib_2565_aux

open Finset GroupPortCode
open scoped Classical
noncomputable section

abbrev Query (n : Nat) := (p : Primes n) × Fin (n.factorization p + 1)
abbrev Reply (n : Nat) := Query n → Nat

def probeExp {n} (q : Query n) : Nat := q.1.val ^ q.2.val

lemma probeExp_le {n} (hn : 0 < n) (q : Query n) : probeExp q ≤ n :=
  (Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors q.1.property).pos (Nat.le_of_lt_succ q.2.isLt)).trans
    (Nat.le_of_dvd hn (Nat.ordProj_dvd _ _))

def observed {n} (w : Pair n) : Reply n := fun q => torsionCard (symSet w) q.1 q.2
def predict {n} (A : Axis n) : Reply n := fun q => torValue q.1 q.2 (A q.1).val

def sigSet (n : Nat) : Finset (Reply n) :=
  ((Finset.univ : Finset (Pair n)).filter (fun w => isPiece w ∧ abelSet (symSet w))).image observed

abbrev Sig (n : Nat) := ↥(sigSet n)
abbrev Key (n : Nat) := Option (Sig n)

lemma sigWitness {n} (s : Sig n) : ∃ w : Pair n,
    (isPiece w ∧ abelSet (symSet w)) ∧ observed w = s.val := by
  simpa [sigSet] using s.property

lemma sig_embed {n} (hn : 0<n) : Nonempty (Sig n ↪ Fin (2^width0 n)) := by
  have model (s : Sig n) : ∃ A : Axis n, predict A = s.val := by
    obtain ⟨w, ⟨hw,ha⟩, he⟩ := sigWitness s
    obtain ⟨D,hs⟩ := sym_torsions hn hw ha
    refine ⟨D, Eq.trans (b := observed w) ?_ he⟩
    funext q
    exact (hs q.1 q.2).symm
  let pick : Sig n ↪ Axis n := ⟨fun s => (model s).choose, fun s t e =>
    Subtype.ext ((model s).choose_spec.symm.trans ((congrArg predict e).trans (model t).choose_spec))⟩
  exact ⟨pick.trans (axis_embed hn).some⟩

lemma key_bound {n} (hn : 0<n) : Fintype.card (Key n) ≤ 2^(1+width0 n) := by
  have h := Fintype.card_le_of_embedding (sig_embed hn).some
  simp only [Fintype.card_fin] at h
  rw [pow_add, pow_one]
  simp only [Key,Fintype.card_option]
  have := Nat.two_pow_pos (width0 n)
  omega

def key {n} (w : Pair n) : Key n :=
  if a : abelSet (symSet w) ∧ observed w ∈ sigSet n then some ⟨_,a.2⟩ else none

lemma key_none {n} (w : Pair n) (hw : isPiece w) :
    key w = none ↔ ¬ abelSet (symSet w) := by
  have mem (a : abelSet (symSet w)) : observed w ∈ sigSet n :=
    Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw,a⟩,rfl⟩
  by_cases a : abelSet (symSet w)
  · rw [key,dif_pos ⟨a,mem a⟩]
    constructor
    · intro h
      cases h
    · intro h
      exact False.elim (h a)
  · rw [key,dif_neg (fun h => a h.1)]
    exact ⟨fun _ => a,fun _ => rfl⟩

lemma key_some {n} (w : Pair n) (hw : isPiece w) (s : Sig n) :
    key w = some s ↔ abelSet (symSet w) ∧ observed w = s.val := by
  unfold key
  split_ifs with h
  · exact ⟨fun e => ⟨h.1,congrArg Subtype.val (Option.some.inj e)⟩, fun he => congrArg some (Subtype.ext he.2)⟩
  · simp only [reduceCtorEq, false_iff,not_and]
    intro ha he
    exact h ⟨ha,he ▸ s.property⟩

lemma sym_dvd {n} {w : Pair n} (hw : isPiece w) : Fintype.card (Additive (symSubgroup w)) ∣ n := by
  rw [(Fintype.card_of_bijective Additive.ofMul.bijective).symm]
  exact (free_hom_orbit_decomp (symSubgroup w).subtype
    (fun a x hfix => Subtype.ext (sym_free_of_piece hw a.2 hfix))).1

lemma sym_iso {n} (hn : 0<n) {w v : Pair n} (hw : isPiece w) (hv : isPiece v)
    (ha : abelSet (symSet w)) (hb : abelSet (symSet v)) (eq : observed w = observed v) :
    Nonempty (symSubgroup w ≃* symSubgroup v) := by
  letI : CommGroup (symSubgroup w) := { mul_comm := fun a b => Subtype.ext (ha a.1 a.2 b.1 b.2) }
  letI : CommGroup (symSubgroup v) := { mul_comm := fun a b => Subtype.ext (hb a.1 a.2 b.1 b.2) }
  have transferw (p e : Nat) :
      (addTorsion (Additive (symSubgroup w)) p e).card = torsionCard (symSet w) p e := by
    unfold addTorsion torsionCard
    refine Finset.card_bij (fun x _ => (Additive.toMul x).1) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨(Additive.toMul x).2, ?_⟩
      exact congrArg Subtype.val (by simpa using congrArg Additive.toMul hx)
    · intro x1 _ x2 _ h; exact Additive.toMul.injective (Subtype.ext h)
    · intro g hg
      obtain ⟨hgW, hgpow⟩ := Finset.mem_filter.mp hg
      refine ⟨Additive.ofMul ⟨g, hgW⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply Additive.toMul.injective; exact Subtype.ext (by simpa using hgpow)
  have transferv (p e : Nat) :
      (addTorsion (Additive (symSubgroup v)) p e).card = torsionCard (symSet v) p e := by
    unfold addTorsion torsionCard
    refine Finset.card_bij (fun x _ => (Additive.toMul x).1) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨(Additive.toMul x).2, ?_⟩
      exact congrArg Subtype.val (by simpa using congrArg Additive.toMul hx)
    · intro x1 _ x2 _ h; exact Additive.toMul.injective (Subtype.ext h)
    · intro g hg
      obtain ⟨hgW, hgpow⟩ := Finset.mem_filter.mp hg
      refine ⟨Additive.ofMul ⟨g, hgW⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply Additive.toMul.injective; exact Subtype.ext (by simpa using hgpow)
  obtain ⟨A,hA⟩ := sym_torsions hn hw ha
  obtain ⟨B,hB⟩ := sym_torsions hn hv hb
  have te (p : Nat) (hp : p ∈ n.primeFactors) (e : Nat) :
      (addTorsion (Additive (symSubgroup w)) p e).card =
      (addTorsion (Additive (symSubgroup v)) p e).card := by
    let u : Primes n := ⟨p,hp⟩
    let j : Fin (n.factorization p+1) := ⟨min e (n.factorization p),Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
    have he := congrFun eq ⟨u,j⟩
    change torsionCard (symSet w) u j = torsionCard (symSet v) u j at he
    rw [hA,hB] at he
    rw [transferw,transferv,show p = u.val from rfl,hA,hB,torValue_trunc (A u),torValue_trunc (B u)]
    exact he
  obtain ⟨eAdd⟩ := abelian_iso_of_torsion_eq hn (sym_dvd hw) (sym_dvd hv) te
  exact ⟨{ toFun := fun a => Additive.toMul (eAdd (Additive.ofMul a))
           invFun := fun b => Additive.toMul (eAdd.symm (Additive.ofMul b))
           left_inv := fun a => by simp
           right_inv := fun a => by simp
           map_mul' := fun a b => by
             simpa [ofMul_mul,toMul_add] using congrArg Additive.toMul (eAdd.map_add (Additive.ofMul a) (Additive.ofMul b)) }⟩

lemma count_source_iso {n : Nat} {w z t : Pair n}
    (hw : isPiece w) (hz : isPiece z) (ht : isPiece t)
    (ha : abelSet (symSet w)) (e : symSubgroup z ≃* symSubgroup t) :
    countVal w z = countVal w t := by
  have card : (symSet z).card = (symSet t).card := by
    rw [←card_symSubgroup,←card_symSubgroup]
    exact Fintype.card_congr e.toEquiv
  have emb : (mulEmb w z).card = (mulEmb w t).card := by
    refine Finset.card_bij (fun f _ x => f (e.symm x)) ?_ ?_ ?_
    · intro f hf
      obtain ⟨hi,hm⟩ := mem_mulEmb.mp hf
      exact mem_mulEmb.mpr ⟨hi.comp e.symm.injective,fun x y => by rw [map_mul,hm]⟩
    · intro f _ g _ h
      funext x
      simpa using congrFun h (e x)
    · intro g hg
      obtain ⟨hi,hm⟩ := mem_mulEmb.mp hg
      refine ⟨fun x => g (e x), mem_mulEmb.mpr ⟨hi.comp e.injective,fun x y => by rw [map_mul,hm]⟩,?_⟩
      funext x
      simp
  have h := countVal_mul_card_abel hw hz ha
  rw [card,emb] at h
  exact Nat.eq_of_mul_eq_mul_right (sym_card_pos w) (h.trans (countVal_mul_card_abel hw ht ha).symm)

lemma nonabel_count {n} {w z : Pair n} (hw : isPiece w) (hz : isPiece z)
    (ha : abelSet (symSet w)) (hb : ¬ abelSet (symSet z)) : countVal w z = 0 := by
  have empty : mulEmb w z = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f hf
    obtain ⟨hinj,hm⟩ := mem_mulEmb.mp hf
    apply hb
    intro g hg h hh
    let x : symSubgroup z := ⟨g,hg⟩
    let y : symSubgroup z := ⟨h,hh⟩
    have xy : x*y=y*x := hinj (by
      rw [hm,hm]
      exact Subtype.ext (ha _ (f x).property _ (f y).property))
    exact congrArg Subtype.val xy
  have h := countVal_mul_card_abel hw hz ha
  rw [empty] at h
  simp only [Finset.card_empty,zero_mul,Nat.mul_eq_zero] at h
  exact h.resolve_right (sym_card_pos w).ne'

def readCount {n} (a b : Key n) : Nat :=
  match a,b with
  | some s, some t => countVal (sigWitness s).choose (sigWitness t).choose
  | _,_ => 0

lemma readCount_key {n} (hn : 0<n) {w z : Pair n} (hw : isPiece w) (hz : isPiece z)
    (ha : abelSet (symSet w)) : readCount (key w) (key z) = countVal w z := by
  cases hk : key w with
  | none => exact False.elim ((key_none w hw).mp hk ha)
  | some s =>
    obtain ⟨_,hs⟩ := (key_some w hw s).mp hk
    cases hl : key z with
    | none => exact (nonabel_count hw hz ha ((key_none z hz).mp hl)).symm
    | some t =>
      obtain ⟨hb,ht⟩ := (key_some z hz t).mp hl
      obtain ⟨⟨hw',ha'⟩,h1⟩ := (sigWitness s).choose_spec
      obtain ⟨⟨hz',hb'⟩,h2⟩ := (sigWitness t).choose_spec
      obtain ⟨ew⟩ := sym_iso hn hw' hw ha' ha (h1.trans hs.symm)
      obtain ⟨ez⟩ := sym_iso hn hz' hz hb' hb (h2.trans ht.symm)
      exact (countVal_eq_of_mulEquiv hw' hw hz' ha' ha ew).trans (count_source_iso hw hz' hz ha ez)

end
end PEqualNP.Outside.L_lib_2565_aux

namespace PEqualNP.Outside.L_lib_2565_aux.Ports
open PEqualNP.CircuitLowerBounds PEqualNP.NotPremium PEqualNP.MetaComplexity.NestedCover
open scoped Classical
noncomputable section

structure Inputs (α : Type) (n : Nat) where
  bits : α → List Bool
  len : ∀ x, (bits x).length = n

structure Net {α : Type} {n : Nat} (C : Inputs α n) where
  gates : List Gate
  legal : Basis2 gates
  back : ReadsBack n ⟨gates,0⟩

namespace Net
variable {α : Type} {n : Nat} {C : Inputs α n}

def val (B : Net C) (i : Nat) (x : α) := ((⟨B.gates,i⟩ : Circuit).eval (C.bits x))
def Has (B : Net C) (P : α → Prop) := ∃ i < n+B.gates.length, ∀ x, B.val i x = true ↔ P x
def Ext (B D : Net C) := ∀ {P}, B.Has P → D.Has P
def Grow (B : Net C) (c : Nat) (A : Net C → Prop) :=
  ∃ D, B.Ext D ∧ D.gates.length ≤ B.gates.length+c ∧ A D

def empty (C : Inputs α n) : Net C := ⟨[],by simp [Basis2],by simp [ReadsBack]⟩

lemma Has.congr {B : Net C} {P Q : α → Prop} (h : B.Has P) (eq : ∀ x, P x ↔ Q x) : B.Has Q := by
  obtain ⟨i,hi,he⟩ := h
  exact ⟨i,hi,fun x => (he x).trans (eq x)⟩

lemma input (i : Fin n) : (empty C).Has (fun x => (C.bits x).getD i false = true) := by
  exact ⟨i,by simpa [empty] using i.isLt,fun _ => Iff.rfl⟩

lemma Grow.pure (B : Net C) {A : Net C → Prop} (h : A B) : B.Grow 0 A := ⟨B,fun h => h,by omega,h⟩
lemma Grow.weaken {B : Net C} {A A' : Net C → Prop} {a b : Nat} (h : B.Grow a A)
    (le : a ≤ b) (map : ∀ D, A D → A' D) : B.Grow b A' := by
  obtain ⟨D,e,c,t⟩ := h
  exact ⟨D,e,by omega,map D t⟩
lemma Grow.bind {B : Net C} {A A' : Net C → Prop} {a b : Nat} (h : B.Grow a A)
    (f : ∀ D, B.Ext D → A D → D.Grow b A') : B.Grow (a+b) A' := by
  obtain ⟨D,e,c,t⟩ := h
  obtain ⟨E,e',c',t'⟩ := f D e t
  exact ⟨E,fun h => e' (e h),by omega,t'⟩

lemma wireLen (gs : List Gate) (x : List Bool) :
    ((⟨gs,0⟩ : Circuit).wires x).length = x.length+gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih =>
    simp [Circuit.wires,List.foldl_append] at ih ⊢
    omega

lemma gate (B : Net C) (g : Gate)
    (ok : (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (back : ∀ i ∈ g.inputs, i < n+B.gates.length) :
    B.Grow 1 (fun D => D.Has (fun x => g.op.eval (g.inputs.map fun i => B.val i x) = true)) := by
  let D : Net C := {
    gates := B.gates ++ [g]
    legal := by
      intro g' h
      rcases List.mem_append.mp h with h|h
      · exact B.legal g' h
      · exact (List.mem_singleton.mp h) ▸ ok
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
  have hv (x : α) :
      ((⟨D.gates,0⟩ : Circuit).wires (C.bits x)) =
        ((⟨B.gates,0⟩ : Circuit).wires (C.bits x)) ++
        [g.op.eval (g.inputs.map fun i => B.val i x)] := by
    simp [D,val,Circuit.eval,Circuit.wires,List.foldl_append]
  have hl (x : α) : ((⟨B.gates,0⟩ : Circuit).wires (C.bits x)).length = n+B.gates.length := by
    rw [wireLen,C.len]
  have value (B : Net C) (i) (x : α) : B.val i x =
      ((⟨B.gates,0⟩ : Circuit).wires (C.bits x)).getD i false := rfl
  refine ⟨D,?_,by simp [D],n+B.gates.length,by simp [D],?_⟩
  · intro P h
    obtain ⟨i,hi,he⟩ := h
    refine ⟨i,by simp [D]; omega,fun x => ?_⟩
    rw [value,hv,List.getD_append _ _ _ _ (by rw [hl];exact hi)]
    exact he x
  · intro x
    rw [value,hv,←hl x]
    simp [List.getD_eq_getElem?_getD]

lemma cst (B : Net C) (p : Prop) : B.Grow 1 (fun D => D.Has (fun _ => p)) := by
  by_cases h : p
  · exact (B.gate ⟨.and,[]⟩ (by simp) (by simp)).weaken (le_refl _) fun _ t =>
      t.congr (fun _ => by simp [GateOp.eval,h])
  · exact (B.gate ⟨.or,[]⟩ (by simp) (by simp)).weaken (le_refl _) fun _ t =>
      t.congr (fun _ => by simp [GateOp.eval,h])

lemma meet {B : Net C} {P Q : α → Prop} (a : B.Has P) (b : B.Has Q) :
    B.Grow 1 (fun D => D.Has (fun x => P x ∧ Q x)) := by
  obtain ⟨i,hi,he⟩ := a
  obtain ⟨j,hj,hf⟩ := b
  exact (B.gate ⟨.and,[i,j]⟩ (by simp) (by simp [hi,hj])).weaken (le_refl _) fun _ t =>
    t.congr (fun x => by simp [GateOp.eval,he,hf])

lemma join {B : Net C} {P Q : α → Prop} (a : B.Has P) (b : B.Has Q) :
    B.Grow 1 (fun D => D.Has (fun x => P x ∨ Q x)) := by
  obtain ⟨i,hi,he⟩ := a
  obtain ⟨j,hj,hf⟩ := b
  exact (B.gate ⟨.or,[i,j]⟩ (by simp) (by simp [hi,hj])).weaken (le_refl _) fun _ t =>
    t.congr (fun x => by simp [GateOp.eval,he,hf])

lemma flip {B : Net C} {P : α → Prop} (a : B.Has P) :
    B.Grow 1 (fun D => D.Has (fun x => ¬P x)) := by
  obtain ⟨i,hi,he⟩ := a
  exact (B.gate ⟨.not,[i]⟩ (by simp) (by simp [hi])).weaken (le_refl _) fun _ t =>
    t.congr (fun x => by simpa [GateOp.eval, ← Bool.not_eq_true,he])

lemma collectList {ι : Type} (B : Net C) (l : List ι) (cost : Nat) (P : ι → Net C → Prop)
    (mono : ∀ {B D : Net C}, B.Ext D → ∀ i,P i B → P i D)
    (emit : ∀ D : Net C, B.Ext D → ∀ i ∈ l, D.Grow cost (P i)) :
    B.Grow (l.length*cost) (fun D => ∀ i ∈ l, P i D) := by
  induction l with
  | nil => simpa using (Grow.pure B (A:=fun D => ∀ i ∈ ([] : List ι), P i D) (by simp))
  | cons a l ih =>
    have t := ih (fun D e i hi => emit D e i (by simp [hi]))
    have out := t.bind (b:=cost) (A':=fun E => ∀ i ∈ a::l, P i E) (by
      intro D e haveL
      obtain ⟨E,e',c',ha⟩ := emit D e a (by simp)
      refine ⟨E,e',c',?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | h
      · exact ha
      · exact mono e' i (haveL i h))
    simpa [Nat.succ_mul] using out

lemma collect {ι : Type} [Fintype ι] (B : Net C) (cost : Nat) (P : ι → α → Prop)
    (emit : ∀ D : Net C, B.Ext D → ∀ i, D.Grow cost (fun E => E.Has (P i))) :
    B.Grow (Fintype.card ι*cost) (fun D => ∀ i, D.Has (P i)) := by
  classical
  simpa using B.collectList (Finset.univ : Finset ι).toList cost
    (fun i D => D.Has (P i)) (fun ext _ h => ext h) (fun D ext i _ => emit D ext i)

lemma existsList {ι : Type} (B : Net C) (l : List ι) (P : ι → α → Prop) (h : ∀ i ∈ l,B.Has (P i)) :
    B.Grow (1+l.length) (fun D => D.Has (fun x => ∃ i ∈ l,P i x)) := by
  induction l with
  | nil => simpa using B.cst False
  | cons i l ih =>
    have t := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
    have u := t.bind (fun D ext tail => join (ext (h i (by simp))) tail)
    exact u.weaken (by simp) (fun _ v => v.congr (fun x => by simp))

lemma existsPort {ι : Type} [Fintype ι] (B : Net C) (P : ι → α → Prop) (h : ∀ i, B.Has (P i)) :
    B.Grow (1+Fintype.card ι) (fun D => D.Has (fun x => ∃ i, P i x)) := by
  simpa using B.existsList (Finset.univ : Finset ι).toList P (fun i _ => h i)

lemma forallPort {ι : Type} [Fintype ι] (B : Net C) (P : ι → α → Prop) (h : ∀ i, B.Has (P i)) :
    B.Grow (2+2*Fintype.card ι) (fun D => D.Has (fun x => ∀ i, P i x)) := by
  have ns := B.collect 1 (fun i x => ¬P i x) (fun D ext i => flip (ext (h i)))
  have ex := ns.bind (fun D _ ns => D.existsPort (fun i x => ¬P i x) ns)
  have r := ex.bind (fun _ _ v => flip v)
  exact r.weaken (by omega) (fun D v => v.congr (fun _ => by simp))

end Net
end
end PEqualNP.Outside.L_lib_2565_aux.Ports

namespace PEqualNP.Outside.L_lib_2565_aux.Ports.Net
open scoped Classical
noncomputable section
variable {α ι : Type} {n : Nat} {C : Inputs α n}

def tally (l : List ι) (p : ι → α → Prop) (x : α) : Nat :=
  (l.filter (fun i => decide (p i x))).length

lemma tally_cons (i : ι) (l : List ι) (p : ι → α → Prop) (x : α) :
    tally (i::l) p x = tally l p x + if p i x then 1 else 0 := by
  by_cases h : p i x <;> simp [tally,h]

lemma choosePort {B : Net C} {p a b : α → Prop} (hp : B.Has p) (ha : B.Has a) (hb : B.Has b) :
    B.Grow 4 (fun D => D.Has (fun x => (p x ∧ a x) ∨ (¬p x ∧ b x))) := by
  obtain ⟨D,e,c,h1⟩ := flip hp
  obtain ⟨E,f,d,h2⟩ := meet (e hp) (e ha)
  obtain ⟨F,g,k,h3⟩ := meet (f h1) (f (e hb))
  obtain ⟨G,j,m,h4⟩ := join (g h2) h3
  exact ⟨G,fun h => j (g (f (e h))),by omega,h4⟩

lemma countsList (B : Net C) (l : List ι) (cap : Nat) (p : ι → α → Prop)
    (ports : ∀ i ∈ l,B.Has (p i)) :
    B.Grow ((cap+1) * (1 + 5*l.length)) (fun D => ∀ j : Fin (cap+1),
      D.Has (fun x => tally l p x = j.val)) := by
  induction l with
  | nil =>
    have h := B.collect 1 (fun j : Fin (cap+1) => fun _ : α => 0=j.val) (fun D _ j => D.cst _)
    simpa [tally] using h
  | cons i l ih =>
    have old := ih (fun j hj => ports j (List.mem_cons_of_mem i hj))
    have u := old.bind (b:=(cap+1)*5) (A':=fun F => ∀ j : Fin (cap+1),F.Has (fun x => tally (i::l) p x = j.val)) (by
      intro D keep data
      have h := D.collect 5 (fun j : Fin (cap+1) => fun x => tally (i::l) p x = j.val) (by
        intro E ext j
        obtain ⟨F,ef,sz,fal⟩ := E.cst False
        have pred : F.Has (fun x => 0 < j.val ∧ tally l p x = j.val-1) := by
          by_cases hj : 0 < j.val
          · exact (ef (ext (data ⟨j.val-1,by omega⟩))).congr (fun _ => by simp [hj])
          · exact fal.congr (fun _ => by simp [hj])
        obtain ⟨G,fg,sz',out⟩ := choosePort (ef (ext (keep (ports i (by simp))))) pred (ef (ext (data j)))
        exact ⟨G,fun h => fg (ef h),by omega,out.congr (fun x => by
          rw [tally_cons]
          by_cases b : p i x
          · simp only [b,true_and,not_true_eq_false,false_and,or_false,if_true]
            omega
          · simp [b])⟩)
      simpa using h)
    apply u.weaken _ (fun _ h => h)
    simp only [List.length_cons]
    exact le_of_eq (by ring)

lemma counts {ι : Type} [Fintype ι] (B : Net C) (p : ι → α → Prop) (ports : ∀ i,B.Has (p i)) :
    B.Grow ((Fintype.card ι+1)*(1+5*Fintype.card ι)) (fun D => ∀ j : Fin (Fintype.card ι+1),
      D.Has (fun x => ((Finset.univ : Finset ι).filter (fun i => p i x)).card = j.val)) := by
  have out := B.countsList (Finset.univ : Finset ι).toList (Fintype.card ι) p (fun i _ => ports i)
  apply out.weaken (by simp)
  intro D h j
  refine (h j).congr (fun x => ?_)
  have eq : tally (Finset.univ : Finset ι).toList p x =
      ((Finset.univ : Finset ι).filter (fun i => p i x)).card := by
    rw [tally,←List.toFinset_card_of_nodup]
    · simp
    · exact (Finset.nodup_toList _).filter _
  rw [eq]

end
end PEqualNP.Outside.L_lib_2565_aux.Ports.Net

namespace PEqualNP.Outside.L_lib_2565_aux
open Ports Ports.Net PEqualNP.CircuitLowerBounds PEqualNP.NotPremium
open PEqualNP.Outside.L_lib_2565_aux.RootBank.Proof2534 (Transitive Perms Commutes)
open scoped Classical
noncomputable section

abbrev Valid (n : Nat) := {w : Perms n // Transitive w}
def pairOf {n} (w : Perms n) : Pair n := (w 0,w 1)

lemma pieceOf {n} (w : Valid n) : isPiece (pairOf w.val) := by
  intro x y
  refine Relation.ReflTransGen.mono ?_ x y (w.property x y)
  rintro a b ⟨j,h⟩
  fin_cases j <;> simp only [pairOf] <;> tauto

lemma commOf {n} (w : Perms n) (g : Equiv.Perm (Fin n)) :
    Commutes w g ↔ g ∈ symSet (pairOf w) := by
  constructor
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun x => ⟨h 0 x,h 1 x⟩⟩
  · intro h j x
    have hc : ∀ y, g (w 0 y) = w 0 (g y) ∧ g (w 1 y) = w 1 (g y) := (Finset.mem_filter.mp h).2
    fin_cases j
    · exact (hc x).1
    · exact (hc x).2

abbrev portBits {n} (w : Perms n) := PEqualNP.Outside.L_lib_2565_aux.RootBank.Proof2534.bits w
def inFrame (n : Nat) : Inputs (Valid n) (2*n*n) :=
  ⟨fun w => portBits w.val,fun w => by
    unfold portBits
    rw [← PEqualNP.Outside.L_lib_2565_aux.RootBank.Proof2534.encode_bits]
    simp [PEqualNP.Outside.L_lib_2565_aux.RootBank.Proof2534.Input,Nat.mul_assoc]⟩

abbrev G {n} (w : Valid n) := symSubgroup (pairOf w.val)
def goes {n} (r y u v : Fin n) (w : Valid n) : Prop := ∃ g : G w, g.val r=y ∧ g.val u=v

lemma root_circuit {n} (r : Fin n) : ∃ B : Net (inFrame n),
    B.gates.length ≤ 100*(n+1)^7 ∧ ∀ y u v,B.Has (goes r y u v) := by
  obtain ⟨gs, wire, basis, back, cost, safe, correct⟩ := rootBankTheorem n r
  have legal : Basis2 gs := by
    intro g h
    obtain ⟨alt,len⟩ := basis g h
    exact ⟨alt.elim Or.inl (fun hs => Or.inr (Or.inl hs)),len⟩
  let B : Net (inFrame n) := ⟨gs,legal,back⟩
  refine ⟨B,cost,fun y u v => ⟨wire y u v,(safe y u v).1,fun w => ?_⟩⟩
  apply (correct w.val w.property y u v).trans
  constructor
  · rintro ⟨g,c,hy,hv⟩
    exact ⟨⟨g,(commOf _ _).mp c⟩,hy,hv⟩
  · rintro ⟨g,hy,hv⟩
    exact ⟨g.val,(commOf _ _).mpr g.property,hy,hv⟩

lemma image_inj {n} (w : Valid n) (r : Fin n) : Function.Injective (fun g : G w => g.val r) := by
  intro a b eq
  change a.val r = b.val r at eq
  have fix : ((b.val)⁻¹*a.val) r = r := by
    change (b.val)⁻¹ (a.val r) = r
    rw [eq]
    exact b.val.symm_apply_apply r
  have h := sym_free_of_piece (pieceOf w) (mul_mem_symSet (inv_mem_symSet b.property) a.property) fix
  exact Subtype.ext (inv_mul_eq_one.mp h).symm

def powerAt {n} (r : Fin n) (j : Nat) (y v : Fin n) (w : Valid n) : Prop :=
  ∃ g : G w, g.val r=y ∧ (g.val^j) r=v

lemma zeroAt {n} (r y v : Fin n) (w : Valid n) :
    powerAt r 0 y v w ↔ goes r y r y w ∧ r=v := by
  constructor
  · rintro ⟨g,h,eq⟩
    exact ⟨⟨g,h,h⟩,by simpa using eq⟩
  · rintro ⟨⟨g,h,_⟩,rfl⟩
    exact ⟨g,h,by simp⟩

lemma succAt {n} (r : Fin n) (j : Nat) (y v : Fin n) (w : Valid n) :
    powerAt r (j+1) y v w ↔ ∃ u : Fin n,powerAt r j y u w ∧ goes r y u v w := by
  constructor
  · rintro ⟨g,h,hv⟩
    exact ⟨(g.val^j) r,⟨g,h,rfl⟩, ⟨g,h,by simpa [pow_succ',Equiv.Perm.mul_apply] using hv⟩⟩
  · rintro ⟨u,⟨g,h,hu⟩,⟨b,hb,hv⟩⟩
    obtain rfl := image_inj w r (h.trans hb.symm)
    exact ⟨g,h,by simpa [pow_succ',Equiv.Perm.mul_apply,hu] using hv⟩

lemma power_ports {n} (r : Fin n) (B : Net (inFrame n)) (mat : ∀ y u v,B.Has (goes r y u v)) (m : Nat) :
    B.Grow (n*n + m*(n*n*(2*n+1))) (fun D => ∀ j ≤ m, ∀ y v,D.Has (powerAt r j y v)) := by
  induction m with
  | zero =>
    have emit := B.collect 1 (fun t : Fin n × Fin n => powerAt r 0 t.1 t.2) (by
      intro D ext t
      by_cases h : r=t.2
      · exact (Grow.pure D ((ext (mat t.1 r t.1)).congr (fun w => by rw [zeroAt];simp [h]))).weaken
            (by decide) (fun _ h => h)
      · exact (D.cst False).weaken (le_refl _) (fun _ z => z.congr (fun w => by rw [zeroAt];simp [h])))
    apply emit.weaken (by simp)
    intro D e j hj y v
    obtain rfl : j=0 := by omega
    exact e (y,v)
  | succ m ih =>
    have step := ih.bind (b:=n*n*(2*n+1)) (A':=fun F => ∀ j ≤ m+1,∀ y v,F.Has (powerAt r j y v)) (by
      intro D ext prior
      have e := D.collect (2*n+1) (fun t : Fin n × Fin n => powerAt r (m+1) t.1 t.2) (by
        intro E ee t
        have terms := E.collect 1 (fun u : Fin n => fun w => powerAt r m t.1 u w ∧ goes r t.1 u t.2 w)
          (fun F ef u => meet (ef (ee (prior m (le_refl _) t.1 u))) (ef (ee (ext (mat t.1 u t.2)))))
        have build := terms.bind (fun F _ h => F.existsPort _ h)
        apply build.weaken (by simp;omega)
        intro F h
        exact h.congr (fun w => (succAt r m t.1 t.2 w).symm))
      obtain ⟨E,ee,c,fin⟩ := e
      refine ⟨E,ee,by simpa using c,fun j hj y v => ?_⟩
      by_cases h : j ≤ m
      · exact ee (prior j h y v)
      · obtain rfl : j=m+1 := by omega
        exact fin (y,v))
    exact step.weaken (by exact le_of_eq (by ring)) (fun _ h => h)

lemma torsion_at {n} (r : Fin n) (q : Query n) (w : Valid n) :
    observed (pairOf w.val) q =
      ((Finset.univ : Finset (Fin n)).filter (fun y => powerAt r (probeExp q) y r w)).card := by
  unfold observed torsionCard
  refine Finset.card_bij (fun g _ => g r) ?_ ?_ ?_
  · intro g hg
    obtain ⟨ha,hp⟩ := Finset.mem_filter.mp hg
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨⟨g,ha⟩,rfl,by simpa [probeExp,hp]⟩⟩
  · intro g hg b hb eq
    have h := @image_inj n w r ⟨g,(Finset.mem_filter.mp hg).1⟩ ⟨b,(Finset.mem_filter.mp hb).1⟩ eq
    exact congrArg Subtype.val h
  · intro y hy
    obtain ⟨g,gr,hp⟩ := (Finset.mem_filter.mp hy).2
    have hg : g.val ^ probeExp q ∈ symSet (pairOf w.val) := (symSubgroup (pairOf w.val)).pow_mem g.property _
    exact ⟨g.val,Finset.mem_filter.mpr ⟨g.property,sym_free_of_piece (pieceOf w) hg hp⟩,gr⟩

end
end PEqualNP.Outside.L_lib_2565_aux

namespace PEqualNP.Outside.L_lib_2565_aux
open Ports Ports.Net
open scoped Classical
noncomputable section

lemma family {α ι : Type} {l} {C : Inputs α l} [Fintype ι] (B : Net C) (cost : Nat)
    (P : ι → Net C → Prop)
    (lift : ∀ {B D : Net C}, B.Ext D → ∀ i,P i B → P i D)
    (emit : ∀ D : Net C, B.Ext D → ∀ i, D.Grow cost (P i)) :
    B.Grow (Fintype.card ι*cost) (fun D => ∀ i,P i D) := by
  simpa using B.collectList (Finset.univ : Finset ι).toList cost P lift (fun D e i _ => emit D e i)

abbrev Quad (n : Nat) := (Fin n × Fin n) × (Fin n × Fin n)
def mismatch {n} (r : Fin n) (t : Quad n) (w : Valid n) :=
  t.2.1 ≠ t.2.2 ∧ goes r t.1.1 t.1.2 t.2.1 w ∧ goes r t.1.2 t.1.1 t.2.2 w

lemma abel_mismatch {n} (r : Fin n) (w : Valid n) :
    abelSet (symSet (pairOf w.val)) ↔ ¬∃ t : Quad n,mismatch r t w := by
  constructor
  · intro ha
    rintro ⟨⟨⟨y,z⟩,u,v⟩,hne,⟨a,hy,hu⟩,⟨b,hz,hv⟩⟩
    have eq := congrArg (fun g : Equiv.Perm (Fin n) => g r) (ha _ a.property _ b.property)
    apply hne
    change a.val (b.val r) = b.val (a.val r) at eq
    rwa [hz,hy,hu,hv] at eq
  · intro no g hg h hh
    let a : G w := ⟨g,hg⟩
    let b : G w := ⟨h,hh⟩
    have eq : g (h r) = h (g r) := by
      by_contra ne
      exact no ⟨((g r,h r),g (h r),h (g r)),ne,⟨a,rfl,rfl⟩,⟨b,rfl,rfl⟩⟩
    have same : a*b=b*a := image_inj w r eq
    exact congrArg Subtype.val same

lemma abel_port {n} (r : Fin n) (B : Net (inFrame n)) (mat : ∀ y u v,B.Has (goes r y u v)) :
    B.Grow (2*n^4+2) (fun D => D.Has (fun w => abelSet (symSet (pairOf w.val)))) := by
  have build := B.collect 1 (mismatch r) (by
    intro D e t
    by_cases ne : t.2.1 ≠ t.2.2
    · have p := meet (e (mat t.1.1 t.1.2 t.2.1)) (e (mat t.1.2 t.1.1 t.2.2))
      exact p.weaken le_rfl (fun _ h => h.congr (fun _ => by simp [mismatch,ne]))
    · exact (D.cst False).weaken le_rfl (fun _ h => h.congr (fun _ => by simp [mismatch,ne])))
  have ex := build.bind (fun D _ h => D.existsPort (mismatch r) h)
  have res := ex.bind (fun _ _ h => flip h)
  apply res.weaken _ (fun _ h => h.congr (fun w => (abel_mismatch r w).symm))
  simp [Quad,Fintype.card_prod]
  ring_nf
  rfl

abbrev Qnum (n : Nat) := Fintype.card (Query n)
abbrev Snum (n : Nat) := Fintype.card (Sig n)

lemma all_counts {n} (hn : 0<n) (r : Fin n) (B : Net (inFrame n))
    (pow : ∀ j ≤ n,∀ y v,B.Has (powerAt r j y v)) :
    B.Grow (Qnum n*((n+1)*(1+5*n))) (fun D => ∀ q : Query n,∀ j : Fin (n+1),
      D.Has (fun w => observed (pairOf w.val) q=j.val)) := by
  apply family B ((n+1)*(1+5*n)) _ (fun ext _ h j => ext (h j))
  intro D ext q
  have h := D.counts (fun y => powerAt r (probeExp q) y r) (fun y => ext (pow _ (probeExp_le hn q) y r))
  apply h.weaken (by simp)
  intro E h j
  exact (h ⟨j.val,by simpa using j.isLt⟩).congr (fun w => by rw [torsion_at r q w])

lemma observed_le {n} (r : Fin n) (w : Valid n) (q : Query n) : observed (pairOf w.val) q ≤ n := by
  rw [torsion_at r]
  simpa using Finset.card_le_card (Finset.filter_subset (fun y => powerAt r (probeExp q) y r w) Finset.univ)

lemma sig_port {n} (r : Fin n) (B : Net (inFrame n)) (f : B.Has (fun _ => False))
    (a : B.Has (fun w => abelSet (symSet (pairOf w.val))))
    (c : ∀ q : Query n,∀ j : Fin (n+1), B.Has (fun w => observed (pairOf w.val) q=j.val)) (s : Sig n) :
    B.Grow (3+2*Qnum n) (fun D => D.Has (fun w => key (pairOf w.val)=some s)) := by
  have tests (q : Query n) : B.Has (fun w => observed (pairOf w.val) q=s.val q) := by
    by_cases le : s.val q ≤ n
    · exact c q ⟨s.val q,by omega⟩
    · exact f.congr (fun w => ⟨False.elim,fun e => le (e ▸ observed_le r w q)⟩)
  have t := B.forallPort _ tests
  have u := t.bind (fun D ext h => meet (ext a) h)
  apply u.weaken (by unfold Qnum; omega)
  intro D h
  exact h.congr (fun w => ((and_congr_right (fun _ => funext_iff.symm))).trans
    (key_some (pairOf w.val) (pieceOf w) s).symm)

def stageCost (n : Nat) := 100*(n+1)^7 + (n*n+n*(n*n*(2*n+1))) + (2*n^4+2) +
  Qnum n*((n+1)*(1+5*n)) + 1 + Snum n*(3+2*Qnum n) + 1

lemma stage {n} (hn : 0<n) : ∃ B : Net (inFrame n),B.gates.length ≤ stageCost n ∧
    ∀ t : Key n,B.Has (fun w => key (pairOf w.val)=t) := by
  let r : Fin n := ⟨0,hn⟩
  obtain ⟨B,b,mat⟩ := root_circuit r
  obtain ⟨D,eb,d,pow⟩ := power_ports r B mat n
  obtain ⟨E,ed,e,abel⟩ := abel_port r D (fun y u v => eb (mat y u v))
  obtain ⟨F,ee,f,cnt⟩ := all_counts hn r E (fun j hj y v => ed (pow j hj y v))
  obtain ⟨H,ef,h,z⟩ := F.cst False
  obtain ⟨J,eh,j,js⟩ := H.collect (3+2*Qnum n) (fun s : Sig n => fun w => key (pairOf w.val)=some s)
    (fun U ext s => sig_port r U (ext z) (ext (ef (ee abel))) (fun q v => ext (ef (cnt q v))) s)
  obtain ⟨K,ej,k,no⟩ := flip (eh (ef (ee abel)))
  refine ⟨K,?_,fun t => ?_⟩
  · unfold stageCost Snum
    omega
  · cases t with
    | none => exact no.congr (fun w => (key_none (pairOf w.val) (pieceOf w)).symm)
    | some s => exact ej (js s)

end
end PEqualNP.Outside.L_lib_2565_aux

namespace PEqualNP.Outside.L_lib_2565_aux
open Ports Ports.Net Finset
open scoped Classical
noncomputable section

abbrev width (n : Nat) := 1+width0 n
abbrev digits (n : Nat) := n*(Nat.log2 n+1)+1
abbrev Words (n : Nat) := Fin (width n) → Bool

def labels {n} (hn : 0<n) : Key n ↪ Words n := by
  classical
  apply Classical.choice
  apply Function.Embedding.nonempty_of_card_le
  simpa [Words,Fintype.card_fun] using key_bound hn

lemma lookup {α ι : Type} {l} {C : Inputs α l} [Fintype ι] (B : Net C) (keyOf : α → ι)
    (eq : ∀ i, B.Has (fun x => keyOf x=i)) (f : ι → Bool) :
    B.Grow (2+Fintype.card ι) (fun D => D.Has (fun x => f (keyOf x)=true)) := by
  obtain ⟨D,e,d,z⟩ := B.cst False
  have h (i : ι) : D.Has (fun x => f i=true ∧ keyOf x=i) := by
    cases h : f i
    · exact z.congr (fun x => by simp [h])
    · exact (e (eq i)).congr (fun x => by simp [h])
  obtain ⟨E,k,c,t⟩ := D.existsPort _ h
  exact ⟨E,fun h => k (e h),by omega,t.congr (fun x => by
    constructor
    · rintro ⟨i,h,rfl⟩
      exact h
    · intro h
      exact ⟨keyOf x,h,rfl⟩)⟩

def encCost (n : Nat) := stageCost n + width n * (2+Fintype.card (Key n))

lemma encoder {n} (hn : 0<n) : ∃ B : Net (inFrame n), B.gates.length ≤ encCost n ∧
    ∀ j : Fin (width n),B.Has (fun w => labels hn (key (pairOf w.val)) j=true) := by
  obtain ⟨B,b,eq⟩ := stage hn
  obtain ⟨D,_,d,hs⟩ := B.collect (2+Fintype.card (Key n))
    (fun j : Fin (width n) => fun w => labels hn (key (pairOf w.val)) j=true)
    (fun E ext j => lookup E (fun w => key (pairOf w.val)) (fun t => ext (eq t)) (fun t => labels hn t j))
  refine ⟨D,?_,hs⟩
  simp only [Fintype.card_fin] at d
  unfold encCost
  omega

def outFrame {n} (hn : 0<n) : Inputs (Key n × Key n) (2*width n) :=
  ⟨fun v => List.ofFn (labels hn v.1) ++ List.ofFn (labels hn v.2),by intro x;simp;omega⟩

def bitPair {n} (hn : 0<n) (v : Key n × Key n) : Fin (2*width n) → Bool :=
  fun i => ((outFrame hn).bits v).getD i.val false

lemma bitsPair_inj {n} (hn : 0<n) : Function.Injective (bitPair hn) := by
  intro x y h
  have eq := congrArg List.ofFn h
  have ls (v : Key n × Key n) : List.ofFn (bitPair hn v)=(outFrame hn).bits v := by
    apply List.ext_getElem
    · simp [(outFrame hn).len]
    · intro i h1 h2
      simp [bitPair,List.getD_eq_getElem?_getD,h2]
  rw [ls,ls] at eq
  have h1 := congrArg (List.take (width n)) eq
  have h2 := congrArg (List.drop (width n)) eq
  simp [outFrame] at h1 h2
  exact Prod.ext h1 h2

def pairCost (n : Nat) := (Fintype.card (Key n))^2*(2+6*width n)

lemma pair_recognize {n} (hn : 0<n) : ∃ B : Net (outFrame hn),B.gates.length ≤ pairCost n ∧
    ∀ t : Key n × Key n, B.Has (fun v => v=t) := by
  let I := Net.empty (outFrame hn)
  have step (D : Net (outFrame hn)) (ext : I.Ext D) (t : Key n × Key n) :
      D.Grow (2+6*width n) (fun E => E.Has (fun v => v=t)) := by
    have base (i : Fin (2*width n)) : D.Has (fun v => bitPair hn v i=true) := ext (Net.input i)
    have per := D.collect 1 (fun i : Fin (2*width n) => fun v => bitPair hn v i=bitPair hn t i) (by
      intro E ex i
      cases h : bitPair hn t i
      · exact (flip (ex (base i))).weaken le_rfl (fun _ b => b.congr (fun v => by simp [h]))
      · exact (Grow.pure E (A:=fun F => F.Has (fun v => bitPair hn v i = true)) (ex (base i))).weaken (by decide) (fun _ b => b.congr (fun v => by simp [h])))
    have all := per.bind (fun E _ hv => E.forallPort _ hv)
    apply all.weaken (by simp;omega)
    intro E h
    exact h.congr (fun v => ⟨fun he => bitsPair_inj hn (funext he),fun he => he ▸ fun _ => rfl⟩)
  obtain ⟨B,e,b,h⟩ := I.collect (2+6*width n) (fun t : Key n × Key n => fun v => v=t) step
  refine ⟨B,?_,h⟩
  simpa [I,Net.empty,pairCost,pow_two,Fintype.card_prod] using b

def decCost (n : Nat) := pairCost n + digits n * (2 + (Fintype.card (Key n))^2)

lemma decoder {n} (hn : 0<n) : ∃ D : Net (outFrame hn), D.gates.length ≤ decCost n ∧
    ∀ j : Fin (digits n),D.Has (fun v => (readCount v.1 v.2).testBit j.val = true) := by
  obtain ⟨B,b,eq⟩ := pair_recognize hn
  obtain ⟨D,_,d,hs⟩ := B.collect (2+Fintype.card (Key n × Key n))
    (fun j : Fin (digits n) => fun v => (readCount v.1 v.2).testBit j.val=true)
    (fun E ext j => lookup E id (fun t => ext (eq t)) (fun v => (readCount v.1 v.2).testBit j.val))
  refine ⟨D,?_,hs⟩
  simp only [Fintype.card_fin,Fintype.card_prod,←pow_two] at d
  unfold decCost
  omega

lemma count_bound {n} (w z : Pair n) : countVal w z < 2^digits n := by
  have h1 : countVal w z ≤ n.factorial := calc
    _ ≤ (goodSet w z).card := Finset.card_image_le
    _ ≤ Fintype.card (Equiv.Perm (Fin n)) := Finset.card_le_univ _
    _ = n.factorial := by simp [Fintype.card_perm]
  have hn : n < 2^(Nat.log2 n + 1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide) n
  calc
    countVal w z ≤ n^n := h1.trans n.factorial_le_pow
    _ ≤ (2^(Nat.log2 n+1))^n := Nat.pow_le_pow_left hn.le _
    _ = 2^(n*(Nat.log2 n+1)) := by rw [←pow_mul,Nat.mul_comm]
    _ < 2^digits n := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

lemma sumBitsIf : ∀ b : ℕ, ∀ a : ℕ, a < 2 ^ b →
    (∑ j : Fin b, if a.testBit j.val then 2 ^ j.val else 0) = a := by
  intro b
  induction b with
  | zero =>
    intro a ha; simp at ha ⊢; omega
  | succ b ih =>
    intro a ha
    rw [Fin.sum_univ_succ]
    have hdiv : a / 2 < 2 ^ b := by
      have : 2 ^ (b + 1) = 2 ^ b * 2 := pow_succ 2 b
      omega
    have hbit0 : (if a.testBit 0 = true then 1 else 0) = a % 2 := by
      rw [Nat.testBit_zero]
      have := Nat.mod_two_eq_zero_or_one a
      rcases this with h0 | h1
      · simp [h0]
      · simp [h1]
    have htail : (∑ i : Fin b, if a.testBit i.succ.val then 2 ^ i.succ.val else 0) =
        2 * ∑ i : Fin b, if (a / 2).testBit i.val then 2 ^ i.val else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hb : a.testBit (i.val + 1) = (a / 2).testBit i.val := by
        rw [Nat.testBit_succ]
      simp only [Fin.val_succ, hb, pow_succ]
      split_ifs <;> ring
    simp only [Fin.val_zero, pow_zero]
    rw [hbit0, htail, ih (a / 2) hdiv]
    omega


lemma recoverBits (m a : Nat) (hm : a < 2^m) :
    (∑ j : Fin m, (a.testBit j.val).toNat*2^j.val)=a := by
  rw [←sumBitsIf m a hm]
  conv_lhs => rw [sumBitsIf m a hm]
  apply Finset.sum_congr rfl
  intro j _
  cases a.testBit j.val <;> simp

end
end PEqualNP.Outside.L_lib_2565_aux

namespace PEqualNP.Outside.L_lib_2565_aux
open Finset
open scoped Classical
noncomputable section

def Poly (f : Nat → Nat) := ∃ k : Nat,∀ n,3≤n → f n ≤ (n+2)^k

lemma polyId : Poly (fun n => n) := ⟨1,fun n _ => by simp⟩
lemma polyConst (c : Nat) : Poly (fun _ => c) := by
  refine ⟨c,fun n _ => (Nat.lt_two_pow_self (n:=c)).le.trans ?_⟩
  exact Nat.pow_le_pow_left (by omega) _
lemma polyAdd {f g : Nat → Nat} (a : Poly f) (b : Poly g) : Poly (fun n => f n+g n) := by
  obtain ⟨i,ai⟩ := a
  obtain ⟨j,bj⟩ := b
  refine ⟨max i j+1,fun n hn => ?_⟩
  let m := max i j
  have af := (ai n hn).trans (Nat.pow_le_pow_right (by omega : 0<n+2) (le_max_left i j))
  have bg := (bj n hn).trans (Nat.pow_le_pow_right (by omega : 0<n+2) (le_max_right i j))
  rw [pow_succ]
  exact (Nat.add_le_add af bg).trans (by rw [←Nat.mul_two];exact Nat.mul_le_mul_left _ (by omega))
lemma polyMul {f g : Nat → Nat} (a : Poly f) (b : Poly g) : Poly (fun n => f n*g n) := by
  obtain ⟨i,ai⟩ := a
  obtain ⟨j,bj⟩ := b
  exact ⟨i+j,fun n hn => (Nat.mul_le_mul (ai n hn) (bj n hn)).trans_eq (pow_add ..).symm⟩
lemma polyPow {f : Nat → Nat} (k : Nat) (a : Poly f) : Poly (fun n => f n^k) := by
  obtain ⟨i,ai⟩ := a
  exact ⟨i*k,fun n hn => (Nat.pow_le_pow_left (ai n hn) k).trans_eq (pow_mul ..).symm⟩

lemma query_bound (n : Nat) : Qnum n ≤ (n+2)^2 := by
  let j : Query n ↪ Fin (n+2) × Fin (n+2) := {
    toFun q :=
      (⟨q.1.val,by have h := Nat.le_of_dvd ((Nat.mem_primeFactors.mp q.1.property).2.2.bot_lt) (Nat.dvd_of_mem_primeFactors q.1.property);omega⟩,
       ⟨q.2.val,by
         have p := (Nat.prime_of_mem_primeFactors q.1.property).pos
         have t : n.factorization q.1 ≤ n := (Nat.le_mul_of_pos_left _ p).trans Nat.mul_factorization_le
         have b := q.2.isLt
         omega⟩)
    inj' := by
      rintro ⟨a,x⟩ ⟨b,y⟩ h
      have e : a=b := Subtype.ext (congrArg (fun v : Fin (n+2) × Fin (n+2) => v.1.val) h)
      subst b
      exact congrArg (Sigma.mk a) (Fin.ext (congrArg (fun v : Fin (n+2) × Fin (n+2) => v.2.val) h)) }
  simpa only [Qnum,Fintype.card_prod,Fintype.card_fin,pow_two] using Fintype.card_le_of_embedding j

lemma key_polysize {n} (hn : 0<n) : 2^width n ≤ (n+2)^17 := by
  rw [width,pow_add,pow_one,show 17=16+1 from rfl,pow_succ (n+2)]
  calc
    2*2^width0 n ≤ 2*n^16 := Nat.mul_le_mul_left _ (pow_width hn)
    _ ≤ (n+2)^16*(n+2) := by
      rw [Nat.mul_comm 2]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)

lemma polyWidth : Poly width := ⟨17,fun n hn => (Nat.lt_two_pow_self (n:=width n)).le.trans (key_polysize (by omega))⟩
lemma polyKey : Poly (fun n => Fintype.card (Key n)) := ⟨17,fun n hn => (key_bound (by omega)).trans (key_polysize (by omega))⟩
lemma polySig : Poly Snum := by
  obtain ⟨k,h⟩ := polyKey
  refine ⟨k,fun n hn => ?_⟩
  have a := h n hn
  simp only [Key,Fintype.card_option] at a
  unfold Snum
  omega
lemma polyQnum : Poly Qnum := ⟨2,fun n _ => query_bound n⟩
lemma polyLog : Poly Nat.log2 := by
  refine ⟨1,fun n hn => ?_⟩
  rw [pow_one,Nat.log2_eq_log_two]
  exact (Nat.log_le_self 2 n).trans (by omega)

lemma gate_budget : Poly (fun n => encCost n+decCost n) := by
  have a := polyId
  have one := polyConst 1
  have two := polyConst 2
  have n2 := polyMul a a
  have n1 := polyAdd a one
  have powers := polyAdd n2 (polyMul a (polyMul n2 (polyAdd (polyMul two a) one)))
  have ab := polyAdd (polyMul two (polyPow 4 a)) two
  have counts := polyMul polyQnum (polyMul n1 (polyAdd one (polyMul (polyConst 5) a)))
  have sigs := polyMul polySig (polyAdd (polyConst 3) (polyMul two polyQnum))
  have initial := polyMul (polyConst 100) (polyPow 7 n1)
  have st := polyAdd (polyAdd (polyAdd (polyAdd (polyAdd (polyAdd initial powers) ab) counts) one) sigs) one
  have enc := polyAdd st (polyMul polyWidth (polyAdd two polyKey))
  have pair := polyMul (polyPow 2 polyKey) (polyAdd two (polyMul (polyConst 6) polyWidth))
  have ds := polyAdd (polyMul a (polyAdd polyLog one)) one
  have dec := polyAdd pair (polyMul ds (polyAdd two (polyPow 2 polyKey)))
  exact polyAdd enc dec

end
end PEqualNP.Outside.L_lib_2565_aux

open PEqualNP.Outside.L_lib_2565_aux

theorem PEqualNP.Outside.L_lib_2565 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∃ K : Nat, ∀ n : Nat, 3 ≤ n →
  let S := Fin n
  let P := Fin 2 → Equiv.Perm S
  let bits := fun w : P => (List.ofFn (fun j : Fin 2 =>
    (List.ofFn (fun x : S => List.ofFn (fun y : S => decide (w j x = y)))).flatten)).flatten
  let trans := fun w : P => ∀ x y, Relation.ReflTransGen
    (fun u v => ∃ j, w j u = v ∨ w j v = u) x y
  let comm := fun (w : P) (g : Equiv.Perm S) => ∀ j x, g (w j x) = w j (g x)
  let sym := fun w : P => Finset.univ.filter (comm w)
  let abel := fun (F : Finset (Equiv.Perm S)) => ∀ g ∈ F, ∀ h ∈ F, g*h = h*g
  let width := 1 + 16 * ∑ p ∈ n.primeFactors, Nat.sqrt (n.factorization p)
  let digits := n*(Nat.log2 n + 1) + 1
  ∃ (enc dec : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin width → Nat)
      (readBit : Fin digits → Nat),
    PEqualNP.NotPremium.Basis2 enc ∧ PEqualNP.NotPremium.Basis2 dec ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*n*n) ⟨enc, 0⟩ ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*width) ⟨dec, 0⟩ ∧
    (∀ j, out j < 2*n*n + enc.length) ∧ (∀ j, readBit j < 2*width + dec.length) ∧
    enc.length + dec.length ≤ (n+2)^K ∧
    let code := fun w : P => List.ofFn (fun j : Fin width =>
      PEqualNP.CircuitLowerBounds.Circuit.eval ⟨enc, out j⟩ (bits w))
    ∀ w z : P, trans w → trans z → abel (sym w) →
      let good := Finset.univ.filter (fun f : Equiv.Perm S =>
        ∀ b ∈ sym z, ∃ leftPerm ∈ sym w, ∀ x, b (f x) = f (leftPerm x))
      let orbit := fun (f : Equiv.Perm S) => Finset.univ.filter (fun v : Equiv.Perm S =>
        ∃ leftPerm ∈ sym w, ∃ b ∈ sym z, ∀ x, v (leftPerm x) = b (f x))
      (∑ j : Fin digits, (PEqualNP.CircuitLowerBounds.Circuit.eval
        ⟨dec, readBit j⟩ (code w ++ code z)).toNat * 2^j.val) = (good.image orbit).card) := by
  classical
  obtain ⟨K,budget⟩ := gate_budget
  refine ⟨K,?_⟩
  intro n hn S P bits trans comm sym abel width' digits'
  have hn0 : 0<n := by omega
  obtain ⟨B,b,enc⟩ := encoder hn0
  obtain ⟨D,d,dec⟩ := decoder hn0
  choose out ho eo using enc
  choose readBit hr er using dec
  refine ⟨B.gates,D.gates,out,readBit,B.legal,D.legal,B.back,D.back,ho,hr,
    (Nat.add_le_add b d).trans (budget n hn),?_⟩
  intro code w z hw hz ha good orbit
  have sameSym (u : P) : sym u = symSet (pairOf u) := by
    ext g
    simp only [sym,Finset.mem_filter,Finset.mem_univ,true_and]
    exact commOf u g
  have sameGood : good = goodSet (pairOf w) (pairOf z) := by
    ext f
    simp only [good,goodSet,Finset.mem_filter,Finset.mem_univ,true_and,sameSym]
    rfl
  have sameOrbit (f : Equiv.Perm (Fin n)) : orbit f = orbitSet (pairOf w) (pairOf z) f := by
    ext v
    simp only [orbit,orbitSet,Finset.mem_filter,Finset.mem_univ,true_and,sameSym]
    rfl
  have reads (v : P) (hv : trans v) : code v = List.ofFn (labels hn0 (key (pairOf v))) := by
    apply congrArg List.ofFn
    funext j
    have hb : bits v = portBits v := by
      dsimp only [bits,portBits,PEqualNP.Outside.L_lib_2565_aux.RootBank.Proof2534.bits]
      apply congrArg List.flatten
      apply congrArg List.ofFn
      funext a
      apply congrArg List.flatten
      apply congrArg List.ofFn
      funext x
      apply congrArg List.ofFn
      funext y
      apply Bool.eq_iff_iff.mpr
      simp
    change PEqualNP.CircuitLowerBounds.Circuit.eval ⟨B.gates,out j⟩ (bits v) = _
    rw [hb]
    have h := eo j (⟨v,hv⟩ : Valid n)
    exact Bool.eq_iff_iff.mpr h
  have atBit (j : Fin digits') :
      PEqualNP.CircuitLowerBounds.Circuit.eval ⟨D.gates, readBit j⟩ (code w ++ code z) =
        (countVal (pairOf w) (pairOf z)).testBit j.val := by
    rw [reads w hw,reads z hz]
    have h := er j (key (pairOf w),key (pairOf z))
    have accept := readCount_key hn0 (pieceOf (⟨w,hw⟩ : Valid n)) (pieceOf (⟨z,hz⟩ : Valid n))
      (by simpa only [←sameSym] using ha)
    exact (Bool.eq_iff_iff.mpr h).trans (congrArg (fun v : Nat => v.testBit j.val) accept)
  rw [sameGood,funext sameOrbit]
  simp only [atBit]
  rw [recoverBits _ _ (count_bound _ _)]
  unfold countVal
  apply congrArg Finset.card
  ext O
  simp only [Finset.mem_image]
  rfl
