import Mathlib
import PEqualNP.Defs

-- Majority and two-gate elimination adapted from L_meta_8451.lean.
-- The seven-input E17 certificate is from L_meta_10984.lean (L-meta-982 originally).
-- Both source files: lean/PEqualNP/Outside at 919b90acd26679ec80c8f214ba980cdfc804af9e.
-- Adaptation: relabel the triangle tips and use the E17 bounds for the cofactors.
namespace PEqualNP.Outside.L_meta_136646

abbrev HCsz := PEqualNP.MetaComplexity.HasCircuitSize
abbrev Ls := List
abbrev Bl := Bool
abbrev Nt := Nat
abbrev Fi := Fin
namespace Maj.Helpers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds
def Z0 (gs: Ls Gate) (w: Ls Bl): Ls Bl:=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w
theorem Z6 (gs gs': Ls Gate) (w: Ls Bl):
    Z0 (gs ++ gs') w = Z0 gs' (Z0 gs w):= by
  simp [Z0,List.foldl_append]
theorem Z35 (gs: Ls Gate): ∀ w: Ls Bl,
    ∃ t: Ls Bl,Z0 gs w = w ++ t ∧ t.length = gs.length:= by
  induction gs with
  | nil => intro w;exact ⟨[],by simp [Z0],rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t,ht,hl⟩:= ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false):: t,?_,by simp [hl]⟩
    have: Z0 (g:: gs) w
        = Z0 gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]):= rfl
    rw [this,ht];simp
theorem Z2 (gs: Ls Gate) (w: Ls Bl):
    (Z0 gs w).length = w.length + gs.length:= by
  obtain ⟨t,ht,hl⟩:= Z35 gs w
  rw [ht];simp [hl]
theorem Z12 (gs: Ls Gate) (w: Ls Bl) (i: ℕ) (h: i < w.length):
    (Z0 gs w).getD i false = w.getD i false:= by
  obtain ⟨t,ht,_⟩:= Z35 gs w
  rw [ht,List.getD_append _ _ _ _ h]
def Ok (g: Gate): Prop:=
  g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}: Set GateOp) ∧ g.inputs.length ≤ 2
end Maj.Helpers
namespace Maj.Helpers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds
variable {n: ℕ}
theorem Z10 {α: Type} (L: Ls α) (S d: α) (j: ℕ) (h: j ≠ L.length):
    (L ++ [S]).getD j d = L.getD j d:= by
  by_cases hj: j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp;omega),List.getD_eq_default _ _ (by omega)]
theorem Z9 {α: Type} (L: Ls α) (S d: α): (L ++ [S]).getD L.length d = S:= by
  simp
def Z52 (L: Ls (Finset (Fi n))) (g: Gate): Finset (Fi n):=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅
theorem Z99 (l: Ls ℕ) (F: ℕ → Finset (Fi n)) (i: Fi n):
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l,i ∈ F a:= by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]
theorem Z95 (L: Ls (Finset (Fi n))) (g: Gate) (i: Fi n):
    i ∈ Z52 L g ↔ ∃ a ∈ g.inputs,i ∈ L.getD a ∅:=
  Z99 _ _ _
def Z5 (gs: Ls Gate) (L: Ls (Finset (Fi n))): Ls (Finset (Fi n)):=
  gs.foldl (fun L g => L ++ [Z52 L g]) L
def Z4 (n: ℕ): Ls (Finset (Fi n)):= List.ofFn fun i: Fi n => {i}
def Agree (x y: Fi n → Bl) (L: Ls (Finset (Fi n))) (w w': Ls Bl): Prop:=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j: ℕ,(∀ i ∈ L.getD j ∅,x i = y i) → w.getD j false = w'.getD j false
theorem Z28 (x y: Fi n → Bl) (gs: Ls Gate):
    ∀ (L: Ls (Finset (Fi n))) (w w': Ls Bl),Agree x y L w w' →
      Agree x y (Z5 gs L) (Z0 gs w) (Z0 gs w'):= by
  induction gs with
  | nil => intro L w w' h;exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1,h2,h3⟩:= h
    apply ih (L ++ [Z52 L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1],by simp [h2],?_⟩
    intro j hj
    by_cases hjl: j = L.length
    · subst hjl
      rw [Z9] at hj
      rw [h1,Z9,h2,Z9]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((Z95 L g i).2 ⟨a,ha,hi⟩))
    · rw [Z10 _ _ _ _ hjl] at hj
      rw [Z10 _ _ _ _ (by omega),Z10 _ _ _ _ (by omega)]
      exact h3 j hj
theorem Z47 (x y: Fi n → Bl):
    Agree x y (Z4 n) (List.ofFn x) (List.ofFn y):= by
  refine ⟨by simp [Z4],by simp,?_⟩
  intro j hj
  by_cases hjn: j < n
  · have hx: x ⟨j,hjn⟩ = y ⟨j,hjn⟩:= hj _ (by simp [Z4,hjn])
    simp [hjn,hx]
  · rw [List.getD_eq_default _ _ (by simp;omega),List.getD_eq_default _ _ (by simp;omega)]
end Maj.Helpers
namespace Maj.Helpers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds
def NOk (g: Gate): Prop:= Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)
inductive Stat: Type
  | const (c: Bl)
  | wire (j: ℕ)
def Stat.val (w: Ls Bl): Stat → Bl
  | Stat.const c => c
  | Stat.wire j => w.getD j false
def Stat.Valid (m: ℕ): Stat → Prop
  | Stat.const _ => True
  | Stat.wire j => j < m
def Z137 (m: ℕ): Ls Stat → Option Gate × Stat
  | [] => (none,Stat.const true)
  | Stat.const c:: _ => (none,Stat.const (!c))
  | Stat.wire j:: _ => (some ⟨GateOp.not,[j]⟩,Stat.wire m)
def Z121 (m: ℕ): Ls Stat → Option Gate × Stat
  | [] => (none,Stat.const true)
  | [Stat.const c] => (none,Stat.const c)
  | [Stat.wire j] => (none,Stat.wire j)
  | [Stat.const c,Stat.const d] => (none,Stat.const (c && d))
  | [Stat.const c,Stat.wire j] => (none,bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j,Stat.const c] => (none,bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j,Stat.wire k] => (some ⟨GateOp.and,[j,k]⟩,Stat.wire m)
  | _ => (none,Stat.const false)
def Z175 (m: ℕ): Ls Stat → Option Gate × Stat
  | [] => (none,Stat.const false)
  | [Stat.const c] => (none,Stat.const c)
  | [Stat.wire j] => (none,Stat.wire j)
  | [Stat.const c,Stat.const d] => (none,Stat.const (c || d))
  | [Stat.const c,Stat.wire j] => (none,bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j,Stat.const c] => (none,bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j,Stat.wire k] => (some ⟨GateOp.or,[j,k]⟩,Stat.wire m)
  | _ => (none,Stat.const false)
def Z7 (op: GateOp) (m: ℕ) (ins: Ls Stat): Option Gate × Stat:=
  match op with
  | GateOp.and => Z121 m ins
  | GateOp.or => Z175 m ins
  | GateOp.not => Z137 m ins
  | _ => (none,Stat.const false)
theorem Z112 (op: GateOp) (m: ℕ) (ins: Ls Stat)
    (hop: op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen: ins.length ≤ 2)
    (hnot: op = GateOp.not → ins.length ≤ 1) (hc: ∃ c,Stat.const c ∈ ins):
    (Z7 op m ins).1 = none:= by
  obtain ⟨c,hc⟩:= hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [Z7,Z121]
  · rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [Z7,Z175]
  · have:= hnot rfl
    rcases ins with _ | ⟨a,_ | ⟨b,l⟩⟩ <;> (try cases a) <;> simp_all [Z7,Z137]
theorem Z113 (op: GateOp) (hop: op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w: Ls Bl) (ins: Ls Stat) (hlen: ins.length ≤ 2)
    (hv: ∀ s ∈ ins,s.Valid w.length):
    ((Z7 op w.length ins).2).Valid (w.length + (Z7 op w.length ins).1.toList.length) ∧
    ((Z7 op w.length ins).2).val (Z0 (Z7 op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)):= by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
    · simp [Z7,Z121,Stat.Valid,Stat.val,GateOp.eval]
    · cases a <;> simp_all [Z7,Z121,Stat.Valid,Stat.val,GateOp.eval,Z0]
    · cases a <;> cases b <;> (try rename_i c e;cases c) <;> (try cases e) <;>
        simp_all [Z7,Z121,Stat.Valid,Stat.val,GateOp.eval,Z0]
    · simp at hlen
  · rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
    · simp [Z7,Z175,Stat.Valid,Stat.val,GateOp.eval]
    · cases a <;> simp_all [Z7,Z175,Stat.Valid,Stat.val,GateOp.eval,Z0]
    · cases a <;> cases b <;> (try rename_i c e;cases c) <;> (try cases e) <;>
        simp_all [Z7,Z175,Stat.Valid,Stat.val,GateOp.eval,Z0]
    · simp at hlen
  · rcases ins with _ | ⟨a,l⟩
    · simp [Z7,Z137,Stat.Valid,Stat.val,GateOp.eval]
    · cases a <;> simp_all [Z7,Z137,Stat.Valid,Stat.val,GateOp.eval,Z0]
def Z8 (n: ℕ) (acc: Ls Stat × Ls Gate) (g: Gate): Ls Stat × Ls Gate:=
  (acc.1 ++ [(Z7 g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2],
    acc.2 ++ (Z7 g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList)
def elim (n: ℕ) (gs: Ls Gate) (acc: Ls Stat × Ls Gate): Ls Stat × Ls Gate:=
  gs.foldl (Z8 n) acc
theorem Z18 {α: Type} (L: Ls α) (S d: α) (k: ℕ) (h: L.length = k):
    (L ++ [S]).getD k d = S:= by
  subst h;simp
theorem Z97 (n k: ℕ) (d: Stat) (gs: Ls Gate): ∀ acc: Ls Stat × Ls Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d:= by
  induction gs with
  | nil => intro acc _;rfl
  | cons g gs ih =>
    intro acc hk
    have h3: elim n (g:: gs) acc = elim n gs (Z8 n acc g):= rfl
    rw [h3,ih (Z8 n acc g) (by simp [Z8];omega)]
    exact Z10 _ _ _ _ (by omega)
theorem Z54 {α: Type} (o: Option α): o.toList.length ≤ 1:= by
  cases o <;> simp
theorem Z148 (n: ℕ) (gs: Ls Gate): ∀ acc: Ls Stat × Ls Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length:= by
  induction gs with
  | nil => intro acc;simp [elim]
  | cons g gs ih =>
    intro acc
    have h1:= ih (Z8 n acc g)
    have h2: (Z8 n acc g).2.length ≤ acc.2.length + 1:= by
      simp only [Z8,List.length_append]
      have:= Z54 (Z7 g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
      omega
    have h3: elim n (g:: gs) acc = elim n gs (Z8 n acc g):= rfl
    rw [h3,List.length_cons];omega
theorem Stat.valid_mono {m m': ℕ} (h: m ≤ m'): ∀ s: Stat,s.Valid m → s.Valid m'
  | Stat.const _,_ => trivial
  | Stat.wire _,hj => lt_of_lt_of_le hj h
theorem Stat.val_append (w t: Ls Bl): ∀ s: Stat,s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Stat.const _,_ => rfl
  | Stat.wire _,hj => List.getD_append _ _ _ _ hj
def Inv (n: ℕ) (y: Ls Bl) (w: Ls Bl) (acc: Ls Stat × Ls Gate): Prop:=
  acc.1.length = w.length ∧ ∀ i: ℕ,
    (acc.1.getD i (Stat.const false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Stat.const false)).val (Z0 acc.2 y) = w.getD i false
theorem Z88 (n: ℕ) (y: Ls Bl) (hy: y.length = n) (gs: Ls Gate):
    ∀ (w: Ls Bl) (acc: Ls Stat × Ls Gate),(∀ g ∈ gs,Ok g) → Inv n y w acc →
      Inv n y (Z0 gs w) (elim n gs acc):= by
  induction gs with
  | nil => intro w acc _ h;exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (Z8 n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl,hi⟩:= h
    set w':= Z0 acc.2 y with hw'
    have lw': w'.length = n + acc.2.length:= by rw [hw',Z2,hy]
    set ins:= g.inputs.map fun i => acc.1.getD i (Stat.const false) with hins
    have hgok:= hok g List.mem_cons_self
    have hs:= Z113 g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a,_,rfl⟩:= List.mem_map.1 hs
        rw [lw'];exact (hi a).1)
    rw [lw'] at hs
    set r:= Z7 g.op (n + acc.2.length) ins with hr
    have hvals: ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false:= by
      rw [hins,List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew: Z0 (acc.2 ++ r.1.toList) y = Z0 r.1.toList w':= by
      rw [Z6]
    obtain ⟨t,ht,htl⟩:= Z35 r.1.toList w'
    refine ⟨by simp [Z8,hl],?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Stat.const false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Stat.const false)).val (Z0 (acc.2 ++ r.1.toList) y) = _
    rw [hnew,List.length_append,← Nat.add_assoc]
    by_cases hil: i = acc.1.length
    · subst hil
      rw [Z9,hl,Z9]
      exact ⟨hs.1,by rw [hs.2,hvals]⟩
    · rw [Z10 _ _ _ _ hil,Z10 _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1,?_⟩
      rw [ht,Stat.val_append _ _ _ (by rw [lw'];exact (hi i).1)]
      exact (hi i).2
end Maj.Helpers
namespace Maj.Helpers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds
theorem Z147 (n: ℕ) (g: Gate) (gs: Ls Gate) (acc: Ls Stat × Ls Gate):
    elim n (g:: gs) acc = elim n gs (Z8 n acc g):= rfl
theorem Z107 (n: ℕ) (pre post: Ls Gate) (acc: Ls Stat × Ls Gate):
    elim n (pre ++ post) acc = elim n post (elim n pre acc):= by
  simp [elim,List.foldl_append]
theorem Z37 (n: ℕ) (gs: Ls Gate): ∀ acc: Ls Stat × Ls Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length:= by
  induction gs with
  | nil => intro acc;rfl
  | cons g gs ih =>
    intro acc
    rw [Z147,ih]
    simp only [Z8,List.length_append,List.length_cons,List.length_nil]
    omega
theorem Z84 (op: GateOp) (m: ℕ) (ins: Ls Stat)
    (hop: op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen: ins.length ≤ 2)
    (hnot: op = GateOp.not → ins.length ≤ 1) (b: Bl)
    (hand: op = GateOp.and → b = false) (hor: op = GateOp.or → b = true)
    (hc: Stat.const b ∈ ins): ∃ c,(Z7 op m ins).2 = Stat.const c:= by
  rcases hop with rfl | rfl | rfl
  · have:= hand rfl
    subst this
    rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [Z7,Z121]
  · have:= hor rfl
    subst this
    rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [Z7,Z175]
  · have:= hnot rfl
    rcases ins with _ | ⟨a,_ | ⟨d,l⟩⟩ <;> (try cases a) <;> simp_all [Z7,Z137]
theorem Z118 (n: ℕ) (acc: Ls Stat × Ls Gate) (g: Gate) (hg: NOk g) (k: ℕ)
    (hk: k ∈ g.inputs) (c: Bl) (hc: acc.1.getD k (Stat.const false) = Stat.const c):
    (Z8 n acc g).2.length = acc.2.length:= by
  have hnone: (Z7 g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none:= by
    apply Z112
    · exact hg.1.1
    · simpa using hg.1.2
    · intro h;simpa using hg.2 h
    · exact ⟨c,List.mem_map.2 ⟨k,hk,hc⟩⟩
  show (acc.2 ++ (Z7 g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
  rw [hnone];simp
def Z61 (g: Gate): Bl:=
  match g.op with
  | GateOp.or => true
  | _ => false
theorem Z106 (n: ℕ) (acc: Ls Stat × Ls Gate) (g: Gate) (hg: NOk g) (k: ℕ)
    (hk: k ∈ g.inputs) (hc: acc.1.getD k (Stat.const false) = Stat.const (Z61 g)):
    ∃ c,(Z8 n acc g).1.getD acc.1.length (Stat.const false) = Stat.const c:= by
  have e: (Z8 n acc g).1.getD acc.1.length (Stat.const false)
      = (Z7 g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2:= Z9 _ _ _
  rw [e]
  apply Z84 _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h => by simpa using hg.2 h)
    (Z61 g)
  · intro h;simp [Z61,h]
  · intro h;simp [Z61,h]
  · exact List.mem_map.2 ⟨k,hk,hc⟩
theorem Z94 {n: ℕ} (pre post: Ls Gate) (L: Ls (Finset (Fi n))):
    Z5 (pre ++ post) L = Z5 post (Z5 pre L):= by
  simp [Z5,List.foldl_append]
theorem Z53 {n: ℕ} (gs: Ls Gate): ∀ L: Ls (Finset (Fi n)),
    (Z5 gs L).length = L.length + gs.length:= by
  induction gs with
  | nil => intro L;rfl
  | cons g gs ih =>
    intro L
    have h: Z5 (g:: gs) L = Z5 gs (L ++ [Z52 L g]):= rfl
    rw [h,ih]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
end Maj.Helpers
namespace Maj.Helpers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds
def Z55 (m: ℕ) (g: Gate): Prop:=
  (g.op = GateOp.not ∧ ∃ j,j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k,j < m ∧ k < m ∧ g.inputs = [j,k])
def Z20 (m: ℕ) (gs: Ls Gate): Prop:=
  ∀ (p: ℕ) (g: Gate),gs[p]? = some g → Z55 (m + p) g
theorem Z55.nok {m: ℕ} {g: Gate} (h: Z55 m g): NOk g:= by
  rcases h with ⟨h1,j,_,h2⟩ | ⟨h1 | h1,j,k,_,_,h2⟩
  · refine ⟨⟨?_,?_⟩,?_⟩
    · rw [h1];exact Or.inr (Or.inr rfl)
    · rw [h2];simp
    · intro _;rw [h2];simp
  · refine ⟨⟨?_,?_⟩,?_⟩
    · rw [h1];exact Or.inl rfl
    · rw [h2];simp
    · intro h;rw [h1] at h;cases h
  · refine ⟨⟨?_,?_⟩,?_⟩
    · rw [h1];exact Or.inr (Or.inl rfl)
    · rw [h2];simp
    · intro h;rw [h1] at h;cases h
theorem Z55.lt {m: ℕ} {g: Gate} (h: Z55 m g): ∀ a ∈ g.inputs,a < m:= by
  intro a ha
  rcases h with ⟨_,j,hj,h2⟩ | ⟨_,j,k,hj,hk,h2⟩
  · rw [h2] at ha
    simp at ha
    subst ha;exact hj
  · rw [h2] at ha
    simp at ha
    rcases ha with rfl | rfl
    · exact hj
    · exact hk
theorem Z59 (m: ℕ) (gs: Ls Gate) (h: Z20 m gs): ∀ g ∈ gs,NOk g:= by
  intro g hg
  obtain ⟨p,hp⟩:= List.mem_iff_getElem?.1 hg
  exact (h p g hp).nok
theorem Z111 (op: GateOp) (m: ℕ) (ins: Ls Stat) (hv: ∀ s ∈ ins,s.Valid m):
    ∀ g ∈ (Z7 op m ins).1,Z55 m g:= by
  intro g hg
  cases op <;> simp only [Z7] at hg
  · rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [Z121] at hg
    subst hg
    refine Or.inr ⟨Or.inl rfl,_,_,?_,?_,rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [Z175] at hg
    subst hg
    refine Or.inr ⟨Or.inr rfl,_,_,?_,?_,rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a,l⟩ <;> (try cases a) <;> simp [Z137] at hg
    subst hg
    refine Or.inl ⟨rfl,_,?_,rfl⟩
    exact hv _ List.mem_cons_self
  · simp at hg
  · simp at hg
theorem Z115? {α: Type} (o: Option α) (k: ℕ) (a: α)
    (h: o.toList[k]? = some a): k = 0 ∧ a ∈ o:= by
  cases o with
  | none => simp at h
  | some b =>
    cases k with
    | zero => simp at h;simp [h]
    | succ k => simp at h
theorem Z67 (n: ℕ) (y: Ls Bl) (hy: y.length = n) (gs: Ls Gate):
    ∀ (w: Ls Bl) (acc: Ls Stat × Ls Gate),(∀ g ∈ gs,Ok g) → Inv n y w acc →
      Z20 n acc.2 → Z20 n (elim n gs acc).2:= by
  induction gs with
  | nil => intro w acc _ _ h;exact h
  | cons g gs ih =>
    intro w acc hok hinv hcl
    have hinv': Inv n y (Z0 [g] w) (Z8 n acc g):=
      Z88 n y hy [g] w acc (fun g' hg' => hok g' (by simp at hg';simp [hg'])) hinv
    refine ih _ (Z8 n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg')) hinv' ?_
    intro p g' hp
    have hp': (acc.2 ++ (Z7 g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList)[p]? = some g':= hp
    by_cases hlt: p < acc.2.length
    · rw [List.getElem?_append_left hlt] at hp'
      exact hcl p g' hp'
    · rw [List.getElem?_append_right (by omega)] at hp'
      obtain ⟨h0,hmem⟩:= Z115? _ _ _ hp'
      have hpl: p = acc.2.length:= by omega
      rw [hpl]
      exact Z111 _ _ _ (fun s hs => by
        obtain ⟨a,_,rfl⟩:= List.mem_map.1 hs
        exact (hinv.2 a).1) g' hmem
def Z164 (n: ℕ) (f: (Fi n → Bl) → Bl) (s: ℕ): Prop:=
  ∃ (gs: Ls Gate) (o: ℕ),Z20 n gs ∧ gs.length ≤ s ∧
    ∀ x: Fi n → Bl,(Z0 gs (List.ofFn x)).getD o false = f x
def Z14 (n: ℕ): Ls Stat:= List.ofFn (fun i: Fi n => Stat.wire i)
theorem Z185 (n: ℕ) (y: Fi n → Bl):
    Inv n (List.ofFn y) (List.ofFn y) (Z14 n,[]):= by
  refine ⟨by simp [Z14],?_⟩
  intro i
  by_cases hlt: i < n
  · simp [Z14,hlt,Stat.Valid,Stat.val,Z0]
  · rw [List.getD_eq_default _ _ (by simp [Z14];omega),
      List.getD_eq_default _ _ (by simp;omega)]
    exact ⟨trivial,rfl⟩
theorem Z184 (n: ℕ) (f: (Fi n → Bl) → Bl) (s: ℕ)
    (hnc: ∃ y y': Fi n → Bl,f y ≠ f y') (h: HCsz n f s): Z164 n f s:= by
  obtain ⟨C,ok,hsz,hev⟩:= h
  have hsz': C.gates.length ≤ s:= hsz
  have hok: ∀ g ∈ C.gates,Ok g:= ok
  set acc:= elim n C.gates (Z14 n,[]) with hacc
  have hinv: ∀ y: Fi n → Bl,
      Inv n (List.ofFn y) (Z0 C.gates (List.ofFn y)) acc:=
    fun y => Z88 n _ (by simp) C.gates _ _ hok (Z185 n y)
  have hval: ∀ y: Fi n → Bl,
      (acc.1.getD C.output (Stat.const false)).val (Z0 acc.2 (List.ofFn y)) = f y:= by
    intro y
    rw [((hinv y).2 C.output).2,← hev y];rfl
  cases hst: acc.1.getD C.output (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y,y',hne⟩:= hnc
    apply hne
    rw [← hval y,← hval y',hst];rfl
  | wire j =>
    refine ⟨acc.2,j,?_,?_,?_⟩
    · exact Z67 n (List.ofFn fun _: Fi n => false) (by simp) C.gates _ _ hok
        (Z185 n _) (by intro p g hp;simp at hp)
    · have:= Z148 n C.gates (Z14 n,[])
      rw [← hacc] at this
      simp only [List.length_nil,zero_add] at this
      omega
    · intro y
      have:= hval y
      rw [hst] at this
      exact this
theorem Z80 {α: Type} (m: ℕ) (F: Fi m → α) (d: α) (j: Fi m):
    (List.ofFn F).getD j d = F j:= by
  simp
def Z64 (n: ℕ) (i: Fi (n + 1)) (b: Bl): Ls Stat:=
  List.ofFn (Fin.insertNth i (Stat.const b) (fun k: Fi n => Stat.wire k): Fi (n + 1) → Stat)
theorem Z32 (n: ℕ) (i: Fi (n + 1)) (b: Bl): (Z64 n i b).length = n + 1:= by
  simp [Z64]
theorem Z157 (n: ℕ) (i: Fi (n + 1)) (b: Bl):
    (Z64 n i b).getD i (Stat.const false) = Stat.const b:= by
  rw [Z64,Z80,Fin.insertNth_apply_same]
theorem Z138 (n: ℕ) (i: Fi (n + 1)) (b: Bl) (k: Fi n):
    (Z64 n i b).getD (i.succAbove k) (Stat.const false) = Stat.wire k:= by
  rw [Z64,Z80,Fin.insertNth_apply_succAbove]
theorem Z203 (n: ℕ) (i: Fi (n + 1)) (b: Bl) (y: Fi n → Bl):
    Inv n (List.ofFn y) (List.ofFn (Fin.insertNth i b y: Fi (n + 1) → Bl))
      (Z64 n i b,[]):= by
  refine ⟨by simp [Z64],?_⟩
  have key: ∀ j: Fi (n + 1),
      ((Z64 n i b).getD j (Stat.const false)).Valid (n + 0) ∧
      ((Z64 n i b).getD j (Stat.const false)).val (List.ofFn y)
        = (List.ofFn (Fin.insertNth i b y: Fi (n + 1) → Bl)).getD j false:= by
    intro j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k,rfl⟩
    · rw [Z157,Z80,Fin.insertNth_apply_same]
      exact ⟨trivial,rfl⟩
    · rw [Z138,Z80,Fin.insertNth_apply_succAbove]
      refine ⟨?_,?_⟩
      · show (k: ℕ) < n + 0
        have:= k.isLt
        omega
      · show (List.ofFn y).getD k false = y k
        exact Z80 n y false k
  intro j
  by_cases hlt: j < n + 1
  · exact key ⟨j,hlt⟩
  · show ((Z64 n i b).getD j (Stat.const false)).Valid (n + 0) ∧
      ((Z64 n i b).getD j (Stat.const false)).val (List.ofFn y)
        = (List.ofFn (Fin.insertNth i b y: Fi (n + 1) → Bl)).getD j false
    rw [List.getD_eq_default _ _ (by rw [Z32];omega),
      List.getD_eq_default _ _ (by simp;omega)]
    exact ⟨trivial,rfl⟩
def stF (n: ℕ) (gs: Ls Gate) (i: Fi (n + 1)) (b: Bl) (a: ℕ): Stat:=
  (elim n gs (Z64 n i b,[])).1.getD a (Stat.const false)
theorem Z155 (n: ℕ) (gs: Ls Gate) (i: Fi (n + 1)) (b: Bl):
    stF n gs i b i = Stat.const b:= by
  show (elim n gs (Z64 n i b,[])).1.getD i (Stat.const false) = _
  rw [Z97 n i _ gs _ (by
    show (i: ℕ) < (Z64 n i b).length
    rw [Z32];exact i.isLt)]
  exact Z157 n i b
theorem Z91 {α: Type}: ∀ (l: Ls α) (p: ℕ) (g: α),l[p]? = some g →
    ∃ pre post,l = pre ++ g:: post ∧ pre.length = p:= by
  intro l
  induction l with
  | nil => intro p g h;simp at h
  | cons x l ih =>
    intro p g h
    cases p with
    | zero =>
      simp at h
      subst h
      exact ⟨[],l,rfl,rfl⟩
    | succ p =>
      simp at h
      obtain ⟨pre,post,rfl,rfl⟩:= ih p g h
      exact ⟨x:: pre,post,rfl,rfl⟩
theorem Z29 (n: ℕ) (pre: Ls Gate) (g: Gate) (post: Ls Gate)
    (acc: Ls Stat × Ls Gate) (a: ℕ) (d: Stat) (h: a ≤ acc.1.length + pre.length):
    (elim n (pre ++ g:: post) acc).1.getD a d = (Z8 n (elim n pre acc) g).1.getD a d:= by
  rw [Z107,Z147,Z97 n a d post _ (by
    show a < ((elim n pre acc).1 ++ [_]).length
    rw [List.length_append,Z37,List.length_singleton];omega)]
theorem Z26 (n: ℕ) (pre: Ls Gate) (g: Gate) (post: Ls Gate)
    (acc: Ls Stat × Ls Gate) (a: ℕ) (d: Stat) (h: a < acc.1.length + pre.length):
    (elim n (pre ++ g:: post) acc).1.getD a d = (elim n pre acc).1.getD a d:= by
  rw [Z29 n pre g post acc a d (le_of_lt h)]
  show ((elim n pre acc).1 ++ [_]).getD a d = _
  exact Z10 _ _ _ _ (by rw [Z37];omega)
theorem Z117 (n: ℕ) (gs: Ls Gate) (acc: Ls Stat × Ls Gate) (p: ℕ) (g: Gate)
    (hp: gs[p]? = some g) (hg: NOk g) (a: ℕ) (ha: a ∈ g.inputs)
    (hlt: a < acc.1.length + p)
    (hc: (elim n gs acc).1.getD a (Stat.const false) = Stat.const (Z61 g)):
    ∃ c,(elim n gs acc).1.getD (acc.1.length + p) (Stat.const false) = Stat.const c:= by
  obtain ⟨pre,post,rfl,rfl⟩:= Z91 gs p g hp
  rw [Z26 n pre g post acc a _ hlt] at hc
  obtain ⟨c,hc'⟩:= Z106 n (elim n pre acc) g hg a ha hc
  refine ⟨c,?_⟩
  rw [Z29 n pre g post acc _ _ (le_refl _)]
  rw [Z37] at hc'
  exact hc'
theorem Z127 (n: ℕ) (acc: Ls Stat × Ls Gate): ∀ gs: Ls Gate,
    (∀ g ∈ gs,NOk g) → ∀ S: Finset ℕ,
    (∀ p ∈ S,∃ g,gs[p]? = some g ∧ ∃ a ∈ g.inputs,a < acc.1.length + p ∧
        ∃ c,(elim n gs acc).1.getD a (Stat.const false) = Stat.const c) →
      (elim n gs acc).2.length + S.card ≤ acc.2.length + gs.length:= by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ S hS
    have hE: S = ∅:= by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨g,hg,_⟩:= hS p hp
      simp at hg
    subst hE
    simp [elim]
  | append_singleton gs g ih =>
    intro hok S hS
    have hstep: elim n (gs ++ [g]) acc = Z8 n (elim n gs acc) g:= by
      rw [Z107];rfl
    have hpre: ∀ (a: ℕ) (d: Stat),a < acc.1.length + gs.length →
        (elim n (gs ++ [g]) acc).1.getD a d = (elim n gs acc).1.getD a d:=
      fun a d h => Z26 n gs g [] acc a d h
    have hok': ∀ g' ∈ gs,NOk g':= fun g' h => hok g' (List.mem_append_left _ h)
    have ih':= ih hok' (S.erase gs.length) (by
      intro p hp
      obtain ⟨hne,hpS⟩:= Finset.mem_erase.1 hp
      obtain ⟨g',hg',a,ha,hlt,c,hc⟩:= hS p hpS
      have hpl: p < gs.length:= by
        obtain ⟨h1,_⟩:= List.getElem?_eq_some_iff.1 hg'
        rw [List.length_append,List.length_singleton] at h1
        omega
      rw [List.getElem?_append_left hpl] at hg'
      rw [hpre a _ (by omega)] at hc
      exact ⟨g',hg',a,ha,hlt,c,hc⟩)
    rw [hstep,List.length_append,List.length_singleton]
    by_cases hin: gs.length ∈ S
    · obtain ⟨g',hg',a,ha,hlt,c,hc⟩:= hS _ hin
      have hgg: g' = g:= by
        rw [List.getElem?_concat_length] at hg'
        exact (Option.some.inj hg').symm
      subst hgg
      rw [hpre a _ hlt] at hc
      have h2:= Z118 n (elim n gs acc) g' (hok g' (by simp)) a ha c hc
      have hcard:= Finset.card_erase_of_mem hin
      have hpos: 1 ≤ S.card:= Finset.card_pos.2 ⟨_,hin⟩
      omega
    · have h2: (Z8 n (elim n gs acc) g).2.length ≤ (elim n gs acc).2.length + 1:= by
        simp only [Z8,List.length_append]
        have:= Z54 (Z7 g.op (n + (elim n gs acc).2.length)
          (g.inputs.map fun i => (elim n gs acc).1.getD i (Stat.const false))).1
        omega
      rw [Finset.erase_eq_of_notMem hin] at ih'
      omega
def RC (n: ℕ) (gs: Ls Gate) (i: Fi (n + 1)) (b: Bl) (p: ℕ): Prop:=
  ∃ g,gs[p]? = some g ∧ ∃ a ∈ g.inputs,∃ c,stF n gs i b a = Stat.const c
end Maj.Helpers
namespace Maj.Helpers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds
def vl {k: ℕ} (gs: Ls Gate) (u: Fi k → Bl) (j: ℕ): Bl:=
  (Z0 gs (List.ofFn u)).getD j false
theorem Z13 {k: ℕ} (gs: Ls Gate) (u: Fi k → Bl) (j: ℕ) (h: j < k):
    vl gs u j = u ⟨j,h⟩:= by
  unfold vl
  rw [Z12 gs _ j (by simpa using h)]
  exact Z80 k u false ⟨j,h⟩
theorem Z23 {k: ℕ} (gs: Ls Gate) (hcl: Z20 k gs) (u: Fi k → Bl) (p: ℕ)
    (g: Gate) (hp: gs[p]? = some g):
    vl gs u (k + p) = g.op.eval (g.inputs.map (vl gs u)):= by
  have hlt:= (hcl p g hp).lt
  obtain ⟨pre,post,rfl,rfl⟩:= Z91 gs p g hp
  have hwl: (Z0 pre (List.ofFn u)).length = k + pre.length:= by
    rw [Z2];simp
  have e: Z0 (pre ++ g:: post) (List.ofFn u)
      = Z0 post (Z0 pre (List.ofFn u) ++
        [g.op.eval (g.inputs.map fun i => (Z0 pre (List.ofFn u)).getD i false)]):= by
    rw [Z6];rfl
  have full: ∀ j,j < k + pre.length →
      (Z0 (pre ++ g:: post) (List.ofFn u)).getD j false
        = (Z0 pre (List.ofFn u)).getD j false:= by
    intro j hj
    rw [e,Z12 _ _ j (by simp [hwl];omega),Z10 _ _ _ _ (by omega)]
  have top: (Z0 (pre ++ g:: post) (List.ofFn u)).getD (k + pre.length) false
      = g.op.eval (g.inputs.map fun i => (Z0 pre (List.ofFn u)).getD i false):= by
    rw [e,Z12 _ _ _ (by simp [hwl]),Z18 _ _ _ _ hwl]
  show (Z0 (pre ++ g:: post) (List.ofFn u)).getD (k + pre.length) false
    = g.op.eval (g.inputs.map fun j => (Z0 (pre ++ g:: post) (List.ofFn u)).getD j false)
  rw [top]
  congr 1
  apply List.map_congr_left
  intro a ha
  exact (full a (hlt a ha)).symm
theorem Z195 {k: ℕ} (gs: Ls Gate) (hcl: Z20 k gs) (u u': Fi k → Bl) (p: ℕ)
    (g: Gate) (hp: gs[p]? = some g) (h: ∀ a ∈ g.inputs,vl gs u a = vl gs u' a):
    vl gs u (k + p) = vl gs u' (k + p):= by
  rw [Z23 gs hcl u p g hp,Z23 gs hcl u' p g hp]
  congr 1
  exact List.map_congr_left h
theorem Z201 {k: ℕ} (gs: Ls Gate) (hcl: Z20 k gs) (u: Fi k → Bl) (p: ℕ) (g: Gate)
    (hp: gs[p]? = some g) (hop: g.op = GateOp.and ∨ g.op = GateOp.or) (w: ℕ)
    (hw: w ∈ g.inputs) (hv: vl gs u w = Z61 g): vl gs u (k + p) = Z61 g:= by
  rw [Z23 gs hcl u p g hp]
  rcases hop with h | h
  · have hf: Z61 g = false:= by simp [Z61,h]
    rw [hf] at hv ⊢
    rw [h]
    show (g.inputs.map (vl gs u)).all id = false
    rw [List.all_eq_false]
    exact ⟨vl gs u w,List.mem_map.2 ⟨w,hw,rfl⟩,by simp [hv]⟩
  · have hf: Z61 g = true:= by simp [Z61,h]
    rw [hf] at hv ⊢
    rw [h]
    show (g.inputs.map (vl gs u)).any id = true
    rw [List.any_eq_true]
    exact ⟨vl gs u w,List.mem_map.2 ⟨w,hw,rfl⟩,by simp [hv]⟩
theorem Z183 {k: ℕ} (gs: Ls Gate) (hcl: Z20 k gs) (u u': Fi k → Bl)
    (B: ℕ → Prop) (L: ℕ) (hin: ∀ j,j < k → ¬ B j → vl gs u j = vl gs u' j)
    (hstep: ∀ p g,gs[p]? = some g → k + p < L → ¬ B (k + p) → (∃ a ∈ g.inputs,B a) →
      (∀ j,j < k + p → ¬ B j → vl gs u j = vl gs u' j) → vl gs u (k + p) = vl gs u' (k + p)):
    ∀ j,j < L → ¬ B j → vl gs u j = vl gs u' j:= by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hjL hB
    by_cases hjk: j < k
    · exact hin j hjk hB
    · obtain ⟨p,rfl⟩: ∃ p,j = k + p:= ⟨j - k,by omega⟩
      cases hp: gs[p]? with
      | none =>
        have hlen: gs.length ≤ p:= List.getElem?_eq_none_iff.1 hp
        have h1: ∀ v: Fi k → Bl,vl gs v (k + p) = false:= by
          intro v
          unfold vl
          exact List.getD_eq_default _ _ (by rw [Z2];simp;omega)
        rw [h1,h1]
      | some g =>
        by_cases hr: ∃ a ∈ g.inputs,B a
        · exact hstep p g hp hjL hB hr (fun j' hj' hB' => ih j' hj' (by omega) hB')
        · exact Z195 gs hcl u u' p g hp (fun a ha =>
            ih a ((hcl p g hp).lt a ha) (by have:= (hcl p g hp).lt a ha;omega)
              (fun hBa => hr ⟨a,ha,hBa⟩))
theorem Z152 {gs: Ls Gate} {p q: ℕ} {g g': Gate} (h: gs[p]? = some g)
    (h': gs[q]? = some g') (e: p = q): g = g':= by
  subst e
  rw [h] at h'
  exact Option.some.inj h'
theorem Z163 {m: ℕ} {g: Gate} (hg: Z55 m g) (a b w: ℕ) (ha: a ∈ g.inputs)
    (hb: b ∈ g.inputs) (hab: a ≠ b) (hw: w ∈ g.inputs): w = a ∨ w = b:= by
  rcases hg with ⟨_,j,_,hin⟩ | ⟨_,j,k,_,_,hin⟩ <;> rw [hin] at ha hb hw <;>
    simp at ha hb hw <;> omega
theorem Z146 (k: ℕ) (pre: Ls Gate) (g: Gate) (post: Ls Gate)
    (hcl: Z20 k (pre ++ g:: post)) (o: ℕ) (S: Stat)
    (hS: ∀ y: Fi k → Bl,S.Valid (k + (elim k pre (Z14 k,[])).2.length) ∧
      S.val (Z0 (elim k pre (Z14 k,[])).2 (List.ofFn y))
        = vl (pre ++ g:: post) y (k + pre.length))
    (hnc: ∃ y y': Fi k → Bl,vl (pre ++ g:: post) y o ≠ vl (pre ++ g:: post) y' o):
    ∃ gs' o',Z20 k gs' ∧ gs'.length + 1 ≤ (pre ++ g:: post).length ∧
      ∀ y: Fi k → Bl,vl gs' y o' = vl (pre ++ g:: post) y o:= by
  have hok: ∀ g' ∈ pre ++ g:: post,Ok g':= fun g' hg' => (Z59 _ _ hcl g' hg').1
  have hokpre: ∀ g' ∈ pre,Ok g':= fun g' h => hok g' (List.mem_append_left _ h)
  have hokpost: ∀ g' ∈ post,Ok g':=
    fun g' h => hok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have inv1: ∀ y: Fi k → Bl,Inv k (List.ofFn y) (Z0 pre (List.ofFn y))
      (elim k pre (Z14 k,[])):=
    fun y => Z88 k _ (by simp) pre _ _ hokpre (Z185 k y)
  have hwl: ∀ y: Fi k → Bl,(Z0 pre (List.ofFn y)).length = k + pre.length:= by
    intro y;rw [Z2];simp
  have hfull: ∀ y: Fi k → Bl,Z0 (pre ++ g:: post) (List.ofFn y)
      = Z0 post (Z0 pre (List.ofFn y) ++
        [g.op.eval (g.inputs.map fun a => (Z0 pre (List.ofFn y)).getD a false)]):= by
    intro y;rw [Z6];rfl
  have hgv: ∀ y: Fi k → Bl,vl (pre ++ g:: post) y (k + pre.length)
      = g.op.eval (g.inputs.map fun a => (Z0 pre (List.ofFn y)).getD a false):= by
    intro y
    show (Z0 (pre ++ g:: post) (List.ofFn y)).getD (k + pre.length) false = _
    rw [hfull,Z12 _ _ _ (by simp [hwl y]),Z18 _ _ _ _ (hwl y)]
  have inv2: ∀ y: Fi k → Bl,Inv k (List.ofFn y)
      (Z0 pre (List.ofFn y) ++
        [g.op.eval (g.inputs.map fun a => (Z0 pre (List.ofFn y)).getD a false)])
      ((elim k pre (Z14 k,[])).1 ++ [S],(elim k pre (Z14 k,[])).2):= by
    intro y
    obtain ⟨hl,hi⟩:= inv1 y
    refine ⟨by simp [hl],?_⟩
    intro a
    show (((elim k pre (Z14 k,[])).1 ++ [S]).getD a (Stat.const false)).Valid
        (k + (elim k pre (Z14 k,[])).2.length) ∧
      (((elim k pre (Z14 k,[])).1 ++ [S]).getD a (Stat.const false)).val
        (Z0 (elim k pre (Z14 k,[])).2 (List.ofFn y)) = _
    by_cases hal: a = (elim k pre (Z14 k,[])).1.length
    · rw [hal,Z9,hl,Z9]
      exact ⟨(hS y).1,by rw [(hS y).2,hgv]⟩
    · rw [Z10 _ _ _ _ hal,Z10 _ _ _ _ (by omega)]
      exact hi a
  have inv3: ∀ y: Fi k → Bl,Inv k (List.ofFn y)
      (Z0 (pre ++ g:: post) (List.ofFn y))
      (elim k post ((elim k pre (Z14 k,[])).1 ++ [S],(elim k pre (Z14 k,[])).2)):= by
    intro y
    rw [hfull]
    exact Z88 k _ (by simp) post _ _ hokpost (inv2 y)
  have hc1: Z20 k (elim k pre (Z14 k,[])).2:=
    Z67 k (List.ofFn fun _: Fi k => false) (by simp) pre _ _ hokpre (Z185 k _)
      (by intro p g' hp;simp at hp)
  have hc3: Z20 k
      (elim k post ((elim k pre (Z14 k,[])).1 ++ [S],(elim k pre (Z14 k,[])).2)).2:=
    Z67 k (List.ofFn fun _: Fi k => false) (by simp) post _ _ hokpost (inv2 _) hc1
  have hlen: (elim k post ((elim k pre (Z14 k,[])).1 ++ [S],
      (elim k pre (Z14 k,[])).2)).2.length + 1 ≤ (pre ++ g:: post).length:= by
    have h1: (elim k post ((elim k pre (Z14 k,[])).1 ++ [S],
        (elim k pre (Z14 k,[])).2)).2.length
        ≤ (elim k pre (Z14 k,[])).2.length + post.length:= Z148 k post _
    have h2: (elim k pre (Z14 k,[])).2.length ≤ 0 + pre.length:=
      Z148 k pre (Z14 k,[])
    simp only [List.length_append,List.length_cons]
    omega
  have hval: ∀ y: Fi k → Bl,
      ((elim k post ((elim k pre (Z14 k,[])).1 ++ [S],
        (elim k pre (Z14 k,[])).2)).1.getD o (Stat.const false)).val
        (Z0 (elim k post ((elim k pre (Z14 k,[])).1 ++ [S],
          (elim k pre (Z14 k,[])).2)).2 (List.ofFn y))
      = vl (pre ++ g:: post) y o:= fun y => ((inv3 y).2 o).2
  cases hst: (elim k post ((elim k pre (Z14 k,[])).1 ++ [S],
      (elim k pre (Z14 k,[])).2)).1.getD o (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y,y',hne⟩:= hnc
    apply hne
    rw [← hval y,← hval y',hst]
    rfl
  | wire j =>
    refine ⟨_,j,hc3,hlen,?_⟩
    intro y
    have h:= hval y
    rw [hst] at h
    exact h
theorem Z126 (k: ℕ) (gs: Ls Gate) (hcl: Z20 k gs) (o p j: ℕ) (hp: p < gs.length)
    (hj: j < k + p) (heq: ∀ y: Fi k → Bl,vl gs y (k + p) = vl gs y j)
    (hnc: ∃ y y': Fi k → Bl,vl gs y o ≠ vl gs y' o):
    ∃ gs' o',Z20 k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y: Fi k → Bl,vl gs' y o' = vl gs y o:= by
  obtain ⟨g,hg⟩: ∃ g,gs[p]? = some g:= ⟨gs[p],List.getElem?_eq_getElem hp⟩
  obtain ⟨pre,post,rfl,rfl⟩:= Z91 gs p g hg
  apply Z146 k pre g post hcl o ((elim k pre (Z14 k,[])).1.getD j (Stat.const false))
    ?_ hnc
  intro y
  have hokpre: ∀ g' ∈ pre,Ok g':=
    fun g' h => (Z59 _ _ hcl g' (List.mem_append_left _ h)).1
  have inv1:= Z88 k (List.ofFn y) (by simp) pre _ _ hokpre (Z185 k y)
  refine ⟨(inv1.2 j).1,?_⟩
  rw [(inv1.2 j).2,heq y]
  show (Z0 pre (List.ofFn y)).getD j false
    = (Z0 (pre ++ g:: post) (List.ofFn y)).getD j false
  rw [Z6,Z12 (g:: post) (Z0 pre (List.ofFn y)) j
    (by rw [Z2];simp;omega)]
theorem Z160 (k: ℕ) (gs: Ls Gate) (hcl: Z20 k gs) (o p: ℕ) (c: Bl)
    (hp: p < gs.length) (heq: ∀ y: Fi k → Bl,vl gs y (k + p) = c)
    (hnc: ∃ y y': Fi k → Bl,vl gs y o ≠ vl gs y' o):
    ∃ gs' o',Z20 k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y: Fi k → Bl,vl gs' y o' = vl gs y o:= by
  obtain ⟨g,hg⟩: ∃ g,gs[p]? = some g:= ⟨gs[p],List.getElem?_eq_getElem hp⟩
  obtain ⟨pre,post,rfl,rfl⟩:= Z91 gs p g hg
  exact Z146 k pre g post hcl o (Stat.const c) (fun y => ⟨trivial,(heq y).symm⟩) hnc
abbrev ins {n: ℕ} (i: Fi (n + 1)) (b: Bl) (y: Fi n → Bl): Fi (n + 1) → Bl:=
  Fin.insertNth i b y
def passG (n: ℕ) (gs: Ls Gate) (i: Fi (n + 1)) (b: Bl): Ls Gate:=
  (elim n gs (Z64 n i b,[])).2
def IsC (n: ℕ) (gs: Ls Gate) (i: Fi (n + 1)) (b: Bl) (a: ℕ): Prop:=
  ∃ c,stF n gs i b a = Stat.const c
theorem Z186 (n: ℕ) (gs: Ls Gate) (hcl: Z20 (n + 1) gs) (i: Fi (n + 1)) (b: Bl)
    (y: Fi n → Bl):
    Inv n (List.ofFn y) (Z0 gs (List.ofFn (ins i b y))) (elim n gs (Z64 n i b,[])):=
  Z88 n _ (by simp) gs _ _ (fun g hg => (Z59 _ gs hcl g hg).1) (Z203 n i b y)
theorem Z96 (n: ℕ) (gs: Ls Gate) (hcl: Z20 (n + 1) gs) (i: Fi (n + 1))
    (b: Bl) (j: ℕ) (c: Bl) (h: stF n gs i b j = Stat.const c) (y: Fi n → Bl):
    vl gs (ins i b y) j = c:= by
  have h1:= ((Z186 n gs hcl i b y).2 j).2
  rw [show (elim n gs (Z64 n i b,[])).1.getD j (Stat.const false) = Stat.const c from h] at h1
  exact h1.symm
theorem Z156 (n: ℕ) (gs: Ls Gate) (hcl: Z20 (n + 1) gs) (i: Fi (n + 1))
    (b: Bl) (j q: ℕ) (h: stF n gs i b j = Stat.wire q) (y: Fi n → Bl):
    vl gs (ins i b y) j = vl (passG n gs i b) y q:= by
  have h1:= ((Z186 n gs hcl i b y).2 j).2
  rw [show (elim n gs (Z64 n i b,[])).1.getD j (Stat.const false) = Stat.wire q from h] at h1
  exact h1.symm
theorem Z197 (n: ℕ) (gs: Ls Gate) (hcl: Z20 (n + 1) gs) (i: Fi (n + 1)) (b: Bl)
    (p: ℕ) (g: Gate) (hp: gs[p]? = some g):
    ∃ t,stF n gs i b (n + 1 + p)
      = (Z7 g.op (n + t) (g.inputs.map (stF n gs i b))).2:= by
  have hlt:= (hcl p g hp).lt
  obtain ⟨pre,post,rfl,rfl⟩:= Z91 gs p g hp
  have hL: (Z64 n i b,([]: Ls Gate)).1.length = n + 1:= Z32 n i b
  refine ⟨(elim n pre (Z64 n i b,[])).2.length,?_⟩
  have e1: stF n (pre ++ g:: post) i b (n + 1 + pre.length)
      = (Z8 n (elim n pre (Z64 n i b,[])) g).1.getD (n + 1 + pre.length)
        (Stat.const false):=
    Z29 n pre g post _ _ _ (by rw [hL])
  have e2: (Z8 n (elim n pre (Z64 n i b,[])) g).1.getD (n + 1 + pre.length)
        (Stat.const false)
      = (Z7 g.op (n + (elim n pre (Z64 n i b,[])).2.length)
          (g.inputs.map fun a => (elim n pre (Z64 n i b,[])).1.getD a (Stat.const false))).2:=
    Z18 _ _ _ _ (by rw [Z37,hL])
  have e3: (g.inputs.map fun a => (elim n pre (Z64 n i b,[])).1.getD a (Stat.const false))
      = g.inputs.map (stF n (pre ++ g:: post) i b):=
    List.map_congr_left (fun a ha =>
      (Z26 n pre g post _ a _ (by rw [hL];exact hlt a ha)).symm)
  rw [e1,e2,e3]
theorem Z122 (op: GateOp) (t: ℕ) (ins: Ls Stat)
    (hop: op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen: ins.length ≤ 2)
    (h: ∀ s ∈ ins,∃ c,s = Stat.const c): ∃ c,(Z7 op t ins).2 = Stat.const c:= by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩
    · exact ⟨_,rfl⟩
    · obtain ⟨c,rfl⟩:= h a (by simp)
      exact ⟨_,rfl⟩
    · obtain ⟨c,rfl⟩:= h a (by simp)
      obtain ⟨c',rfl⟩:= h d (by simp)
      exact ⟨_,rfl⟩
    · simp at hlen
  · rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩
    · exact ⟨_,rfl⟩
    · obtain ⟨c,rfl⟩:= h a (by simp)
      exact ⟨_,rfl⟩
    · obtain ⟨c,rfl⟩:= h a (by simp)
      obtain ⟨c',rfl⟩:= h d (by simp)
      exact ⟨_,rfl⟩
    · simp at hlen
  · rcases ins with _ | ⟨a,l⟩
    · exact ⟨_,rfl⟩
    · obtain ⟨c,rfl⟩:= h a (by simp)
      exact ⟨_,rfl⟩
theorem Z114 (n: ℕ) (gs: Ls Gate) (hcl: Z20 (n + 1) gs) (i: Fi (n + 1))
    (b: Bl) (p: ℕ) (g: Gate) (hp: gs[p]? = some g)
    (h: ∀ a ∈ g.inputs,IsC n gs i b a): IsC n gs i b (n + 1 + p):= by
  obtain ⟨t,ht⟩:= Z197 n gs hcl i b p g hp
  have hn:= (hcl p g hp).nok
  obtain ⟨c,hc⟩:= Z122 g.op (n + t) (g.inputs.map (stF n gs i b)) hn.1.1
    (by simpa using hn.1.2) (by
      intro s hs
      obtain ⟨a,ha,rfl⟩:= List.mem_map.1 hs
      exact h a ha)
  exact ⟨c,by rw [ht];exact hc⟩
theorem Z124 (n: ℕ) (gs: Ls Gate) (hcl: Z20 (n + 1) gs) (i: Fi (n + 1))
    (b: Bl) (p: ℕ) (g: Gate) (hp: gs[p]? = some g) (a: ℕ) (ha: a ∈ g.inputs)
    (hc: stF n gs i b a = Stat.const (Z61 g)): IsC n gs i b (n + 1 + p):= by
  have hL: (Z64 n i b,([]: Ls Gate)).1.length = n + 1:= Z32 n i b
  have h:= Z117 n gs (Z64 n i b,[]) p g hp ((hcl p g hp).nok) a ha
    (by rw [hL];exact (hcl p g hp).lt a ha) hc
  rw [hL] at h
  exact h
section
variable {n: ℕ} {gs: Ls Gate} {o: ℕ}
end
end Maj.Helpers
namespace Maj.Helpers.PermInputs
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def wmap (n m: ℕ) (π: Fi n → Fi m) (w: ℕ): ℕ:=
  if h: w < n then (π ⟨w,h⟩: ℕ) else w - n + m
def Z120 (n m: ℕ) (π: Fi n → Fi m) (g: Gate): Gate:=
  ⟨g.op,g.inputs.map (wmap n m π)⟩
def Z190 (n m: ℕ) (π: Fi n → Fi m) (C: Circuit): Circuit:=
  ⟨C.gates.map (Z120 n m π),wmap n m π C.output⟩
def step (w: Ls Bl) (g: Gate): Ls Bl:=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def Rel (n m: ℕ) (π: Fi n → Fi m) (W W': Ls Bl): Prop:=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w: ℕ,W'.getD (wmap n m π w) false = W.getD w false
theorem Z189 (n m: ℕ) (π: Fi n → Fi m) (W W': Ls Bl) (g: Gate)
    (h: Rel n m π W W'): Rel n m π (step W g) (step W' (Z120 n m π g)):= by
  obtain ⟨h1,h2,h3⟩:= h
  have hv: (Z120 n m π g).op.eval
      ((Z120 n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false):= by
    simp only [Z120,List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step];omega,by simp [step];omega,?_⟩
  intro w
  simp only [step,hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt: wmap n m π w < W'.length:= by
      unfold wmap
      split
      · have:= (π ⟨w,by assumption⟩).2;omega
      · omega
    rw [List.getD_append _ _ _ _ hlt,List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he: wmap n m π w = W'.length:= by
      unfold wmap
      split
      · omega
      · omega
    rw [he,hw,Z9,Z9]
  · have hge: W'.length + 1 ≤ wmap n m π w:= by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp;omega),List.getD_eq_default _ _ (by simp;omega)]
theorem Z187 (n m: ℕ) (π: Fi n → Fi m) (gs: Ls Gate):
    ∀ W W': Ls Bl,Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (Z120 n m π)).foldl step W'):= by
  induction gs with
  | nil => intro W W' h;exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (Z189 n m π W W' g h)
theorem Z188 (n m: ℕ) (π: Fi n → Fi m) (x: Fi m → Bl):
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x):= by
  refine ⟨by simp,by simp;omega,?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp),List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp),List.getD_eq_default _ _ (by simp;omega)]
theorem Z136 {n m: ℕ} (π: Fi n → Fi m) (h: (Fi n → Bl) → Bl) (s: ℕ)
    (hc: HCsz n h s): HCsz m (fun x => h (x ∘ π)) s:= by
  obtain ⟨C,ok,hsz,hev⟩:= hc
  refine ⟨Z190 n m π C,?_,?_,?_⟩
  · intro g hg
    obtain ⟨g0,hg0,rfl⟩:= List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1,by simpa [Z120] using (ok g0 hg0).2⟩
  · simpa [Z190,Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have:= (Z187 n m π C.gates _ _ (Z188 n m π x)).2.2 C.output
    exact this
end Maj.Helpers.PermInputs
namespace Maj.Helpers.Forest
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_136646.Maj.Helpers.PermInputs
end Maj.Helpers.Forest
namespace Maj.Helpers.Readers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136646.Maj.Helpers
open PEqualNP.Outside.L_meta_136646.Maj.Helpers.PermInputs
def Dep {m: ℕ} (f: (Fi m → Bl) → Bl) (p: Fi m): Prop:=
  ∃ x: Fi m → Bl,f (Function.update x p (!x p)) ≠ f x
abbrev set2 {m: ℕ} (x: Fi m → Bl) (p: Fi m) (a: Bl) (q: Fi m) (b: Bl):
    Fi m → Bl:=
  Function.update (Function.update x p a) q b
def Z159 {m: ℕ} (f: (Fi m → Bl) → Bl) (p q: Fi m): Prop:=
  ∃ a b: Bl,∀ x: Fi m → Bl,
    f (set2 x p (!a) q b) = f (set2 x p a q (!b)) ∧
    f (set2 x p a q (!b)) = f (set2 x p (!a) q (!b))
def Drop {m: ℕ} (f: (Fi m → Bl) → Bl) (y: Fi m) (b: Bl) (k s: ℕ): Prop:=
  ∃ s': ℕ,s' + k ≤ s ∧ HCsz m (fun x => f (Function.update x y b)) s'
def Pays {m: ℕ} (f: (Fi m → Bl) → Bl) (y: Fi m) (s: ℕ): Prop:=
  (Drop f y false 3 s ∧ Drop f y true 3 s) ∨ (Drop f y false 4 s ∧ Drop f y true 2 s) ∨
    (Drop f y false 2 s ∧ Drop f y true 4 s)
structure Least (m: ℕ) (f: (Fi m → Bl) → Bl) (gs: Ls Gate) (o: ℕ): Prop where
  hcl: Z20 m gs
  hev: ∀ x: Fi m → Bl,vl gs x o = f x
  hmin: ∀ (gs': Ls Gate) (o': ℕ),Z20 m gs' → (∀ x: Fi m → Bl,vl gs' x o' = f x) →
    gs.length ≤ gs'.length
def Reads (gs: Ls Gate) (p w: ℕ): Prop:= ∃ g,gs[p]? = some g ∧ w ∈ g.inputs
theorem Drop.mono {m: ℕ} {f: (Fi m → Bl) → Bl} {y: Fi m} {b: Bl} {k s k' s': ℕ}
    (h: Drop f y b k s) (hk: k' ≤ k) (hs: s ≤ s'): Drop f y b k' s':= by
  obtain ⟨t,ht,hc⟩:= h
  exact ⟨t,by omega,hc⟩
theorem Z134 (k: ℕ) (gs: Ls Gate) (o: ℕ) (hcl: Z20 k gs):
    HCsz k (fun y => vl gs y o) gs.length:= by
  refine ⟨⟨gs,o⟩,?_,le_refl _,fun y => rfl⟩
  intro g hg
  exact (Z59 k gs hcl g hg).1
theorem Z74 {k: ℕ} {gs: Ls Gate} (hcl: Z20 k gs) {q w: ℕ} (h: Reads gs q w):
    w < k + q:= by
  obtain ⟨g,hg,hw⟩:= h
  exact (hcl q g hg).lt w hw
theorem Z100 {gs: Ls Gate} {q w: ℕ} (h: Reads gs q w): q < gs.length:= by
  obtain ⟨g,hg,_⟩:= h
  exact (List.getElem?_eq_some_iff.1 hg).1
theorem Z22 {k: ℕ} (gs: Ls Gate) (u: Fi k → Bl) (w: ℕ) (h: k + gs.length ≤ w):
    vl gs u w = false:= by
  unfold vl
  exact List.getD_eq_default _ _ (by rw [Z2];simp;omega)
theorem Z158 {k: ℕ} (gs: Ls Gate) (hcl: Z20 k gs) (u: Fi k → Bl) (q: ℕ) (g: Gate)
    (hq: gs[q]? = some g) (j: ℕ) (hop: g.op = GateOp.not) (hin: g.inputs = [j]):
    vl gs u (k + q) = !vl gs u j:= by
  rw [Z23 gs hcl u q g hq,hop,hin]
  rfl
theorem Z133 (m: ℕ) (f: (Fi m → Bl) → Bl) (s: ℕ)
    (hnc: ∃ x y: Fi m → Bl,f x ≠ f y) (h: HCsz m f s):
    ∃ (gs: Ls Gate) (o: ℕ),Least m f gs o ∧ gs.length ≤ s:= by
  classical
  have hc:= Z184 m f s hnc h
  have hex: ∃ t,Z164 m f t:= ⟨s,hc⟩
  obtain ⟨gs,o,hcl,hsz,hev⟩:= Nat.find_spec hex
  have hfs: Nat.find hex ≤ s:= Nat.find_min' hex hc
  refine ⟨gs,o,⟨hcl,hev,?_⟩,by omega⟩
  intro gs' o' hc' he'
  have:= Nat.find_min' hex ⟨gs',o',hc',le_refl _,he'⟩
  omega
theorem Z172 (k: ℕ) (gs: Ls Gate) (hcl: Z20 k gs) (o p: ℕ) (hp: p < gs.length)
    (ho: o ≠ k + p) (hno: ∀ q,¬ Reads gs q (k + p))
    (hnc: ∃ y y': Fi k → Bl,vl gs y o ≠ vl gs y' o):
    ∃ gs' o',Z20 k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y: Fi k → Bl,vl gs' y o' = vl gs y o:= by
  obtain ⟨g,hg⟩: ∃ g,gs[p]? = some g:= ⟨gs[p],List.getElem?_eq_getElem hp⟩
  have hpos: 0 < k + p:= by
    rcases hcl p g hg with ⟨_,j,hj,_⟩ | ⟨_,j,_,hj,_,_⟩ <;> omega
  let g0: Gate:= ⟨GateOp.and,[0,0]⟩
  let gs':= gs.set p g0
  have hlen: gs'.length = gs.length:= by simp [gs']
  have hget_p: gs'[p]? = some g0:= by simp [gs',hp]
  have hget_ne: ∀ r,r ≠ p → gs'[r]? = gs[r]?:= by
    intro r hr
    simp [gs',Ne.symm hr]
  have hcl': Z20 k gs':= by
    intro r g' hr'
    by_cases hrp: r = p
    · subst hrp
      rw [hget_p] at hr'
      cases hr'
      exact Or.inr ⟨Or.inl rfl,0,0,hpos,hpos,rfl⟩
    · rw [hget_ne r hrp] at hr'
      exact hcl r g' hr'
  have hagree: ∀ y: Fi k → Bl,∀ w,w ≠ k + p → vl gs' y w = vl gs y w:= by
    intro y w
    induction w using Nat.strong_induction_on with
    | _ w ih =>
      intro hw
      by_cases hwk: w < k
      · rw [Z13 gs' y w hwk,Z13 gs y w hwk]
      · obtain ⟨r,rfl⟩: ∃ r,w = k + r:= ⟨w - k,by omega⟩
        have hrp: r ≠ p:= fun e => hw (by rw [e])
        cases hr: gs[r]? with
        | none =>
          have hl: gs.length ≤ r:= List.getElem?_eq_none_iff.1 hr
          rw [Z22 gs' y _ (by omega),Z22 gs y _ (by omega)]
        | some g' =>
          have hr': gs'[r]? = some g':= by rw [hget_ne r hrp];exact hr
          rw [Z23 gs' hcl' y r g' hr',Z23 gs hcl y r g' hr]
          congr 1
          apply List.map_congr_left
          intro a ha
          have hlt:= (hcl r g' hr).lt a ha
          exact ih a hlt (fun e => hno r ⟨g',hr,e ▸ ha⟩)
  have halias: ∀ y: Fi k → Bl,vl gs' y (k + p) = vl gs' y 0:= by
    intro y
    rw [Z23 gs' hcl' y p g0 hget_p]
    simp [g0,GateOp.eval]
  have hnc': ∃ y y': Fi k → Bl,vl gs' y o ≠ vl gs' y' o:= by
    obtain ⟨y,y',h⟩:= hnc
    exact ⟨y,y',by rw [hagree y o ho,hagree y' o ho];exact h⟩
  obtain ⟨gs'',o'',hc'',hl'',he''⟩:=
    Z126 k gs' hcl' o p 0 (by omega) hpos halias hnc'
  exact ⟨gs'',o'',hc'',by omega,fun y => by rw [he'' y,hagree y o ho]⟩
section
variable {m: ℕ} {f: (Fi m → Bl) → Bl} {gs: Ls Gate} {o: ℕ}
theorem Least.ncv (L: Least m f gs o) (hnc: ∃ x y: Fi m → Bl,f x ≠ f y):
    ∃ y y': Fi m → Bl,vl gs y o ≠ vl gs y' o:= by
  obtain ⟨x,y,h⟩:= hnc
  exact ⟨x,y,by rw [L.hev,L.hev];exact h⟩
theorem Least.no_const (L: Least m f gs o) (hnc: ∃ x y: Fi m → Bl,f x ≠ f y) (p: ℕ)
    (hp: p < gs.length) (c: Bl): ¬ ∀ u: Fi m → Bl,vl gs u (m + p) = c:= by
  intro hall
  obtain ⟨gs',o',hc',hl',he'⟩:= Z160 m gs L.hcl o p c hp hall (L.ncv hnc)
  have:= L.hmin gs' o' hc' (fun x => by rw [he' x];exact L.hev x)
  omega
theorem Least.no_alias (L: Least m f gs o) (hnc: ∃ x y: Fi m → Bl,f x ≠ f y) (p: ℕ)
    (hp: p < gs.length) (j: ℕ) (hj: j < m + p):
    ¬ ∀ u: Fi m → Bl,vl gs u (m + p) = vl gs u j:= by
  intro hall
  obtain ⟨gs',o',hc',hl',he'⟩:= Z126 m gs L.hcl o p j hp hj hall (L.ncv hnc)
  have:= L.hmin gs' o' hc' (fun x => by rw [he' x];exact L.hev x)
  omega
theorem Least.live (L: Least m f gs o) (hnc: ∃ x y: Fi m → Bl,f x ≠ f y) (p: ℕ)
    (hp: p < gs.length) (ho: o ≠ m + p): ∃ q,p < q ∧ Reads gs q (m + p):= by
  by_contra hno
  have hno': ∀ q,¬ Reads gs q (m + p):= by
    intro q hq
    by_cases hpq: p < q
    · exact hno ⟨q,hpq,hq⟩
    · have:= Z74 L.hcl hq
      omega
  obtain ⟨gs',o',hc',hl',he'⟩:= Z172 m gs L.hcl o p hp ho hno' (L.ncv hnc)
  have:= L.hmin gs' o' hc' (fun x => by rw [he' x];exact L.hev x)
  omega
end
theorem Z194 {n: ℕ} (i: Fi (n + 1)) (b: Bl) (x: Fi (n + 1) → Bl):
    Function.update x i b = ins i b (Fin.removeNth i x):=
  (Fin.insertNth_removeNth i b x).symm
theorem Z75 {n: ℕ} {f: (Fi (n + 1) → Bl) → Bl} {gs: Ls Gate} {o: ℕ}
    (hcl: Z20 (n + 1) gs) (hev: ∀ x: Fi (n + 1) → Bl,vl gs x o = f x)
    (i: Fi (n + 1)) (b c: Bl) (h: stF n gs i b o = Stat.const c) (x: Fi (n + 1) → Bl):
    f (Function.update x i b) = c:= by
  rw [Z194,← hev]
  exact Z96 n gs hcl i b o c h _
theorem save (n: ℕ) (f: (Fi (n + 1) → Bl) → Bl) (gs: Ls Gate) (o: ℕ)
    (hcl: Z20 (n + 1) gs) (hev: ∀ x: Fi (n + 1) → Bl,vl gs x o = f x)
    (i: Fi (n + 1)) (b: Bl)
    (hnc: ∃ x y: Fi (n + 1) → Bl,f (Function.update x i b) ≠ f (Function.update y i b))
    (S: Finset ℕ) (hS: ∀ p ∈ S,RC n gs i b p): Drop f i b S.card gs.length:= by
  have hL: (Z64 n i b,([]: Ls Gate)).1.length = n + 1:= Z32 n i b
  have hcount:= Z127 n (Z64 n i b,[]) gs (Z59 _ gs hcl) S (by
    intro p hp
    obtain ⟨g,hg,a,ha,c,hc⟩:= hS p hp
    refine ⟨g,hg,a,ha,?_,c,hc⟩
    rw [hL]
    exact (hcl p g hg).lt a ha)
  simp only [List.length_nil,zero_add] at hcount
  cases hst: stF n gs i b o with
  | const c =>
    exfalso
    obtain ⟨x,y,hxy⟩:= hnc
    exact hxy ((Z75 hcl hev i b c hst x).trans (Z75 hcl hev i b c hst y).symm)
  | wire j =>
    have hc: Z20 n (passG n gs i b):=
      Z67 n (List.ofFn fun _: Fi n => false) (by simp) gs _ _
        (fun g hg => (Z59 _ gs hcl g hg).1) (Z203 n i b _) (by intro p g hp;simp at hp)
    have h2:= Z136 (Fin.succAbove i) _ _ (Z134 n (passG n gs i b) j hc)
    have e: (fun x: Fi (n + 1) → Bl => f (Function.update x i b))
        = fun x => vl (passG n gs i b) (x ∘ Fin.succAbove i) j:= by
      funext x
      rw [Z194,← hev,Z156 n gs hcl i b o j hst]
      rfl
    refine ⟨(passG n gs i b).length,hcount,?_⟩
    rw [e]
    exact h2
section
variable {n: ℕ} {f: (Fi (n + 1) → Bl) → Bl} {gs: Ls Gate} {o: ℕ}
theorem Least.save (L: Least (n + 1) f gs o) (i: Fi (n + 1)) (b: Bl)
    (hnc: ∃ x y: Fi (n + 1) → Bl,f (Function.update x i b) ≠ f (Function.update y i b))
    (S: Finset ℕ) (hS: ∀ p ∈ S,RC n gs i b p): Drop f i b S.card gs.length:=
  PEqualNP.Outside.L_meta_136646.Maj.Helpers.Readers.save n f gs o L.hcl L.hev i b hnc S hS
theorem Least.save2 (L: Least (n + 1) f gs o) (i: Fi (n + 1)) (b: Bl)
    (hnc: ∃ x y: Fi (n + 1) → Bl,f (Function.update x i b) ≠ f (Function.update y i b))
    (p1 p2: ℕ) (h12: p1 ≠ p2) (h1: RC n gs i b p1) (h2: RC n gs i b p2):
    Drop f i b 2 gs.length:= by
  have:= L.save i b hnc {p1,p2} (by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption)
  rwa [Finset.card_pair h12] at this
theorem Least.save3 (L: Least (n + 1) f gs o) (i: Fi (n + 1)) (b: Bl)
    (hnc: ∃ x y: Fi (n + 1) → Bl,f (Function.update x i b) ≠ f (Function.update y i b))
    (p1 p2 p3: ℕ) (h12: p1 ≠ p2) (h13: p1 ≠ p3) (h23: p2 ≠ p3)
    (h1: RC n gs i b p1) (h2: RC n gs i b p2) (h3: RC n gs i b p3):
    Drop f i b 3 gs.length:= by
  have:= L.save i b hnc {p1,p2,p3} (by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption)
  rwa [Finset.card_eq_three.2 ⟨p1,p2,p3,h12,h13,h23,rfl⟩] at this
theorem Least.save4 (L: Least (n + 1) f gs o) (i: Fi (n + 1)) (b: Bl)
    (hnc: ∃ x y: Fi (n + 1) → Bl,f (Function.update x i b) ≠ f (Function.update y i b))
    (p1 p2 p3 p4: ℕ) (h12: p1 ≠ p2) (h13: p1 ≠ p3) (h14: p1 ≠ p4)
    (h23: p2 ≠ p3) (h24: p2 ≠ p4) (h34: p3 ≠ p4)
    (h1: RC n gs i b p1) (h2: RC n gs i b p2) (h3: RC n gs i b p3) (h4: RC n gs i b p4):
    Drop f i b 4 gs.length:= by
  have:= L.save i b hnc {p1,p2,p3,p4} (by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption)
  have hcard: ({p1,p2,p3,p4}: Finset ℕ).card = 4:= by
    rw [Finset.card_insert_of_notMem (by simp [h12,h13,h14]),
      Finset.card_eq_three.2 ⟨p2,p3,p4,h23,h24,h34,rfl⟩]
  rwa [hcard] at this
theorem Z31 {gs: Ls Gate} {q: ℕ} {i: Fi (n + 1)} (b: Bl) (h: Reads gs q i):
    RC n gs i b q:= by
  obtain ⟨g,hg,hin⟩:= h
  exact ⟨g,hg,i,hin,b,Z155 n gs i b⟩
theorem Z38 {gs: Ls Gate} {q w: ℕ} {i: Fi (n + 1)} {b: Bl} (h: Reads gs q w)
    (hc: IsC n gs i b w): RC n gs i b q:= by
  obtain ⟨g,hg,hin⟩:= h
  obtain ⟨c,hc⟩:= hc
  exact ⟨g,hg,w,hin,c,hc⟩
theorem Least.next (L: Least (n + 1) f gs o) (i: Fi (n + 1)) (b: Bl)
    (hnc: ∃ x y: Fi (n + 1) → Bl,f (Function.update x i b) ≠ f (Function.update y i b))
    (p: ℕ) (hp: p < gs.length) (hc: IsC n gs i b (n + 1 + p)):
    ∃ q,p < q ∧ Reads gs q (n + 1 + p) ∧ RC n gs i b q:= by
  have hfnc: ∃ x y: Fi (n + 1) → Bl,f x ≠ f y:= by
    obtain ⟨x,y,h⟩:= hnc
    exact ⟨_,_,h⟩
  have ho: o ≠ n + 1 + p:= by
    intro e
    obtain ⟨c,hc'⟩:= hc
    obtain ⟨x,y,hxy⟩:= hnc
    rw [← e] at hc'
    exact hxy ((Z75 L.hcl L.hev i b c hc' x).trans (Z75 L.hcl L.hev i b c hc' y).symm)
  obtain ⟨q,hpq,hr⟩:= L.live hfnc p hp ho
  exact ⟨q,hpq,hr,Z38 hr hc⟩
end
end Maj.Helpers.Readers
namespace Maj.Helpers.Readers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136646.Maj.Helpers
theorem Z128 {k: ℕ} (gs: Ls Gate) (hcl: Z20 k gs) (q: ℕ) (g: Gate)
    (hq: gs[q]? = some g) (a: ℕ) (ha: a ∈ g.inputs):
    (g.op = GateOp.not ∧ g.inputs = [a] ∧ ∀ u: Fi k → Bl,vl gs u (k + q) = !vl gs u a) ∨
    ∃ w,(g.inputs = [a,w] ∨ g.inputs = [w,a]) ∧
      ((g.op = GateOp.and ∧ ∀ u: Fi k → Bl,vl gs u (k + q) = (vl gs u a && vl gs u w)) ∨
       (g.op = GateOp.or ∧ ∀ u: Fi k → Bl,vl gs u (k + q) = (vl gs u a || vl gs u w))):= by
  rcases hcl q g hq with ⟨hop,j,_,hin⟩ | ⟨hop,j,j',_,_,hin⟩
  · left
    have e: a = j:= by rw [hin] at ha;simpa using ha
    subst e
    exact ⟨hop,hin,fun u => Z158 gs hcl u q g hq a hop hin⟩
  · right
    have e: a = j ∨ a = j':= by rw [hin] at ha;simpa using ha
    rcases e with e | e
    · subst e
      refine ⟨j',Or.inl hin,?_⟩
      rcases hop with hop | hop
      · exact Or.inl ⟨hop,fun u => by rw [Z23 gs hcl u q g hq,hop,hin];simp [GateOp.eval]⟩
      · exact Or.inr ⟨hop,fun u => by rw [Z23 gs hcl u q g hq,hop,hin];simp [GateOp.eval]⟩
    · subst e
      refine ⟨j,Or.inr hin,?_⟩
      rcases hop with hop | hop
      · refine Or.inl ⟨hop,fun u => ?_⟩
        rw [Z23 gs hcl u q g hq,hop,hin]
        simp only [GateOp.eval,List.map_cons,List.map_nil,List.all_cons,List.all_nil,id,
          Bool.and_true]
        exact Bool.and_comm _ _
      · refine Or.inr ⟨hop,fun u => ?_⟩
        rw [Z23 gs hcl u q g hq,hop,hin]
        simp only [GateOp.eval,List.map_cons,List.map_nil,List.any_cons,List.any_nil,id,
          Bool.or_false]
        exact Bool.or_comm _ _
section
variable {m: ℕ} {f: (Fi m → Bl) → Bl} {gs: Ls Gate} {o: ℕ}
theorem Least.no_tri (L: Least m f gs o) (hnc: ∃ x y: Fi m → Bl,f x ≠ f y) (p q a: ℕ)
    (hpa: Reads gs p a) (hqa: Reads gs q a) (hqp: Reads gs q (m + p)): False:= by
  obtain ⟨gp,hgp,hap⟩:= hpa
  obtain ⟨gq,hgq,haq⟩:= hqa
  obtain ⟨gq',hgq',hpq⟩:= hqp
  have e: gq' = gq:= by rw [hgq] at hgq';exact (Option.some.inj hgq').symm
  subst e
  have hlt_a: a < m + p:= (L.hcl p gp hgp).lt a hap
  have hlt_p: m + p < m + q:= (L.hcl q gq' hgq).lt _ hpq
  have hqlen: q < gs.length:= (List.getElem?_eq_some_iff.1 hgq).1
  rcases Z128 gs L.hcl q gq' hgq a haq with ⟨_,hin,_⟩ | ⟨w,hin,hq⟩
  · rw [hin] at hpq
    simp at hpq
    omega
  · have hw: w = m + p:= by
      rcases hin with hin | hin <;> rw [hin] at hpq <;> simp at hpq <;> omega
    subst hw
    rcases Z128 gs L.hcl p gp hgp a hap with ⟨_,_,hp⟩ | ⟨w',_,hp⟩
    · rcases hq with ⟨_,hq⟩ | ⟨_,hq⟩
      · exact L.no_const hnc q hqlen false (fun u => by
          rw [hq u,hp u];cases vl gs u a <;> rfl)
      · exact L.no_const hnc q hqlen true (fun u => by
          rw [hq u,hp u];cases vl gs u a <;> rfl)
    · rcases hq with ⟨_,hq⟩ | ⟨_,hq⟩ <;> rcases hp with ⟨_,hp⟩ | ⟨_,hp⟩
      · exact L.no_alias hnc q hqlen (m + p) hlt_p (fun u => by
          rw [hq u,hp u];cases vl gs u a <;> cases vl gs u w' <;> rfl)
      · exact L.no_alias hnc q hqlen a (by omega) (fun u => by
          rw [hq u,hp u];cases vl gs u a <;> cases vl gs u w' <;> rfl)
      · exact L.no_alias hnc q hqlen a (by omega) (fun u => by
          rw [hq u,hp u];cases vl gs u a <;> cases vl gs u w' <;> rfl)
      · exact L.no_alias hnc q hqlen (m + p) hlt_p (fun u => by
          rw [hq u,hp u];cases vl gs u a <;> cases vl gs u w' <;> rfl)
end
section
variable {n: ℕ} {f: (Fi (n + 1) → Bl) → Bl} {gs: Ls Gate} {o: ℕ}
theorem Z72 (hcl: Z20 (n + 1) gs) (i: Fi (n + 1)) (p: ℕ) (gp: Gate)
    (hgp: gs[p]? = some gp) (hip: (i: ℕ) ∈ gp.inputs) (b: Bl)
    (h: gp.op = GateOp.not ∨ b = Z61 gp): IsC n gs i b (n + 1 + p):= by
  rcases h with h | rfl
  · apply Z114 n gs hcl i b p gp hgp
    intro a ha
    rcases hcl p gp hgp with ⟨_,j,_,hin⟩ | ⟨hop,_⟩
    · rw [hin] at ha hip
      simp at ha hip
      rw [ha,← hip]
      exact ⟨b,Z155 n gs i b⟩
    · rcases hop with hop | hop <;> rw [hop] at h <;> cases h
  · exact Z124 n gs hcl i _ p gp hgp i hip (Z155 n gs i _)
theorem Least.third (L: Least (n + 1) f gs o) (i: Fi (n + 1)) (b: Bl)
    (hnc: ∃ x y: Fi (n + 1) → Bl,f (Function.update x i b) ≠ f (Function.update y i b))
    (p q: ℕ) (hpq: p ≠ q) (hp: Reads gs p i) (hq: Reads gs q i)
    (hc: IsC n gs i b (n + 1 + p)): Drop f i b 3 gs.length:= by
  have hfnc: ∃ x y: Fi (n + 1) → Bl,f x ≠ f y:= by
    obtain ⟨x,y,h⟩:= hnc
    exact ⟨_,_,h⟩
  obtain ⟨J,hJp,hJr,hJrc⟩:= L.next i b hnc p (Z100 hp) hc
  have hJq: J ≠ q:= by
    rintro rfl
    exact L.no_tri hfnc p J i hp hq hJr
  exact L.save3 i b hnc p q J hpq (by omega) (Ne.symm hJq) (Z31 b hp) (Z31 b hq) hJrc
theorem Least.fourth (L: Least (n + 1) f gs o) (i: Fi (n + 1)) (b: Bl)
    (hnc: ∃ x y: Fi (n + 1) → Bl,f (Function.update x i b) ≠ f (Function.update y i b))
    (p q: ℕ) (hpq: p ≠ q) (hp: Reads gs p i) (hq: Reads gs q i)
    (hcp: IsC n gs i b (n + 1 + p)) (hcq: IsC n gs i b (n + 1 + q)):
    Drop f i b 4 gs.length:= by
  have hfnc: ∃ x y: Fi (n + 1) → Bl,f x ≠ f y:= by
    obtain ⟨x,y,h⟩:= hnc
    exact ⟨_,_,h⟩
  obtain ⟨J1,h1p,h1r,h1rc⟩:= L.next i b hnc p (Z100 hp) hcp
  obtain ⟨J2,h2q,h2r,h2rc⟩:= L.next i b hnc q (Z100 hq) hcq
  have h1q: J1 ≠ q:= by
    rintro rfl
    exact L.no_tri hfnc p J1 i hp hq h1r
  have h2p: J2 ≠ p:= by
    rintro rfl
    exact L.no_tri hfnc q J2 i hq hp h2r
  by_cases h12: J1 = J2
  · have h2r': Reads gs J1 (n + 1 + q):= by rw [h12];exact h2r
    have h2q': q < J1:= by rw [h12];exact h2q
    obtain ⟨gJ,hgJ,hinp⟩:= h1r
    obtain ⟨gJ',hgJ',hinq⟩:= h2r'
    have e: gJ' = gJ:= Z152 hgJ' hgJ rfl
    subst e
    have hcJ: IsC n gs i b (n + 1 + J1):= Z114 n gs L.hcl i b J1 gJ' hgJ (fun a ha => by
      rcases Z163 (L.hcl J1 gJ' hgJ) (n + 1 + p) (n + 1 + q) a hinp hinq (by omega) ha
        with e | e
      · rw [e];exact hcp
      · rw [e];exact hcq)
    obtain ⟨K,hKJ,_,hKrc⟩:= L.next i b hnc J1 (List.getElem?_eq_some_iff.1 hgJ).1 hcJ
    exact L.save4 i b hnc p q J1 K hpq (by omega) (by omega) (Ne.symm h1q) (by omega) (by omega)
      (Z31 b hp) (Z31 b hq) h1rc hKrc
  · exact L.save4 i b hnc p q J1 J2 hpq (by omega) (Ne.symm h2p) (Ne.symm h1q) (by omega) h12
      (Z31 b hp) (Z31 b hq) h1rc h2rc
theorem Least.two_readers (L: Least (n + 1) f gs o) (i: Fi (n + 1))
    (hnc: ∀ b: Bl,∃ x y: Fi (n + 1) → Bl,
      f (Function.update x i b) ≠ f (Function.update y i b))
    (p q: ℕ) (hpq: p ≠ q) (hp: Reads gs p i) (hq: Reads gs q i): Pays f i gs.length:= by
  obtain ⟨gp,hgp,hip⟩:= hp
  obtain ⟨gq,hgq,hiq⟩:= hq
  have hp: Reads gs p i:= ⟨gp,hgp,hip⟩
  have hq: Reads gs q i:= ⟨gq,hgq,hiq⟩
  have cp:= Z72 L.hcl i p gp hgp hip
  have cq:= Z72 L.hcl i q gq hgq hiq
  by_cases hnp: gp.op = GateOp.not
  · exact Or.inl ⟨L.third i false (hnc false) p q hpq hp hq (cp false (Or.inl hnp)),
      L.third i true (hnc true) p q hpq hp hq (cp true (Or.inl hnp))⟩
  by_cases hnq: gq.op = GateOp.not
  · exact Or.inl ⟨L.third i false (hnc false) q p (Ne.symm hpq) hq hp (cq false (Or.inl hnq)),
      L.third i true (hnc true) q p (Ne.symm hpq) hq hp (cq true (Or.inl hnq))⟩
  by_cases hfb: Z61 gp = Z61 gq
  · cases hc: Z61 gp
    · exact Or.inr (Or.inl ⟨L.fourth i false (hnc false) p q hpq hp hq
        (cp false (Or.inr hc.symm)) (cq false (Or.inr (by rw [← hfb,hc]))),
        L.save2 i true (hnc true) p q hpq (Z31 true hp) (Z31 true hq)⟩)
    · exact Or.inr (Or.inr ⟨L.save2 i false (hnc false) p q hpq (Z31 false hp)
        (Z31 false hq),L.fourth i true (hnc true) p q hpq hp hq
        (cp true (Or.inr hc.symm)) (cq true (Or.inr (by rw [← hfb,hc])))⟩)
  · have key: ∀ b,Drop f i b 3 gs.length:= by
      intro b
      by_cases hb: b = Z61 gp
      · exact L.third i b (hnc b) p q hpq hp hq (cp b (Or.inr hb))
      · have hb': b = Z61 gq:= by
          revert hb hfb
          cases b <;> cases Z61 gp <;> cases Z61 gq <;> simp
        exact L.third i b (hnc b) q p (Ne.symm hpq) hq hp (cq b (Or.inr hb'))
    exact Or.inl ⟨key false,key true⟩
theorem Least.not_two_readers (L: Least (n + 1) f gs o) (i: Fi (n + 1))
    (hnc: ∀ b: Bl,∃ x y: Fi (n + 1) → Bl,
      f (Function.update x i b) ≠ f (Function.update y i b))
    (r: ℕ) (g: Gate) (hr: gs[r]? = some g) (hop: g.op = GateOp.not)
    (hin: (i: ℕ) ∈ g.inputs) (p q: ℕ) (hpq: p ≠ q) (hp: Reads gs p (n + 1 + r))
    (hq: Reads gs q (n + 1 + r)): Drop f i false 3 gs.length ∧ Drop f i true 3 gs.length:= by
  have key: ∀ b,Drop f i b 3 gs.length:= by
    intro b
    have hc:= Z72 L.hcl i r g hr hin b (Or.inl hop)
    have hpr:= Z74 L.hcl hp
    have hqr:= Z74 L.hcl hq
    exact L.save3 i b (hnc b) r p q (by omega) (by omega) hpq (Z31 b ⟨g,hr,hin⟩)
      (Z38 hp hc) (Z38 hq hc)
  exact ⟨key false,key true⟩
end
end Maj.Helpers.Readers
namespace Maj.Helpers.Readers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136646.Maj.Helpers
theorem Z207 {m: ℕ} (x: Fi m → Bl) {p q: Fi m} (h: p ≠ q) (a b: Bl):
    set2 x p a q b p = a:= by
  simp [set2,Function.update_of_ne h]
theorem Z208 {m: ℕ} (x: Fi m → Bl) (p q: Fi m) (a b: Bl):
    set2 x p a q b q = b:= by
  simp [set2]
theorem Z205 {m: ℕ} (x: Fi m → Bl) (p q: Fi m) (a b: Bl) (i: Fi m) (hp: i ≠ p)
    (hq: i ≠ q): set2 x p a q b i = x i:= by
  simp [set2,Function.update_of_ne hp,Function.update_of_ne hq]
section
variable {n: ℕ} {f: (Fi (n + 1) → Bl) → Bl} {gs: Ls Gate} {o: ℕ}
end
end Maj.Helpers.Readers
namespace Maj.Helpers.Readers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136646.Maj.Helpers
end Maj.Helpers.Readers
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136646.Maj.Helpers
open PEqualNP.Outside.L_meta_136646.Maj.Helpers.Readers
def rd (N p a w: ℕ): ℕ:= if w < N + p then w else if w = N + p then a else w - 1
def rdel (N p a: ℕ) (gs: Ls Gate): Ls Gate:=
  gs.take p ++ (gs.drop (p + 1)).map fun g => ⟨g.op,g.inputs.map (rd N p a)⟩
def Z179 (N: ℕ) (F: (Fi N → Bl) → Bl) (gs: Ls Gate) (j: ℕ): Prop:=
  ∃ g,gs[j]? = some g ∧ (g.op = GateOp.not ∨
    (g.op = GateOp.or ∧ ∀ x: Fi N → Bl,vl gs x (N + j) = true → F x = true))
def Z101 (N: ℕ) (F: (Fi N → Bl) → Bl) (gs: Ls Gate) (t: ℕ): Prop:=
  t ≤ gs.length ∧ ∀ j,gs.length ≤ j + t → j < gs.length → Z179 N F gs j
def Z166: Prop:=
  ∀ (N: ℕ) (F: (Fi N → Bl) → Bl) (gs: Ls Gate) (o p l h: ℕ) (g: Gate),
    Least N F gs o → (∃ x y: Fi N → Bl,F x ≠ F y) →
    gs[p]? = some g → g.op = GateOp.or → (g.inputs = [l,h] ∨ g.inputs = [h,l]) →
    (∀ x: Fi N → Bl,vl gs x h = true → F x = true) →
    Least N F (rdel N p l gs ++ [⟨GateOp.or,[rd N p l o,h]⟩]) (N + (gs.length - 1)) ∧
    (¬ Z179 N F gs p → ∀ t,Z101 N F gs t →
      Z101 N F (rdel N p l gs ++ [⟨GateOp.or,[rd N p l o,h]⟩]) (t + 1))
def Z141: Prop:=
  ∀ (N: ℕ) (F: (Fi N → Bl) → Bl) (gs: Ls Gate) (o p p' l q h: ℕ) (g g': Gate),
    Least N F gs o → (∃ x y: Fi N → Bl,F x ≠ F y) → p < p' →
    gs[p]? = some g → g.op = GateOp.and → (g.inputs = [l,h] ∨ g.inputs = [h,l]) →
    gs[p']? = some g' → g'.op = GateOp.and → (g'.inputs = [q,h] ∨ g'.inputs = [h,q]) →
    (∀ x: Fi N → Bl,vl gs x h = false → F x = true) →
    ∃ (gs': Ls Gate) (o': ℕ),Least N F gs' o' ∧
      ∀ t,Z101 N F gs t → Z101 N F gs' (t + 2)
def Z165: Prop:=
  ∀ (N: ℕ) (F: (Fi N → Bl) → Bl) (gs: Ls Gate) (o h: ℕ) (T: Finset ℕ),
    Z20 N gs → (∀ x: Fi N → Bl,vl gs x o = F x) → (∃ x y: Fi N → Bl,F x ≠ F y) →
    (∀ x: Fi N → Bl,vl gs x h = false → F x = true) →
    (∀ t ∈ T,Reads gs t h ∨ ∃ (r: ℕ) (g: Gate),gs[r]? = some g ∧
      (g.op = GateOp.or ∨ g.op = GateOp.not) ∧ Reads gs r h ∧ Reads gs t (N + r)) →
    ∃ (gs': Ls Gate) (o': ℕ),Z20 N gs' ∧ (∀ x: Fi N → Bl,vl gs' x o' = F x) ∧
      gs'.length + T.card ≤ gs.length + 2
def Z103 {N: ℕ} (D: Finset (Fi N)) (x: Fi N → Bl): Fi N → Bl:=
  fun i => if i ∈ D then false else x i
structure Z56 {N: ℕ} (F: (Fi N → Bl) → Bl) (D: Finset (Fi N)): Prop where
  nc: ∀ y ∈ D,∀ b: Bl,∃ x x': Fi N → Bl,
    F (Function.update x y b) ≠ F (Function.update x' y b)
  nf: ∀ y ∈ D,∀ y' ∈ D,y ≠ y' → ¬ Z159 F y y'
  win: ∀ y ∈ D,∀ x: Fi N → Bl,F (Z103 D x) = false →
    ∃ x': Fi N → Bl,(∀ i,i ∉ D → x' i = x i) ∧ x' y = false ∧ F x' = false ∧
      F (Function.update x' y true) = true
  mono: ∀ x: Fi N → Bl,F (Z103 D x) = true → F x = true
  zero: F (fun _ => false) = false
def IsLit (N: ℕ) (gs: Ls Gate) (y: Fi N) (l: ℕ): Prop:=
  l = (y: ℕ) ∨ ∃ pn,l = N + pn ∧ gs[pn]? = some ⟨GateOp.not,[(y: ℕ)]⟩
def DFree {N: ℕ} (D: Finset (Fi N)) (gs: Ls Gate) (h: ℕ): Prop:=
  ∀ y ∈ D,y ∉ (Z5 gs (Z4 N)).getD h ∅
def Z57 {N: ℕ} (D: Finset (Fi N)) (gs: Ls Gate): Prop:=
  (∀ y ∈ D,∀ p q: ℕ,Reads gs p (y: ℕ) → Reads gs q (y: ℕ) → p = q) ∧
  (∀ y ∈ D,∀ pn: ℕ,gs[pn]? = some ⟨GateOp.not,[(y: ℕ)]⟩ →
    ∀ p q: ℕ,Reads gs p (N + pn) → Reads gs q (N + pn) → p = q)
def Front {N: ℕ} (D: Finset (Fi N)) (gs: Ls Gate) (p: ℕ) (g: Gate) (y: Fi N)
    (l h: ℕ): Prop:=
  gs[p]? = some g ∧ (g.op = GateOp.and ∨ g.op = GateOp.or) ∧
    (g.inputs = [l,h] ∨ g.inputs = [h,l]) ∧ y ∈ D ∧ IsLit N gs y l ∧ DFree D gs h
def Z140: Prop:=
  ∀ (n: ℕ) (F: (Fi (n + 1) → Bl) → Bl) (D: Finset (Fi (n + 1))) (gs: Ls Gate)
    (o: ℕ),Z56 F D → D.Nonempty → Least (n + 1) F gs o → Z57 D gs →
    ∃ (p: ℕ) (g: Gate) (y: Fi (n + 1)) (l h: ℕ),Front D gs p g y l h ∧ o ≠ n + 1 + p
def Z170: Prop:=
  ∀ (n: ℕ) (F: (Fi (n + 1) → Bl) → Bl) (D: Finset (Fi (n + 1))) (gs: Ls Gate)
    (o p: ℕ) (g: Gate) (y: Fi (n + 1)) (l h: ℕ),
    Z56 F D → Least (n + 1) F gs o → Z57 D gs → Front D gs p g y l h →
    (g.op = GateOp.or → ∀ x: Fi (n + 1) → Bl,vl gs x h = true → F x = true) ∧
    (g.op = GateOp.and →
      (∀ x: Fi (n + 1) → Bl,vl gs x h = false → F x = true) ∧ n + 1 ≤ h)
def Z182: Prop:=
  ∀ (n: ℕ) (F: (Fi (n + 1) → Bl) → Bl) (D: Finset (Fi (n + 1))) (gs: Ls Gate)
    (o p: ℕ) (g: Gate) (y: Fi (n + 1)) (l h: ℕ),
    Z56 F D → Least (n + 1) F gs o → Z57 D gs → Front D gs p g y l h →
    g.op = GateOp.and → (∃ r,r ≠ p ∧ Reads gs r h) →
    ∃ (r: ℕ) (g': Gate) (q: ℕ),r ≠ p ∧ gs[r]? = some g' ∧ g'.op = GateOp.and ∧
      (g'.inputs = [q,h] ∨ g'.inputs = [h,q]) ∧
      ∀ t,Reads gs t h → t = p ∨ t = r
def Z180: Prop:=
  ∀ (n: ℕ) (F: (Fi (n + 1) → Bl) → Bl) (gs: Ls Gate) (o p ph l: ℕ) (g: Gate)
    (y: Fi (n + 1)),
    Least (n + 1) F gs o →
    (∀ b: Bl,∃ x x': Fi (n + 1) → Bl,
      F (Function.update x y b) ≠ F (Function.update x' y b)) →
    Dep F y → gs[p]? = some g → g.op = GateOp.and →
    (g.inputs = [l,n + 1 + ph] ∨ g.inputs = [n + 1 + ph,l]) → IsLit (n + 1) gs y l →
    ph < gs.length → (∀ t,Reads gs t (n + 1 + ph) → t = p) →
    o ≠ n + 1 + p → o ≠ n + 1 + ph →
    (l = (y: ℕ) → Drop F y false 3 gs.length) ∧
    (l ≠ (y: ℕ) → Drop F y true 4 gs.length)
def Z181: Prop:=
  ∀ (n: ℕ) (F: (Fi (n + 1) → Bl) → Bl) (D: Finset (Fi (n + 1))) (s: ℕ),
    Z56 F D → D.Nonempty → HCsz (n + 1) F s →
    ∃ (gs: Ls Gate) (o: ℕ),Least (n + 1) F gs o ∧ gs.length ≤ s ∧
      (¬ Z57 D gs ∨
        ∃ (p: ℕ) (g: Gate) (y: Fi (n + 1)) (l h: ℕ),Front D gs p g y l h ∧
          g.op = GateOp.and ∧ n + 1 ≤ h ∧ o ≠ n + 1 + p ∧ ∀ t,Reads gs t h → t = p)
def Z202: Prop:=
  ∀ (n: ℕ) (F: (Fi (n + 1) → Bl) → Bl) (D: Finset (Fi (n + 1))) (s: ℕ),
    Z56 F D → D.Nonempty → HCsz (n + 1) F s →
    ∃ y ∈ D,
      (∃ s': ℕ,s' + 3 ≤ s ∧
        HCsz (n + 1) (fun x => F (Function.update x y false)) s') ∨
      (∃ s': ℕ,s' + 4 ≤ s ∧
        HCsz (n + 1) (fun x => F (Function.update x y true)) s')
end Maj.EdgeFn
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136646.Maj.Helpers
open PEqualNP.Outside.L_meta_136646.Maj.Helpers.Readers
theorem Z46 (N p a: ℕ) (gs: Ls Gate) (hp: p < gs.length):
    (rdel N p a gs).length + 1 = gs.length:= by
  simp [rdel];omega
theorem Z90 (N p a: ℕ) (gs: Ls Gate) (hp: p < gs.length) (j: ℕ) (hj: j < p):
    (rdel N p a gs)[j]? = gs[j]?:= by
  unfold rdel
  rw [List.getElem?_append_left (by simp;omega),List.getElem?_take_of_lt hj]
theorem Z89 (N p a: ℕ) (gs: Ls Gate) (hp: p < gs.length) (j: ℕ) (hj: p ≤ j):
    (rdel N p a gs)[j]? =
      (gs[j + 1]?).map fun g => (⟨g.op,g.inputs.map (rd N p a)⟩: Gate):= by
  unfold rdel
  rw [List.getElem?_append_right (by simp;omega)]
  simp only [List.length_take,List.getElem?_map,List.getElem?_drop]
  congr 2
  omega
theorem Z39 {N: ℕ} (gs gs': Ls Gate) (x: Fi N → Bl) (w: ℕ)
    (hw: w < N + gs.length): vl (gs ++ gs') x w = vl gs x w:= by
  unfold vl
  rw [Z6,Z12 _ _ w (by rw [Z2];simp;omega)]
theorem rd_lt (N p a w: ℕ) (hw: w < N + p): rd N p a w = w:= by
  simp [rd,hw]
theorem rd_eq (N p a: ℕ): rd N p a (N + p) = a:= by
  simp [rd]
theorem rd_gt (N p a w: ℕ) (hw: N + p < w): rd N p a w = w - 1:= by
  unfold rd
  split_ifs <;> omega
theorem Z73 (N p a: ℕ) (gs: Ls Gate) (hcl: Z20 N gs) (hp: p < gs.length)
    (ha: a < N + p): Z20 N (rdel N p a gs):= by
  intro j g hj
  by_cases hjp: j < p
  · rw [Z90 N p a gs hp j hjp] at hj
    exact hcl j g hj
  · rw [Z89 N p a gs hp j (by omega)] at hj
    obtain ⟨g0,hg0,rfl⟩:= Option.map_eq_some_iff.1 hj
    have hc:= hcl (j + 1) g0 hg0
    have hmap: ∀ i,i < N + (j + 1) → rd N p a i < N + j:= by
      intro i hi
      unfold rd
      split_ifs <;> omega
    rcases hc with ⟨h1,i,hi,h2⟩ | ⟨h1,i,k,hi,hk,h2⟩
    · exact Or.inl ⟨h1,rd N p a i,hmap i hi,by simp [h2]⟩
    · exact Or.inr ⟨h1,rd N p a i,rd N p a k,hmap i hi,hmap k hk,by simp [h2]⟩
theorem Z15 (N p a: ℕ) (gs: Ls Gate) (hcl: Z20 N gs) (hp: p < gs.length)
    (ha: a < N + p) (x: Fi N → Bl):
    ∀ w: ℕ,w < N + p → vl (rdel N p a gs) x w = vl gs x w:= by
  have hcl':= Z73 N p a gs hcl hp ha
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw
    by_cases hwN: w < N
    · rw [Z13 _ x w hwN,Z13 _ x w hwN]
    · obtain ⟨j,rfl⟩: ∃ j,w = N + j:= ⟨w - N,by omega⟩
      have hj: j < p:= by omega
      obtain ⟨g,hg⟩: ∃ g,gs[j]? = some g:= ⟨gs[j],List.getElem?_eq_getElem (by omega)⟩
      have hg': (rdel N p a gs)[j]? = some g:= by rw [Z90 N p a gs hp j hj,hg]
      rw [Z23 _ hcl' x j g hg',Z23 _ hcl x j g hg]
      congr 1
      apply List.map_congr_left
      intro i hi
      exact ih i ((hcl j g hg).lt i hi) (by have:= (hcl j g hg).lt i hi;omega)
theorem Z132 (N p a: ℕ) (gs: Ls Gate) (hcl: Z20 N gs) (hp: p < gs.length)
    (ha: a < N + p) (x: Fi N → Bl) (hx: vl gs x (N + p) = vl gs x a):
    ∀ w: ℕ,vl (rdel N p a gs) x (rd N p a w) = vl gs x w:= by
  have hcl':= Z73 N p a gs hcl hp ha
  have hlen:= Z46 N p a gs hp
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    rcases lt_trichotomy w (N + p) with hw | rfl | hw
    · rw [rd_lt N p a w hw]
      exact Z15 N p a gs hcl hp ha x w hw
    · rw [rd_eq,hx]
      exact Z15 N p a gs hcl hp ha x a ha
    · rw [rd_gt N p a w hw]
      obtain ⟨j,rfl⟩: ∃ j,w = N + (j + 1):= ⟨w - N - 1,by omega⟩
      have e: N + (j + 1) - 1 = N + j:= by omega
      rw [e]
      by_cases hjl: j + 1 < gs.length
      · obtain ⟨g,hg⟩: ∃ g,gs[j + 1]? = some g:= ⟨gs[j + 1],List.getElem?_eq_getElem hjl⟩
        have hg': (rdel N p a gs)[j]? = some ⟨g.op,g.inputs.map (rd N p a)⟩:= by
          rw [Z89 N p a gs hp j (by omega),hg];rfl
        rw [Z23 _ hcl' x j _ hg',Z23 _ hcl x (j + 1) g hg]
        simp only [List.map_map]
        congr 1
        apply List.map_congr_left
        intro i hi
        exact ih i ((hcl (j + 1) g hg).lt i hi)
      · rw [Z22 _ x _ (by omega),Z22 _ x _ (by omega)]
theorem Z101.zero (N: ℕ) (F: (Fi N → Bl) → Bl) (gs: Ls Gate): Z101 N F gs 0:=
  ⟨Nat.zero_le _,fun j h1 h2 => absurd h2 (by omega)⟩
theorem Z101.mono {N: ℕ} {F: (Fi N → Bl) → Bl} {gs: Ls Gate} {t t': ℕ}
    (h: Z101 N F gs t) (ht: t' ≤ t): Z101 N F gs t':=
  ⟨le_trans ht h.1,fun j h1 h2 => h.2 j (by omega) h2⟩
theorem Z101.le {N: ℕ} {F: (Fi N → Bl) → Bl} {gs: Ls Gate} {t: ℕ}
    (h: Z101 N F gs t): t ≤ gs.length:= h.1
theorem Z101.lt_of_not {N: ℕ} {F: (Fi N → Bl) → Bl} {gs: Ls Gate} {t p: ℕ}
    (h: Z101 N F gs t) (hp: p < gs.length) (hn: ¬ Z179 N F gs p): p + t < gs.length:= by
  by_contra hc
  exact hn (h.2 p (by omega) hp)
theorem Z43 (N: ℕ) (F: (Fi N → Bl) → Bl) (gs new: Ls Gate) (p a t: ℕ)
    (S: (Fi N → Bl) → Prop) (hcl: Z20 N gs) (hp: p < gs.length) (ha: a < N + p)
    (ht: Z101 N F gs t) (hpt: p + t < gs.length)
    (hS: ∀ x,S x → vl gs x (N + p) = vl gs x a) (hF: ∀ x,¬ S x → F x = true)
    (hnew: ∀ i,i < new.length → Z179 N F (rdel N p a gs ++ new) (gs.length - 1 + i)):
    Z101 N F (rdel N p a gs ++ new) (t + new.length):= by
  have hlen:= Z46 N p a gs hp
  have hl': (rdel N p a gs ++ new).length = gs.length - 1 + new.length:= by
    simp;omega
  refine ⟨by rw [hl'];omega,?_⟩
  intro j h1 h2
  rw [hl'] at h1 h2
  by_cases hj: gs.length - 1 ≤ j
  · have:= hnew (j - (gs.length - 1)) (by omega)
    rwa [show gs.length - 1 + (j - (gs.length - 1)) = j by omega] at this
  · have hok:= ht.2 (j + 1) (by omega) (by omega)
    obtain ⟨g,hg,hop⟩:= hok
    have hj': (rdel N p a gs ++ new)[j]? = some ⟨g.op,g.inputs.map (rd N p a)⟩:= by
      rw [List.getElem?_append_left (by omega),Z89 N p a gs hp j (by omega),hg];rfl
    refine ⟨_,hj',?_⟩
    rcases hop with hop | ⟨hop,hbel⟩
    · exact Or.inl hop
    · refine Or.inr ⟨hop,fun x hx => ?_⟩
      by_cases hSx: S x
      · apply hbel x
        rw [← Z132 N p a gs hcl hp ha x (hS x hSx) (N + (j + 1)),
          rd_gt N p a _ (by omega),show N + (j + 1) - 1 = N + j by omega,
          ← Z39 (rdel N p a gs) new x (N + j) (by omega)]
        exact hx
      · exact hF x hSx
theorem Z168 {N: ℕ} {F: (Fi N → Bl) → Bl} {gs gs0: Ls Gate} {o o0: ℕ}
    (h0: Least N F gs0 o0) (hcl: Z20 N gs) (hev: ∀ x,vl gs x o = F x)
    (hle: gs.length ≤ gs0.length): Least N F gs o:=
  ⟨hcl,hev,fun gs' o' hc he => le_trans hle (h0.hmin gs' o' hc he)⟩
end Maj.EdgeFn
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136646.Maj.Helpers
open PEqualNP.Outside.L_meta_136646.Maj.Helpers.Readers
theorem Z125 {N: ℕ} {F: (Fi N → Bl) → Bl} {D: Finset (Fi N)}
    (hD: Z56 F D) (hne: D.Nonempty): ∃ x y: Fi N → Bl,F x ≠ F y:= by
  obtain ⟨y,hy⟩:= hne
  obtain ⟨x,x',h⟩:= hD.nc y hy false
  exact ⟨_,_,h⟩
theorem Z144 {N: ℕ} {F: (Fi N → Bl) → Bl} {D: Finset (Fi N)}
    (hD: Z56 F D) {y: Fi N} (hy: y ∈ D): Dep F y:= by
  have h0: F (Z103 D (fun _ => false)) = false:= by
    have: Z103 D (fun _: Fi N => false) = fun _ => false:= by
      funext i;simp [Z103]
    rw [this];exact hD.zero
  obtain ⟨x',-,hx'y,hF,hF'⟩:= hD.win y hy _ h0
  refine ⟨x',?_⟩
  rw [hx'y,hF,show (!false) = true from rfl,hF']
  simp
theorem Z154 {N: ℕ} {F: (Fi N → Bl) → Bl} {gs gs': Ls Gate} {o o': ℕ}
    (L: Least N F gs o) (L': Least N F gs' o'): gs.length = gs'.length:=
  le_antisymm (L.hmin gs' o' L'.hcl L'.hev) (L'.hmin gs o L.hcl L.hev)
theorem Z210 {N: ℕ} (gs: Ls Gate) (hcl: Z20 N gs) (x: Fi N → Bl) (p l h: ℕ)
    (g: Gate) (hg: gs[p]? = some g) (hin: g.inputs = [l,h] ∨ g.inputs = [h,l]):
    (g.op = GateOp.or → vl gs x (N + p) = (vl gs x l || vl gs x h)) ∧
    (g.op = GateOp.and → vl gs x (N + p) = (vl gs x l && vl gs x h)):= by
  rw [Z23 gs hcl x p g hg]
  constructor <;> intro hop <;> rw [hop] <;>
    rcases hin with e | e <;> rw [e] <;> simp [GateOp.eval,Bool.or_comm,Bool.and_comm]
theorem Z119 {n: ℕ} {F: (Fi (n + 1) → Bl) → Bl} {D: Finset (Fi (n + 1))}
    {gs: Ls Gate} {o p: ℕ} {g: Gate} {y: Fi (n + 1)} {l h: ℕ}
    (hD: Z56 F D) (L: Least (n + 1) F gs o) (hf: Front D gs p g y l h)
    (hop: g.op = GateOp.or): ¬ Z179 (n + 1) F gs p:= by
  obtain ⟨hg,-,hin,hy,hlit,-⟩:= hf
  rintro ⟨g',hg',hop' | ⟨-,hbel⟩⟩
  · rw [hg] at hg';cases hg';rw [hop] at hop';cases hop'
  · rw [hg] at hg';cases hg'
    have key: ∀ b: Bl,(∀ x: Fi (n + 1) → Bl,x y = b → vl gs x l = true) → False:= by
      intro b hb
      obtain ⟨x,x',hne⟩:= hD.nc y hy b
      have: ∀ z: Fi (n + 1) → Bl,F (Function.update z y b) = true:= by
        intro z
        apply hbel
        rw [(Z210 gs L.hcl _ p l h g hg hin).1 hop,hb _ (by simp)]
        rfl
      exact hne (by rw [this,this])
    rcases hlit with rfl | ⟨pn,rfl,hpn⟩
    · apply key true
      intro x hx
      rw [Z13 gs x y y.isLt]
      simpa using hx
    · apply key false
      intro x hx
      rw [Z158 gs L.hcl x pn _ hpn y rfl rfl,Z13 gs x y y.isLt]
      simpa using hx
theorem Z199 (hLift: Z166) (hX: Z141) (hFront: Z140) (hWin: Z170)
    (hTwo: Z182): Z181:= by
  classical
  intro n F D s hD hne hs
  have hnc:= Z125 hD hne
  obtain ⟨gs0,o0,L0,hl0⟩:= Z133 (n + 1) F s hnc hs
  let P: ℕ → Prop:= fun t => ∃ (gs: Ls Gate) (o: ℕ),Least (n + 1) F gs o ∧
    Z101 (n + 1) F gs t
  have hP0: P 0:= ⟨gs0,o0,L0,Z101.zero _ _ _⟩
  have hbound: ∀ t,P t → t ≤ gs0.length:= by
    rintro t ⟨gs,o,L,ht⟩
    exact (Z154 L L0) ▸ ht.le
  set M:= Nat.findGreatest P gs0.length with hM
  obtain ⟨gs,o,L,ht⟩: P M:= Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hmax: ∀ t,P t → t ≤ M:= fun t h => Nat.le_findGreatest (hbound t h) h
  refine ⟨gs,o,L,by rw [Z154 L L0];exact hl0,?_⟩
  by_contra hstop
  push Not at hstop
  obtain ⟨hone,hnoand⟩:= hstop
  obtain ⟨p,g,y,l,h,hf,hop⟩:= hFront n F D gs o hD hne L hone
  have hw:= hWin n F D gs o p g y l h hD L hone hf
  obtain ⟨hg,hor,hin,-,-,-⟩:= id hf
  rcases hor with hand | hor
  · 
    obtain ⟨hbel,hhN⟩:= hw.2 hand
    obtain ⟨t,htr,htp⟩:= hnoand p g y l h hf hand hhN hop
    obtain ⟨r,g',q,hrp,hg',hand',hin',-⟩:=
      hTwo n F D gs o p g y l h hD L hone hf hand ⟨t,htp,htr⟩
    obtain ⟨gs',o',L',ht'⟩: P (M + 2):= by
      rcases lt_or_gt_of_ne hrp with hlt | hlt
      · obtain ⟨gs',o',L',ht'⟩:=
          hX (n + 1) F gs o r p q l h g' g L hnc hlt hg' hand' hin' hg hand hin hbel
        exact ⟨gs',o',L',ht' M ht⟩
      · obtain ⟨gs',o',L',ht'⟩:=
          hX (n + 1) F gs o p r l q h g g' L hnc hlt hg hand hin hg' hand' hin' hbel
        exact ⟨gs',o',L',ht' M ht⟩
    have:= hmax _ ⟨gs',o',L',ht'⟩
    omega
  · 
    have hbel:= hw.1 hor
    obtain ⟨L',ht'⟩:= hLift (n + 1) F gs o p l h g L hnc hg hor hin hbel
    have:= hmax _ ⟨_,_,L',ht' (Z119 hD L hf hor) M ht⟩
    omega
theorem Z209 (hAnd: Z180) (hExt: Z181): Z202:= by
  intro n F D s hD hne hs
  have hnc:= Z125 hD hne
  obtain ⟨gs,o,L,hls,halt⟩:= hExt n F D s hD hne hs
  rcases halt with hone | ⟨p,g,y,l,h,hf,hand,hhN,hop,honly⟩
  · simp only [Z57,not_and_or] at hone
    push Not at hone
    rcases hone with ⟨y,hy,p,q,hp,hq,hpq⟩ | ⟨y,hy,pn,hpn,p,q,hp,hq,hpq⟩
    · refine ⟨y,hy,?_⟩
      rcases L.two_readers y (hD.nc y hy) p q hpq hp hq with
        ⟨h3,-⟩ | ⟨h4,-⟩ | ⟨-,h4⟩
      · exact Or.inl (h3.mono le_rfl hls)
      · exact Or.inl (h4.mono (by omega) hls)
      · exact Or.inr (h4.mono le_rfl hls)
    · refine ⟨y,hy,Or.inl ?_⟩
      exact (L.not_two_readers y (hD.nc y hy) pn _ hpn rfl (by simp) p q hpq hp hq).1.mono
        le_rfl hls
  · obtain ⟨hg,-,hin,hy,hlit,hfree⟩:= hf
    refine ⟨y,hy,?_⟩
    have hrd: Reads gs p h:= ⟨g,hg,by rcases hin with e | e <;> rw [e] <;> simp⟩
    have hhlt:= Z74 L.hcl hrd
    have hplt:= Z100 hrd
    have hdep:= Z144 hD hy
    have hoh: o ≠ h:= by
      rintro rfl
      obtain ⟨x,hx⟩:= hdep
      apply hx
      rw [← L.hev,← L.hev]
      exact (Z28 (Function.update x y (!x y)) x gs _ _ _
        (Z47 _ _)).2.2 o (by
          intro k hk
          have: k ≠ y:= fun e => hfree y hy (e ▸ hk)
          simp [Function.update_of_ne this])
    obtain ⟨ph,rfl⟩: ∃ ph,h = n + 1 + ph:= ⟨h - (n + 1),by omega⟩
    have hA:= hAnd n F gs o p ph l g y L (hD.nc y hy) hdep hg hand hin hlit (by omega)
      honly hop hoh
    by_cases hl: l = (y: ℕ)
    · exact Or.inl ((hA.1 hl).mono le_rfl hls)
    · exact Or.inr ((hA.2 hl).mono le_rfl hls)
end Maj.EdgeFn
namespace Maj.Helpers.TableSearch
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds
end Maj.Helpers.TableSearch
namespace Maj.Exchange
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
end Maj.Exchange
namespace Maj.Exchange
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136646.Maj.Helpers
theorem Z149 (n: ℕ) (gs: Ls Gate): ∀ acc: Ls Stat × Ls Gate,
    ∃ t: Ls Gate,(elim n gs acc).2 = acc.2 ++ t:= by
  induction gs with
  | nil => intro acc;exact ⟨[],by simp [elim]⟩
  | cons g gs ih =>
    intro acc
    obtain ⟨t,ht⟩:= ih (Z8 n acc g)
    refine ⟨(Z7 g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList ++ t,?_⟩
    have h3: elim n (g:: gs) acc = elim n gs (Z8 n acc g):= rfl
    rw [h3,ht]
    simp [Z8]
def Z42 (m h: ℕ): Ls Stat:=
  (List.range m).map fun i => if i = h then Stat.const true else Stat.wire i
theorem Z77 (m h i: ℕ):
    (Z42 m h).getD i (Stat.const false) =
      if i < m then (if i = h then Stat.const true else Stat.wire i) else Stat.const false:= by
  unfold Z42
  by_cases hi: i < m
  · simp [hi]
  · rw [List.getD_eq_default _ _ (by simp;omega)];simp [hi]
theorem Z153 (n h: ℕ) (pre: Ls Gate) (y: Ls Bl) (hy: y.length = n)
    (hh: (Z0 pre y).getD h false = true):
    Inv n y (Z0 pre y) (Z42 (n + pre.length) h,pre):= by
  have lw: (Z0 pre y).length = n + pre.length:= by rw [Z2,hy]
  refine ⟨by simp [Z42,lw],?_⟩
  intro i
  rw [Z77]
  by_cases hi: i < n + pre.length
  · by_cases hih: i = h
    · subst hih;simp only [hi,ite_true];exact ⟨trivial,hh.symm⟩
    · simp only [hi,hih,ite_true,ite_false];exact ⟨hi,rfl⟩
  · simp only [hi,ite_false]
    exact ⟨trivial,by rw [List.getD_eq_default _ _ (by omega)];rfl⟩
end Maj.Exchange
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136646.Maj.Helpers
open PEqualNP.Outside.L_meta_136646.Maj.Helpers.Readers
theorem Z50 (m h: ℕ): (Exchange.Z42 m h).length = m:= by
  simp [Exchange.Z42]
theorem Z98 (N k: ℕ) (gs: Ls Gate) (hcl: Z20 N gs):
    Z20 N (gs.take k):= by
  intro p g hp
  rw [List.getElem?_take] at hp
  by_cases hpk: p < k
  · rw [if_pos hpk] at hp;exact hcl p g hp
  · rw [if_neg hpk] at hp;cases hp
theorem Z86 (N: ℕ) (post: Ls Gate) (acc: Ls Stat × Ls Gate)
    (hok: ∀ g ∈ post,NOk g) (h q: ℕ) (g: Gate) (hq: post[q]? = some g)
    (hop: g.op = GateOp.or ∨ g.op = GateOp.not) (hh: h ∈ g.inputs) (hlt: h < acc.1.length)
    (hst: acc.1.getD h (Stat.const false) = Stat.const true):
    ∃ c,(elim N post acc).1.getD (acc.1.length + q) (Stat.const false) = Stat.const c:= by
  obtain ⟨pre,post',rfl,rfl⟩:= Z91 post q g hq
  rw [Z29 N pre g post' acc _ _ (le_refl _)]
  have hgok: NOk g:= hok g (by simp)
  have hl: (elim N pre acc).1.length = acc.1.length + pre.length:= Z37 N pre acc
  simp only [Z8]
  rw [Z18 _ _ _ _ hl]
  apply Z84 _ _ _ hgok.1.1 (by simpa using hgok.1.2)
    (fun h' => by simpa using hgok.2 h') true
  · intro h';rcases hop with h2 | h2 <;> rw [h2] at h' <;> cases h'
  · intro _;rfl
  · refine List.mem_map.2 ⟨h,hh,?_⟩
    rw [Z97 N h _ pre acc hlt];exact hst
theorem Z191: Z165:= by
  intro N F gs o h T hcl hev hnc hcov hT
  have hyl: ∀ x: Fi N → Bl,(List.ofFn x).length = N:= by simp
  have hnotT: ¬ ∀ x: Fi N → Bl,F x = true:= by
    intro hT'
    obtain ⟨x,y,hxy⟩:= hnc
    exact hxy (by rw [hT' x,hT' y])
  have hex: ∃ x0: Fi N → Bl,vl gs x0 h = true:= by
    by_contra hne
    push Not at hne
    exact hnotT fun x => hcov x (by simpa using hne x)
  obtain ⟨x0,hx0⟩:= hex
  have hhs: h < N + gs.length:= by
    by_contra hlt
    rw [Z22 gs x0 h (by omega)] at hx0
    cases hx0
  set k:= h + 1 - N with hk
  have hks: k ≤ gs.length:= by omega
  have hhk: h < N + k:= by omega
  set pre:= gs.take k with hpre
  set post:= gs.drop k with hpost
  have hlpre: pre.length = k:= by simp [hpre];omega
  have hlpost: post.length = gs.length - k:= by simp [hpost]
  have hnok: ∀ g ∈ gs,NOk g:= Z59 N gs hcl
  have hnokpost: ∀ g ∈ post,NOk g:= fun g hg => hnok g (List.mem_of_mem_drop hg)
  have hclpre: Z20 N pre:= Z98 N k gs hcl
  have hwg: ∀ y: Ls Bl,Z0 gs y = Z0 post (Z0 pre y):= by
    intro y
    rw [← Z6,hpre,hpost,List.take_append_drop]
  have hwh: ∀ x: Fi N → Bl,vl gs x h = (Z0 pre (List.ofFn x)).getD h false:= by
    intro x
    show (Z0 gs (List.ofFn x)).getD h false = _
    rw [hwg,Z12 _ _ _ (by rw [Z2,hyl,hlpre];exact hhk)]
  set acc0: Ls Stat × Ls Gate:= (Exchange.Z42 (N + pre.length) h,pre) with hacc0
  have hl0: acc0.1.length = N + k:= by
    rw [hacc0,Z50,hlpre]
  set acc:= elim N post acc0 with hacc
  have hinv: ∀ x: Fi N → Bl,vl gs x h = true →
      Inv N (List.ofFn x) (Z0 gs (List.ofFn x)) acc:= by
    intro x hx
    rw [hwg,hacc]
    exact Z88 N _ (hyl x) post _ _ (fun g hg => (hnokpost g hg).1)
      (Exchange.Z153 N h pre _ (hyl x) (by rw [← hwh];exact hx))
  obtain ⟨tl,htl⟩:= Exchange.Z149 N post acc0
  rw [← hacc] at htl
  have hLk: acc.2.length = k + tl.length:= by rw [htl];simp [hacc0,hlpre]
  have hclacc: Z20 N acc.2:=
    Z67 N (List.ofFn x0) (hyl x0) post _ _ (fun g hg => (hnokpost g hg).1)
      (Exchange.Z153 N h pre _ (hyl x0) (by rw [← hwh];exact hx0)) hclpre
  have hsth0: acc0.1.getD h (Stat.const false) = Stat.const true:= by
    rw [hacc0,Exchange.Z77];simp [hlpre,hhk]
  have hsth: acc.1.getD h (Stat.const false) = Stat.const true:= by
    rw [hacc,Z97 N h _ post acc0 (by omega)];exact hsth0
  have hTk: ∀ t ∈ T,k ≤ t:= by
    intro t ht
    rcases hT t ht with hr | ⟨r,g,_,_,hrh,htr⟩
    · have:= Z74 hcl hr;omega
    · have:= Z74 hcl hrh;have:= Z74 hcl htr;omega
  have hcount:= Helpers.Z127 N acc0 post hnokpost (T.image fun t => t - k) (by
    intro p hp
    obtain ⟨t,ht,rfl⟩:= Finset.mem_image.1 hp
    have htk:= hTk t ht
    have hpt: post[t - k]? = gs[t]?:= by
      rw [hpost,List.getElem?_drop];congr 1;omega
    rcases hT t ht with ⟨g,hg,hhg⟩ | ⟨r,g',hg',hop,hrh,⟨g,hg,hrg⟩⟩
    · refine ⟨g,by rw [hpt];exact hg,h,hhg,?_,true,?_⟩
      · have:= (hcl t g hg).lt h hhg;omega
      · rw [← hacc];exact hsth
    · refine ⟨g,by rw [hpt];exact hg,N + r,hrg,?_,?_⟩
      · have:= (hcl t g hg).lt _ hrg;omega
      · have hrk: k ≤ r:= by have:= Z74 hcl hrh;omega
        obtain ⟨g'',hg'',hhg''⟩:= hrh
        rw [hg'] at hg''
        cases hg''
        have hpr: post[r - k]? = some g':= by
          rw [hpost,List.getElem?_drop]
          have e: k + (r - k) = r:= by omega
          rw [e];exact hg'
        obtain ⟨c,hc⟩:= Z86 N post acc0 hnokpost h (r - k) g' hpr hop hhg''
          (by omega) hsth0
        refine ⟨c,?_⟩
        have e: acc0.1.length + (r - k) = N + r:= by omega
        rw [e] at hc;exact hc)
  have hcard: (T.image fun t => t - k).card = T.card:= by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    have:= hTk a ha;have:= hTk b hb
    simp only at hab;omega
  rw [hcard,← hacc] at hcount
  have hsize: acc.2.length + T.card ≤ gs.length:= by
    have: acc0.2.length = k:= by simp [hacc0,hlpre]
    omega
  have hwhA: ∀ x: Fi N → Bl,(Z0 acc.2 (List.ofFn x)).getD h false = vl gs x h:= by
    intro x
    rw [htl,Z6,hwh,Z12 _ _ _ (by
      rw [Z2,hyl];simp [hacc0,hlpre];exact hhk)]
  have hval: ∀ x: Fi N → Bl,vl gs x h = true →
      (acc.1.getD o (Stat.const false)).val (Z0 acc.2 (List.ofFn x)) = F x:= by
    intro x hx
    rw [((hinv x hx).2 o).2,← hev x];rfl
  have hvalid: (acc.1.getD o (Stat.const false)).Valid (N + acc.2.length):=
    ((hinv x0 hx0).2 o).1
  cases hst: acc.1.getD o (Stat.const false) with
  | const c =>
    cases c with
    | true =>
      exfalso
      apply hnotT
      intro x
      by_cases hx: vl gs x h = true
      · rw [← hval x hx,hst];rfl
      · exact hcov x (by simpa using hx)
    | false =>
      refine ⟨pre ++ [⟨GateOp.not,[h]⟩],N + k,?_,?_,?_⟩
      · intro p g hp
        by_cases hlt: p < pre.length
        · rw [List.getElem?_append_left hlt] at hp;exact hclpre p g hp
        · rw [List.getElem?_append_right (by omega)] at hp
          have hp0: p - pre.length = 0:= by
            by_contra hne
            rw [List.getElem?_singleton,if_neg hne] at hp;cases hp
          rw [hp0,List.getElem?_singleton,if_pos rfl] at hp
          cases hp
          have hpl: p = k:= by omega
          rw [hpl]
          exact Or.inl ⟨rfl,h,by omega,rfl⟩
      · intro x
        show (Z0 (pre ++ [⟨GateOp.not,[h]⟩]) (List.ofFn x)).getD (N + k) false = _
        rw [Z6]
        have hl: (Z0 pre (List.ofFn x)).length = N + k:= by
          rw [Z2,hyl,hlpre]
        show ((Z0 pre (List.ofFn x)) ++ [GateOp.not.eval
          ([h].map fun i => (Z0 pre (List.ofFn x)).getD i false)]).getD (N + k) false = _
        rw [Z18 _ _ _ _ hl]
        simp only [List.map_cons,List.map_nil,GateOp.eval,List.headD_cons]
        rw [← hwh]
        by_cases hx: vl gs x h = true
        · rw [hx,← hval x hx,hst];rfl
        · rw [hcov x (by simpa using hx)];simpa using hx
      · simp only [List.length_append,List.length_cons,List.length_nil,hlpre]
        omega
  | wire j =>
    rw [hst] at hvalid
    have hj: j < N + acc.2.length:= hvalid
    set L:= acc.2.length with hL
    refine ⟨acc.2 ++ [⟨GateOp.not,[h]⟩,⟨GateOp.or,[j,N + L]⟩],N + L + 1,?_,?_,?_⟩
    · intro p g hp
      by_cases hlt: p < L
      · rw [List.getElem?_append_left hlt] at hp;exact hclacc p g hp
      · rw [List.getElem?_append_right (by omega)] at hp
        by_cases h0: p - L = 0
        · rw [h0] at hp
          simp only [List.getElem?_cons_zero,Option.some.injEq] at hp
          subst hp
          have hpl: p = L:= by omega
          rw [hpl]
          exact Or.inl ⟨rfl,h,by omega,rfl⟩
        · by_cases h1: p - L = 1
          · rw [h1] at hp
            simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,
              Option.some.injEq] at hp
            subst hp
            have hpl: p = L + 1:= by omega
            rw [hpl]
            exact Or.inr ⟨Or.inr rfl,j,N + L,by omega,by omega,rfl⟩
          · obtain ⟨d,hd⟩: ∃ d,p - L = d + 2:= ⟨p - L - 2,by omega⟩
            rw [hd] at hp
            simp at hp
    · intro x
      show (Z0 (acc.2 ++ [⟨GateOp.not,[h]⟩,⟨GateOp.or,[j,N + L]⟩])
        (List.ofFn x)).getD (N + L + 1) false = _
      rw [Z6]
      set W:= Z0 acc.2 (List.ofFn x) with hW
      have hl: W.length = N + L:= by rw [hW,Z2,hyl]
      set W':= W ++ [GateOp.not.eval ([h].map fun i => W.getD i false)] with hW'
      have hl': W'.length = N + L + 1:= by simp [hW',hl]
      show (W' ++ [GateOp.or.eval ([j,N + L].map fun i => W'.getD i false)]).getD
        (N + L + 1) false = _
      rw [Z18 _ _ _ _ hl']
      have e1: W'.getD j false = W.getD j false:= List.getD_append _ _ _ _ (by omega)
      have e2: W'.getD (N + L) false = !(W.getD h false):= by
        rw [hW',Z18 _ _ _ _ hl];simp [GateOp.eval]
      simp only [List.map_cons,List.map_nil,GateOp.eval,List.any_cons,List.any_nil,
        id,Bool.or_false,e1,e2]
      rw [hW,hwhA]
      by_cases hx: vl gs x h = true
      · rw [hx,← hval x hx,hst];simp [Stat.val]
      · have hx': vl gs x h = false:= by simpa using hx
        rw [hcov x hx',hx'];simp
    · simp only [List.length_append,List.length_cons,List.length_nil]
      omega
end Maj.EdgeFn
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136646.Maj.Helpers
open PEqualNP.Outside.L_meta_136646.Maj.Helpers.Readers
theorem Z135 {N: ℕ} {F: (Fi N → Bl) → Bl} {gs: Ls Gate} {o: ℕ}
    (hev: ∀ x,vl gs x o = F x) (hnc: ∃ x y: Fi N → Bl,F x ≠ F y):
    o < N + gs.length:= by
  by_contra hc
  obtain ⟨x,y,hxy⟩:= hnc
  apply hxy
  rw [← hev x,← hev y,Z22 _ x o (by omega),Z22 _ y o (by omega)]
theorem Z192: Z166:= by
  intro N F gs o p l h g hle hnc hg hop hin hbel
  have hcl:= hle.hcl
  have hp: p < gs.length:= (List.getElem?_eq_some_iff.1 hg).1
  have hlen:= Z46 N p l gs hp
  have ho:= Z135 hle.hev hnc
  have hlh: l < N + p ∧ h < N + p:= by
    rcases hcl p g hg with ⟨h1,_⟩ | ⟨_,j,k,hj,hk,h2⟩
    · rw [hop] at h1;cases h1
    · rcases hin with e | e <;> rw [e] at h2 <;> simp at h2 <;> omega
  obtain ⟨hl,hh⟩:= hlh
  have hS: ∀ x: Fi N → Bl,vl gs x h = false → vl gs x (N + p) = vl gs x l:= by
    intro x hx
    rw [Z23 _ hcl x p g hg,hop]
    rcases hin with e | e <;> rw [e] <;> simp [hx,GateOp.eval]
  have hro: rd N p l o < N + (gs.length - 1):= by
    unfold rd;split_ifs <;> omega
  set gs2:= rdel N p l gs ++ [⟨GateOp.or,[rd N p l o,h]⟩] with hgs2
  have hcl':= Z73 N p l gs hcl hp hl
  have hcl2: Z20 N gs2:= by
    intro j g' hj
    by_cases hj': j < (rdel N p l gs).length
    · rw [hgs2,List.getElem?_append_left hj'] at hj
      exact hcl' j g' hj
    · rw [hgs2,List.getElem?_append_right (by omega)] at hj
      obtain ⟨e1,e2⟩:= List.getElem?_eq_some_iff.1 hj
      simp at e1
      have ej: j = (rdel N p l gs).length:= by omega
      subst ej
      simp at e2
      subst e2
      exact Or.inr ⟨Or.inr rfl,rd N p l o,h,by omega,by omega,rfl⟩
  have hlast: (gs2)[gs.length - 1]? = some ⟨GateOp.or,[rd N p l o,h]⟩:= by
    rw [hgs2,List.getElem?_append_right (by omega)]
    rw [show gs.length - 1 - (rdel N p l gs).length = 0 by omega];rfl
  have hval: ∀ x: Fi N → Bl,vl gs2 x (N + (gs.length - 1)) = F x:= by
    intro x
    rw [Z23 _ hcl2 x _ _ hlast]
    have e1: vl gs2 x (rd N p l o) = vl (rdel N p l gs) x (rd N p l o):=
      Z39 _ _ x _ (by omega)
    have e2: vl gs2 x h = vl gs x h:= by
      rw [Z39 _ _ x _ (by omega),Z15 N p l gs hcl hp hl x h hh]
    simp only [List.map,GateOp.eval,e1,e2]
    cases hx: vl gs x h
    · rw [Z132 N p l gs hcl hp hl x (hS x hx) o,hle.hev x];simp
    · rw [hbel x hx];simp
  refine ⟨Z168 hle hcl2 hval (by simp [hgs2];omega),?_⟩
  intro hnt t ht
  have hpt:= ht.lt_of_not hp hnt
  have:= Z43 N F gs [⟨GateOp.or,[rd N p l o,h]⟩] p l t
    (fun x: Fi N → Bl => vl gs x h = false) hcl hp hl ht hpt hS
    (fun x hx => hbel x (by simpa using hx)) ?_
  · simpa using this
  · intro i hi
    simp at hi
    subst hi
    refine ⟨_,by simpa using hlast,Or.inr ⟨rfl,fun x hx => ?_⟩⟩
    rw [← hval x];simpa using hx
end Maj.EdgeFn
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136646.Maj.Helpers
open PEqualNP.Outside.L_meta_136646.Maj.Helpers.Readers
theorem Z108 {N: ℕ} {F: (Fi N → Bl) → Bl} {gs: Ls Gate} {j: ℕ} {g: Gate}
    (hg: gs[j]? = some g) (hop: g.op = GateOp.and): ¬ Z179 N F gs j:= by
  rintro ⟨g0,hg0,h | ⟨h,_⟩⟩ <;>
  · rw [hg] at hg0
    cases hg0
    rw [hop] at h
    cases h
theorem Z79 {N: ℕ} (gs: Ls Gate) (hcl: Z20 N gs) (x: Fi N → Bl) (p l h: ℕ)
    (g: Gate) (hg: gs[p]? = some g) (hop: g.op = GateOp.and)
    (hin: g.inputs = [l,h] ∨ g.inputs = [h,l]) (hx: vl gs x h = true):
    vl gs x (N + p) = vl gs x l:= by
  rw [Z23 gs hcl x p g hg,hop]
  rcases hin with hi | hi <;> rw [hi] <;> simp [GateOp.eval,hx]
theorem Z177: Z141:= by
  intro N F gs o p p' l q h g g' hL hnc hpp hg hop hin hg' hop' hin' hbel
  have hcl:= hL.hcl
  have hp's: p' < gs.length:= (List.getElem?_eq_some_iff.1 hg').1
  have hl: l < N + p:= (hcl p g hg).lt l (by rcases hin with hi | hi <;> simp [hi])
  have hh: h < N + p:= (hcl p g hg).lt h (by rcases hin with hi | hi <;> simp [hi])
  have hq: q < N + p':= (hcl p' g' hg').lt q (by rcases hin' with hi | hi <;> simp [hi])
  have ho: o < N + gs.length:= by
    by_contra hc
    obtain ⟨x,y,hxy⟩:= hnc
    apply hxy
    rw [← hL.hev x,← hL.hev y,Z22 _ x o (by omega),Z22 _ y o (by omega)]
  have hcl1:= Z73 N p' q gs hcl hp's hq
  have hlen1:= Z46 N p' q gs hp's
  have hp1: p < (rdel N p' q gs).length:= by omega
  have hg1: (rdel N p' q gs)[p]? = some g:= by rw [Z90 N p' q gs hp's p hpp,hg]
  have hcl2:= Z73 N p l (rdel N p' q gs) hcl1 hp1 hl
  have hlen2:= Z46 N p l (rdel N p' q gs) hp1
  have ho2: rd N p l (rd N p' q o) < N + (rdel N p l (rdel N p' q gs)).length:= by
    unfold rd
    split_ifs <;> omega
  have hh2: h < N + (rdel N p l (rdel N p' q gs)).length:= by omega
  have hgood: ∀ x: Fi N → Bl,vl gs x h = true →
      vl (rdel N p l (rdel N p' q gs)) x (rd N p l (rd N p' q o)) = F x ∧
      vl (rdel N p l (rdel N p' q gs)) x h = true:= by
    intro x hx
    have hx1:= Z79 gs hcl x p' q h g' hg' hop' hin' hx
    have hx2: vl (rdel N p' q gs) x (N + p) = vl (rdel N p' q gs) x l:= by
      rw [Z15 N p' q gs hcl hp's hq x (N + p) (by omega),
        Z15 N p' q gs hcl hp's hq x l (by omega)]
      exact Z79 gs hcl x p l h g hg hop hin hx
    refine ⟨?_,?_⟩
    · rw [Z132 N p l _ hcl1 hp1 hl x hx2,Z132 N p' q gs hcl hp's hq x hx1,hL.hev x]
    · rw [Z15 N p l _ hcl1 hp1 hl x h hh,
        Z15 N p' q gs hcl hp's hq x h (by omega),hx]
  set gs2:= rdel N p l (rdel N p' q gs) with hgs2
  set o2:= rd N p l (rd N p' q o) with ho2def
  set new: Ls Gate:= [⟨GateOp.not,[h]⟩,⟨GateOp.or,[o2,N + gs2.length]⟩] with hnew
  have hget0: (gs2 ++ new)[gs2.length]? = some ⟨GateOp.not,[h]⟩:= by simp [hnew]
  have hget1: (gs2 ++ new)[gs2.length + 1]? = some ⟨GateOp.or,[o2,N + gs2.length]⟩:= by
    simp [hnew]
  have hclA: Z20 N (gs2 ++ new):= by
    intro j g0 hj
    by_cases hj2: j < gs2.length
    · rw [List.getElem?_append_left hj2] at hj
      exact hcl2 j g0 hj
    · rw [List.getElem?_append_right (by omega)] at hj
      have hjl: j - gs2.length < 2:= by
        have:= (List.getElem?_eq_some_iff.1 hj).1
        simpa [hnew] using this
      rcases (by omega: j - gs2.length = 0 ∨ j - gs2.length = 1) with e | e
      · rw [e] at hj
        simp [hnew] at hj
        subst hj
        exact Or.inl ⟨rfl,h,by omega,rfl⟩
      · rw [e] at hj
        simp [hnew] at hj
        subst hj
        exact Or.inr ⟨Or.inr rfl,o2,N + gs2.length,by omega,by omega,rfl⟩
  have hvtop: ∀ x: Fi N → Bl,vl (gs2 ++ new) x (N + (gs2.length + 1)) = F x:= by
    intro x
    have h0: vl (gs2 ++ new) x (N + gs2.length) = !vl gs2 x h:= by
      rw [Z23 _ hclA x _ _ hget0]
      simp [GateOp.eval,Z39 gs2 new x h hh2]
    rw [Z23 _ hclA x _ _ hget1]
    simp only [GateOp.eval,List.map_cons,List.map_nil,List.any_cons,List.any_nil,id,
      Bool.or_false]
    rw [h0,Z39 gs2 new x o2 ho2]
    by_cases hx: vl gs x h = true
    · obtain ⟨e1,e2⟩:= hgood x hx
      rw [e1,e2]
      simp
    · have hF:= hbel x (by simpa using hx)
      have e2: vl gs2 x h = vl gs x h:= by
        rw [hgs2,Z15 N p l _ hcl1 hp1 hl x h hh,
          Z15 N p' q gs hcl hp's hq x h (by omega)]
      rw [hF,e2]
      simp [hx]
  have hlenA: (gs2 ++ new).length = gs.length:= by simp [hnew];omega
  refine ⟨gs2 ++ new,N + (gs2.length + 1),
    Z168 hL hclA hvtop (le_of_eq hlenA),?_⟩
  intro t ht
  have hpt': p' + t < gs.length:= ht.lt_of_not hp's (Z108 hg' hop')
  have hF: ∀ x: Fi N → Bl,¬ (vl gs x h = true) → F x = true:=
    fun x hx => hbel x (by simpa using hx)
  have ht1: Z101 N F (rdel N p' q gs) t:= by
    have:= Z43 N F gs [] p' q t (fun x => vl gs x h = true) hcl hp's hq ht hpt'
      (fun x hx => Z79 gs hcl x p' q h g' hg' hop' hin' hx) hF
      (fun i hi => absurd hi (by simp))
    simpa using this
  have hS2: ∀ x: Fi N → Bl,vl gs x h = true →
      vl (rdel N p' q gs) x (N + p) = vl (rdel N p' q gs) x l:= by
    intro x hx
    rw [Z15 N p' q gs hcl hp's hq x (N + p) (by omega),
      Z15 N p' q gs hcl hp's hq x l (by omega)]
    exact Z79 gs hcl x p l h g hg hop hin hx
  have hlen2': gs2.length = (rdel N p' q gs).length - 1:= by omega
  have:= Z43 N F (rdel N p' q gs) new p l t (fun x => vl gs x h = true) hcl1 hp1 hl
    ht1 (by omega) hS2 hF (by
      intro i hi
      have hi2: i < 2:= by simpa [hnew] using hi
      rw [← hlen2']
      rcases (by omega: i = 0 ∨ i = 1) with rfl | rfl
      · exact ⟨_,by simpa using hget0,Or.inl rfl⟩
      · refine ⟨_,hget1,Or.inr ⟨rfl,fun x hx => ?_⟩⟩
        rw [show N + (gs2.length + 1) = N + (gs2.length + 1) from rfl,hvtop x] at hx
        exact hx)
  simpa [hnew] using this
end Maj.EdgeFn
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136646.Maj.Helpers
open PEqualNP.Outside.L_meta_136646.Maj.Helpers.Readers
def Z25 (gs: Ls Gate) (ph: ℕ) {N: ℕ} (y: Fi N): Ls Gate:=
  gs.set ph ⟨GateOp.not,[(y: ℕ)]⟩
theorem Z82 (gs: Ls Gate) (ph: ℕ) {N: ℕ} (y: Fi N):
    (Z25 gs ph y).length = gs.length:= by
  simp [Z25]
theorem Z24 (gs: Ls Gate) (ph: ℕ) {N: ℕ} (y: Fi N) (r: ℕ) (hr: r ≠ ph):
    (Z25 gs ph y)[r]? = gs[r]?:= by
  simp [Z25,Ne.symm hr]
theorem Z81 (gs: Ls Gate) (ph: ℕ) {N: ℕ} (y: Fi N) (hph: ph < gs.length):
    (Z25 gs ph y)[ph]? = some ⟨GateOp.not,[(y: ℕ)]⟩:= by
  simp [Z25,hph]
theorem Z58 {N: ℕ} (gs: Ls Gate) (ph: ℕ) (y: Fi N) (hcl: Z20 N gs)
    (hph: ph < gs.length): Z20 N (Z25 gs ph y):= by
  intro r g' hr'
  by_cases hrp: r = ph
  · subst hrp
    rw [Z81 gs r y hph] at hr'
    cases hr'
    exact Or.inl ⟨rfl,y,by omega,rfl⟩
  · rw [Z24 gs ph y r hrp] at hr'
    exact hcl r g' hr'
theorem Z116 {N: ℕ} (gs: Ls Gate) (hcl: Z20 N gs) (p ph l: ℕ) (g: Gate)
    (y: Fi N) (hph: ph < gs.length) (hgp: gs[p]? = some g) (hop: g.op = GateOp.and)
    (hin: g.inputs = [l,N + ph] ∨ g.inputs = [N + ph,l]) (hlne: l ≠ N + ph)
    (hone: ∀ t,Reads gs t (N + ph) → t = p) (x: Fi N → Bl) (hlx: vl gs x l = false):
    ∀ w,w ≠ N + ph → vl (Z25 gs ph y) x w = vl gs x w:= by
  have hcl':= Z58 gs ph y hcl hph
  have hlen:= Z82 gs ph y
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw
    by_cases hwk: w < N
    · rw [Z13 _ x w hwk,Z13 gs x w hwk]
    · obtain ⟨r,rfl⟩: ∃ r,w = N + r:= ⟨w - N,by omega⟩
      have hrp: r ≠ ph:= fun e => hw (by rw [e])
      cases hr: gs[r]? with
      | none =>
        have hl: gs.length ≤ r:= List.getElem?_eq_none_iff.1 hr
        rw [Z22 _ x _ (by omega),Z22 gs x _ (by omega)]
      | some g' =>
        have hr': (Z25 gs ph y)[r]? = some g':= by
          rw [Z24 gs ph y r hrp];exact hr
        rw [Z23 _ hcl' x r g' hr',Z23 gs hcl x r g' hr]
        by_cases hrp': r = p
        · subst hrp'
          rw [hgp] at hr
          cases hr
          have hllt: l < N + r:= (hcl r g hgp).lt l (by rcases hin with h | h <;> simp [h])
          have hl': vl (Z25 gs ph y) x l = false:= by rw [ih l hllt hlne];exact hlx
          rw [hop]
          rcases hin with h | h <;> rw [h] <;> simp [GateOp.eval,hl',hlx]
        · congr 1
          apply List.map_congr_left
          intro a ha
          have hlt:= (hcl r g' hr).lt a ha
          exact ih a hlt (fun e => hrp' (hone r ⟨g',hr,e ▸ ha⟩))
theorem Z142 {N: ℕ} (x: Fi N → Bl) (y: Fi N) (b: Bl):
    Function.update x y b y = b:= Function.update_self y b x
theorem Z167 (n: ℕ) (F: (Fi (n + 1) → Bl) → Bl) (gs: Ls Gate) (o p ph l: ℕ)
    (g: Gate) (y: Fi (n + 1)) (L: Least (n + 1) F gs o) (b: Bl)
    (hnc: ∃ x x': Fi (n + 1) → Bl,
      F (Function.update x y b) ≠ F (Function.update x' y b))
    (hgp: gs[p]? = some g) (hop: g.op = GateOp.and)
    (hin: g.inputs = [l,n + 1 + ph] ∨ g.inputs = [n + 1 + ph,l]) (hlne: l ≠ n + 1 + ph)
    (hph: ph < gs.length) (hone: ∀ t,Reads gs t (n + 1 + ph) → t = p)
    (ho2: o ≠ n + 1 + ph)
    (hlx: ∀ x: Fi (n + 1) → Bl,x y = b → vl gs x l = false)
    (S: Finset ℕ) (hS: ∀ q ∈ S,RC n (Z25 gs ph y) y b q):
    Drop F y b S.card gs.length:= by
  have hcl':= Z58 gs ph y L.hcl hph
  have hag: ∀ x: Fi (n + 1) → Bl,
      vl (Z25 gs ph y) (Function.update x y b) o = F (Function.update x y b):= by
    intro x
    rw [Z116 gs L.hcl p ph l g y hph hgp hop hin hlne hone _
      (hlx _ (Z142 x y b)) o ho2,L.hev]
  have hnc': ∃ x x': Fi (n + 1) → Bl,
      vl (Z25 gs ph y) (Function.update x y b) o
        ≠ vl (Z25 gs ph y) (Function.update x' y b) o:= by
    obtain ⟨x,x',h⟩:= hnc
    exact ⟨x,x',by rw [hag,hag];exact h⟩
  obtain ⟨s',hs',hc⟩:= save n (fun x => vl (Z25 gs ph y) x o) (Z25 gs ph y) o hcl'
    (fun _ => rfl) y b hnc' S hS
  refine ⟨s',by rw [Z82] at hs';exact hs',?_⟩
  have e: (fun x: Fi (n + 1) → Bl => F (Function.update x y b))
      = fun x => (fun x => vl (Z25 gs ph y) x o) (Function.update x y b):= by
    funext x
    exact (hag x).symm
  rw [e]
  exact hc
theorem Z198: Z180:= by
  intro n F gs o p ph l g y L hnc _hdep hgp hop hin hlit hph hone ho1 ho2
  have hfnc: ∃ x x': Fi (n + 1) → Bl,F x ≠ F x':= by
    obtain ⟨x,x',h⟩:= hnc false
    exact ⟨_,_,h⟩
  have hlmem: l ∈ g.inputs:= by rcases hin with h | h <;> simp [h]
  have hhmem: n + 1 + ph ∈ g.inputs:= by rcases hin with h | h <;> simp [h]
  have hp: p < gs.length:= (List.getElem?_eq_some_iff.1 hgp).1
  have hphp: n + 1 + ph < n + 1 + p:= (L.hcl p g hgp).lt _ hhmem
  have hllt: l < n + 1 + p:= (L.hcl p g hgp).lt _ hlmem
  have hlne: l ≠ n + 1 + ph:= by
    intro e
    apply L.no_alias hfnc p hp (n + 1 + ph) hphp
    intro u
    rw [Z23 gs L.hcl u p g hgp,hop]
    rcases hin with h | h <;> rw [h,← e] <;> simp [GateOp.eval]
  have hcl':= Z58 gs ph y L.hcl hph
  have hgp': (Z25 gs ph y)[p]? = some g:= by
    rw [Z24 gs ph y p (by omega)];exact hgp
  obtain ⟨S,hpS,hSr⟩:= L.live hfnc p hp ho1
  have hSr': Reads (Z25 gs ph y) S (n + 1 + p):= by
    obtain ⟨g',hg',hm⟩:= hSr
    exact ⟨g',by rw [Z24 gs ph y S (by omega)];exact hg',hm⟩
  have hphR: Reads (Z25 gs ph y) ph y:= ⟨_,Z81 gs ph y hph,by simp⟩
  have hpR: Reads (Z25 gs ph y) p l:= ⟨g,hgp',hlmem⟩
  refine ⟨fun hly => ?_,fun hly => ?_⟩
  · 
    subst hly
    have hlx: ∀ x: Fi (n + 1) → Bl,x y = false → vl gs x y = false:= by
      intro x hx
      rw [Z13 gs x y y.isLt]
      exact hx
    have hcp: IsC n (Z25 gs ph y) y false (n + 1 + p):=
      Z72 hcl' y p g hgp' hlmem false (Or.inr (by simp [Z61,hop]))
    have h3:= Z167 n F gs o p ph y g y L false (hnc false) hgp hop hin hlne hph hone ho2 hlx
      {ph,p,S} (by
        intro q hq
        simp only [Finset.mem_insert,Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · exact Z31 false hphR
        · exact Z31 false hpR
        · exact Z38 hSr' hcp)
    rwa [Finset.card_eq_three.2 ⟨ph,p,S,by omega,by omega,by omega,rfl⟩] at h3
  · 
    rcases hlit with e | ⟨pn,rfl,hpn⟩
    · exact absurd e hly
    have hpnp: pn < p:= by omega
    have hpnph: pn ≠ ph:= fun e => hlne (by rw [e])
    have hpn': (Z25 gs ph y)[pn]? = some ⟨GateOp.not,[(y: ℕ)]⟩:= by
      rw [Z24 gs ph y pn hpnph];exact hpn
    have hlx: ∀ x: Fi (n + 1) → Bl,x y = true → vl gs x (n + 1 + pn) = false:= by
      intro x hx
      rw [Z158 gs L.hcl x pn _ hpn (y: ℕ) rfl rfl,Z13 gs x y y.isLt]
      simp [hx]
    have hpnR: Reads (Z25 gs ph y) pn y:= ⟨_,hpn',by simp⟩
    obtain ⟨c,hc⟩:= Z72 hcl' y pn _ hpn' (by simp) true (Or.inl rfl)
    have hc0: c = false:= by
      have h1:= Z96 n _ hcl' y true _ c hc (fun _ => false)
      rw [Z158 _ hcl' _ pn _ hpn' (y: ℕ) rfl rfl,Z13 _ _ y y.isLt] at h1
      simp [ins] at h1
      exact h1
    subst hc0
    have hcp: IsC n (Z25 gs ph y) y true (n + 1 + p):=
      Z124 n _ hcl' y true p g hgp' (n + 1 + pn) hlmem (by simp [hc,Z61,hop])
    have h4:= Z167 n F gs o p ph (n + 1 + pn) g y L true (hnc true) hgp hop hin hlne hph
      hone ho2 hlx {ph,pn,p,S} (by
        intro q hq
        simp only [Finset.mem_insert,Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact Z31 true hphR
        · exact Z31 true hpnR
        · exact Z38 hpR ⟨false,hc⟩
        · exact Z38 hSr' hcp)
    have hcard: ({ph,pn,p,S}: Finset ℕ).card = 4:= by
      rw [Finset.card_insert_of_notMem (by simp;omega),
        Finset.card_eq_three.2 ⟨pn,p,S,by omega,by omega,by omega,rfl⟩]
    rwa [hcard] at h4
end Maj.EdgeFn
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136646.Maj.Helpers
open PEqualNP.Outside.L_meta_136646.Maj.Helpers.Readers
theorem Z169 {N: ℕ} {D: Finset (Fi N)} {gs: Ls Gate} {h: ℕ} (hD: DFree D gs h)
    (u u': Fi N → Bl) (hu: ∀ i,i ∉ D → u i = u' i): vl gs u h = vl gs u' h:= by
  unfold vl
  exact (Z28 u u' gs _ _ _ (Z47 _ _)).2.2 h (fun i hi =>
    hu i (fun hiD => hD i hiD hi))
theorem Z130 {N: ℕ} {F: (Fi N → Bl) → Bl} {gs: Ls Gate} {o: ℕ}
    (hcl: Z20 N gs) (hev: ∀ x: Fi N → Bl,vl gs x o = F x) (y: Fi N)
    (hnc: ∀ b: Bl,∃ x x': Fi N → Bl,
      F (Function.update x y b) ≠ F (Function.update x' y b))
    (l: ℕ) (hl: IsLit N gs y l): o ≠ l:= by
  intro e
  subst e
  obtain ⟨x,x',hne⟩:= hnc false
  apply hne
  rw [← hev,← hev]
  rcases hl with e | ⟨pn,e,hpn⟩
  · rw [e,Z13 _ _ _ y.isLt,Z13 _ _ _ y.isLt]
    simp
  · rw [e,Z158 gs hcl _ pn _ hpn (y: ℕ) rfl rfl,Z158 gs hcl _ pn _ hpn (y: ℕ) rfl rfl,
      Z13 _ _ _ y.isLt,Z13 _ _ _ y.isLt]
    simp
theorem Z196 {N: ℕ} {F: (Fi N → Bl) → Bl} {D: Finset (Fi N)} {gs: Ls Gate}
    {o p: ℕ} {g: Gate} {y: Fi N} {l h: ℕ} (H: Z56 F D) (hcl: Z20 N gs)
    (hev: ∀ x: Fi N → Bl,vl gs x o = F x) (hO: Z57 D gs)
    (hF: Front D gs p g y l h): ∀ x: Fi N → Bl,vl gs x h = Z61 g → F x = true:= by
  obtain ⟨hp,hop,hin,hy,hl,hD⟩:= hF
  intro x hx
  cases hFx: F x with
  | true => rfl
  | false =>
  exfalso
  have hz: F (Z103 D x) = false:= by
    cases e: F (Z103 D x) with
    | false => rfl
    | true => rw [H.mono x e] at hFx;cases hFx
  obtain ⟨x',hx'D,_,hF0,hF1⟩:= H.win y hy x hz
  have hagr: ∀ i,i ∉ D → x i = Function.update x' y true i:= by
    intro i hi
    have hiy: i ≠ y:= fun e => hi (e ▸ hy)
    rw [Function.update_of_ne hiy,hx'D i hi]
  have hagr': ∀ i,i ∉ D → x i = x' i:= fun i hi => (hx'D i hi).symm
  have hlmem: l ∈ g.inputs:= by rcases hin with e | e <;> simp [e]
  have hhmem: h ∈ g.inputs:= by rcases hin with e | e <;> simp [e]
  have hc1: vl gs x' (N + p) = Z61 g:=
    Z201 gs hcl x' p g hp hop h hhmem (by rw [← Z169 hD x x' hagr'];exact hx)
  have hc2: vl gs (Function.update x' y true) (N + p) = Z61 g:=
    Z201 gs hcl _ p g hp hop h hhmem (by rw [← Z169 hD x _ hagr];exact hx)
  have hol: o ≠ l:= Z130 hcl hev y (H.nc y hy) l hl
  have hoy: o ≠ (y: ℕ):= Z130 hcl hev y (H.nc y hy) y (Or.inl rfl)
  have key:= Z183 gs hcl x' (Function.update x' y true) (fun j => j = (y: ℕ) ∨ j = l)
    (o + 1)
    (by
      intro j hj hB
      rw [Z13 _ _ _ hj,Z13 _ _ _ hj]
      have hne: (⟨j,hj⟩: Fi N) ≠ y:= fun e => hB (Or.inl (by rw [← e]))
      rw [Function.update_of_ne hne])
    (by
      intro q g' hq _ hBq hBa _
      obtain ⟨a,ha,hBa⟩:= hBa
      have hreads: Reads gs q a:= ⟨g',hq,ha⟩
      have hqp: q = p:= by
        rcases hl with el | ⟨pn,el,hpn⟩
        · have hay: a = (y: ℕ):= by
            rcases hBa with e | e
            · exact e
            · rw [e,el]
          exact hO.1 y hy q p (hay ▸ hreads) ⟨g,hp,el ▸ hlmem⟩
        · rcases hBa with e | e
          · exfalso
            have hq':= hO.1 y hy q pn (e ▸ hreads) ⟨_,hpn,by simp⟩
            apply hBq
            right
            rw [el,hq']
          · exact hO.2 y hy pn hpn q p (by rw [← el,← e];exact hreads)
              ⟨g,hp,el ▸ hlmem⟩
      rw [hqp,hc1,hc2])
    o (by omega) (by rintro (e | e) <;> contradiction)
  rw [hev,hev,hF0,hF1] at key
  cases key
theorem Z193: Z170:= by
  intro n F D gs o p g y l h H L hO hF
  have core:= Z196 H L.hcl L.hev hO hF
  refine ⟨fun e x hx => core x (by simp [Z61,e,hx]),
    fun e => ⟨fun x hx => core x (by simp [Z61,e,hx]),?_⟩⟩
  by_contra hge
  have hlt: h < n + 1:= by omega
  have h0:= core (fun _ => false) (by rw [Z13 _ _ _ hlt];simp [Z61,e])
  rw [H.zero] at h0
  cases h0
end Maj.EdgeFn
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136646.Maj.Helpers
open PEqualNP.Outside.L_meta_136646.Maj.Helpers.Readers
theorem Z63 {N: ℕ} (gs: Ls Gate) (h: ℕ) (y: Fi N)
    (hy: y ∉ (Z5 gs (Z4 N)).getD h ∅) (x: Fi N → Bl) (b: Bl):
    vl gs (Function.update x y b) h = vl gs x h:= by
  have A:= Z28 (Function.update x y b) x gs _ _ _
    (Z47 (Function.update x y b) x)
  refine A.2.2 h ?_
  intro i hi
  have hiy: i ≠ y:= fun e => hy (e ▸ hi)
  exact Function.update_of_ne hiy b x
theorem Z200: Z165 → Z170 → Z182:= by
  intro hEx hWin n F D gs o p g y l h hD L hOne hF hand hsec
  obtain ⟨hgp,_,hin,hyD,hlit,hfree⟩:= hF
  have hcl:= L.hcl
  have hnc: ∃ x x': Fi (n + 1) → Bl,F x ≠ F x':= by
    obtain ⟨x,x',hx⟩:= hD.nc y hyD false
    exact ⟨_,_,hx⟩
  obtain ⟨-,hW⟩:= hWin n F D gs o p g y l h hD L hOne ⟨hgp,Or.inl hand,hin,hyD,hlit,hfree⟩
  obtain ⟨hcov,hhN⟩:= hW hand
  have hT: ∀ T: Finset ℕ,(∀ t ∈ T,Reads gs t h ∨ ∃ (r: ℕ) (g: Gate),gs[r]? = some g ∧
      (g.op = GateOp.or ∨ g.op = GateOp.not) ∧ Reads gs r h ∧ Reads gs t (n + 1 + r)) →
      T.card ≤ 2:= by
    intro T hTm
    obtain ⟨gs',o',hc',he',hlen⟩:= hEx (n + 1) F gs o h T hcl L.hev hnc hcov hTm
    have:= L.hmin gs' o' hc' he'
    omega
  have hpread: Reads gs p h:= ⟨g,hgp,by rcases hin with e | e <;> rw [e] <;> simp⟩
  obtain ⟨r,hrp,hrr⟩:= hsec
  have hall: ∀ t,Reads gs t h → t = p ∨ t = r:= by
    intro t ht
    by_contra hne
    push_neg at hne
    have:= hT {p,r,t} (by
      intro u hu
      simp only [Finset.mem_insert,Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact Or.inl hpread
      · exact Or.inl hrr
      · exact Or.inl ht)
    rw [Finset.card_insert_of_notMem (by simp [hrp.symm,hne.1.symm]),
      Finset.card_insert_of_notMem (by simp [hne.2.symm]),Finset.card_singleton] at this
    omega
  obtain ⟨gr,hgr,hhr⟩:= hrr
  have hrlen: r < gs.length:= (List.getElem?_eq_some_iff.1 hgr).1
  have hhlt: h < n + 1 + r:= Z74 hcl ⟨gr,hgr,hhr⟩
  rcases hcl r gr hgr with ⟨hnot,j,_,hjin⟩ | ⟨hop,j,k,_,_,hjk⟩
  · 
    exfalso
    have hj: j = h:= by rw [hjin] at hhr;simp at hhr;exact hhr.symm
    rw [hj] at hjin
    by_cases ho: o = n + 1 + r
    · 
      have h0: F (Z103 D (fun _ => false)) = false:= by
        have: Z103 D (fun _: Fi (n + 1) => false) = fun _ => false:= by
          funext i;simp [Z103]
        rw [this];exact hD.zero
      obtain ⟨x',_,hx'y,hFx',hFx''⟩:= hD.win y hyD _ h0
      have e1:= L.hev x'
      have e2:= L.hev (Function.update x' y true)
      rw [ho,Z158 gs hcl _ r gr hgr h hnot hjin] at e1 e2
      rw [Z63 gs h y (hfree y hyD) x' true] at e2
      have: F x' = F (Function.update x' y true):= by rw [← e1,← e2]
      rw [this,hFx''] at hFx'
      exact Bool.noConfusion hFx'
    · obtain ⟨t,hrt,htr⟩:= L.live hnc r hrlen ho
      have htp: t ≠ p:= by
        rintro rfl
        obtain ⟨g2,hg2,hmem⟩:= htr
        have:= Z152 hgp hg2 rfl
        subst this
        have hm: n + 1 + r = l ∨ n + 1 + r = h:= by
          rcases hin with e | e <;> rw [e] at hmem <;> simp at hmem <;> omega
        rcases hm with e | e
        · rcases hlit with e' | ⟨pn,e',hpn⟩
          · have:= y.isLt;omega
          · have hrpn: r = pn:= by omega
            subst hrpn
            have:= Z152 hgr hpn rfl
            rw [this] at hjin
            simp at hjin
            have:= y.isLt;omega
        · omega
      have:= hT {p,r,t} (by
        intro u hu
        simp only [Finset.mem_insert,Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact Or.inl hpread
        · exact Or.inl ⟨gr,hgr,hhr⟩
        · exact Or.inr ⟨r,gr,hgr,Or.inr hnot,⟨gr,hgr,hhr⟩,htr⟩)
      rw [Finset.card_insert_of_notMem (by simp [hrp.symm,htp.symm]),
        Finset.card_insert_of_notMem (by simp;omega),Finset.card_singleton] at this
      omega
  · rcases hop with hop | hop
    · 
      refine ⟨r,gr,(if j = h then k else j),hrp,hgr,hop,?_,hall⟩
      rw [hjk] at hhr ⊢
      by_cases hjh: j = h
      · subst hjh;right;simp
      · left
        simp at hhr ⊢
        omega
    · 
      exfalso
      by_cases ho: o = n + 1 + r
      · 
        apply hnc.elim
        intro x hx
        obtain ⟨x',hxx'⟩:= hx
        have key: ∀ z: Fi (n + 1) → Bl,F z = true:= by
          intro z
          cases hz: vl gs z h
          · exact hcov z hz
          · rw [← L.hev z,ho,Z23 gs hcl z r gr hgr,hop,hjk]
            rw [hjk] at hhr
            simp at hhr
            rcases hhr with e | e <;> subst e <;> simp [GateOp.eval,hz]
        exact hxx' (by rw [key x,key x'])
      · obtain ⟨t,hrt,htr⟩:= L.live hnc r hrlen ho
        have htp: t ≠ p:= by
          rintro rfl
          obtain ⟨g2,hg2,hmem⟩:= htr
          have:= Z152 hgp hg2 rfl
          subst this
          have hm: n + 1 + r = l ∨ n + 1 + r = h:= by
            rcases hin with e | e <;> rw [e] at hmem <;> simp at hmem <;> omega
          rcases hm with e | e
          · rcases hlit with e' | ⟨pn,e',hpn⟩
            · have:= y.isLt;omega
            · have hrpn: r = pn:= by omega
              subst hrpn
              have:= Z152 hgr hpn rfl
              rw [this] at hop
              exact GateOp.noConfusion hop
          · omega
        have:= hT {p,r,t} (by
          intro u hu
          simp only [Finset.mem_insert,Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact Or.inl hpread
          · exact Or.inl ⟨gr,hgr,hhr⟩
          · exact Or.inr ⟨r,gr,hgr,Or.inl hop,⟨gr,hgr,hhr⟩,htr⟩)
        rw [Finset.card_insert_of_notMem (by simp [hrp.symm,htp.symm]),
          Finset.card_insert_of_notMem (by simp;omega),Finset.card_singleton] at this
        omega
end Maj.EdgeFn
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136646.Maj.Helpers
open PEqualNP.Outside.L_meta_136646.Maj.Helpers.Readers
theorem Z27 {m: ℕ} (gs: Ls Gate):
    ∀ L: Ls (Finset (Fi m)),∃ T,Z5 gs L = L ++ T:= by
  induction gs with
  | nil => intro L;exact ⟨[],by simp [Z5]⟩
  | cons g gs ih =>
    intro L
    obtain ⟨T,hT⟩:= ih (L ++ [Z52 L g])
    exact ⟨[Z52 L g] ++ T,by
      show Z5 gs (L ++ [Z52 L g]) = _
      rw [hT,List.append_assoc]⟩
theorem Z93 {m: ℕ} (gs: Ls Gate) (i: ℕ) (hi: i < m):
    (Z5 gs (Z4 m)).getD i ∅ = {(⟨i,hi⟩: Fi m)}:= by
  obtain ⟨T,hT⟩:= Z27 gs (Z4 m)
  rw [hT,List.getD_append _ _ _ _ (by simp [Z4];exact hi)]
  simp [Z4,hi]
theorem Z87 {m: ℕ} (gs: Ls Gate) (w: ℕ) (hw: m + gs.length ≤ w):
    (Z5 gs (Z4 m)).getD w ∅ = ∅:=
  List.getD_eq_default _ _ (by rw [Z53];simp [Z4];omega)
theorem Z70 {m: ℕ} (gs: Ls Gate) (hcl: Z20 m gs) (p: ℕ) (g: Gate)
    (hp: gs[p]? = some g) (i: Fi m):
    i ∈ (Z5 gs (Z4 m)).getD (m + p) ∅ ↔
      ∃ a ∈ g.inputs,i ∈ (Z5 gs (Z4 m)).getD a ∅:= by
  have hlt:= (hcl p g hp).lt
  obtain ⟨pre,post,rfl,rfl⟩:= Z91 gs p g hp
  set L0:= Z5 pre (Z4 m) with hL0
  have hl0: L0.length = m + pre.length:= by rw [hL0,Z53];simp [Z4]
  have e: Z5 (pre ++ g:: post) (Z4 m)
      = Z5 post (L0 ++ [Z52 L0 g]):= by
    rw [Z94];rfl
  obtain ⟨T,hT⟩:= Z27 post (L0 ++ [Z52 L0 g])
  have full: ∀ j,j < m + pre.length →
      (Z5 (pre ++ g:: post) (Z4 m)).getD j ∅ = L0.getD j ∅:= by
    intro j hj
    rw [e,hT,List.getD_append _ _ _ _ (by simp [hl0];omega),Z10 _ _ _ _ (by omega)]
  have top: (Z5 (pre ++ g:: post) (Z4 m)).getD (m + pre.length) ∅
      = Z52 L0 g:= by
    rw [e,hT,List.getD_append _ _ _ _ (by simp [hl0]),← hl0,Z9]
  rw [top,Z95]
  constructor
  · rintro ⟨a,ha,hia⟩
    exact ⟨a,ha,by rw [full a (hlt a ha)];exact hia⟩
  · rintro ⟨a,ha,hia⟩
    exact ⟨a,ha,by rw [← full a (hlt a ha)];exact hia⟩
section
variable {n: ℕ} {F: (Fi (n + 1) → Bl) → Bl} {D: Finset (Fi (n + 1))} {gs: Ls Gate}
  {o: ℕ}
theorem Z69 (DH: Z56 F D) {y: Fi (n + 1)} (hy: y ∈ D) (c: Bl):
    ¬ ∀ u,F u = xor (u y) c:= by
  intro h
  obtain ⟨x,x',hx⟩:= DH.nc y hy false
  apply hx
  rw [h,h]
  simp
theorem Z150 (DH: Z56 F D) {y: Fi (n + 1)} (hy: y ∈ D):
    ∃ x x': Fi (n + 1) → Bl,F x ≠ F x':= by
  obtain ⟨x,x',hx⟩:= DH.nc y hy false
  exact ⟨_,_,hx⟩
theorem Z173 (DH: Z56 F D) (L: Least (n + 1) F gs o) {y: Fi (n + 1)} (hy: y ∈ D):
    y ∈ (Z5 gs (Z4 (n + 1))).getD o ∅:= by
  have hz: Z103 D (fun _: Fi (n + 1) => false) = fun _ => false:= by
    funext i;simp [Z103]
  obtain ⟨x',-,-,hF0,hF1⟩:= DH.win y hy (fun _ => false) (by rw [hz];exact DH.zero)
  by_contra hno
  have hag:= (Z28 (Function.update x' y true) x' gs _ _ _
    (Z47 _ _)).2.2 o (by
      intro k hk
      have: k ≠ y:= fun e => hno (e ▸ hk)
      simp [Function.update_of_ne this])
  have e: F (Function.update x' y true) = F x':= by
    rw [← L.hev,← L.hev]
    exact hag
  rw [hF0,hF1] at e
  cases e
theorem Z68 (L: Least (n + 1) F gs o) (hfnc: ∃ x x': Fi (n + 1) → Bl,F x ≠ F x')
    (p0: ℕ) (hmin: ∀ r < p0,∀ g,gs[r]? = some g → (g.op = GateOp.and ∨ g.op = GateOp.or) →
      ∀ i ∈ D,i ∉ (Z5 gs (Z4 (n + 1))).getD (n + 1 + r) ∅):
    ∀ w,w < n + 1 + p0 → (∃ i ∈ D,i ∈ (Z5 gs (Z4 (n + 1))).getD w ∅) →
      ∃ y ∈ D,∃ c: Bl,(∀ u,vl gs u w = xor (u y) c) ∧
        (w = y ∨ ∃ pn,pn < p0 ∧ w = n + 1 + pn ∧ gs[pn]? = some ⟨GateOp.not,[(y: ℕ)]⟩):= by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    rintro hw ⟨i,hi,his⟩
    by_cases hwn: w < n + 1
    · rw [Z93 gs w hwn,Finset.mem_singleton] at his
      subst his
      exact ⟨⟨w,hwn⟩,hi,false,fun u => by rw [Z13 gs u w hwn];simp,Or.inl rfl⟩
    · obtain ⟨r,rfl⟩: ∃ r,w = n + 1 + r:= ⟨w - (n + 1),by omega⟩
      cases hg: gs[r]? with
      | none =>
        have hlen: gs.length ≤ r:= List.getElem?_eq_none_iff.1 hg
        rw [Z87 gs _ (by omega)] at his
        simp at his
      | some g =>
        have hrl: r < gs.length:= (List.getElem?_eq_some_iff.1 hg).1
        rcases L.hcl r g hg with ⟨hop,j,hj,hin⟩ | ⟨hop,_⟩
        · obtain ⟨a,ha,hia⟩:= (Z70 gs L.hcl r g hg i).1 his
          rw [hin,List.mem_singleton] at ha
          subst ha
          obtain ⟨y,hy,c,hv,hs⟩:= ih a (by omega) (by omega) ⟨i,hi,hia⟩
          rcases hs with e | ⟨pn,hpn,e,hgpn⟩
          · have hge: g = ⟨GateOp.not,[(y: ℕ)]⟩:= by
              cases g
              simp only at hop hin
              rw [hop,hin,e]
            refine ⟨y,hy,!c,fun u => ?_,Or.inr ⟨r,by omega,rfl,by rw [← hge];exact hg⟩⟩
            rw [Z158 gs L.hcl u r g hg a hop hin,hv]
            cases u y <;> cases c <;> rfl
          · exfalso
            have hpl: pn < gs.length:= (List.getElem?_eq_some_iff.1 hgpn).1
            refine L.no_alias hfnc r hrl y (by have:= y.isLt;omega) (fun u => ?_)
            rw [Z158 gs L.hcl u r g hg a hop hin,e,
              Z158 gs L.hcl u pn _ hgpn (y: ℕ) rfl rfl,Z13 gs u y y.isLt]
            simp
        · exact absurd his (hmin r (by omega) g hg hop i hi)
theorem Z151 (DH: Z56 F D) (L: Least (n + 1) F gs o) (p: ℕ) (g: Gate)
    (hg: gs[p]? = some g) (hop: g.op = GateOp.and ∨ g.op = GateOp.or) (l: ℕ)
    (hl: l ∈ g.inputs) {y: Fi (n + 1)} (hy: y ∈ D) (c: Bl)
    (hv: ∀ u,vl gs u l = xor (u y) c): o ≠ n + 1 + p:= by
  intro e
  obtain ⟨x,x',hx⟩:= DH.nc y hy (xor (Z61 g) c)
  have hc: ∀ z: Fi (n + 1) → Bl,F (Function.update z y (xor (Z61 g) c)) = Z61 g:= by
    intro z
    rw [← L.hev,e]
    refine Z201 gs L.hcl _ p g hg hop l hl ?_
    rw [hv]
    simp
  exact hx (by rw [hc,hc])
theorem Z174 (DH: Z56 F D) (L: Least (n + 1) F gs o) (OR: Z57 D gs) (p: ℕ)
    (g: Gate) (hg: gs[p]? = some g) (hop: g.op = GateOp.and ∨ g.op = GateOp.or) (j k: ℕ)
    (hin: g.inputs = [j,k]) (hj: j < n + 1 + p) (hk: k < n + 1 + p)
    (yj: Fi (n + 1)) (hyj: yj ∈ D) (cj: Bl) (hvj: ∀ u,vl gs u j = xor (u yj) cj)
    (hsj: j = yj ∨ ∃ pn,pn < p ∧ j = n + 1 + pn ∧ gs[pn]? = some ⟨GateOp.not,[(yj: ℕ)]⟩)
    (yk: Fi (n + 1)) (hyk: yk ∈ D) (ck: Bl) (hvk: ∀ u,vl gs u k = xor (u yk) ck)
    (hsk: k = yk ∨ ∃ pn,pn < p ∧ k = n + 1 + pn ∧ gs[pn]? = some ⟨GateOp.not,[(yk: ℕ)]⟩):
    False:= by
  have hfnc:= Z150 DH hyj
  have htl: p < gs.length:= (List.getElem?_eq_some_iff.1 hg).1
  have hRj: Reads gs p j:= ⟨g,hg,by rw [hin];simp⟩
  have hRk: Reads gs p k:= ⟨g,hg,by rw [hin];simp⟩
  have hopnd: ∀ (w: ℕ) (v: Fi (n + 1)),v ∈ D → Reads gs p w →
      (w = v ∨ ∃ pn,pn < p ∧ w = n + 1 + pn ∧ gs[pn]? = some ⟨GateOp.not,[(v: ℕ)]⟩) →
      ∀ p' a,(a = (v: ℕ) ∨ a = w) → Reads gs p' a → n + 1 + p' ≠ w → p' = p:= by
    intro w v hv hw hs p' a ha hr hne
    rcases hs with e | ⟨r,_,er,hg'⟩
    · have ha': a = v:= by
        rcases ha with ha | ha
        · exact ha
        · rw [ha,e]
      rw [ha'] at hr
      exact OR.1 v hv p' p hr (by rw [← e];exact hw)
    · have hrv: Reads gs r v:= ⟨_,hg',by simp⟩
      rcases ha with ha | ha
      · rw [ha] at hr
        have:= OR.1 v hv p' r hr hrv
        exact (hne (by rw [this,er])).elim
      · rw [ha,er] at hr
        rw [er] at hw
        exact OR.2 v hv r hg' p' p hr hw
  have hvjk: yj ≠ yk:= by
    intro e
    have hjk: j ≠ k:= by
      intro e'
      subst e'
      exact L.no_alias hfnc p htl j hj (fun u => by
        rw [Z23 gs L.hcl u p g hg,hin]
        rcases hop with h | h <;> rw [h] <;> simp [GateOp.eval])
    rcases hsj with ej | ⟨r1,hr1,ej,hg1⟩ <;> rcases hsk with ek | ⟨r2,hr2,ek,hg2⟩
    · exact hjk (by rw [ej,ek,e])
    · have:= OR.1 yj hyj p r2 (by rw [← ej];exact hRj) ⟨_,hg2,by rw [← e];simp⟩
      omega
    · have:= OR.1 yk hyk p r1 (by rw [← ek];exact hRk) ⟨_,hg1,by rw [e];simp⟩
      omega
    · have:= OR.1 yj hyj r1 r2 ⟨_,hg1,by simp⟩ ⟨_,hg2,by rw [← e];simp⟩
      exact hjk (by rw [ej,ek,this])
  have KC: ∀ u u': Fi (n + 1) → Bl,(∀ i,i ≠ yj → i ≠ yk → u i = u' i) →
      vl gs u (n + 1 + p) = vl gs u' (n + 1 + p) → F u = F u':= by
    intro u u' hagr hgv
    rw [← L.hev,← L.hev]
    refine Z183 gs L.hcl u u' (fun a => a = (yj: ℕ) ∨ a = (yk: ℕ) ∨ a = j ∨ a = k) (o + 1)
      ?_ ?_ o (by omega) ?_
    · intro a ha hBa
      have hBa': ¬ (a = (yj: ℕ) ∨ a = (yk: ℕ) ∨ a = j ∨ a = k):= hBa
      rw [Z13 gs u a ha,Z13 gs u' a ha]
      apply hagr
      · intro e
        exact hBa' (Or.inl (congrArg Fin.val e))
      · intro e
        exact hBa' (Or.inr (Or.inl (congrArg Fin.val e)))
    · intro p' g' hp' _ hB' hr _
      have hB'': ¬ (n + 1 + p' = (yj: ℕ) ∨ n + 1 + p' = (yk: ℕ) ∨ n + 1 + p' = j ∨
          n + 1 + p' = k):= hB'
      obtain ⟨a,ha,hBa⟩:= hr
      have hBa': a = (yj: ℕ) ∨ a = (yk: ℕ) ∨ a = j ∨ a = k:= hBa
      have hR: Reads gs p' a:= ⟨g',hp',ha⟩
      have hpt: p' = p:= by
        rcases hBa' with e | e | e | e
        · exact hopnd j yj hyj hRj hsj p' a (Or.inl e) hR
            (fun e' => hB'' (Or.inr (Or.inr (Or.inl e'))))
        · exact hopnd k yk hyk hRk hsk p' a (Or.inl e) hR
            (fun e' => hB'' (Or.inr (Or.inr (Or.inr e'))))
        · exact hopnd j yj hyj hRj hsj p' a (Or.inr e) hR
            (fun e' => hB'' (Or.inr (Or.inr (Or.inl e'))))
        · exact hopnd k yk hyk hRk hsk p' a (Or.inr e) hR
            (fun e' => hB'' (Or.inr (Or.inr (Or.inr e'))))
      rw [hpt]
      exact hgv
    · intro hB
      have hB': o = (yj: ℕ) ∨ o = (yk: ℕ) ∨ o = j ∨ o = k:= hB
      rcases hB' with e | e | e | e
      · exact Z69 DH hyj false (fun x => by
          rw [← L.hev,e,Z13 gs x yj yj.isLt];simp)
      · exact Z69 DH hyk false (fun x => by
          rw [← L.hev,e,Z13 gs x yk yk.isLt];simp)
      · exact Z69 DH hyj cj (fun x => by rw [← L.hev,e,hvj])
      · exact Z69 DH hyk ck (fun x => by rw [← L.hev,e,hvk])
  have hag: ∀ (x: Fi (n + 1) → Bl) (a b a' b': Bl),∀ i,i ≠ yj → i ≠ yk →
      set2 x yj a yk b i = set2 x yj a' yk b' i:= by
    intro x a b a' b' i e1 e2
    rw [Z205 x yj yk a b i e1 e2,Z205 x yj yk a' b' i e1 e2]
  have hval: ∀ (x: Fi (n + 1) → Bl) (a b: Bl),
      vl gs (set2 x yj a yk b) (n + 1 + p) = g.op.eval [xor a cj,xor b ck]:= by
    intro x a b
    rw [Z23 gs L.hcl _ p g hg,hin]
    simp only [List.map_cons,List.map_nil]
    rw [hvj,hvk,Z207 x hvjk,Z208 x]
  apply DH.nf yj hyj yk hyk hvjk
  rcases hop with hop | hop
  · refine ⟨!cj,!ck,fun x => ⟨KC _ _ (hag x _ _ _ _) ?_,KC _ _ (hag x _ _ _ _) ?_⟩⟩ <;>
      rw [hval,hval,hop] <;> cases cj <;> cases ck <;> rfl
  · refine ⟨cj,ck,fun x => ⟨KC _ _ (hag x _ _ _ _) ?_,KC _ _ (hag x _ _ _ _) ?_⟩⟩ <;>
      rw [hval,hval,hop] <;> cases cj <;> cases ck <;> rfl
end
theorem Z176: Z140:= by
  intro n F D gs o DH hD L OR
  classical
  obtain ⟨y0,hy0⟩:= hD
  have hfnc:= Z150 DH hy0
  by_cases hex: ∃ p g,gs[p]? = some g ∧ (g.op = GateOp.and ∨ g.op = GateOp.or) ∧
      ∃ i ∈ D,i ∈ (Z5 gs (Z4 (n + 1))).getD (n + 1 + p) ∅
  · obtain ⟨g,hg,hop,i,hi,his⟩:= Nat.find_spec hex
    set p:= Nat.find hex with hpdef
    have hmin: ∀ r < p,∀ g',gs[r]? = some g' → (g'.op = GateOp.and ∨ g'.op = GateOp.or) →
        ∀ i ∈ D,i ∉ (Z5 gs (Z4 (n + 1))).getD (n + 1 + r) ∅:=
      fun r hr g' hg' hop' i hi his => Nat.find_min hex hr ⟨g',hg',hop',i,hi,his⟩
    rcases L.hcl p g hg with ⟨hop2,_⟩ | ⟨_,j,k,hj,hk,hin⟩
    · rcases hop with h | h <;> rw [h] at hop2 <;> cases hop2
    obtain ⟨a,ha,hia⟩:= (Z70 gs L.hcl p g hg i).1 his
    rw [hin] at ha
    have hlitof: ∀ (w: ℕ) (y: Fi (n + 1)),
        (w = y ∨ ∃ pn,pn < p ∧ w = n + 1 + pn ∧ gs[pn]? = some ⟨GateOp.not,[(y: ℕ)]⟩) →
        IsLit (n + 1) gs y w:= by
      rintro w y (e | ⟨pn,_,e,hpn⟩)
      · exact Or.inl e
      · exact Or.inr ⟨pn,e,hpn⟩
    by_cases mj: ∃ i ∈ D,i ∈ (Z5 gs (Z4 (n + 1))).getD j ∅ <;>
      by_cases mk: ∃ i ∈ D,i ∈ (Z5 gs (Z4 (n + 1))).getD k ∅
    · exfalso
      obtain ⟨yj,hyj,cj,hvj,hsj⟩:= Z68 L hfnc p hmin j hj mj
      obtain ⟨yk,hyk,ck,hvk,hsk⟩:= Z68 L hfnc p hmin k hk mk
      exact Z174 DH L OR p g hg hop j k hin hj hk yj hyj cj hvj hsj yk hyk ck hvk hsk
    · obtain ⟨y,hy,c,hv,hs⟩:= Z68 L hfnc p hmin j hj mj
      refine ⟨p,g,y,j,k,⟨hg,hop,Or.inl hin,hy,hlitof j y hs,
        fun y' hy' hm => mk ⟨y',hy',hm⟩⟩,
        Z151 DH L p g hg hop j (by rw [hin];simp) hy c hv⟩
    · obtain ⟨y,hy,c,hv,hs⟩:= Z68 L hfnc p hmin k hk mk
      refine ⟨p,g,y,k,j,⟨hg,hop,Or.inr hin,hy,hlitof k y hs,
        fun y' hy' hm => mj ⟨y',hy',hm⟩⟩,
        Z151 DH L p g hg hop k (by rw [hin];simp) hy c hv⟩
    · exfalso
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl
      · exact mj ⟨i,hi,hia⟩
      · exact mk ⟨i,hi,hia⟩
  · exfalso
    have hmin: ∀ r < gs.length,∀ g',gs[r]? = some g' →
        (g'.op = GateOp.and ∨ g'.op = GateOp.or) →
        ∀ i ∈ D,i ∉ (Z5 gs (Z4 (n + 1))).getD (n + 1 + r) ∅:=
      fun r _ g' hg' hop' i hi his => hex ⟨r,g',hg',hop',i,hi,his⟩
    by_cases hol: o < n + 1 + gs.length
    · obtain ⟨y,hy,c,hv,_⟩:= Z68 L hfnc gs.length hmin o hol
        ⟨y0,hy0,Z173 DH L hy0⟩
      exact Z69 DH hy c (fun u => by rw [← L.hev,hv])
    · obtain ⟨x,x',hxx⟩:= hfnc
      apply hxx
      rw [← L.hev,← L.hev,Z22 gs x o (by omega),Z22 gs x' o (by omega)]
end Maj.EdgeFn
namespace Maj
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_136646.Maj.Helpers
open PEqualNP.Outside.L_meta_136646.Maj.Helpers.PermInputs
open PEqualNP.Outside.L_meta_136646.Maj.Helpers.Forest
open PEqualNP.Outside.L_meta_136646.Maj.Helpers.Readers
open PEqualNP.Outside.L_meta_136646.Maj.EdgeFn
theorem Z139: Z202:=
  Z209 Z198 (Z199 Z192 Z177 Z176 Z193 (Z200 Z191 Z193))
end Maj

namespace Base
lemma bFT:(false=true)=False:=Bool.false_eq_true
lemma bTA {b:Bl}:(true&&b)=b:=Bool.true_and b
lemma bOT {a b:Bl}:((a||b)=true)=(a=true\/b=true):=Bool.or_eq_true a b
lemma bAT {a b:Bl}:((a&&b)=true)=(a=true/\b=true):=Bool.and_eq_true a b
lemma bNF:(!false)=true:=Bool.not_false
lemma bNT {b:Bl}:((!b)=true)=(b=false):=Bool.not_eq_true' b
lemma lAA {α:Type _} (l1 l2 l3:Ls α):(l1++l2)++l3=l1++(l2++l3):=List.append_assoc l1 l2 l3
lemma lMC {α β:Type _} {f: α->β} {a: α} {l:Ls α}:(a::l).map f=f a::l.map f:=List.map_cons
lemma lMM {α:Type _} {a b: α} {l:Ls α}:a ∈ b::l ↔ a=b\/a ∈ l:=List.mem_cons
lemma lLC {α:Type _} {a: α} {l:Ls α}:(a::l).length=l.length+1:=List.length_cons
lemma lLA {α:Type _} {l1 l2:Ls α}:(l1++l2).length=l1.length+l2.length:=List.length_append
lemma lRC {α:Type _} {a: α} {l:Ls α}:(a::l).reverse=l.reverse++[a]:=List.reverse_cons
lemma lFC {α β:Type _} {f: α->β->β} {b: β} {a: α} {l:Ls α}:(a::l).foldr f b=f a (l.foldr f b):=List.foldr_cons
lemma lAL {α:Type _} {p: α->Bl} {l:Ls α}:l.all p=true ↔ ∀ x ∈ l,p x=true:=List.all_eq_true
lemma lAN {α:Type _} {p: α->Bl} {l:Ls α}:l.any p=true ↔ ∃ x ∈ l,p x=true:=List.any_eq_true
lemma nTB {n i:Nat}:(2 ^ n - 1).testBit i=decide (i < n):=by simp [Nat.testBit_two_pow_sub_one]
lemma nEQ {x y:Nat} (h:∀ i,x.testBit i=y.testBit i):x=y:=Nat.eq_of_testBit_eq h
lemma nTO {x y i:Nat}:(x|||y).testBit i=(x.testBit i||y.testBit i):=by simp [Nat.testBit_or]
lemma nTA {x y i:Nat}:(x&&&y).testBit i=(x.testBit i&&y.testBit i):=by simp [Nat.testBit_and]
lemma nTX {x y i:Nat}:(x^^^y).testBit i=(x.testBit i ^^ y.testBit i):=by simp [Nat.testBit_xor]
lemma nTS {x k i:Nat}:(x >>> k).testBit i=x.testBit (k+i):=by simp [Nat.testBit_shiftRight]
lemma nLO {x y:Nat}:Nat.lor x y=x|||y:=Nat.lor_eq
lemma nLA {x y:Nat}:Nat.land x y=x&&&y:=Nat.land_eq
lemma nXO {x y:Nat}:Nat.xor x y=x^^^y:=Nat.xor_eq
lemma nZT {i:Nat}:(0:Nat).testBit i=false:=Nat.zero_testBit i
lemma fUN {α:Type _} [DecidableEq α] {β: α->Sort _} {f:∀ a,β a} {a b: α} {v: β a} (h:b≠a):Function.update f a v b=f b:=Function.update_of_ne h v f
lemma fUS {α:Type _} [DecidableEq α] {β: α->Sort _} {f:∀ a,β a} {a: α} {v: β a}:Function.update f a v a=v:=Function.update_self a v f
lemma lMA {α β:Type _} {f: α->β} {l1 l2:Ls α}:(l1++l2).map f=l1.map f++l2.map f:=List.map_append
lemma lLM {α β:Type _} (f: α->β) {l:Ls α}:(l.map f).length=l.length:=List.length_map f
lemma lRR {α:Type _} {l:Ls α}:l.reverse.reverse=l:=List.reverse_reverse l
lemma lANil {α:Type _} {l:Ls α}:l++[]=l:=List.append_nil l
lemma lCA {α:Type _} {a: α} {l1 l2:Ls α}:(a::l1)++l2=a::(l1++l2):=List.cons_append
lemma lPM {α:Type _} {a: α} {l₁ l₂:Ls α}:(l₁++a::l₂).Perm (a::(l₁++l₂)):=List.perm_middle
lemma nAC (a b:Nat):a+b=b+a:=Nat.add_comm a b
lemma nAA (a b d:Nat):a+b+d=a+(b+d):=Nat.add_assoc a b d
lemma nAZ {a:Nat}:a+0=a:=Nat.add_zero a
lemma nZL (a:Nat): 0<=a:=Nat.zero_le a
lemma bOS {a:Bl}:(a||a)=a:=Bool.or_self a
lemma bOTR {a:Bl}:(a||true)=true:=Bool.or_true a
lemma bTOR {a:Bl}:(true||a)=true:=Bool.true_or a
lemma bATR {a:Bl}:(a&&true)=a:=Bool.and_true a
lemma bBT {a:Bl}:(a ^^ true)=!a:=Bool.bne_true a
lemma n2P (n:Nat): 0 < 2 ^ n:=Nat.two_pow_pos n
lemma lMMp {α β γ:Type _} {g: β->γ} {f: α->β} {l:Ls α}:(l.map f).map g=l.map (g ∘ f):=List.map_map
lemma fCD {α β γ:Type _} (f: β->γ) (g: α->β):f ∘ g=fun x => f (g x):=Function.comp_def f g
lemma lPR {α:Type _} (l:Ls α):l.Perm l:=List.Perm.refl l
lemma lGD {α:Type _} (l:Ls α) (d: α) {i:Nat} (h:l.length<=i):l.getD i d=d:=List.getD_eq_default l d h
lemma lPC {α:Type _} (x: α) {l1 l2:Ls α} (h:l1.Perm l2):(x::l1).Perm (x::l2):=List.Perm.cons x h
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev BFn (n: ℕ):=(Fi n->Bl)->Bl
def q3 (gs:Ls Gate) (w:Ls Bl):Ls Bl:=
 gs.foldl (fun w g => w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) w
lemma zd (gs gs':Ls Gate) (w:Ls Bl):
   q3 (gs++gs') w=q3 gs' (q3 gs w):=by
 simp [q3,List.foldl_append]
lemma y1 (gs:Ls Gate):∀ w:Ls Bl,
   ∃ t:Ls Bl,q3 gs w=w++t/\t.length=gs.length:=by
 induction gs with
 | nil => intro w;exact ⟨[],by simp [q3],rfl⟩
 | cons g gs ih =>
   intro w
   obtain ⟨t,ht,hl⟩:=ih (w++[g.op.eval (g.inputs.map fun i => w.getD i false)])
   refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false)::t,?_,by simp [hl]⟩
   have:q3 (g::gs) w
       = q3 gs (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]):=rfl
   rw [this,ht];simp
lemma qu (gs:Ls Gate) (w:Ls Bl):
   (q3 gs w).length=w.length+gs.length:=by
 obtain ⟨t,ht,hl⟩:=y1 gs w
 rw [ht];simp [hl]
lemma ve (gs:Ls Gate) (w:Ls Bl) (i: ℕ) (h:i < w.length):
   (q3 gs w).getD i false=w.getD i false:=by
 obtain ⟨t,ht,_⟩:=y1 gs w
 rw [ht,List.getD_append _ _ _ _ h]
def Ok (g:Gate):Prop:=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma q8 {α:Type} (L:Ls α) (S d: α) (j: ℕ) (h:j≠L.length):
   (L++[S]).getD j d=L.getD j d:=by
 by_cases hj:j < L.length
 . exact List.getD_append _ _ _ _ hj
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by omega)]
lemma z0 {α:Type} (L:Ls α) (S d: α):(L++[S]).getD L.length d=S:=by
 simp
lemma z2 {α:Type} (L:Ls α) (S d: α) (k: ℕ) (h:L.length=k):
   (L++[S]).getD k d=S:=by
 subst h;simp
def yb {n: ℕ} (L:Ls (Finset (Fi n))) (g:Gate):Finset (Fi n):=
 (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅
lemma q71 {n: ℕ} (l:Ls ℕ) (F: ℕ->Finset (Fi n)) (i:Fi n):
   i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l,i ∈ F a:=by
 induction l with
 | nil => simp
 | cons b l ih => simp [ih]
lemma kf {n: ℕ} (L:Ls (Finset (Fi n))) (g:Gate) (i:Fi n):
   i ∈ yb L g ↔ ∃ a ∈ g.inputs,i ∈ L.getD a ∅:=
 q71 _ _ _
def zb {n: ℕ} (gs:Ls Gate) (L:Ls (Finset (Fi n))):Ls (Finset (Fi n)):=
 gs.foldl (fun L g => L++[yb L g]) L
def qr (n: ℕ):Ls (Finset (Fi n)):=List.ofFn fun i:Fi n => {i}
def q207 {n: ℕ} (x y:Fi n->Bl) (L:Ls (Finset (Fi n))) (w w':Ls Bl):Prop:=
 L.length=w.length/\w.length=w'.length /\
   ∀ j: ℕ,(∀ i ∈ L.getD j ∅,x i=y i)->w.getD j false=w'.getD j false
lemma k6 {n: ℕ} (x y:Fi n->Bl) (gs:Ls Gate):
   ∀ (L:Ls (Finset (Fi n))) (w w':Ls Bl),q207 x y L w w' ->
     q207 x y (zb gs L) (q3 gs w) (q3 gs w'):=by
 induction gs with
 | nil => intro L w w' h;exact h
 | cons g gs ih =>
   intro L w w' h
   obtain ⟨h1,h2,h3⟩:=h
   apply ih (L++[yb L g])
     (w++[g.op.eval (g.inputs.map fun i => w.getD i false)])
     (w'++[g.op.eval (g.inputs.map fun i => w'.getD i false)])
   refine ⟨by simp [h1],by simp [h2],?_⟩
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0] at hj
     rw [h1,z0,h2,z0]
     congr 1
     apply List.map_congr_left
     intro a ha
     exact h3 a (fun i hi => hj i ((kf L g i).2 ⟨a,ha,hi⟩))
   . rw [q8 _ _ _ _ hjl] at hj
     rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
     exact h3 j hj
lemma j4 {n: ℕ} (x y:Fi n->Bl):
   q207 x y (qr n) (List.ofFn x) (List.ofFn y):=by
 refine ⟨by simp [qr],by simp,?_⟩
 intro j hj
 by_cases hjn:j < n
 . have hx:x ⟨j,hjn⟩=y ⟨j,hjn⟩:=hj _ (by simp [qr,hjn])
   simp [hjn,hx]
 . rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
def Cnt {n: ℕ} (t: ℕ) (L:Ls (Finset (Fi n))):Prop:=
 ∀ W:Finset ℕ,(W.biUnion fun j => L.getD j ∅).card<=t+W.card
lemma q166 {n: ℕ}:Cnt 0 (qr n):=by
 intro W
 refine le_trans Finset.card_biUnion_le ?_
 rw [zero_add,Finset.card_eq_sum_ones]
 apply Finset.sum_le_sum
 intro j _
 by_cases hjn:j < n
 . simp [qr,hjn]
 . rw [lGD _ _ (by simp [qr];omega)];simp
lemma q194 {n: ℕ} (t: ℕ) (L:Ls (Finset (Fi n))) (g:Gate) (hg:g.inputs.length<=2)
   (h:Cnt t L):Cnt (t+1) (L++[yb L g]):=by
 intro W
 by_cases hW:L.length ∈ W
 . have hsub:(W.biUnion fun j => (L++[yb L g]).getD j ∅)
       ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅):=by
     intro i hi
     rw [Finset.mem_biUnion] at hi ⊢
     obtain ⟨j,hjW,hij⟩:=hi
     by_cases hjl:j=L.length
     . subst hjl
       rw [z0] at hij
       obtain ⟨a,ha,hia⟩:=(kf L g i).1 hij
       exact ⟨a,Finset.mem_union_right _ (List.mem_toFinset.2 ha),hia⟩
     . rw [q8 _ _ _ _ hjl] at hij
       exact ⟨j,Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl,hjW⟩),hij⟩
   have hc1:(W.erase L.length ∪ g.inputs.toFinset).card<=(W.card - 1)+2:=by
     refine le_trans (Finset.card_union_le _ _) ?_
     rw [Finset.card_erase_of_mem hW]
     exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
   have hWpos: 1<=W.card:=Finset.card_pos.2 ⟨_,hW⟩
   have:=h (W.erase L.length ∪ g.inputs.toFinset)
   have:=Finset.card_le_card hsub
   omega
 . have heq:(W.biUnion fun j => (L++[yb L g]).getD j ∅)
       = (W.biUnion fun j => L.getD j ∅):=by
     apply Finset.biUnion_congr rfl
     intro j hj
     exact q8 _ _ _ _ (fun e => hW (e ▸ hj))
   rw [heq]
   have:=h W
   omega
lemma q118 {n: ℕ} (gs:Ls Gate):∀ (t: ℕ) (L:Ls (Finset (Fi n))),
   (∀ g ∈ gs,Ok g)->Cnt t L->Cnt (t+gs.length) (zb gs L):=by
 induction gs with
 | nil => intro t L _ h;exact h
 | cons g gs ih =>
   intro t L hok h
   have:=ih (t+1) (L++[yb L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
     (q194 t L g (hok g List.mem_cons_self).2 h)
   rw [lLC,show t+(gs.length+1)=t+1+gs.length by omega]
   exact this
lemma q117 (n: ℕ) (f:(Fi n->Bl)->Bl) (T:Finset (Fi n))
   (hdep:∀ i ∈ T,∃ x:Fi n->Bl,f (Function.update x i (!x i))≠f x)
   (s: ℕ) (h:HCsz n f s):T.card<=s+1:=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have hsz':C.gates.length<=s:=hsz
 set S:=(zb C.gates (qr n)).getD C.output ∅ with hS
 have hall:T ⊆ S:=by
   intro i hiT
   by_contra hi
   obtain ⟨x,hx⟩:=hdep i hiT
   apply hx
   have hag:=(k6 (Function.update x i (!x i)) x C.gates _ _ _
     (j4 _ _)).2.2 C.output (by
       intro k hk
       have:k≠i:=fun e => hi (e ▸ hk)
       simp [fUN this])
   rw [← hev,← hev]
   exact hag
 have hc:=q118 C.gates 0 (qr n) ok q166 {C.output}
 simp only [Finset.singleton_biUnion,Finset.card_singleton,zero_add] at hc
 rw [← hS] at hc
 have:=Finset.card_le_card hall
 omega
def vg (g:Gate):Gate:=
 match g.op with
 | GateOp.not => ⟨GateOp.not,g.inputs.take 1⟩
 | _ => g
lemma q107 (g:Gate) (F: ℕ->Bl):
   (vg g).op.eval ((vg g).inputs.map F)=g.op.eval (g.inputs.map F):=by
 obtain ⟨op,inputs⟩:=g
 cases op <;> simp only [vg]
 cases inputs <;> simp [GateOp.eval]
def NOk (g:Gate):Prop:=Ok g/\(g.op=GateOp.not->g.inputs.length<=1)
lemma q45 (g:Gate) (h:Ok g):NOk (vg g):=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=h
 rcases hop with h | h | h
 . have:op=GateOp.and:=h
   subst this;exact ⟨⟨Or.inl rfl,hlen⟩,by simp [vg]⟩
 . have:op=GateOp.or:=h
   subst this;exact ⟨⟨Or.inr (Or.inl rfl),hlen⟩,by simp [vg]⟩
 . have:op=GateOp.not:=h
   subst this
   refine ⟨⟨Or.inr (Or.inr rfl),?_⟩,fun _ => ?_⟩ <;> simp [vg] <;> omega
lemma jd (gs:Ls Gate):∀ w:Ls Bl,
   q3 (gs.map vg) w=q3 gs w:=by
 induction gs with
 | nil => intro w;rfl
 | cons g gs ih =>
   intro w
   have s1:q3 ((g::gs).map vg) w=q3 (gs.map vg)
       (w++[(vg g).op.eval ((vg g).inputs.map fun i => w.getD i false)]):=rfl
   have s2:q3 (g::gs) w
       = q3 gs (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]):=rfl
   rw [s1,s2,q107,ih]
abbrev Stat:=Sum Bl ℕ
def ze (w:Ls Bl):Stat->Bl
 | Sum.inl c => c
 | Sum.inr j => w.getD j false
def qn (m: ℕ):Stat->Prop
 | Sum.inl _ => True
 | Sum.inr j => j < m
def wr (m: ℕ):Ls Stat->Option Gate × Stat
 | [] => (none,Sum.inl true)
 | Sum.inl c::_ => (none,Sum.inl (!c))
 | Sum.inr j::_ => (some ⟨GateOp.not,[j]⟩,Sum.inr m)
def ko (m: ℕ):Ls Stat->Option Gate × Stat
 | [] => (none,Sum.inl true)
 | [Sum.inl c] => (none,Sum.inl c)
 | [Sum.inr j] => (none,Sum.inr j)
 | [Sum.inl c,Sum.inl d] => (none,Sum.inl (c&&d))
 | [Sum.inl c,Sum.inr j] => (none,bif c then Sum.inr j else Sum.inl false)
 | [Sum.inr j,Sum.inl c] => (none,bif c then Sum.inr j else Sum.inl false)
 | [Sum.inr j,Sum.inr k] => (some ⟨GateOp.and,[j,k]⟩,Sum.inr m)
 | _ => (none,Sum.inl false)
def ji (m: ℕ):Ls Stat->Option Gate × Stat
 | [] => (none,Sum.inl false)
 | [Sum.inl c] => (none,Sum.inl c)
 | [Sum.inr j] => (none,Sum.inr j)
 | [Sum.inl c,Sum.inl d] => (none,Sum.inl (c||d))
 | [Sum.inl c,Sum.inr j] => (none,bif c then Sum.inl true else Sum.inr j)
 | [Sum.inr j,Sum.inl c] => (none,bif c then Sum.inl true else Sum.inr j)
 | [Sum.inr j,Sum.inr k] => (some ⟨GateOp.or,[j,k]⟩,Sum.inr m)
 | _ => (none,Sum.inl false)
def qg (op:GateOp) (m: ℕ) (ins:Ls Stat):Option Gate × Stat:=
 match op with
 | GateOp.and => ko m ins
 | GateOp.or => ji m ins
 | GateOp.not => wr m ins
 | _ => (none,Sum.inl false)
def q161 (m: ℕ) (g:Gate):Prop:=
 (g.op=GateOp.not/\∃ j,j < m/\g.inputs=[j]) \/
 ((g.op=GateOp.and\/g.op=GateOp.or)/\∃ j k,j < m/\k < m/\g.inputs=[j,k])
lemma j2 {m: ℕ} {g:Gate} (h:q161 m g):∀ a ∈ g.inputs,a < m:=by
 rcases h with ⟨_,j,hj,hin⟩ | ⟨_,j,k,hj,hk,hin⟩
 . intro a ha;simp [hin] at ha;omega
 . intro a ha;simp [hin] at ha;rcases ha with rfl | rfl <;> omega
def yq (n: ℕ) (gs:Ls Gate):Prop:=
 ∀ p g,gs[p]?=some g->q161 (n+p) g
lemma q151 (op:GateOp) (m: ℕ) (ins:Ls Stat):
   ∀ g ∈ (qg op m ins).1,Ok g:=by
 intro g hg
 cases op <;> simp only [qg] at hg
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp [ko] at hg <;> (subst hg;simp [Ok])
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp [ji] at hg <;> (subst hg;simp [Ok])
 . rcases ins with _ | ⟨a,l⟩ <;> (try cases a) <;>
     simp [wr] at hg <;> (subst hg;simp [Ok])
 . simp at hg
 . simp at hg
lemma q80 (op:GateOp) (m: ℕ) (ins:Ls Stat)
   (hv:∀ s ∈ ins,qn m s):
   ∀ g ∈ (qg op m ins).1,q161 m g:=by
 intro g hg
 cases op <;> simp only [qg] at hg
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp [ko] at hg
   subst hg
   exact Or.inr ⟨Or.inl rfl,_,_,hv (Sum.inr _) (by simp),hv (Sum.inr _) (by simp),rfl⟩
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp [ji] at hg
   subst hg
   exact Or.inr ⟨Or.inr rfl,_,_,hv (Sum.inr _) (by simp),hv (Sum.inr _) (by simp),rfl⟩
 . rcases ins with _ | ⟨a,l⟩ <;> (try cases a) <;> simp [wr] at hg
   subst hg
   exact Or.inl ⟨rfl,_,hv (Sum.inr _) (by simp),rfl⟩
 . simp at hg
 . simp at hg
lemma jh (op:GateOp) (m: ℕ) (ins:Ls Stat)
   (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not) (hlen:ins.length<=2)
   (hnot:op=GateOp.not->ins.length<=1) (hc:∃ c,Sum.inl c ∈ ins):
   (qg op m ins).1=none:=by
 obtain ⟨c,hc⟩:=hc
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [qg,ko]
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
     simp_all [qg,ji]
 . have:=hnot rfl
   rcases ins with _ | ⟨a,_ | ⟨b,l⟩⟩ <;> (try cases a) <;> simp_all [qg,wr]
lemma kn (op:GateOp) (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not)
   (w:Ls Bl) (ins:Ls Stat) (hlen:ins.length<=2)
   (hv:∀ s ∈ ins,qn w.length s):
   qn (w.length+(qg op w.length ins).1.toList.length) (qg op w.length ins).2 /\
   ze (q3 (qg op w.length ins).1.toList w) (qg op w.length ins).2
     = op.eval (ins.map (ze w)):=by
 rcases hop with rfl | rfl | rfl
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ko,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . cases a <;> cases b <;> (try rename_i c e;cases c) <;> (try cases e) <;>
       simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . simp at hlen
 . rcases ins with _ | ⟨a,_ | ⟨b,_ | ⟨d,l⟩⟩⟩
   . simp [qg,ji,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . cases a <;> cases b <;> (try rename_i c e;cases c) <;> (try cases e) <;>
       simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . simp at hlen
 . rcases ins with _ | ⟨a,l⟩
   . simp [qg,wr,qn,ze,GateOp.eval]
   . cases a <;> simp_all [qg,wr,qn,ze,GateOp.eval,q3]
def qa (n: ℕ) (acc:Ls Stat × Ls Gate) (g:Gate):Ls Stat × Ls Gate:=
 (acc.1++[(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
   acc.2++(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)
def elim (n: ℕ) (gs:Ls Gate) (acc:Ls Stat × Ls Gate):Ls Stat × Ls Gate:=
 gs.foldl (qa n) acc
lemma k4 (n: ℕ) (g:Gate) (gs:Ls Gate) (acc:Ls Stat × Ls Gate):
   elim n (g::gs) acc=elim n gs (qa n acc g):=rfl
lemma jz (n: ℕ) (pre post:Ls Gate) (acc:Ls Stat × Ls Gate):
   elim n (pre++post) acc=elim n post (elim n pre acc):=by
 simp [elim,List.foldl_append]
lemma q50 (n: ℕ) (gs:Ls Gate):∀ acc:Ls Stat × Ls Gate,
   (elim n gs acc).1.length=acc.1.length+gs.length:=by
 induction gs with
 | nil => intro acc;rfl
 | cons g gs ih =>
   intro acc
   rw [k4,ih]
   simp only [qa,lLA,lLC,List.length_nil]
   omega
lemma wy (n k: ℕ) (d:Stat) (gs:Ls Gate):∀ acc:Ls Stat × Ls Gate,
   k < acc.1.length->(elim n gs acc).1.getD k d=acc.1.getD k d:=by
 induction gs with
 | nil => intro acc _;rfl
 | cons g gs ih =>
   intro acc hk
   rw [k4,ih (qa n acc g) (by simp [qa];omega)]
   exact q8 _ _ _ _ (by omega)
lemma y2 {α:Type} (o:Option α):o.toList.length<=1:=by
 cases o <;> simp
lemma q156 (n: ℕ) (gs:Ls Gate):∀ acc:Ls Stat × Ls Gate,
   (∀ g ∈ acc.2,Ok g)->∀ g ∈ (elim n gs acc).2,Ok g:=by
 induction gs with
 | nil => intro acc h;exact h
 | cons g gs ih =>
   intro acc h
   apply ih (qa n acc g)
   intro g' hg'
   rcases List.mem_append.1 hg' with h1 | h1
   . exact h g' h1
   . exact q151 _ _ _ g' (by simpa using h1)
lemma q29 (n: ℕ) (gs:Ls Gate):∀ acc:Ls Stat × Ls Gate,
   (elim n gs acc).2.length<=acc.2.length+gs.length:=by
 induction gs with
 | nil => intro acc;simp [elim]
 | cons g gs ih =>
   intro acc
   have h1:=ih (qa n acc g)
   have h2:(qa n acc g).2.length<=acc.2.length+1:=by
     simp only [qa,lLA]
     have:=y2 (qg g.op (n+acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
     omega
   rw [k4,lLC];omega
lemma zt (n k: ℕ) (gs:Ls Gate):∀ acc:Ls Stat × Ls Gate,
   (∀ g ∈ gs,NOk g)->k < acc.1.length->(∃ c,acc.1.getD k (Sum.inl false)=Sum.inl c) ->
   (∃ g ∈ gs,k ∈ g.inputs)->(elim n gs acc).2.length+1<=acc.2.length+gs.length:=by
 induction gs with
 | nil => intro acc _ _ _ h;obtain ⟨g,hg,_⟩:=h;simp at hg
 | cons g gs ih =>
   intro acc hok hk hc hex
   rw [k4,lLC]
   by_cases hkg:k ∈ g.inputs
   . obtain ⟨c,hc⟩:=hc
     have hnok:=hok g List.mem_cons_self
     have hnone:(qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1=none:=by
       apply jh
       . exact hnok.1.1
       . simpa using hnok.1.2
       . intro h;simpa using hnok.2 h
       . exact ⟨c,List.mem_map.2 ⟨k,hkg,hc⟩⟩
     have h2:(qa n acc g).2.length=acc.2.length:=by
       show (acc.2++(qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length=_
       rw [hnone];simp
     have:=q29 n gs (qa n acc g)
     omega
   . have hex':∃ g' ∈ gs,k ∈ g'.inputs:=by
       obtain ⟨g',hg',hk'⟩:=hex
       rcases List.mem_cons.1 hg' with rfl | h
       . exact absurd hk' hkg
       . exact ⟨g',h,hk'⟩
     have h1:=ih (qa n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
       (by simp [qa];omega)
       (by
         obtain ⟨c,hc⟩:=hc
         refine ⟨c,?_⟩
         simp only [qa]
         rw [q8 _ _ _ _ (by omega)];exact hc)
       hex'
     have h2:(qa n acc g).2.length<=acc.2.length+1:=by
       simp only [qa,lLA]
       have:=y2 (qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
       omega
     omega
lemma km {m m': ℕ} (h:m<=m'):∀ s:Stat,qn m s->qn m' s
 | Sum.inl _,_ => trivial
 | Sum.inr _,hj => lt_of_lt_of_le hj h
lemma jg (w t:Ls Bl):∀ s:Stat,qn w.length s ->
   ze (w++t) s=ze w s
 | Sum.inl _,_ => rfl
 | Sum.inr _,hj => List.getD_append _ _ _ _ hj
def Inv (n: ℕ) (y:Ls Bl) (w:Ls Bl) (acc:Ls Stat × Ls Gate):Prop:=
 acc.1.length=w.length/\∀ i: ℕ,
   qn (n+acc.2.length) (acc.1.getD i (Sum.inl false)) /\
   ze (q3 acc.2 y) (acc.1.getD i (Sum.inl false))=w.getD i false
lemma j7 (n: ℕ) (y:Ls Bl) (hy:y.length=n) (gs:Ls Gate):
   ∀ (w:Ls Bl) (acc:Ls Stat × Ls Gate),(∀ g ∈ gs,Ok g)->Inv n y w acc ->
     Inv n y (q3 gs w) (elim n gs acc):=by
 induction gs with
 | nil => intro w acc _ h;exact h
 | cons g gs ih =>
   intro w acc hok h
   apply ih (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) (qa n acc g)
     (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
   obtain ⟨hl,hi⟩:=h
   set w':=q3 acc.2 y with hw'
   have lw':w'.length=n+acc.2.length:=by rw [hw',qu,hy]
   set ins:=g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
   have hgok:=hok g List.mem_cons_self
   have hs:=kn g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
     (by
       intro s hs
       obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
       rw [lw'];exact (hi a).1)
   rw [lw'] at hs
   set r:=qg g.op (n+acc.2.length) ins with hr
   have hvals:ins.map (ze w')=g.inputs.map fun i => w.getD i false:=by
     rw [hins,lMMp]
     apply List.map_congr_left
     intro a _
     exact (hi a).2
   have hnew:q3 (acc.2++r.1.toList) y=q3 r.1.toList w':=by
     rw [zd]
   obtain ⟨t,ht,_⟩:=y1 r.1.toList w'
   refine ⟨by simp [qa,hl],?_⟩
   intro i
   show qn (n+(acc.2++r.1.toList).length) ((acc.1++[r.2]).getD i (Sum.inl false)) /\
     ze (q3 (acc.2++r.1.toList) y) ((acc.1++[r.2]).getD i (Sum.inl false))=_
   rw [hnew,lLA,← nAA]
   by_cases hil:i=acc.1.length
   . subst hil
     rw [z0,hl,z0]
     exact ⟨hs.1,by rw [hs.2,hvals]⟩
   . rw [q8 _ _ _ _ hil,q8 _ _ _ _ (by omega)]
     refine ⟨km (by omega) _ (hi i).1,?_⟩
     rw [ht,jg _ _ _ (by rw [lw'];exact (hi i).1)]
     exact (hi i).2
lemma q100 (n: ℕ) (gs:Ls Gate):∀ acc:Ls Stat × Ls Gate,
   (∀ g ∈ gs,Ok g)->(∀ i,qn (n+acc.2.length) (acc.1.getD i (Sum.inl false))) ->
   yq n acc.2->yq n (elim n gs acc).2:=by
 induction gs with
 | nil => intro acc _ _ hc;exact hc
 | cons g gs ih =>
   intro acc hok hv hc
   have hstep:=ih (qa n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
   apply hstep
   . intro i
     set ins:=g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
     have hgok:=hok g List.mem_cons_self
     have hs:=kn g.op hgok.1 (List.replicate (n+acc.2.length) false) ins
       (by simpa [hins] using hgok.2)
       (by
         intro s hs
         obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
         simpa using hv a)
     simp only [List.length_replicate] at hs
     show qn (n+(acc.2++_).length) ((acc.1++[_]).getD i (Sum.inl false))
     rw [lLA,← nAA]
     by_cases hil:i=acc.1.length
     . subst hil;rw [z0];exact hs.1
     . rw [q8 _ _ _ _ hil];exact km (by omega) _ (hv i)
   . intro p g' hp
     simp only [qa] at hp
     by_cases hlt:p < acc.2.length
     . rw [List.getElem?_append_left hlt] at hp
       exact hc p g' hp
     . rw [List.getElem?_append_right (by omega)] at hp
       set r:=qg g.op (n+acc.2.length)
         (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
       cases ho:r.1 with
       | none => simp [ho] at hp
       | some g0 =>
         rw [ho] at hp
         have hp0:p - acc.2.length=0:=by
           have:=(List.getElem?_eq_some_iff.1 hp).1
           simp at this;omega
         have hpeq:p=acc.2.length:=by omega
         rw [hp0] at hp
         simp at hp
         subst hp
         rw [hpeq]
         exact q80 g.op (n+acc.2.length) _ (by
           intro s hs
           obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
           exact hv a) g0 (by rw [← hr,ho];rfl)
def qd (n: ℕ) (b:Bl):Ls Stat:=
 List.ofFn (fun i:Fi n => Sum.inr (i: ℕ))++[Sum.inl b]
lemma kp (n: ℕ) (b:Bl):
   (qd n b).getD n (Sum.inl false)=Sum.inl b:=
 z2 _ _ _ _ (by simp)
lemma q159 (n: ℕ) (b:Bl) (y:Fi n->Bl):
   Inv n (List.ofFn y) (List.ofFn y++[b]) (qd n b,[]):=by
 refine ⟨by simp [qd],?_⟩
 intro i
 have l1:(List.ofFn (fun i:Fi n => (Sum.inr (i: ℕ):Stat))).length=n:=by simp
 have l2:(List.ofFn y).length=n:=by simp
 by_cases hin:i=n
 . subst hin
   simp only [qd]
   rw [z2 _ _ _ _ l1,z2 _ _ _ _ l2]
   exact ⟨trivial,rfl⟩
 . simp only [qd]
   rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
   by_cases hlt:i < n
   . simp [hlt,qn,ze,q3]
   . rw [lGD _ _ (by omega),lGD _ _ (by omega)]
     exact ⟨trivial,rfl⟩
lemma q134 (n: ℕ) (y:Fi n->Bl) (b:Bl):
   List.ofFn (Fin.snoc y b:Fi (n+1)->Bl)=List.ofFn y++[b]:=by
 rw [List.ofFn_succ']
 simp
lemma jr (n: ℕ) (gs:Ls Gate):∀ L:Ls (Finset (Fi (n+1))),
   (∀ g ∈ gs,n ∉ g.inputs)->(∀ j: ℕ,j≠n->Fin.last n ∉ L.getD j ∅) ->
   ∀ j: ℕ,j≠n->Fin.last n ∉ (zb gs L).getD j ∅:=by
 induction gs with
 | nil => intro L _ h;exact h
 | cons g gs ih =>
   intro L hno h
   apply ih (L++[yb L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0]
     intro hmem
     obtain ⟨a,ha,hia⟩:=(kf L g _).1 hmem
     exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
   . rw [q8 _ _ _ _ hjl];exact h j hj
lemma q74 (m j: ℕ) (h:j < m):
   (qr m).getD j ∅={⟨j,h⟩}:=by
 simp [qr,h]
lemma yi (n: ℕ):∀ j: ℕ,j≠n ->
   Fin.last n ∉ (qr (n+1)).getD j ∅:=by
 intro j hj
 by_cases hlt:j < n+1
 . have e:(qr (n+1)).getD j ∅={⟨j,hlt⟩}:=q74 (n+1) j hlt
   rw [e,Finset.mem_singleton]
   intro e'
   exact hj (by have:=congrArg Fin.val e';simpa using this.symm)
 . rw [lGD _ _ (by simp [qr];omega)];simp
lemma q115 (n: ℕ) (f:(Fi (n+1)->Bl)->Bl) (b:Bl) (s: ℕ)
   (hdep:∃ x:Fi (n+1)->Bl,f (Function.update x (Fin.last n) (!x (Fin.last n)))≠f x)
   (hnc:∃ y y':Fi n->Bl,f (Fin.snoc y b)≠f (Fin.snoc y' b))
   (h:HCsz (n+1) f s):
   ∃ s',s'+1<=s/\HCsz n (fun y:Fi n->Bl => f (Fin.snoc y b)) s':=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have hsz':C.gates.length<=s:=hsz
 set gs:=C.gates.map vg with hgs
 have hnok:∀ g ∈ gs,NOk g:=by
   intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact q45 g0 (ok g0 hg0)
 have hevg:∀ x:Fi (n+1)->Bl,(q3 gs (List.ofFn x)).getD C.output false=f x:=by
   intro x
   rw [hgs,jd,← hev x];rfl
 set acc:=elim n gs (qd n b,[]) with hacc
 have hinv:∀ y:Fi n->Bl,
     Inv n (List.ofFn y) (q3 gs (List.ofFn (Fin.snoc y b:Fi (n+1)->Bl))) acc:=by
   intro y
   rw [q134]
   exact j7 n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (q159 n b y)
 have hval:∀ y:Fi n->Bl,
     ze (q3 acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
       = f (Fin.snoc y b):=by
   intro y
   rw [((hinv y).2 C.output).2,hevg]
 cases hst:acc.1.getD C.output (Sum.inl false) with
 | inl c =>
   exfalso
   obtain ⟨y,y',hne⟩:=hnc
   apply hne
   rw [← hval y,← hval y',hst];rfl
 | inr j =>
   have hlen:acc.2.length+1<=s:=by
     by_cases hread:∃ g ∈ gs,n ∈ g.inputs
     . have:=zt n n gs (qd n b,[]) hnok (by simp [qd])
         ⟨b,z2 _ _ _ _ (by simp)⟩ hread
       rw [← hacc] at this
       have hl:gs.length=C.gates.length:=by simp [hgs]
       simp only [List.length_nil,zero_add] at this
       omega
     . exfalso
       push Not at hread
       have hout:C.output≠n:=by
         intro e
         rw [e,hacc,wy n n _ gs _ (by simp [qd])] at hst
         have hb:(qd n b).getD n (Sum.inl false)=Sum.inl b:=
           z2 _ _ _ _ (by simp)
         rw [show ((qd n b,([]:Ls Gate))).1=qd n b from rfl,hb] at hst
         cases hst
       obtain ⟨x,hx⟩:=hdep
       apply hx
       have hns:=jr n gs (qr (n+1)) hread (yi n) C.output hout
       have hag:=(k6 (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
         (j4 _ _)).2.2 C.output (by
           intro k hk
           have:k≠Fin.last n:=fun e => hns (e ▸ hk)
           simp [fUN this])
       rw [← hevg,← hevg]
       exact hag
   refine ⟨acc.2.length,hlen,⟨acc.2,j⟩,q156 n gs _ (by simp),le_refl _,?_⟩
   intro y
   have:=hval y
   rw [hst] at this
   exact this
lemma q79 (op:GateOp) (m: ℕ) (ins:Ls Stat)
   (hop:op=GateOp.and\/op=GateOp.or\/op=GateOp.not) (hlen:ins.length<=2)
   (hnot:op=GateOp.not->ins.length<=1) (b:Bl)
   (hand:op=GateOp.and->b=false) (hor:op=GateOp.or->b=true)
   (hc:Sum.inl b ∈ ins):∃ c,(qg op m ins).2=Sum.inl c:=by
 rcases hop with rfl | rfl | rfl
 . have:=hand rfl
   subst this
   rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
     simp_all [qg,ko]
 . have:=hor rfl
   subst this
   rcases ins with _ | ⟨a,_ | ⟨d,_ | ⟨e,l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
     simp_all [qg,ji]
 . have:=hnot rfl
   rcases ins with _ | ⟨a,_ | ⟨d,l⟩⟩ <;> (try cases a) <;> simp_all [qg,wr]
lemma vs (n: ℕ) (acc:Ls Stat × Ls Gate) (g:Gate) (hg:NOk g) (k: ℕ)
   (hk:k ∈ g.inputs) (c:Bl) (hc:acc.1.getD k (Sum.inl false)=Sum.inl c):
   (qa n acc g).2.length=acc.2.length:=by
 have hnone:(qg g.op (n+acc.2.length)
     (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1=none:=by
   apply jh
   . exact hg.1.1
   . simpa using hg.1.2
   . intro h;simpa using hg.2 h
   . exact ⟨c,List.mem_map.2 ⟨k,hk,hc⟩⟩
 show (acc.2++(qg g.op (n+acc.2.length)
   (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length=_
 rw [hnone];simp
def wl (g:Gate):Bl:=
 match g.op with
 | GateOp.or => true
 | _ => false
lemma q90 (n: ℕ) (acc:Ls Stat × Ls Gate) (g:Gate) (hg:NOk g) (k: ℕ)
   (hk:k ∈ g.inputs) (hc:acc.1.getD k (Sum.inl false)=Sum.inl (wl g)):
   ∃ c,(qa n acc g).1.getD acc.1.length (Sum.inl false)=Sum.inl c:=by
 have e:(qa n acc g).1.getD acc.1.length (Sum.inl false)
     = (qg g.op (n+acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2:=z0 _ _ _
 rw [e]
 apply q79 _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h => by simpa using hg.2 h)
   (wl g)
 . intro h;simp [wl,h]
 . intro h;simp [wl,h]
 . exact List.mem_map.2 ⟨k,hk,hc⟩
lemma q53 {n: ℕ} (pre post:Ls Gate) (L:Ls (Finset (Fi n))):
   zb (pre++post) L=zb post (zb pre L):=by
 simp [zb,List.foldl_append]
lemma q54 {n: ℕ} (gs:Ls Gate):∀ L:Ls (Finset (Fi n)),
   (zb gs L).length=L.length+gs.length:=by
 induction gs with
 | nil => intro L;rfl
 | cons g gs ih =>
   intro L
   have h:zb (g::gs) L=zb gs (L++[yb L g]):=rfl
   rw [h,ih]
   simp only [lLA,lLC,List.length_nil]
   omega
lemma q124 (n: ℕ) (D: ℕ->Prop) (gs:Ls Gate):
   ∀ L:Ls (Finset (Fi (n+1))),
   (∀ g ∈ gs,∀ a ∈ g.inputs,¬ D a)->(∀ j: ℕ,¬ D j->Fin.last n ∉ L.getD j ∅) ->
   ∀ j: ℕ,¬ D j->Fin.last n ∉ (zb gs L).getD j ∅:=by
 induction gs with
 | nil => intro L _ h;exact h
 | cons g gs ih =>
   intro L hno h
   apply ih (L++[yb L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
   intro j hj
   by_cases hjl:j=L.length
   . subst hjl
     rw [z0]
     intro hmem
     obtain ⟨a,ha,hia⟩:=(kf L g _).1 hmem
     exact h a (hno g List.mem_cons_self a ha) hia
   . rw [q8 _ _ _ _ hjl];exact h j hj
lemma q173 (n: ℕ) (gs:Ls Gate) (hnok:∀ g ∈ gs,NOk g) (o: ℕ)
   (hdep:Fin.last n ∈ (zb gs (qr (n+1))).getD o ∅)
   (hout:∀ b c,(elim n gs (qd n b,[])).1.getD o (Sum.inl false)≠Sum.inl c):
   ∃ b,(elim n gs (qd n b,[])).2.length+2<=gs.length:=by
 have hon:o≠n:=by
   intro e
   apply hout false false
   rw [e,wy n n _ gs _ (by simp [qd])]
   exact kp n false
 by_cases hread:∃ g ∈ gs,n ∈ g.inputs
 swap
 . exfalso
   push Not at hread
   exact jr n gs (qr (n+1)) hread (yi n) o hon hdep
 obtain ⟨g,hg,hng⟩:=hread
 obtain ⟨pre,post,rfl⟩:=List.append_of_mem hg
 have hgn:NOk g:=hnok g hg
 have hpren:∀ g' ∈ pre,NOk g':=fun g' h => hnok g' (List.mem_append_left _ h)
 have hpostn:∀ g' ∈ post,NOk g':=
   fun g' h => hnok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
 have hsplit:∀ b,elim n (pre++g::post) (qd n b,[])
     = elim n post (qa n (elim n pre (qd n b,[])) g):=
   fun b => by rw [jz,k4]
 have hAn:∀ b,(elim n pre (qd n b,[])).1.getD n (Sum.inl false)=Sum.inl b:=by
   intro b
   rw [wy n n _ pre _ (by simp [qd])]
   exact kp n b
 have hAl:∀ b,(elim n pre (qd n b,[])).1.length=n+1+pre.length:=by
   intro b
   rw [q50]
   simp [qd]
 have hA2:∀ b,(elim n pre (qd n b,[])).2.length<=0+pre.length:=
   fun b => q29 n pre (qd n b,[])
 have hB2:=fun b => vs n (elim n pre (qd n b,[])) g hgn n hng b (hAn b)
 have hBl:∀ b,(qa n (elim n pre (qd n b,[])) g).1.length
     = n+1+pre.length+1:=by
   intro b
   simp [qa,hAl b]
 have hBn:∀ b,(qa n (elim n pre (qd n b,[])) g).1.getD n (Sum.inl false)
     = Sum.inl b:=by
   intro b
   show ((elim n pre (qd n b,[])).1++[_]).getD n _=_
   rw [q8 _ _ _ _ (by rw [hAl b];omega)]
   exact hAn b
 have hF:=fun b => q29 n post (qa n (elim n pre (qd n b,[])) g)
 have hlen:(pre++g::post).length=pre.length+post.length+1:=by
   simp only [lLA,lLC];omega
 by_cases h1:∃ g' ∈ pre,n ∈ g'.inputs
 . refine ⟨false,?_⟩
   have a1:(elim n pre (qd n false,[])).2.length+1<=0+pre.length:=
     zt n n pre (qd n false,[]) hpren (by simp [qd])
       ⟨false,kp n false⟩ h1
   have:=hF false
   have:=hB2 false
   rw [hsplit,hlen]
   omega
 by_cases h2:∃ g' ∈ post,n ∈ g'.inputs
 . refine ⟨false,?_⟩
   have a1:=zt n n post (qa n (elim n pre (qd n false,[])) g) hpostn
     (by rw [hBl];omega) ⟨false,hBn false⟩ h2
   have:=hA2 false
   have:=hB2 false
   rw [hsplit,hlen]
   omega
 obtain ⟨c,hc⟩:=q90 n (elim n pre (qd n (wl g),[])) g hgn n hng
   (hAn (wl g))
 rw [hAl (wl g)] at hc
 refine ⟨wl g,?_⟩
 by_cases h3:∃ g' ∈ post,(n+1+pre.length) ∈ g'.inputs
 . have a1:=zt n (n+1+pre.length) post
     (qa n (elim n pre (qd n (wl g),[])) g) hpostn
     (by rw [hBl];omega) ⟨c,hc⟩ h3
   have:=hA2 (wl g)
   have:=hB2 (wl g)
   rw [hsplit,hlen]
   omega
 . exfalso
   have hom:o≠n+1+pre.length:=by
     intro e
     apply hout (wl g) c
     rw [hsplit,e,wy n _ _ post _ (by rw [hBl];omega)]
     exact hc
   push Not at h1 h2 h3
   have hs:zb (pre++g::post) (qr (n+1))
       = zb post (zb pre (qr (n+1))
         ++ [yb (zb pre (qr (n+1))) g]):=by
     rw [q53];rfl
   rw [hs] at hdep
   have hL:=jr n pre (qr (n+1)) h1 (yi n)
   have hLl:(zb pre (qr (n+1))).length=n+1+pre.length:=by
     rw [q54]
     simp [qr]
   refine q124 n (fun j => j=n\/j=n+1+pre.length) post _ ?_ ?_ o
     (by simp [hon,hom]) hdep
   . intro g' hg' a ha hD
     rcases hD with rfl | rfl
     . exact h2 g' hg' ha
     . exact h3 g' hg' ha
   . intro j hj
     have hj':j≠n/\j≠n+1+pre.length:=by
       constructor
       . exact fun e => hj (Or.inl e)
       . exact fun e => hj (Or.inr e)
     rw [q8 _ _ _ _ (by rw [hLl];exact hj'.2)]
     exact hL j hj'.1
lemma q114 (n: ℕ) (f:(Fi (n+1)->Bl)->Bl) (s: ℕ)
   (hdep:∃ x:Fi (n+1)->Bl,f (Function.update x (Fin.last n) (!x (Fin.last n)))≠f x)
   (hnc:∀ b:Bl,∃ y y':Fi n->Bl,f (Fin.snoc y b)≠f (Fin.snoc y' b))
   (h:HCsz (n+1) f s):
   ∃ (b:Bl) (s': ℕ),s'+2<=s /\
     HCsz n (fun y:Fi n->Bl => f (Fin.snoc y b)) s':=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have hsz':C.gates.length<=s:=hsz
 set gs:=C.gates.map vg with hgs
 have hl:gs.length=C.gates.length:=by simp [hgs]
 have hnok:∀ g ∈ gs,NOk g:=by
   intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact q45 g0 (ok g0 hg0)
 have hevg:∀ x:Fi (n+1)->Bl,(q3 gs (List.ofFn x)).getD C.output false=f x:=by
   intro x
   rw [hgs,jd,← hev x];rfl
 have hinv:∀ (b:Bl) (y:Fi n->Bl),
     Inv n (List.ofFn y) (q3 gs (List.ofFn (Fin.snoc y b:Fi (n+1)->Bl)))
       (elim n gs (qd n b,[])):=by
   intro b y
   rw [q134]
   exact j7 n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (q159 n b y)
 have hval:∀ (b:Bl) (y:Fi n->Bl),
     ze (q3 (elim n gs (qd n b,[])).2 (List.ofFn y))
       ((elim n gs (qd n b,[])).1.getD C.output (Sum.inl false))=f (Fin.snoc y b):=by
   intro b y
   rw [((hinv b y).2 C.output).2,hevg]
 have hout:∀ b c,
     (elim n gs (qd n b,[])).1.getD C.output (Sum.inl false)≠Sum.inl c:=by
   intro b c hst
   obtain ⟨y,y',hne⟩:=hnc b
   apply hne
   rw [← hval b y,← hval b y',hst];rfl
 have hsupp:Fin.last n ∈ (zb gs (qr (n+1))).getD C.output ∅:=by
   by_contra hns
   obtain ⟨x,hx⟩:=hdep
   apply hx
   have hag:=(k6 (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
     (j4 _ _)).2.2 C.output (by
       intro k hk
       have:k≠Fin.last n:=fun e => hns (e ▸ hk)
       simp [fUN this])
   rw [← hevg,← hevg]
   exact hag
 obtain ⟨b,hb⟩:=q173 n gs hnok C.output hsupp hout
 cases hst:(elim n gs (qd n b,[])).1.getD C.output (Sum.inl false) with
 | inl c => exact absurd hst (hout b c)
 | inr j =>
   refine ⟨b,(elim n gs (qd n b,[])).2.length,by omega,
     ⟨(elim n gs (qd n b,[])).2,j⟩,q156 n gs _ (by simp),le_refl _,?_⟩
   intro y
   have:=hval b y
   rw [hst] at this
   exact this
def wmap (n m: ℕ) (π:Fi n->Fi m) (w: ℕ): ℕ:=
 if h:w < n then (π ⟨w,h⟩: ℕ) else w - n+m
def jt (n m: ℕ) (π:Fi n->Fi m) (g:Gate):Gate:=
 ⟨g.op,g.inputs.map (wmap n m π)⟩
def q174 (n m: ℕ) (π:Fi n->Fi m) (C:Circuit):Circuit:=
 ⟨C.gates.map (jt n m π),wmap n m π C.output⟩
def step (w:Ls Bl) (g:Gate):Ls Bl:=
 w++[g.op.eval (g.inputs.map fun i => w.getD i false)]
def Rel (n m: ℕ) (π:Fi n->Fi m) (W W':Ls Bl):Prop:=
 n<=W.length/\W'.length+n=W.length+m /\
   ∀ w: ℕ,W'.getD (wmap n m π w) false=W.getD w false
lemma q182 (n m: ℕ) (π:Fi n->Fi m) (W W':Ls Bl) (g:Gate)
   (h:Rel n m π W W'):Rel n m π (step W g) (step W' (jt n m π g)):=by
 obtain ⟨h1,h2,h3⟩:=h
 have hv:(jt n m π g).op.eval
     ((jt n m π g).inputs.map fun i => W'.getD i false)
     = g.op.eval (g.inputs.map fun i => W.getD i false):=by
   simp only [jt,lMMp]
   congr 1
   apply List.map_congr_left
   intro a _
   exact h3 a
 refine ⟨by simp [step];omega,by simp [step];omega,?_⟩
 intro w
 simp only [step,hv]
 rcases Nat.lt_trichotomy w W.length with hw | hw | hw
 . have hlt:wmap n m π w < W'.length:=by
     unfold wmap
     split
     . have:=(π ⟨w,by assumption⟩).2;omega
     . omega
   rw [List.getD_append _ _ _ _ hlt,List.getD_append _ _ _ _ hw]
   exact h3 w
 . have he:wmap n m π w=W'.length:=by
     unfold wmap
     split
     . omega
     . omega
   rw [he,hw,z0,z0]
 . have hge:W'.length+1<=wmap n m π w:=by
     unfold wmap
     split
     . omega
     . omega
   rw [lGD _ _ (by simp;omega),lGD _ _ (by simp;omega)]
lemma q184 (n m: ℕ) (π:Fi n->Fi m) (gs:Ls Gate):
   ∀ W W':Ls Bl,Rel n m π W W' ->
     Rel n m π (gs.foldl step W) ((gs.map (jt n m π)).foldl step W'):=by
 induction gs with
 | nil => intro W W' h;exact h
 | cons g gs ih =>
   intro W W' h
   exact ih _ _ (q182 n m π W W' g h)
lemma q183 (n m: ℕ) (π:Fi n->Fi m) (x:Fi m->Bl):
   Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x):=by
 refine ⟨by simp,by simp;omega,?_⟩
 intro w
 unfold wmap
 split
 . rename_i hw
   rw [List.getD_eq_getElem _ _ (by simp),List.getD_eq_getElem _ _ (by simpa using hw)]
   simp
 . rename_i hw
   rw [lGD _ _ (by simp),lGD _ _ (by simp;omega)]
lemma yn {n m: ℕ} (π:Fi n->Fi m) (h:(Fi n->Bl)->Bl) (s: ℕ)
   (hc:HCsz n h s):HCsz m (fun x => h (x ∘ π)) s:=by
 obtain ⟨C,ok,hsz,hev⟩:=hc
 refine ⟨q174 n m π C,?_,?_,?_⟩
 . intro g hg
   obtain ⟨g0,hg0,rfl⟩:=List.mem_map.1 hg
   exact ⟨(ok g0 hg0).1,by simpa [jt] using (ok g0 hg0).2⟩
 . simpa [q174,Circuit.size] using hsz
 . intro x
   show _=h (x ∘ π)
   rw [← hev (x ∘ π)]
   have:=(q184 n m π C.gates _ _ (q183 n m π x)).2.2 C.output
   exact this
lemma ks (n: ℕ) (p:Fi (n+1)) (x:Fi (n+1)->Bl) (b:Bl):
   (Fin.snoc (fun j:Fi n => x (Equiv.swap p (Fin.last n) j.castSucc)) b:
       Fi (n+1)->Bl) ∘ (Equiv.swap p (Fin.last n))
     = Function.update x p b:=by
 funext j
 simp only [Function.comp_apply]
 by_cases hj:j=p
 . subst hj
   rw [Equiv.swap_apply_left,Fin.snoc_last,fUS]
 . have hl:Equiv.swap p (Fin.last n) j≠Fin.last n:=by
     intro e
     apply hj
     have:=congrArg (Equiv.swap p (Fin.last n)) e
     rwa [Equiv.swap_apply_self,Equiv.swap_apply_right] at this
   obtain ⟨t,ht⟩:=Fin.exists_castSucc_eq.2 hl
   rw [← ht,Fin.snoc_castSucc,ht,Equiv.swap_apply_self,fUN hj]
lemma q70 (n: ℕ) (f:(Fi (n+1)->Bl)->Bl) (p:Fi (n+1)) (b:Bl) (s: ℕ)
   (hdep:∃ x:Fi (n+1)->Bl,f (Function.update x p (!x p))≠f x)
   (hnc:∃ x y:Fi (n+1)->Bl,
     f (Function.update x p b)≠f (Function.update y p b))
   (h:HCsz (n+1) f s):
   ∃ s': ℕ,s'+1<=s /\
     HCsz (n+1) (fun x => f (Function.update x p b)) s':=by
 set σ:Equiv.Perm (Fi (n+1)):=Equiv.swap p (Fin.last n) with hσ
 have hg:HCsz (n+1) (fun x => f (x ∘ σ)) s:=yn (⇑σ) f s h
 have hss:∀ x:Fi (n+1)->Bl,(x ∘ σ) ∘ σ=x:=by
   intro x;funext j;simp [hσ,Equiv.swap_apply_self]
 have hsl: σ.symm (Fin.last n)=p:=by
   rw [hσ,Equiv.symm_swap,Equiv.swap_apply_right]
 have hdep':∃ x:Fi (n+1)->Bl,
     (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
       ≠ (fun x => f (x ∘ σ)) x:=by
   obtain ⟨x0,hx0⟩:=hdep
   refine ⟨x0 ∘ σ,?_⟩
   simp only
   rw [Function.update_comp_equiv,hsl,hss]
   have:(x0 ∘ ⇑σ) (Fin.last n)=x0 p:=by simp [hσ,Equiv.swap_apply_right]
   rw [this];exact hx0
 have hnc':∃ y y':Fi n->Bl,
     (fun x => f (x ∘ σ)) (Fin.snoc y b)≠(fun x => f (x ∘ σ)) (Fin.snoc y' b):=by
   obtain ⟨x,y,hxy⟩:=hnc
   refine ⟨fun j => x (σ j.castSucc),fun j => y (σ j.castSucc),?_⟩
   simp only
   rw [ks,ks]
   exact hxy
 obtain ⟨s',hs,h'⟩:=q115 n _ b s hdep' hnc' hg
 refine ⟨s',hs,?_⟩
 have h'':=yn (fun j:Fi n => σ j.castSucc) _ s' h'
 have e:(fun x:Fi (n+1)->Bl =>
     (fun y:Fi n->Bl => (fun x => f (x ∘ σ)) (Fin.snoc y b))
       (x ∘ fun j:Fi n => σ j.castSucc))
     = fun x => f (Function.update x p b):=by
   funext x
   simp only
   exact congrArg f (ks n p x b)
 rw [e] at h''
 exact h''
lemma q141 (n: ℕ) (f:(Fi (n+1)->Bl)->Bl) (p:Fi (n+1)) (s: ℕ)
   (hdep:∃ x:Fi (n+1)->Bl,f (Function.update x p (!x p))≠f x)
   (hnc:∀ b:Bl,∃ x y:Fi (n+1)->Bl,
     f (Function.update x p b)≠f (Function.update y p b))
   (h:HCsz (n+1) f s):
   ∃ (b:Bl) (s': ℕ),s'+2<=s /\
     HCsz (n+1) (fun x => f (Function.update x p b)) s':=by
 set σ:Equiv.Perm (Fi (n+1)):=Equiv.swap p (Fin.last n) with hσ
 have hg:HCsz (n+1) (fun x => f (x ∘ σ)) s:=yn (⇑σ) f s h
 have hss:∀ x:Fi (n+1)->Bl,(x ∘ σ) ∘ σ=x:=by
   intro x;funext j;simp [hσ,Equiv.swap_apply_self]
 have hsl: σ.symm (Fin.last n)=p:=by
   rw [hσ,Equiv.symm_swap,Equiv.swap_apply_right]
 have hdep':∃ x:Fi (n+1)->Bl,
     (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
       ≠ (fun x => f (x ∘ σ)) x:=by
   obtain ⟨x0,hx0⟩:=hdep
   refine ⟨x0 ∘ σ,?_⟩
   simp only
   rw [Function.update_comp_equiv,hsl,hss]
   have:(x0 ∘ ⇑σ) (Fin.last n)=x0 p:=by simp [hσ,Equiv.swap_apply_right]
   rw [this];exact hx0
 have hnc':∀ b:Bl,∃ y y':Fi n->Bl,
     (fun x => f (x ∘ σ)) (Fin.snoc y b)≠(fun x => f (x ∘ σ)) (Fin.snoc y' b):=by
   intro b
   obtain ⟨x,y,hxy⟩:=hnc b
   refine ⟨fun j => x (σ j.castSucc),fun j => y (σ j.castSucc),?_⟩
   simp only
   rw [ks,ks]
   exact hxy
 obtain ⟨b,s',hs,h'⟩:=q114 n _ s hdep' hnc' hg
 refine ⟨b,s',hs,?_⟩
 have h'':=yn (fun j:Fi n => σ j.castSucc) _ s' h'
 have e:(fun x:Fi (n+1)->Bl =>
     (fun y:Fi n->Bl => (fun x => f (x ∘ σ)) (Fin.snoc y b))
       (x ∘ fun j:Fi n => σ j.castSucc))
     = fun x => f (Function.update x p b):=by
   funext x
   simp only
   exact congrArg f (ks n p x b)
 rw [e] at h''
 exact h''
def val (gs:Ls Gate) (n: ℕ) (a: ℕ):BFn n:=
 fun x => (q3 gs (List.ofFn x)).getD a false
lemma q172 (gs:Ls Gate) (n: ℕ) (i:Fi n):val gs n i=fun x => x i:=by
 funext x
 unfold val
 rw [ve _ _ _ (by simp)]
 simp
lemma q60 {α:Type} (gs:Ls α) (p: ℕ) (g: α) (hp:gs[p]?=some g):
   ∃ pre post,gs=pre++g::post/\pre.length=p:=by
 have hlt:p < gs.length:=(List.getElem?_eq_some_iff.1 hp).1
 have hget:gs[p]=g:=(List.getElem?_eq_some_iff.1 hp).2
 refine ⟨gs.take p,gs.drop (p+1),?_,by simp;omega⟩
 have h1:gs=gs.take p++gs.drop p:=(List.take_append_drop p gs).symm
 have h2:gs.drop p=gs[p]::gs.drop (p+1):=List.drop_eq_getElem_cons hlt
 exact h1.trans (by rw [h2,hget])
lemma q103 (n: ℕ) (gs:Ls Gate) (p: ℕ) (g:Gate) (hp:gs[p]?=some g)
   (hlt:∀ a ∈ g.inputs,a < n+p) (x:Fi n->Bl):
   val gs n (n+p) x=g.op.eval (g.inputs.map fun a => val gs n a x):=by
 obtain ⟨pre,post,rfl,hlen⟩:=q60 gs p g hp
 unfold val
 have h1:q3 (pre++g::post) (List.ofFn x)=q3 post
     (q3 pre (List.ofFn x) ++
       [g.op.eval (g.inputs.map fun i => (q3 pre (List.ofFn x)).getD i false)]):=by
   rw [zd];rfl
 have hl:(q3 pre (List.ofFn x)).length=n+p:=by
   rw [qu];simp [hlen]
 rw [h1,ve _ _ _ (by simp [hl]),z2 _ _ _ _ hl]
 congr 1
 apply List.map_congr_left
 intro a ha
 have hal:=hlt a ha
 have e1:=ve post (q3 pre (List.ofFn x) ++
       [g.op.eval (g.inputs.map fun i => (q3 pre (List.ofFn x)).getD i false)]) a
       (by simp [hl];omega)
 rw [e1,List.getD_append _ _ _ _ (by omega)]
def vi (n: ℕ):Ls Stat:=List.ofFn fun i:Fi n => Sum.inr (i: ℕ)
lemma q165 (n: ℕ) (y:Fi n->Bl):
   Inv n (List.ofFn y) (List.ofFn y) (vi n,[]):=by
 refine ⟨by simp [vi],?_⟩
 intro i
 by_cases hlt:i < n
 . simp [vi,hlt,qn,ze,q3]
 . rw [lGD _ _ (by simp [vi];omega),
       lGD _ _ (by simp;omega)]
   exact ⟨trivial,rfl⟩
lemma q48 (n: ℕ) (f:BFn n) (s: ℕ)
   (hnc:∃ y y':Fi n->Bl,f y≠f y') (h:HCsz n f s):
   ∃ gs o,yq n gs/\gs.length<=s/\o < n+gs.length/\∀ x,val gs n o x=f x:=by
 obtain ⟨C,ok,hsz,hev⟩:=h
 have hsz':C.gates.length<=s:=hsz
 set acc:=elim n C.gates (vi n,[]) with hacc
 have hinv:∀ y:Fi n->Bl,Inv n (List.ofFn y) (q3 C.gates (List.ofFn y)) acc:=
   fun y => j7 n _ (by simp) C.gates _ _ ok (q165 n y)
 have hcl:yq n acc.2:=by
   apply q100 n C.gates (vi n,[]) ok
   . intro i
     by_cases hlt:i < n
     . simp [vi,hlt,qn]
     . rw [lGD _ _ (by simp [vi];omega)];trivial
   . intro p g hp;simp at hp
 have hlen:acc.2.length<=s:=by
   have:=q29 n C.gates (vi n,[])
   rw [← hacc] at this
   simp only [List.length_nil,zero_add] at this
   omega
 cases hst:acc.1.getD C.output (Sum.inl false) with
 | inl c =>
   exfalso
   obtain ⟨y,y',hne⟩:=hnc
   apply hne
   have e1:=((hinv y).2 C.output).2
   have e2:=((hinv y').2 C.output).2
   rw [hst] at e1 e2
   have h1:(q3 C.gates (List.ofFn y)).getD C.output false=f y:=hev y
   have h2:(q3 C.gates (List.ofFn y')).getD C.output false=f y':=hev y'
   rw [← h1,← h2,← e1,← e2];rfl
 | inr j =>
   have hj:j < n+acc.2.length:=by
     obtain ⟨y,_,_⟩:=hnc
     have:=((hinv y).2 C.output).1
     rw [hst] at this
     exact this
   refine ⟨acc.2,j,hcl,hlen,hj,?_⟩
   intro x
   have e1:=((hinv x).2 C.output).2
   rw [hst] at e1
   exact e1.trans (hev x)
def qk {α:Type} (b:Bl) (x: α) (xs:Ls α):Ls α:=
 if b then x::xs else xs
def Run {α:Type} (inv: α->α) (meet join: α->α->α) (y: α) (t: ℕ) (ws:Ls α):Prop:=
 ∀ P: ℕ->Ls α->Prop,P 0 [y] ->
   (∀ {s xs zs},List.Perm xs zs->P s xs->P s zs) ->
   (∀ {s a r} (neg save:Bl),P s ((if neg then inv a else a)::qk save a r) ->
     P (s+1) (a::r)) ->
   (∀ {s a b r} (c ka kb:Bl),
     P s ((if c then meet a b else join a b)::qk ka a (qk kb b r)) ->
     P (s+1) (a::b::r))->P t ws
lemma Run.done {α inv meet join y}: @Run α inv meet join y 0 [y]:=fun _ d _ _ _ => d
lemma Run.perm {α inv meet join y s xs zs} (p:List.Perm xs zs)
   (h: @Run α inv meet join y s xs):Run inv meet join y s zs:=
 fun P d q u b => q p (h P d q u b)
lemma Run.one {α inv meet join y s a r} (neg save:Bl)
   (h: @Run α inv meet join y s ((if neg then inv a else a)::qk save a r)):
   Run inv meet join y (s+1) (a::r):=fun P d q u b => u neg save (h P d q u b)
lemma Run.two {α inv meet join y s a b r} (c ka kb:Bl)
   (h: @Run α inv meet join y s ((if c then meet a b else join a b)::qk ka a (qk kb b r))):
   Run inv meet join y (s+1) (a::b::r):=fun P d q u v => v c ka kb (h P d q u v)
lemma Run.fold {α inv meet join y} {P:∀ t ws,@Run α inv meet join y t ws->Prop}
   (done:P 0 [y] Run.done)
   (perm:∀ {s xs zs} (hp:List.Perm xs zs) (h:Run inv meet join y s xs),
     P s xs h->P s zs (Run.perm hp h))
   (one:∀ {s a r} (neg save:Bl)
     (h:Run inv meet join y s ((if neg then inv a else a)::qk save a r)),
     P _ _ h->P _ _ (Run.one neg save h))
   (two:∀ {s a b r} (c ka kb:Bl)
     (h:Run inv meet join y s ((if c then meet a b else join a b)::qk ka a (qk kb b r))),
     P _ _ h->P _ _ (Run.two c ka kb h))
   {t ws} (h:Run inv meet join y t ws):P t ws h:=by
 have hex:=h (fun s xs => ∃ h':Run inv meet join y s xs,P s xs h')
   ⟨Run.done,done⟩
   (fun hp ⟨h',ih⟩ => ⟨Run.perm hp h',perm hp h' ih⟩)
   (fun n k ⟨h',ih⟩ => ⟨Run.one n k h',one n k h' ih⟩)
   (fun c a b ⟨h',ih⟩ => ⟨Run.two c a b h',two c a b h' ih⟩)
 exact hex.elim fun _ hp => hp
lemma wd {α β:Type} (e: α->β) (b:Bl) (x: α) (xs:Ls α):
   (qk b x xs).map e=qk b (e x) (xs.map e):=by cases b <;> simp [qk]
lemma wa {α:Type} (b:Bl) (x a: α) (xs:Ls α):
   a ∈ qk b x xs ↔ (b=true/\a=x)\/a ∈ xs:=by cases b <;> simp [qk]
lemma q36 {α:Type} (b:Bl) (x: α) (xs:Ls α) (h:xs.Nodup) (hx:x ∉ xs):
   (qk b x xs).Nodup:=by
 cases b
 . simpa [qk] using h
 . simpa [qk] using And.intro hx h
lemma Run.map {α β:Type} (e: α->β) {inv: α->α} {meet join: α->α->α}
   {inv': β->β} {meet' join': β->β->β}
   (hi:∀ a,e (inv a)=inv' (e a)) (hm:∀ a b,e (meet a b)=meet' (e a) (e b))
   (hj:∀ a b,e (join a b)=join' (e a) (e b))
   {y: α} {s: ℕ} {ws:Ls α} (h:Run inv meet join y s ws):
   Run inv' meet' join' (e y) s (ws.map e):=by
 induction h using Run.fold with
 | done => exact Run.done
 | perm hp _ ih => exact Run.perm (hp.map e) ih
 | @one s a rest neg save _ ih =>
   have e1:((if neg then inv a else a)::qk save a rest).map e
       = (if neg then inv' (e a) else e a)::qk save (e a) (rest.map e):=by
     cases neg <;> simp [wd,hi]
   rw [e1] at ih
   exact Run.one neg save ih
 | @two s a b rest conj ka kb _ ih =>
   have e1:((if conj then meet a b else join a b)::qk ka a (qk kb b rest)).map e
       = (if conj then meet' (e a) (e b) else join' (e a) (e b))
           :: qk ka (e a) (qk kb (e b) (rest.map e)):=by
     cases conj <;> simp [wd,hm,hj]
   rw [e1] at ih
   exact Run.two conj ka kb ih
def wn (n: ℕ) (gs:Ls Gate) (o a: ℕ):Prop:=
 ∀ P: ℕ->Prop,P o ->
   (∀ q g,gs[q]?=some g->P (n+q)->∀ u ∈ g.inputs,P u)->P a
lemma q34 (n: ℕ) (gs:Ls Gate) (o: ℕ):wn n gs o o:=
 fun _ ho _ => ho
lemma q33 {n: ℕ} {gs:Ls Gate} {o q u: ℕ} {g:Gate}
   (hq:gs[q]?=some g) (hr:wn n gs o (n+q)) (hu:u ∈ g.inputs):
   wn n gs o u:=
 fun P ho hs => hs q g hq (hr P ho hs) u hu
lemma q66 {n: ℕ} {gs:Ls Gate} {o a: ℕ} (h:wn n gs o a):
   a=o\/∃ q g,gs[q]?=some g/\a ∈ g.inputs/\wn n gs o (n+q):=by
 apply h (fun x => x=o\/∃ q g,gs[q]?=some g/\x ∈ g.inputs/\wn n gs o (n+q))
 . exact Or.inl rfl
 . intro q g hq hP u hu
   refine Or.inr ⟨q,g,hq,hu,?_⟩
   rcases hP with rfl | ⟨q',g',hq',hin',hr'⟩
   . exact q34 n gs (n+q)
   . exact q33 hq' hr' hin'
def q11 (n: ℕ) (gs:Ls Gate) (o p a: ℕ):Prop:=
 a=o\/∃ q,p<=q/\∃ g,gs[q]?=some g/\a ∈ g.inputs/\wn n gs o (n+q)
open Classical in
noncomputable def liveList (gs:Ls Gate) (n o p: ℕ):Ls ℕ:=
 (List.range (n+p)).filter (fun a => decide (q11 n gs o p a))
lemma qw (gs:Ls Gate) (n o p a: ℕ):
   a ∈ liveList gs n o p ↔ a < n+p/\q11 n gs o p a:=by
 simp [liveList]
lemma vy (gs:Ls Gate) (n o p: ℕ):(liveList gs n o p).Nodup:=
 List.Nodup.filter _ List.nodup_range
abbrev invF {n: ℕ}:BFn n->BFn n:=fun a x => !a x
abbrev meetF {n: ℕ}:BFn n->BFn n->BFn n:=fun a b x => a x&&b x
abbrev joinF {n: ℕ}:BFn n->BFn n->BFn n:=fun a b x => a x||b x
lemma q73 (n: ℕ) (gs:Ls Gate) (o: ℕ) (hcl:yq n gs)
   (p: ℕ) (g:Gate) (hg:gs[p]?=some g) (hr:wn n gs o (n+p)) (a: ℕ):
   a ∈ liveList gs n o (p+1) ↔
     a=n+p\/(a ∈ liveList gs n o p/\(a ∈ g.inputs->q11 n gs o (p+1) a)):=by
 rw [qw,qw]
 constructor
 . rintro ⟨hlt,hl⟩
   by_cases ha:a=n+p
   . exact Or.inl ha
   . refine Or.inr ⟨⟨by omega,?_⟩,fun _ => hl⟩
     rcases hl with h | ⟨q,hq,g',hg',hin,hrq⟩
     . exact Or.inl h
     . exact Or.inr ⟨q,by omega,g',hg',hin,hrq⟩
 . rintro (rfl | ⟨⟨hlt,hl⟩,himp⟩)
   . refine ⟨by omega,?_⟩
     rcases q66 hr with h | ⟨q,g',hg',hin,hrq⟩
     . exact Or.inl h
     . refine Or.inr ⟨q,?_,g',hg',hin,hrq⟩
       have:=j2 (hcl q g' hg') _ hin
       omega
   . refine ⟨by omega,?_⟩
     rcases hl with h | ⟨q,hq,g',hg',hin,hrq⟩
     . exact Or.inl h
     . by_cases hqp:q=p
       . subst hqp
         rw [hg] at hg'
         cases hg'
         exact himp hin
       . exact Or.inr ⟨q,by omega,g',hg',hin,hrq⟩
def gfn {n: ℕ} (A:Ls (Fi n)) (E:Ls (Fi n × Fi n)):BFn n:=
 fun x => A.any (fun a => x a)||E.any (fun e => x e.1&&x e.2)
def j9 {α:Type} [BEq α]:Ls α->Ls α->Ls α
 | [],acc => acc.reverse
 | a::t,acc => if acc.contains a then j9 t acc else j9 t (a::acc)
def q206 {α:Type} [BEq α] (l:Ls α):Ls α:=j9 l []
lemma ww {α:Type} [DecidableEq α]:∀ (l acc:Ls α) (x: α),
   x ∈ j9 l acc ↔ x ∈ l\/x ∈ acc
 | [],acc,x => by simp [j9]
 | a::t,acc,x => by
   simp only [j9]
   by_cases h:acc.contains a=true
   . simp only [h,↓reduceIte,ww,lMM]
     have ha:a ∈ acc:=by simpa using h
     constructor
     . rintro (ht | hacc)
       . exact Or.inl (Or.inr ht)
       . exact Or.inr hacc
     . rintro ((rfl | ht) | hacc)
       . exact Or.inr ha
       . exact Or.inl ht
       . exact Or.inr hacc
   . simp only [h,bFT,↓reduceIte,ww,lMM]
     tauto
lemma q23 {α:Type} [DecidableEq α] (l:Ls α) (x: α):
   x ∈ q206 l ↔ x ∈ l:=by
 simpa [q206] using ww l [] x
def fix0A {n: ℕ} (A:Ls (Fi n)) (p:Fi n):Ls (Fi n):=
 A.filter (·!=p)
def fix0E {n: ℕ} (E:Ls (Fi n × Fi n)) (p:Fi n):Ls (Fi n × Fi n):=
 E.filter (fun e => e.1!=p&&e.2!=p)
def nbrs {n: ℕ} (E:Ls (Fi n × Fi n)) (p:Fi n):Ls (Fi n):=
 E.filterMap (fun e => if e.1==p then some e.2 else if e.2==p then some e.1 else none)
def fix1A {n: ℕ} (A:Ls (Fi n)) (E:Ls (Fi n × Fi n)) (p:Fi n):Ls (Fi n):=
 q206 (A++nbrs E p)
def fix1E {n: ℕ} (A:Ls (Fi n)) (E:Ls (Fi n × Fi n)) (p:Fi n):Ls (Fi n × Fi n):=
 let A1:=fix1A A E p
 E.filter (fun e => e.1!=p&&e.2!=p&&!A1.contains e.1&&!A1.contains e.2)
def Z83 {n: ℕ} (A:Ls (Fi n)) (E:Ls (Fi n × Fi n)) (p:Fi n):Bl:=
 A.contains p ||
   (E.all (fun e => e.1!=e.2) &&
     E.any (fun e => (e.1==p&&!A.contains e.2)||(e.2==p&&!A.contains e.1)))
def Z129 {n k: ℕ} (E:Ls (Fi n × Fi n)) (Eb:Ls (Fi k × Fi k)) (π:Fi n->Fi k):Bl:=
 E.all (fun e => Eb.any (fun e' => (π e.1==e'.1&&π e.2==e'.2)||(π e.1==e'.2&&π e.2==e'.1))) &&
 Eb.all (fun e' => E.any (fun e => (π e.1==e'.1&&π e.2==e'.2)||(π e.1==e'.2&&π e.2==e'.1)))
lemma q176 {n: ℕ} (A:Ls (Fi n)) (hnd:A.Nodup):
   ∀ s: ℕ,HCsz n (gfn A []) s->A.length - 1<=s:=by
 intro s h
 have hd:=q117 n (gfn A []) A.toFinset (by
   intro i hi
   have hiA:i ∈ A:=List.mem_toFinset.1 hi
   refine ⟨fun _ => false,?_⟩
   have h0:gfn A [] (fun _ => false)=false:=by simp [gfn]
   have h1:gfn A [] (Function.update (fun _ => false) i true)=true:=by
     simp only [gfn,List.any_nil,Bool.or_false,lAN]
     exact ⟨i,hiA,by simp⟩
   simpa [h0,h1]) s h
 rw [List.toFinset_card_of_nodup hnd] at hd
 omega
lemma q99 {n: ℕ} (A:Ls (Fi n)) (E:Ls (Fi n × Fi n))
   (h:(!A.isEmpty||!E.isEmpty)=true):
   ∃ x y:Fi n->Bl,gfn A E x≠gfn A E y:=by
 refine ⟨fun _ => false,fun _ => true,?_⟩
 have h0:gfn A E (fun _ => false)=false:=by simp [gfn]
 have h1:gfn A E (fun _ => true)=true:=by
   cases A with
   | cons a t => simp [gfn]
   | nil =>
     cases E with
     | nil => simp at h
     | cons e t => simp [gfn]
 rw [h0,h1];decide
lemma q154 {n: ℕ} (A:Ls (Fi n)) (E:Ls (Fi n × Fi n)) (p:Fi n)
   (h:Z83 A E p=true):
   ∃ x:Fi n->Bl,gfn A E (Function.update x p (!x p))≠gfn A E x:=by
 simp only [Z83,bOT,bAT,List.contains_eq_mem,decide_eq_true_eq,
   lAL,lAN,bne_iff_ne,beq_iff_eq,bNT,
   decide_eq_false_iff_not] at h
 rcases h with hpA | ⟨hloop,⟨e,heE,⟨rfl,hqA⟩ | ⟨rfl,hqA⟩⟩⟩
 . refine ⟨fun _ => false,?_⟩
   have h0:gfn A E (fun _ => false)=false:=by simp [gfn]
   have h1:gfn A E (Function.update (fun _ => false) p true)=true:=by
     simp only [gfn,bOT,lAN]
     exact Or.inl ⟨p,hpA,by simp⟩
   simpa [h0,h1]
 . have hne:e.1≠e.2:=hloop e heE
   refine ⟨fun i => decide (i=e.2),?_⟩
   have h0:gfn A E (fun i => decide (i=e.2))=false:=by
     simp only [gfn,Bool.or_eq_false_iff,List.any_eq_false,decide_eq_true_eq,bAT]
     refine ⟨fun a ha hEq => hqA (hEq ▸ ha),fun e' he' => ?_⟩
     intro ⟨h1,h2⟩
     exact hloop e' he' (h1.trans h2.symm)
   have h1:gfn A E (Function.update (fun i => decide (i=e.2)) e.1 (!decide (e.1=e.2)))=true:=by
     simp only [gfn,bOT,lAN,bAT]
     refine Or.inr ⟨e,heE,?_,?_⟩
     . simp [hne]
     . simp [fUN (Ne.symm hne)]
   rw [h0,h1];decide
 . have hne:e.1≠e.2:=hloop e heE
   refine ⟨fun i => decide (i=e.1),?_⟩
   have h0:gfn A E (fun i => decide (i=e.1))=false:=by
     simp only [gfn,Bool.or_eq_false_iff,List.any_eq_false,decide_eq_true_eq,bAT]
     refine ⟨fun a ha hEq => hqA (hEq ▸ ha),fun e' he' => ?_⟩
     intro ⟨h1,h2⟩
     exact hloop e' he' (h1.trans h2.symm)
   have h1:gfn A E (Function.update (fun i => decide (i=e.1)) e.2 (!decide (e.2=e.1)))=true:=by
     simp only [gfn,bOT,lAN,bAT]
     refine Or.inr ⟨e,heE,?_,?_⟩
     . simp [fUN hne]
     . simp [Ne.symm hne]
   rw [h0,h1];decide
lemma zo {n: ℕ} (A:Ls (Fi n)) (E:Ls (Fi n × Fi n)) (p:Fi n):
   (fun x => gfn A E (Function.update x p false))=gfn (fix0A A p) (fix0E E p):=by
 funext x
 apply Bool.eq_iff_iff.2
 simp only [gfn,fix0A,fix0E,bOT,lAN,List.mem_filter,
   bAT,bne_iff_ne]
 constructor
 . rintro (⟨a,ha,hxa⟩ | ⟨e,he,h1,h2⟩)
   . by_cases hap:a=p
     . subst hap;simp at hxa
     . exact Or.inl ⟨a,⟨ha,hap⟩,by simpa [fUN hap] using hxa⟩
   . by_cases h1p:e.1=p
     . rw [h1p,fUS] at h1;cases h1
     . by_cases h2p:e.2=p
       . rw [h2p,fUS] at h2;cases h2
       . exact Or.inr ⟨e,⟨he,h1p,h2p⟩,
           by simpa [fUN h1p] using h1,
           by simpa [fUN h2p] using h2⟩
 . rintro (⟨a,⟨ha,hap⟩,hxa⟩ | ⟨e,⟨he,h1p,h2p⟩,h1,h2⟩)
   . exact Or.inl ⟨a,ha,by simpa [fUN hap] using hxa⟩
   . exact Or.inr ⟨e,he,
       by simpa [fUN h1p] using h1,
       by simpa [fUN h2p] using h2⟩
lemma q109 {n: ℕ} (E:Ls (Fi n × Fi n)) (p q:Fi n):
   q ∈ nbrs E p ↔ ∃ e ∈ E,(e.1=p/\e.2=q)\/(e.1≠p/\e.2=p/\e.1=q):=by
 simp only [nbrs,List.mem_filterMap,beq_iff_eq]
 constructor
 . rintro ⟨e,he,h⟩
   split_ifs at h with h1 h2
   . cases h;exact ⟨e,he,Or.inl ⟨h1,rfl⟩⟩
   . cases h;exact ⟨e,he,Or.inr ⟨h1,h2,rfl⟩⟩
 . rintro ⟨e,he,⟨h1,h2⟩ | ⟨h1,h2,h3⟩⟩
   . exact ⟨e,he,by rw [if_pos h1,h2]⟩
   . exact ⟨e,he,by rw [if_neg h1,if_pos h2,h3]⟩
lemma kx {n: ℕ} (A:Ls (Fi n)) (E:Ls (Fi n × Fi n)) (p:Fi n)
   (hpA: !A.contains p=true) (hloop:E.all (fun e => e.1!=e.2)=true):
   (fun x => gfn A E (Function.update x p true))=gfn (fix1A A E p) (fix1E A E p):=by
 have hpnot:p ∉ A:=by simpa [List.contains_eq_mem] using hpA
 have hne:∀ e ∈ E,e.1≠e.2:=by simpa [lAL,bne_iff_ne] using hloop
 funext x
 apply Bool.eq_iff_iff.2
 simp only [gfn,fix1E,bOT,lAN,bAT,List.mem_filter,
   bne_iff_ne,bNT,List.contains_eq_mem,decide_eq_false_iff_not]
 constructor
 . rintro (⟨a,ha,hxa⟩ | ⟨e,he,h1,h2⟩)
   . have hap:a≠p:=fun h => hpnot (h ▸ ha)
     refine Or.inl ⟨a,?_,by simpa [fUN hap] using hxa⟩
     rw [fix1A,q23];exact List.mem_append_left _ ha
   . by_cases h1p:e.1=p
     . have h2p:e.2≠p:=fun h => hne e he (h1p.trans h.symm)
       refine Or.inl ⟨e.2,?_,by simpa [fUN h2p] using h2⟩
       rw [fix1A,q23];exact List.mem_append_right _ ((q109 E p e.2).2 ⟨e,he,Or.inl ⟨h1p,rfl⟩⟩)
     . by_cases h2p:e.2=p
       . refine Or.inl ⟨e.1,?_,by simpa [fUN h1p] using h1⟩
         rw [fix1A,q23];exact List.mem_append_right _ ((q109 E p e.1).2 ⟨e,he,Or.inr ⟨h1p,h2p,rfl⟩⟩)
       . have hx1:x e.1=true:=by simpa [fUN h1p] using h1
         have hx2:x e.2=true:=by simpa [fUN h2p] using h2
         by_cases m1:e.1 ∈ fix1A A E p
         . exact Or.inl ⟨e.1,m1,hx1⟩
         . by_cases m2:e.2 ∈ fix1A A E p
           . exact Or.inl ⟨e.2,m2,hx2⟩
           . exact Or.inr ⟨e,⟨he,⟨⟨h1p,h2p⟩,m1⟩,m2⟩,hx1,hx2⟩
 . rintro (⟨a,ha,hxa⟩ | ⟨e,⟨he,⟨⟨h1p,h2p⟩,_⟩,_⟩,hx1,hx2⟩)
   . rw [fix1A,q23,List.mem_append] at ha
     rcases ha with haA | han
     . have hap:a≠p:=fun h => hpnot (h ▸ haA)
       exact Or.inl ⟨a,haA,by simpa [fUN hap] using hxa⟩
     . obtain ⟨e,he,⟨h1,rfl⟩ | ⟨h1,h2,rfl⟩⟩:=(q109 E p a).1 han
       . have h2p:e.2≠p:=fun h => hne e he (h1.trans h.symm)
         exact Or.inr ⟨e,he,by simp [h1],by simpa [fUN h2p] using hxa⟩
       . exact Or.inr ⟨e,he,by simpa [fUN h1] using hxa,by simp [h2]⟩
   . exact Or.inr ⟨e,he,
       by simpa [fUN h1p] using hx1,
       by simpa [fUN h2p] using hx2⟩
lemma q190 {n: ℕ} (A:Ls (Fi (n+1))) (E:Ls (Fi (n+1) × Fi (n+1)))
   (p:Fi (n+1)) (A':Ls (Fi (n+1))) (E':Ls (Fi (n+1) × Fi (n+1))) (k: ℕ)
   (hdep:Z83 A E p=true)
   (hA:A'=fix0A A p) (hE:E'=fix0E E p)
   (hnc:(!A'.isEmpty||!E'.isEmpty)=true)
   (ih:∀ s,HCsz (n+1) (gfn A' E') s->k<=s):
   ∀ s,HCsz (n+1) (gfn A E) s->k+1<=s:=by
 intro s h
 have hres:(fun x => gfn A E (Function.update x p false))=gfn A' E':=by
   rw [hA,hE];exact zo A E p
 have hnc':∃ x y,gfn A E (Function.update x p false)≠gfn A E (Function.update y p false):=by
   obtain ⟨x,y,hxy⟩:=q99 A' E' hnc
   exact ⟨x,y,by simpa [congrFun hres] using hxy⟩
 obtain ⟨s',hs',h'⟩:=q70 n (gfn A E) p false s (q154 A E p hdep) hnc' h
 rw [hres] at h'
 have:=ih s' h'
 omega
lemma q189 {n: ℕ} (A:Ls (Fi (n+1))) (E:Ls (Fi (n+1) × Fi (n+1)))
   (p:Fi (n+1)) (A':Ls (Fi (n+1))) (E':Ls (Fi (n+1) × Fi (n+1))) (k: ℕ)
   (hdep:Z83 A E p=true)
   (hpA: !A.contains p=true) (hloop:E.all (fun e => e.1!=e.2)=true)
   (hA:A'=fix1A A E p) (hE:E'=fix1E A E p)
   (hnc:(!A'.isEmpty||!E'.isEmpty)=true)
   (ih:∀ s,HCsz (n+1) (gfn A' E') s->k<=s):
   ∀ s,HCsz (n+1) (gfn A E) s->k+1<=s:=by
 intro s h
 have hres:(fun x => gfn A E (Function.update x p true))=gfn A' E':=by
   rw [hA,hE];exact kx A E p hpA hloop
 have hnc':∃ x y,gfn A E (Function.update x p true)≠gfn A E (Function.update y p true):=by
   obtain ⟨x,y,hxy⟩:=q99 A' E' hnc
   exact ⟨x,y,by simpa [congrFun hres] using hxy⟩
 obtain ⟨s',hs',h'⟩:=q70 n (gfn A E) p true s (q154 A E p hdep) hnc' h
 rw [hres] at h'
 have:=ih s' h'
 omega
lemma q155 {n: ℕ} (A:Ls (Fi (n+1))) (E:Ls (Fi (n+1) × Fi (n+1)))
   (p:Fi (n+1))
   (A0:Ls (Fi (n+1))) (E0:Ls (Fi (n+1) × Fi (n+1)))
   (A1:Ls (Fi (n+1))) (E1:Ls (Fi (n+1) × Fi (n+1))) (k: ℕ)
   (hdep:Z83 A E p=true)
   (hpA: !A.contains p=true) (hloop:E.all (fun e => e.1!=e.2)=true)
   (hA0:A0=fix0A A p) (hE0:E0=fix0E E p)
   (hA1:A1=fix1A A E p) (hE1:E1=fix1E A E p)
   (hnc0:(!A0.isEmpty||!E0.isEmpty)=true)
   (hnc1:(!A1.isEmpty||!E1.isEmpty)=true)
   (ih0:∀ s,HCsz (n+1) (gfn A0 E0) s->k<=s)
   (ih1:∀ s,HCsz (n+1) (gfn A1 E1) s->k<=s):
   ∀ s,HCsz (n+1) (gfn A E) s->k+2<=s:=by
 intro s h
 have hres0:(fun x => gfn A E (Function.update x p false))=gfn A0 E0:=by
   rw [hA0,hE0];exact zo A E p
 have hres1:(fun x => gfn A E (Function.update x p true))=gfn A1 E1:=by
   rw [hA1,hE1];exact kx A E p hpA hloop
 have hnc:∀ b:Bl,∃ x y,gfn A E (Function.update x p b)≠gfn A E (Function.update y p b):=by
   intro b
   cases b with
   | false =>
     obtain ⟨x,y,hxy⟩:=q99 A0 E0 hnc0
     exact ⟨x,y,by simpa [congrFun hres0] using hxy⟩
   | true =>
     obtain ⟨x,y,hxy⟩:=q99 A1 E1 hnc1
     exact ⟨x,y,by simpa [congrFun hres1] using hxy⟩
 obtain ⟨b,s',hs',h'⟩:=q141 n (gfn A E) p s (q154 A E p hdep) hnc h
 cases b with
 | false => rw [hres0] at h';have:=ih0 s' h';omega
 | true => rw [hres1] at h';have:=ih1 s' h';omega
lemma q204 {n k: ℕ} (E:Ls (Fi n × Fi n)) (Eb:Ls (Fi k × Fi k))
   (π:Fi n->Fi k) (hiso:Z129 E Eb π=true):
   (fun y:Fi k->Bl => gfn [] E (y ∘ π))=gfn [] Eb:=by
 simp only [Z129,bAT,lAL,lAN,
   bOT,beq_iff_eq] at hiso
 obtain ⟨h1,h2⟩:=hiso
 funext y
 apply Bool.eq_iff_iff.2
 simp only [gfn,List.any_nil,Bool.false_or,lAN,bAT,Function.comp_apply]
 constructor
 . rintro ⟨e,he,hy1,hy2⟩
   obtain ⟨e',he',⟨a,b⟩ | ⟨a,b⟩⟩:=h1 e he
   . exact ⟨e',he',a ▸ hy1,b ▸ hy2⟩
   . exact ⟨e',he',b ▸ hy2,a ▸ hy1⟩
 . rintro ⟨e',he',hy1,hy2⟩
   obtain ⟨e,he,⟨a,b⟩ | ⟨a,b⟩⟩:=h2 e' he'
   . exact ⟨e,he,a.symm ▸ hy1,b.symm ▸ hy2⟩
   . exact ⟨e,he,a.symm ▸ hy2,b.symm ▸ hy1⟩
lemma q191 {n k val: ℕ} (E:Ls (Fi n × Fi n)) (Eb:Ls (Fi k × Fi k))
   (π:Fi n->Fi k) (hiso:Z129 E Eb π=true)
   (hb:∀ s: ℕ,HCsz k (gfn [] Eb) s->val<=s):
   ∀ s: ℕ,HCsz n (gfn [] E) s->val<=s:=by
 intro s h
 have h':=yn π (gfn [] E) s h
 rw [q204 E Eb π hiso] at h'
 exact hb s h'
lemma q202 {α inv meet join y s xs} (h: @Run α inv meet join y s xs):
   xs.length<=s+1:=by
 induction h using Run.fold with
 | done => simp
 | perm hp _ ih => rwa [← hp.length_eq]
 | one neg save h ih => cases save <;> simp_all [qk] <;> omega
 | two conj ka kb h ih => cases ka <;> cases kb <;> simp_all [qk] <;> omega
lemma q101 {m: ℕ} {g:Gate} (h:q161 m g):NOk g:=by
 rcases h with ⟨hop,j,_,hin⟩ | ⟨hop,j,k,_,_,hin⟩
 . exact ⟨⟨by simp [hop],by simp [hin]⟩,fun _ => by simp [hin]⟩
 . refine ⟨⟨?_,by simp [hin]⟩,fun hnot => ?_⟩
   . rcases hop with h1 | h1 <;> simp [h1]
   . rcases hop with h1 | h1 <;> rw [h1] at hnot <;> cases hnot
lemma ja {n: ℕ} {gs:Ls Gate} (h:yq n gs):∀ g ∈ gs,NOk g:=by
 intro g hg
 obtain ⟨p,hp,rfl⟩:=List.getElem_of_mem hg
 exact q101 (h p gs[p] (List.getElem?_eq_getElem hp))
lemma q157 {n: ℕ} {gs:Ls Gate} (h:yq n gs) (p: ℕ):yq n (gs.take p):=by
 intro q g hq
 have hlt:q < (gs.take p).length:=(List.getElem?_eq_some_iff.1 hq).1
 have hqp:q < p:=by simp at hlt;omega
 rw [List.getElem?_take_of_lt hqp] at hq
 exact h q g hq
def InvR (R: ℕ->Prop) (n: ℕ) (y:Ls Bl) (w:Ls Bl) (acc:Ls Stat × Ls Gate):Prop:=
 acc.1.length=w.length /\
 (∀ i: ℕ,qn (n+acc.2.length) (acc.1.getD i (Sum.inl false))) /\
 (∀ i: ℕ,R i->ze (q3 acc.2 y) (acc.1.getD i (Sum.inl false))=w.getD i false)
lemma q175 (R: ℕ->Prop) (n: ℕ) (y:Ls Bl) (hy:y.length=n) (gs:Ls Gate):
   ∀ (w:Ls Bl) (acc:Ls Stat × Ls Gate),(∀ g ∈ gs,Ok g) ->
     (∀ q g,gs[q]?=some g->R (acc.1.length+q)->∀ a ∈ g.inputs,R a) ->
     InvR R n y w acc ->
     InvR R n y (q3 gs w) (elim n gs acc):=by
 induction gs with
 | nil => intro w acc _ _ h;exact h
 | cons g gs ih =>
   intro w acc hok hR h
   apply ih (w++[g.op.eval (g.inputs.map fun i => w.getD i false)]) (qa n acc g)
     (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
   . intro q g' hq hRq a ha
     have hlen:(qa n acc g).1.length=acc.1.length+1:=by simp [qa]
     rw [hlen] at hRq
     exact hR (q+1) g' (by simpa using hq) (by simpa [nAA,nAC 1 q] using hRq) a ha
   . obtain ⟨hl,hv,he⟩:=h
     set w':=q3 acc.2 y with hw'
     have lw':w'.length=n+acc.2.length:=by rw [hw',qu,hy]
     set ins:=g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
     have hgok:=hok g List.mem_cons_self
     have hs:=kn g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
       (by
         intro s hs
         obtain ⟨a,_,rfl⟩:=List.mem_map.1 hs
         rw [lw'];exact hv a)
     rw [lw'] at hs
     set r:=qg g.op (n+acc.2.length) ins with hr
     have hnew:q3 (acc.2++r.1.toList) y=q3 r.1.toList w':=by
       rw [zd]
     obtain ⟨t,ht,_⟩:=y1 r.1.toList w'
     refine ⟨by simp [qa,hl],?_,?_⟩
     . intro i
       show qn (n+(acc.2++r.1.toList).length) ((acc.1++[r.2]).getD i (Sum.inl false))
       rw [lLA,← nAA]
       by_cases hil:i=acc.1.length
       . subst hil;rw [z0];exact hs.1
       . rw [q8 _ _ _ _ hil];exact km (by omega) _ (hv i)
     . intro i hi
       show ze (q3 (acc.2++r.1.toList) y) ((acc.1++[r.2]).getD i (Sum.inl false))=_
       rw [hnew]
       by_cases hil:i=acc.1.length
       . subst hil
         rw [z0,hl,z0,hs.2]
         congr 1
         rw [hins,lMMp]
         apply List.map_congr_left
         intro a ha
         exact he a (hR 0 g rfl (by simpa using hi) a ha)
       . rw [q8 _ _ _ _ hil,q8 _ _ _ _ (by omega)]
         rw [ht,jg _ _ _ (by rw [lw'];exact hv i)]
         exact he i hi
lemma y7 (n: ℕ) (f:BFn n) (pre post:Ls Gate) (g:Gate) (o: ℕ)
   (hcl:yq n (pre++g::post)) (ho:o < n+(pre++g::post).length)
   (hev:∀ x,val (pre++g::post) n o x=f x)
   (hnc:∃ y y':Fi n->Bl,f y≠f y')
   (st:Stat) (hstV:qn (n+pre.length) st)
   (hcond:(∀ x,ze (q3 pre (List.ofFn x)) st=val (pre++g::post) n (n+pre.length) x) \/
            ¬ wn n (pre++g::post) o (n+pre.length)):
   ∃ gs' o',yq n gs'/\gs'.length<=pre.length+post.length /\
     o' < n+gs'.length/\∀ x,val gs' n o' x=f x:=by
 set gs:=pre++g::post with hgs
 set p:=pre.length with hp
 set acc0:Ls Stat × Ls Gate:=(vi (n+p)++[st],pre) with hacc0
 set acc:=elim n post acc0 with hacc
 have hok_post:∀ g' ∈ post,Ok g':=fun g' hg' =>
   (ja hcl g' (List.mem_append_right _ (List.mem_cons_of_mem _ hg'))).1
 have hcl_pre:yq n pre:=by
   have:pre=gs.take p:=by simp [hgs,hp]
   rw [this];exact q157 hcl p
 have hv0:∀ i,qn (n+acc0.2.length) (acc0.1.getD i (Sum.inl false)):=by
   intro i
   simp only [hacc0,hp]
   by_cases hip:i=n+pre.length
   . subst hip;rw [z2 _ _ _ _ (by simp [vi])];exact hstV
   . rw [q8 _ _ _ _ (by simp [vi];omega)]
     by_cases hlt:i < n+pre.length
     . simp [vi,hlt,qn]
     . rw [lGD _ _ (by simp [vi];omega)];trivial
 have hcl':yq n acc.2:=q100 n post acc0 hok_post hv0 hcl_pre
 have hlen':acc.2.length<=pre.length+post.length:=by
   simpa [hacc,hacc0] using q29 n post acc0
 have hinv_all:∀ x:Fi n->Bl,
     qn (n+acc.2.length) (acc.1.getD o (Sum.inl false)) /\
     ze (q3 acc.2 (List.ofFn x)) (acc.1.getD o (Sum.inl false))=f x:=by
   intro x
   have hsplit:q3 gs (List.ofFn x)=q3 post (q3 (pre++[g]) (List.ofFn x)):=by
     have:gs=(pre++[g])++post:=by simp [hgs]
     rw [this,zd]
   have hl1:(q3 (pre++[g]) (List.ofFn x)).length=n+p+1:=by
     rw [qu];simp [hp];omega
   have hval_lt:∀ i < n+p,(q3 (pre++[g]) (List.ofFn x)).getD i false =
       (q3 pre (List.ofFn x)).getD i false:=by
     intro i hi
     rw [zd,ve _ _ _ (by rw [qu];simp;omega)]
   rcases hcond with hval_eq | hdead
   . have hinv0:Inv n (List.ofFn x) (q3 (pre++[g]) (List.ofFn x)) acc0:=by
       refine ⟨by simp [hacc0,vi,hl1],?_⟩
       intro i
       refine ⟨hv0 i,?_⟩
       simp only [hacc0]
       by_cases hip:i=n+p
       . subst hip
         rw [z2 _ _ _ _ (by simp [vi])]
         have h1:=hval_eq x
         unfold val at h1
         rw [hsplit,ve _ _ _ (by omega)] at h1
         exact h1
       . rw [q8 _ _ _ _ (by simp [vi];omega)]
         by_cases hlt:i < n+p
         . simp only [vi,List.getD_eq_getElem?_getD,List.getElem?_ofFn,hlt,↓reduceDIte,
             Option.getD_some,ze]
           exact (hval_lt i hlt).symm
         . rw [lGD _ _ (by simp [vi];omega),
               lGD _ _ (by omega)];rfl
     have hres:=j7 n (List.ofFn x) (by simp) post _ acc0 hok_post hinv0
     rw [← hsplit] at hres
     have h1:=hres.2 o
     exact ⟨h1.1,h1.2.trans (hev x)⟩
   . have hinv0:InvR (wn n gs o) n (List.ofFn x) (q3 (pre++[g]) (List.ofFn x)) acc0:=by
       refine ⟨by simp [hacc0,vi,hl1],hv0,?_⟩
       intro i hi
       simp only [hacc0]
       have hne:i≠n+p:=fun e => hdead (e ▸ hi)
       rw [q8 _ _ _ _ (by simp [vi];omega)]
       by_cases hlt:i < n+p
       . simp only [vi,List.getD_eq_getElem?_getD,List.getElem?_ofFn,hlt,↓reduceDIte,
           Option.getD_some,ze]
         exact (hval_lt i hlt).symm
       . rw [lGD _ _ (by simp [vi];omega),
             lGD _ _ (by omega)];rfl
     have hR:∀ q g',post[q]?=some g'->wn n gs o (acc0.1.length+q)->∀ a ∈ g'.inputs,wn n gs o a:=by
       intro q g' hq hRq a ha
       have hidx:gs[p+1+q]?=some g':=by
         have:gs=(pre++[g])++post:=by simp [hgs]
         rw [this,List.getElem?_append_right (by simp [hp])]
         simpa [hp,Nat.add_sub_cancel_left] using hq
       have hlen0:acc0.1.length=n+p+1:=by simp [hacc0,vi]
       rw [hlen0] at hRq
       exact q33 hidx (by simpa [nAA] using hRq) ha
     have hres:=q175 (wn n gs o) n (List.ofFn x) (by simp) post _ acc0 hok_post hR hinv0
     rw [← hsplit] at hres
     exact ⟨hres.2.1 o,(hres.2.2 o (q34 n gs o)).trans (hev x)⟩
 cases hst:acc.1.getD o (Sum.inl false) with
 | inl c =>
   exfalso
   obtain ⟨y,y',hne⟩:=hnc
   apply hne
   have e1:=(hinv_all y).2
   have e2:=(hinv_all y').2
   rw [hst] at e1 e2
   exact e1.symm.trans e2
 | inr j =>
   obtain ⟨y,_,_⟩:=hnc
   have hj:=(hinv_all y).1
   rw [hst] at hj
   refine ⟨acc.2,j,hcl',hlen',hj,?_⟩
   intro x
   have e:=(hinv_all x).2
   rw [hst] at e
   exact e
structure Z104 (n: ℕ) (f:BFn n) (gs:Ls Gate) (o: ℕ):Prop where
 hcl:yq n gs
 ho:o < n+gs.length
 hev:∀ x,val gs n o x=f x
 hreach:∀ p < gs.length,wn n gs o (n+p)
 hncG:∀ p < gs.length,∀ c:Bl,val gs n (n+p)≠fun _ => c
 hndup:∀ p < gs.length,∀ u < n+p,val gs n (n+p)≠val gs n u
open Classical in
lemma q56 (n: ℕ) (f:BFn n) (s: ℕ)
   (hnc:∃ y y':Fi n->Bl,f y≠f y') (h:HCsz n f s):
   ∃ gs o,Z104 n f gs o/\gs.length<=s:=by
 have hex:∃ k,∃ gs o,yq n gs/\gs.length=k/\o < n+gs.length/\∀ x,val gs n o x=f x:=by
   obtain ⟨gs,o,hcl,hlen,ho,hev⟩:=q48 n f s hnc h
   exact ⟨gs.length,gs,o,hcl,rfl,ho,hev⟩
 set k:=Nat.find hex with hk
 obtain ⟨gs,o,hcl,hlen,ho,hev⟩:=Nat.find_spec hex
 have hle:k<=s:=by
   obtain ⟨gs0,o0,hcl0,hlen0,ho0,hev0⟩:=q48 n f s hnc h
   exact le_trans (Nat.find_min' hex ⟨gs0,o0,hcl0,rfl,ho0,hev0⟩) hlen0
 have hmin:∀ gs' o',yq n gs'->o' < n+gs'.length->(∀ x,val gs' n o' x=f x)->gs.length<=gs'.length:=by
   intro gs' o' hcl' ho' hev'
   rw [hlen]
   exact Nat.find_min' hex ⟨gs',o',hcl',rfl,ho',hev'⟩
 refine ⟨gs,o,⟨hcl,ho,hev,?_,?_,?_⟩,by omega⟩
 . intro p hp
   by_contra hnr
   obtain ⟨g0,hg0⟩:∃ g0,gs[p]?=some g0:=⟨gs[p],List.getElem?_eq_getElem hp⟩
   obtain ⟨pre,post,hgs,hpl⟩:=q60 gs p g0 hg0
   subst hpl;subst hgs
   obtain ⟨gs',o',hcl',hlen',ho',hev'⟩:=
     y7 n f pre post g0 o hcl ho hev hnc (Sum.inl false) trivial (Or.inr hnr)
   have:=hmin gs' o' hcl' ho' hev'
   simp at this;omega
 . intro p hp c heqc
   obtain ⟨g0,hg0⟩:∃ g0,gs[p]?=some g0:=⟨gs[p],List.getElem?_eq_getElem hp⟩
   obtain ⟨pre,post,hgs,hpl⟩:=q60 gs p g0 hg0
   subst hpl;subst hgs
   obtain ⟨gs',o',hcl',hlen',ho',hev'⟩:=
     y7 n f pre post g0 o hcl ho hev hnc (Sum.inl c) trivial
       (Or.inl fun x => by rw [heqc];rfl)
   have:=hmin gs' o' hcl' ho' hev'
   simp at this;omega
 . intro p hp u hu hequ
   obtain ⟨g0,hg0⟩:∃ g0,gs[p]?=some g0:=⟨gs[p],List.getElem?_eq_getElem hp⟩
   obtain ⟨pre,post,hgs,hpl⟩:=q60 gs p g0 hg0
   subst hpl;subst hgs
   obtain ⟨gs',o',hcl',hlen',ho',hev'⟩:=
     y7 n f pre post g0 o hcl ho hev hnc (Sum.inr u) hu
       (Or.inl fun x => by
         rw [hequ];unfold val
         rw [zd,ve _ _ _ (by rw [qu];simp;omega)];rfl)
   have:=hmin gs' o' hcl' ho' hev'
   simp at this;omega
def wf (n: ℕ) (v:Fi n):Ls Stat:=
 List.ofFn fun i:Fi n => if i=v then Sum.inl false else Sum.inr (i: ℕ)
lemma q139 (n: ℕ) (v:Fi n) (x:Fi n->Bl):
   Inv n (List.ofFn x) (List.ofFn (Function.update x v false)) (wf n v,[]):=by
 refine ⟨by simp [wf],?_⟩
 intro i
 by_cases hlt:i < n
 . by_cases hiv:(⟨i,hlt⟩:Fi n)=v
   . subst hiv;simp [wf,hlt,qn,ze]
   . simp [wf,hlt,hiv,qn,ze,q3,fUN hiv]
 . rw [lGD _ _ (by simp [wf];omega),
       lGD _ _ (by simp;omega)]
   exact ⟨trivial,rfl⟩
lemma wz (n: ℕ) (f:BFn n) (gs:Ls Gate) (o: ℕ) (v:Fi n) (B: ℕ)
   (hcl:yq n gs) (hev:∀ x,val gs n o x=f x)
   (hnc0:∃ x y:Fi n->Bl,f (Function.update x v false)≠f (Function.update y v false))
   (hlb:∀ s',HCsz n (fun x => f (Function.update x v false)) s'->B<=s'):
   (∀ c,(elim n gs (wf n v,[])).1.getD o (Sum.inl false)≠Sum.inl c) /\
   B<=(elim n gs (wf n v,[])).2.length:=by
 set acc:=elim n gs (wf n v,[]) with hacc
 have hinv:∀ x,Inv n (List.ofFn x) (q3 gs (List.ofFn (Function.update x v false))) acc:=
   fun x => j7 n _ (by simp) gs _ _ (fun g hg => (ja hcl g hg).1) (q139 n v x)
 have hval:∀ x,ze (q3 acc.2 (List.ofFn x)) (acc.1.getD o (Sum.inl false))
     = f (Function.update x v false):=fun x => ((hinv x).2 o).2.trans (hev _)
 have hno:∀ c,acc.1.getD o (Sum.inl false)≠Sum.inl c:=by
   intro c hc
   obtain ⟨x,y,hne⟩:=hnc0
   apply hne
   rw [← hval x,← hval y,hc];rfl
 refine ⟨hno,?_⟩
 cases hst:acc.1.getD o (Sum.inl false) with
 | inl c => exact absurd hst (hno c)
 | inr j =>
   apply hlb acc.2.length
   refine ⟨⟨acc.2,j⟩,q156 n gs _ (by simp),le_refl _,?_⟩
   intro x;have:=hval x;rw [hst] at this;exact this
lemma k3 (n u w: ℕ) (gs:Ls Gate):∀ acc:Ls Stat × Ls Gate,
   (∀ g ∈ gs,NOk g)->u < acc.1.length->w < acc.1.length ->
   (∃ cu,acc.1.getD u (Sum.inl false)=Sum.inl cu) ->
   (∃ cw,acc.1.getD w (Sum.inl false)=Sum.inl cw) ->
   (∃ g₁ ∈ gs,u ∈ g₁.inputs) ->
   (∃ g₂ ∈ gs,w ∈ g₂.inputs) ->
   (∀ g ∈ gs,¬ (u ∈ g.inputs/\w ∈ g.inputs)) ->
   (elim n gs acc).2.length+2<=acc.2.length+gs.length:=by
 induction gs with
 | nil => intro acc _ _ _ _ _ h1 _ _;obtain ⟨g,hg,_⟩:=h1;simp at hg
 | cons g gs ih =>
   intro acc hok hu hw hcu hcw hg1 hg2 hdisj
   rw [k4,lLC]
   have hgn:NOk g:=hok g List.mem_cons_self
   have hgsn:∀ g' ∈ gs,NOk g':=fun g' hg' => hok g' (List.mem_cons_of_mem _ hg')
   by_cases hug:u ∈ g.inputs
   . have hwg:w ∉ g.inputs:=fun h => hdisj g List.mem_cons_self ⟨hug,h⟩
     obtain ⟨cu,hcu⟩:=hcu
     have h0:=vs n acc g hgn u hug cu hcu
     have hg2':∃ g' ∈ gs,w ∈ g'.inputs:=by
       obtain ⟨g',hg',hw'⟩:=hg2
       rcases List.mem_cons.1 hg' with rfl | hmem
       . exact absurd hw' hwg
       . exact ⟨g',hmem,hw'⟩
     have h1:=zt n w gs (qa n acc g) hgsn (by simp [qa];omega)
       (by obtain ⟨cw,hcw⟩:=hcw;exact ⟨cw,by simp only [qa];rw [q8 _ _ _ _ (by omega)];exact hcw⟩)
       hg2'
     omega
   . by_cases hwg:w ∈ g.inputs
     . obtain ⟨cw,hcw⟩:=hcw
       have h0:=vs n acc g hgn w hwg cw hcw
       have hg1':∃ g' ∈ gs,u ∈ g'.inputs:=by
         obtain ⟨g',hg',hu'⟩:=hg1
         rcases List.mem_cons.1 hg' with rfl | hmem
         . exact absurd hu' hug
         . exact ⟨g',hmem,hu'⟩
       have h1:=zt n u gs (qa n acc g) hgsn (by simp [qa];omega)
         (by obtain ⟨cu,hcu⟩:=hcu;exact ⟨cu,by simp only [qa];rw [q8 _ _ _ _ (by omega)];exact hcu⟩)
         hg1'
       omega
     . have hg1':∃ g' ∈ gs,u ∈ g'.inputs:=by
         obtain ⟨g',hg',hu'⟩:=hg1
         rcases List.mem_cons.1 hg' with rfl | hmem
         . exact absurd hu' hug
         . exact ⟨g',hmem,hu'⟩
       have hg2':∃ g' ∈ gs,w ∈ g'.inputs:=by
         obtain ⟨g',hg',hw'⟩:=hg2
         rcases List.mem_cons.1 hg' with rfl | hmem
         . exact absurd hw' hwg
         . exact ⟨g',hmem,hw'⟩
       have h1:=ih (qa n acc g) hgsn (by simp [qa];omega) (by simp [qa];omega)
         (by obtain ⟨cu,hcu⟩:=hcu;exact ⟨cu,by simp only [qa];rw [q8 _ _ _ _ (by omega)];exact hcu⟩)
         (by obtain ⟨cw,hcw⟩:=hcw;exact ⟨cw,by simp only [qa];rw [q8 _ _ _ _ (by omega)];exact hcw⟩)
         hg1' hg2' (fun g' hg' => hdisj g' (List.mem_cons_of_mem _ hg'))
       have h2:(qa n acc g).2.length<=acc.2.length+1:=by
         simp only [qa,lLA]
         have:=y2 (qg g.op (n+acc.2.length)
           (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
         omega
       omega
inductive Z19 {α:Type} (inv: α->α) (meet join: α->α->α) (zero one goal: α):
   ℕ->Ls (α × ℕ)->Prop where
 | done (tg: ℕ):Z19 inv meet join zero one goal 0 [(goal,tg)]
 | perm {s xs zs}:List.Perm xs zs ->
     Z19 inv meet join zero one goal s xs ->
     Z19 inv meet join zero one goal s zs
 | uNot {s a ta r} (save:Bl):
     ta≠1->ta≠2->(ta=3->save=false) ->
     inv a≠zero->inv a≠one->inv a≠a->(∀ x ∈ r,x.1≠inv a) ->
     Z19 inv meet join zero one goal s
       ((inv a,if ta=3 then 2 else 0)::qk save (a,0) r) ->
     Z19 inv meet join zero one goal (s+1) ((a,ta)::r)
 | bOr {s a ta b tb r} (ka kb:Bl):
     ta≠2->tb≠2->(ta=1->ka=false)->(tb=1->kb=false) ->
     join a b≠zero->join a b≠one ->
     join a b≠a->join a b≠b->(∀ x ∈ r,x.1≠join a b) ->
     Z19 inv meet join zero one goal s
       ((join a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r)) ->
     Z19 inv meet join zero one goal (s+1) ((a,ta)::(b,tb)::r)
 | bAnd {s a ta b tb r} (ka kb:Bl):
     ta≠1->tb≠1->(ta≠0->ka=false)->(tb≠0->kb=false) ->
     meet a b≠zero->meet a b≠one ->
     meet a b≠a->meet a b≠b->(∀ x ∈ r,x.1≠meet a b) ->
     Z19 inv meet join zero one goal s
       ((meet a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r)) ->
     Z19 inv meet join zero one goal (s+1) ((a,ta)::(b,tb)::r)
lemma Z19.toRun {α:Type} {inv: α->α} {meet join: α->α->α} {zero one goal: α}
   {s: ℕ} {ws:Ls (α × ℕ)} (h:Z19 inv meet join zero one goal s ws):
   Run inv meet join goal s (ws.map Prod.fst):=by
 induction h with
 | done _ => exact Run.done
 | perm hp _ ih => exact Run.perm (hp.map Prod.fst) ih
 | @uNot s a ta r save _ _ _ _ _ _ _ _ ih =>
   have e:(((inv a,if ta=3 then 2 else 0)::qk save (a,0) r).map Prod.fst)
       = (if true then inv a else a)::qk save a (r.map Prod.fst):=by
     cases save <;> simp [qk]
   rw [e] at ih
   exact Run.one true save ih
 | @bOr s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ _ ih =>
   have e:(((join a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r)).map Prod.fst)
       = (if false then meet a b else join a b)::qk ka a (qk kb b (r.map Prod.fst)):=by
     cases ka <;> cases kb <;> simp [qk]
   rw [e] at ih
   exact Run.two false ka kb ih
 | @bAnd s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ _ ih =>
   have e:(((meet a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r)).map Prod.fst)
       = (if true then meet a b else join a b)::qk ka a (qk kb b (r.map Prod.fst)):=by
     cases ka <;> cases kb <;> simp [qk]
   rw [e] at ih
   exact Run.two true ka kb ih
lemma Z19.len_le {α:Type} {inv: α->α} {meet join: α->α->α} {zero one goal: α}
   {s: ℕ} {ws:Ls (α × ℕ)} (h:Z19 inv meet join zero one goal s ws):
   ws.length<=s+1:=by
 have:=q202 h.toRun
 simpa using this
lemma Z19.map {α β:Type} (e: α->β) (hinj:Function.Injective e)
   {inv: α->α} {meet join: α->α->α} {zero one goal: α}
   {inv': β->β} {meet' join': β->β->β} {zero' one' goal': β}
   (h0:e zero=zero') (h1:e one=one') (hg:e goal=goal')
   (hi:∀ a,e (inv a)=inv' (e a))
   (hm:∀ a b,e (meet a b)=meet' (e a) (e b))
   (hj:∀ a b,e (join a b)=join' (e a) (e b))
   {s: ℕ} {ws:Ls (α × ℕ)} (h:Z19 inv meet join zero one goal s ws):
   Z19 inv' meet' join' zero' one' goal' s (ws.map fun p => (e p.1,p.2)):=by
 induction h with
 | done tg => rw [← hg];exact Z19.done tg
 | perm hp _ ih => exact Z19.perm (hp.map _) ih
 | @uNot s a ta r save h1t h2t h3t hnz hno hna hnr _ ih =>
   have e1:(((inv a,if ta=3 then 2 else 0)::qk save (a,0) r).map fun p => (e p.1,p.2))
       = (inv' (e a),if ta=3 then 2 else 0)::qk save (e a,0) (r.map fun p => (e p.1,p.2)):=by
     cases save <;> simp [qk,hi]
   rw [e1] at ih
   refine Z19.uNot save h1t h2t h3t ?_ ?_ ?_ ?_ ih
   . rw [← hi,← h0];exact fun h => hnz (hinj h)
   . rw [← hi,← h1];exact fun h => hno (hinj h)
   . rw [← hi];exact fun h => hna (hinj h)
   . intro x hx
     obtain ⟨y,hy,rfl⟩:=List.mem_map.1 hx
     rw [← hi];exact fun h => hnr y hy (hinj h)
 | @bOr s a ta b tb r ka kb h1t h2t h3t h4t hnz hno hna hnb hnr _ ih =>
   have e1:(((join a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r)).map fun p => (e p.1,p.2))
       = (join' (e a) (e b),0)::qk ka (e a,if ta=3 then 1 else 0) (qk kb (e b,if tb=3 then 1 else 0) (r.map fun p => (e p.1,p.2))):=by
     cases ka <;> cases kb <;> simp [qk,hj]
   rw [e1] at ih
   refine Z19.bOr ka kb h1t h2t h3t h4t ?_ ?_ ?_ ?_ ?_ ih
   . rw [← hj,← h0];exact fun h => hnz (hinj h)
   . rw [← hj,← h1];exact fun h => hno (hinj h)
   . rw [← hj];exact fun h => hna (hinj h)
   . rw [← hj];exact fun h => hnb (hinj h)
   . intro x hx
     obtain ⟨y,hy,rfl⟩:=List.mem_map.1 hx
     rw [← hj];exact fun h => hnr y hy (hinj h)
 | @bAnd s a ta b tb r ka kb h1t h2t h3t h4t hnz hno hna hnb hnr _ ih =>
   have e1:(((meet a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r)).map fun p => (e p.1,p.2))
       = (meet' (e a) (e b),if ta=3\/tb=3 then 1 else 0)::qk ka (e a,0) (qk kb (e b,0) (r.map fun p => (e p.1,p.2))):=by
     cases ka <;> cases kb <;> simp [qk,hm]
   rw [e1] at ih
   refine Z19.bAnd ka kb h1t h2t h3t h4t ?_ ?_ ?_ ?_ ?_ ih
   . rw [← hm,← h0];exact fun h => hnz (hinj h)
   . rw [← hm,← h1];exact fun h => hno (hinj h)
   . rw [← hm];exact fun h => hna (hinj h)
   . rw [← hm];exact fun h => hnb (hinj h)
   . intro x hx
     obtain ⟨y,hy,rfl⟩:=List.mem_map.1 hx
     rw [← hm];exact fun h => hnr y hy (hinj h)
def v3 (n: ℕ) (gs:Ls Gate) (v:Fi n) (p: ℕ):Ls Stat × Ls Gate:=
 elim n (gs.take p) (wf n v,[])
lemma vb (n: ℕ) (gs:Ls Gate) (v:Fi n) (p: ℕ) (hp:p<=gs.length):
   (v3 n gs v p).1.length=n+p:=by
 unfold v3
 rw [q50]
 simp [wf,List.length_take,Nat.min_eq_left hp]
lemma q30 (n: ℕ) (gs:Ls Gate) (v:Fi n) (p: ℕ) (g:Gate) (hg:gs[p]?=some g):
   v3 n gs v (p+1)=qa n (v3 n gs v p) g:=by
 unfold v3
 have hlt:p < gs.length:=(List.getElem?_eq_some_iff.1 hg).1
 have hge:gs[p]=g:=(List.getElem?_eq_some_iff.1 hg).2
 rw [List.take_succ_eq_append_getElem hlt,hge,jz,k4]
 rfl
lemma zj (n: ℕ) (gs:Ls Gate) (v:Fi n) (p: ℕ):
   elim n (gs.drop p) (v3 n gs v p)=elim n gs (wf n v,[]):=by
 unfold v3
 rw [← jz,List.take_append_drop]
def yf (n: ℕ) (gs:Ls Gate) (f:BFn n) (p a tg: ℕ):Prop:=
 match tg with
 | 0 => True
 | 1 => ∃ v:Fi n,
     (∃ x y,f (Function.update x v false)≠f (Function.update y v false)) /\
     (v3 n gs v p).1.getD a (Sum.inl false)=Sum.inl false /\
     (v3 n gs v p).2.length+(gs.drop p).length<=(elim n (gs.drop p) (v3 n gs v p)).2.length+1
 | 2 => ∃ v:Fi n,
     (∃ x y,f (Function.update x v false)≠f (Function.update y v false)) /\
     (v3 n gs v p).1.getD a (Sum.inl false)=Sum.inl true /\
     (v3 n gs v p).2.length+(gs.drop p).length<=(elim n (gs.drop p) (v3 n gs v p)).2.length+1
 | 3 => ∃ v:Fi n,
     (∃ x y,f (Function.update x v false)≠f (Function.update y v false)) /\
     (v3 n gs v p).1.getD a (Sum.inl false)=Sum.inl false /\
     (v3 n gs v p).2.length+(gs.drop p).length<=(elim n (gs.drop p) (v3 n gs v p)).2.length+2
 | _ => False
lemma q12 {n: ℕ} {gs:Ls Gate} {f:BFn n} {p a tg: ℕ}
   (h:yf n gs f p a tg):tg<=3:=by
 match tg with
 | 0 | 1 | 2 | 3 => omega
 | _+4 => exact False.elim h
lemma vv {n: ℕ} {gs:Ls Gate} {f:BFn n} {p a tg: ℕ} {g:Gate}
   (hg:gs[p]?=some g) (ha:a < n+p) (h:yf n gs f p a tg):
   yf n gs f (p+1) a tg:=by
 have hlt:p < gs.length:=(List.getElem?_eq_some_iff.1 hg).1
 have hge:gs[p]=g:=(List.getElem?_eq_some_iff.1 hg).2
 have hdrop:gs.drop p=g::gs.drop (p+1):=by rw [List.drop_eq_getElem_cons hlt,hge]
 have step_aux:∀ v c B,
     (v3 n gs v p).1.getD a (Sum.inl false)=Sum.inl c ->
     (v3 n gs v p).2.length+(gs.drop p).length<=(elim n (gs.drop p) (v3 n gs v p)).2.length+B ->
     (v3 n gs v (p+1)).1.getD a (Sum.inl false)=Sum.inl c /\
     (v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length <=
       (elim n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B:=by
   intro v c B hget hbd
   have hsucc:=q30 n gs v p g hg
   have hfl:=vb n gs v p (by omega)
   constructor
   . rw [hsucc];simp only [qa];rw [q8 _ _ _ _ (by omega)];exact hget
   . have heq:elim n (gs.drop (p+1)) (v3 n gs v (p+1))=elim n (gs.drop p) (v3 n gs v p):=by
       rw [zj,zj]
     have hlen2:(v3 n gs v (p+1)).2.length<=(v3 n gs v p).2.length+1:=by
       rw [hsucc];simp only [qa,lLA]
       have:=y2 (qg g.op (n+(v3 n gs v p).2.length)
         (g.inputs.map fun i => (v3 n gs v p).1.getD i (Sum.inl false))).1
       omega
     have hdl:(gs.drop p).length=(gs.drop (p+1)).length+1:=by rw [hdrop];simp
     rw [heq];omega
 match tg with
 | 0 => trivial
 | 1 => obtain ⟨v,hnc,hget,hbd⟩:=h;exact ⟨v,hnc,step_aux v false 1 hget hbd⟩
 | 2 => obtain ⟨v,hnc,hget,hbd⟩:=h;exact ⟨v,hnc,step_aux v true 1 hget hbd⟩
 | 3 => obtain ⟨v,hnc,hget,hbd⟩:=h;exact ⟨v,hnc,step_aux v false 2 hget hbd⟩
 | _+4 => exact False.elim h
lemma zr {n: ℕ} {gs:Ls Gate} {o p u: ℕ} {f:BFn n} {v:Fi n} {c:Bl}
   (hm:Z104 n f gs o) (hp:p<=gs.length)
   (hlive:u ∈ liveList gs n o p)
   (hnc:∃ x y,f (Function.update x v false)≠f (Function.update y v false))
   (hconst:(v3 n gs v p).1.getD u (Sum.inl false)=Sum.inl c):
   ∃ g' ∈ gs.drop p,u ∈ g'.inputs:=by
 have ⟨hlt,hl⟩:=(qw gs n o p u).1 hlive
 rcases hl with rfl | ⟨q,hq,g',hg',hin,_⟩
 . exfalso
   have hfl:=vb n gs v p hp
   have heq:(elim n gs (wf n v,[])).1.getD u (Sum.inl false)=Sum.inl c:=by
     rw [← zj n gs v p,wy n u _ _ _ (by omega)];exact hconst
   have hinv:∀ x,Inv n (List.ofFn x) (q3 gs (List.ofFn (Function.update x v false))) (elim n gs (wf n v,[])):=
     fun x => j7 n _ (by simp) gs _ _ (fun g hg => (ja hm.hcl g hg).1) (q139 n v x)
   obtain ⟨x,y,hne⟩:=hnc
   apply hne
   have e1:=((hinv x).2 u).2.trans (hm.hev _)
   have e2:=((hinv y).2 u).2.trans (hm.hev _)
   rw [heq] at e1 e2
   exact e1.symm.trans e2
 . have hqlt:q < gs.length:=(List.getElem?_eq_some_iff.1 hg').1
   have hqeq:gs[q]=g':=(List.getElem?_eq_some_iff.1 hg').2
   refine ⟨g',?_,hin⟩
   have:g'=(gs.drop p)[q - p]'(by simp;omega):=by
     rw [List.getElem_drop];simp [show p+(q - p)=q by omega,hqeq]
   rw [this]
   exact List.getElem_mem _
lemma q21 {n: ℕ} {gs:Ls Gate} {o p j: ℕ} {f:BFn n}
   (hm:Z104 n f gs o) (hp:p < gs.length)
   (hval:∀ x,val gs n (n+p) x=!(val gs n j x)):
   ∀ g' ∈ gs.drop (p+1),¬ (j ∈ g'.inputs/\(n+p) ∈ g'.inputs):=by
 intro g' hg' ⟨hj,hnp⟩
 obtain ⟨r,hr,rfl⟩:=List.getElem_of_mem hg'
 have hrlt:p+1+r < gs.length:=by simp at hr;omega
 have hge:(gs.drop (p+1))[r]=gs[p+1+r]:=List.getElem_drop
 rw [hge] at hj hnp
 set q:=p+1+r with hq
 have hqg:gs[q]?=some gs[q]:=List.getElem?_eq_getElem hrlt
 have hcg:=hm.hcl q gs[q] hqg
 have hvg:=q103 n gs q gs[q] hqg (j2 hcg)
 have hne:j≠n+p:=by
   intro e;have h0:=hval (fun _ => false);rw [e] at h0
   cases hv:val gs n (n+p) (fun _ => false) <;> rw [hv] at h0 <;> cases h0
 rcases hcg with ⟨_,a,_,hin⟩ | ⟨hop,a,b,_,_,hin⟩
 . rw [hin] at hj hnp;simp at hj hnp;exact hne (hj.trans hnp.symm)
 . rw [hin] at hj hnp;simp at hj hnp
   rcases hop with hop | hop
   . apply hm.hncG q hrlt false
     funext x;rw [hvg x,hop,hin];simp only [lMC,List.map_nil,GateOp.eval]
     rcases hj with rfl | rfl <;> rcases hnp with h1 | h1
     . exact absurd h1.symm hne
     . rw [← h1,hval x];cases val gs n j x <;> rfl
     . rw [← h1,hval x];cases val gs n j x <;> rfl
     . exact absurd h1.symm hne
   . apply hm.hncG q hrlt true
     funext x;rw [hvg x,hop,hin];simp only [lMC,List.map_nil,GateOp.eval]
     rcases hj with rfl | rfl <;> rcases hnp with h1 | h1
     . exact absurd h1.symm hne
     . rw [← h1,hval x];cases val gs n j x <;> rfl
     . rw [← h1,hval x];cases val gs n j x <;> rfl
     . exact absurd h1.symm hne
lemma q22 {n: ℕ} {gs:Ls Gate} {o p j k: ℕ} {f:BFn n}
   (hm:Z104 n f gs o) (hp:p < gs.length) (hjlt:j < n+p)
   (hval:∀ x,val gs n (n+p) x=(val gs n j x&&val gs n k x)):
   ∀ g' ∈ gs.drop (p+1),¬ (j ∈ g'.inputs/\(n+p) ∈ g'.inputs):=by
 intro g' hg' ⟨hj,hnp⟩
 obtain ⟨r,hr,rfl⟩:=List.getElem_of_mem hg'
 have hrlt:p+1+r < gs.length:=by simp at hr;omega
 have hge:(gs.drop (p+1))[r]=gs[p+1+r]:=List.getElem_drop
 rw [hge] at hj hnp
 set q:=p+1+r with hq
 have hqg:gs[q]?=some gs[q]:=List.getElem?_eq_getElem hrlt
 have hcg:=hm.hcl q gs[q] hqg
 have hvg:=q103 n gs q gs[q] hqg (j2 hcg)
 have hne:j≠n+p:=by omega
 rcases hcg with ⟨_,a,_,hin⟩ | ⟨hop,a,b,_,_,hin⟩
 . rw [hin] at hj hnp;simp at hj hnp;omega
 . rw [hin] at hj hnp;simp at hj hnp
   rcases hop with hop | hop
   . apply hm.hndup q hrlt (n+p) (by omega)
     funext x;rw [hvg x,hop,hin];simp only [lMC,List.map_nil,GateOp.eval]
     rcases hj with rfl | rfl <;> rcases hnp with h1 | h1
     . exact absurd h1.symm hne
     . rw [← h1,hval x];cases val gs n j x <;> cases val gs n k x <;> rfl
     . rw [← h1,hval x];cases val gs n j x <;> cases val gs n k x <;> rfl
     . exact absurd h1.symm hne
   . apply hm.hndup q hrlt j (by omega)
     funext x;rw [hvg x,hop,hin];simp only [lMC,List.map_nil,GateOp.eval]
     rcases hj with rfl | rfl <;> rcases hnp with h1 | h1
     . exact absurd h1.symm hne
     . rw [← h1,hval x];cases val gs n j x <;> cases val gs n k x <;> rfl
     . rw [← h1,hval x];cases val gs n j x <;> cases val gs n k x <;> rfl
     . exact absurd h1.symm hne
lemma q193 {n: ℕ} {gs:Ls Gate} (hcl:yq n gs) (p: ℕ):
   ∀ g ∈ gs.drop p,NOk g:=fun g hg => ja hcl g (List.mem_of_mem_drop hg)
open Classical in
lemma q123 (n: ℕ) (f:BFn n) (gs:Ls Gate) (o: ℕ) (hm:Z104 n f gs o):
   ∀ d p,p+d=gs.length ->
     ∀ tg: ℕ->ℕ,(∀ a ∈ liveList gs n o p,yf n gs f p a (tg a)) ->
       Z19 (invF (n:=n)) meetF joinF (fun _ => false) (fun _ => true) f d
         ((liveList gs n o p).map fun a => (val gs n a,tg a)):=by
 intro d
 induction d with
 | zero =>
   intro p hp tg _
   have hperm: [o].Perm (liveList gs n o p):=by
     refine (List.perm_ext_iff_of_nodup (List.nodup_singleton o) (vy _ _ _ _)).2 ?_
     intro a
     rw [qw,List.mem_singleton]
     constructor
     . rintro rfl;exact ⟨by have:=hm.ho;omega,Or.inl rfl⟩
     . rintro ⟨_,h | ⟨q,hq,g',hg',_,_⟩⟩
       . exact h
       . have:=(List.getElem?_eq_some_iff.1 hg').1;omega
   have hf:val gs n o=f:=funext hm.hev
   have h1:([(f,tg o)]).Perm ((liveList gs n o p).map fun a => (val gs n a,tg a)):=by
     rw [← hf];exact hperm.map (fun a => (val gs n a,tg a))
   exact Z19.perm h1 (Z19.done (tg o))
 | succ d ih =>
   intro p hp tg hok
   have hplt:p < gs.length:=by omega
   obtain ⟨g,hg⟩:∃ g,gs[p]?=some g:=⟨gs[p],List.getElem?_eq_getElem hplt⟩
   have hr:wn n gs o (n+p):=hm.hreach p hplt
   have hstep:=q73 n gs o hm.hcl p g hg hr
   have hin:∀ a ∈ g.inputs,a ∈ liveList gs n o p:=fun a ha =>
     (qw _ _ _ _ _).2 ⟨j2 (hm.hcl p g hg) a ha,Or.inr ⟨p,le_rfl,g,hg,ha,hr⟩⟩
   have hnew:∀ a ∈ liveList gs n o p,a≠n+p:=fun a ha =>
     Nat.ne_of_lt ((qw _ _ _ _ _).1 ha).1
   have hvg:=q103 n gs p g hg (j2 (hm.hcl p g hg))
   have hnd0:=vy gs n o p
   have hdrop:gs.drop p=g::gs.drop (p+1):=by
     rw [List.drop_eq_getElem_cons hplt];have hge:gs[p]=g:=(List.getElem?_eq_some_iff.1 hg).2;rw [hge]
   have hgn:NOk g:=q101 (hm.hcl p g hg)
   have hdrop_nok:=q193 hm.hcl (p+1)
   have hnz:val gs n (n+p)≠fun _ => false:=hm.hncG p hplt false
   have hno:val gs n (n+p)≠fun _ => true:=hm.hncG p hplt true
   have hnd:∀ a ∈ liveList gs n o p,val gs n a≠val gs n (n+p):=fun a ha e =>
     hm.hndup p hplt a ((qw _ _ _ _ _).1 ha).1 e.symm
   rcases hm.hcl p g hg with ⟨hop,j,hj,hinp⟩ | ⟨hop,j,k,hj,hk,hinp⟩
   ·
     have hjm:j ∈ liveList gs n o p:=hin j (by simp [hinp])
     have hval:val gs n (n+p)=invF (val gs n j):=by
       funext x;rw [hvg x,hop,hinp];simp [GateOp.eval]
     have hsave_not:∀ v c B,
         (∃ x y,f (Function.update x v false)≠f (Function.update y v false)) ->
         (v3 n gs v p).1.getD j (Sum.inl false)=Sum.inl c ->
         (v3 n gs v p).2.length+(gs.drop p).length<=(elim n (gs.drop p) (v3 n gs v p)).2.length+B ->
         2<=B /\
         (v3 n gs v (p+1)).1.getD (n+p) (Sum.inl false)=Sum.inl (!c) /\
         (v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length+1 <=
           (elim n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B /\
         (q11 n gs o (p+1) j->3<=B):=by
       intro v c B hncv hget hbd
       have hsucc:=q30 n gs v p g hg
       have hfl:=vb n gs v p (by omega)
       have hfl1:=vb n gs v (p+1) (by omega)
       have h0:(v3 n gs v (p+1)).2.length=(v3 n gs v p).2.length:=by
         rw [hsucc];exact vs n _ g hgn j (by simp [hinp]) c hget
       have hout_c:(v3 n gs v (p+1)).1.getD (n+p) (Sum.inl false)=Sum.inl (!c):=by
         rw [hsucc];simp only [qa]
         rw [z2 _ _ _ _ hfl,hop,hinp]
         simp only [lMC,List.map_nil,hget,qg,wr]
       have heq_e:elim n (gs.drop (p+1)) (v3 n gs v (p+1))=elim n (gs.drop p) (v3 n gs v p):=by
         rw [zj,zj]
       have hdl:(gs.drop p).length=(gs.drop (p+1)).length+1:=by rw [hdrop];simp
       have hbd1:(v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length+1 <=
           (elim n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B:=by
         rw [heq_e,h0];omega
       have hnp_live:n+p ∈ liveList gs n o (p+1):=(hstep (n+p)).2 (Or.inl rfl)
       have hread_np:=zr hm (by omega) hnp_live hncv hout_c
       have hkill1:=zt n (n+p) (gs.drop (p+1)) (v3 n gs v (p+1)) hdrop_nok
         (by omega) ⟨!c,hout_c⟩ hread_np
       refine ⟨by omega,hout_c,hbd1,?_⟩
       intro hjlive
       have hj_live1:j ∈ liveList gs n o (p+1):=(qw _ _ _ _ _).2 ⟨by omega,hjlive⟩
       have hj_c1:(v3 n gs v (p+1)).1.getD j (Sum.inl false)=Sum.inl c:=by
         rw [hsucc];simp only [qa];rw [q8 _ _ _ _ (by omega)];exact hget
       have hread_j:=zr hm (by omega) hj_live1 hncv hj_c1
       have hdisj:=q21 hm hplt (fun x => congrFun hval x)
       have hkill2:=k3 n j (n+p) (gs.drop (p+1)) (v3 n gs v (p+1))
         hdrop_nok (by omega) (by omega) ⟨c,hj_c1⟩ ⟨!c,hout_c⟩ hread_j hread_np hdisj
       omega
     have ht1:tg j≠1:=by
       intro h1;have hw:=hok j hjm;rw [h1] at hw
       obtain ⟨v,hncv,hget,hbd⟩:=hw
       have:=(hsave_not v false 1 hncv hget hbd).1;omega
     have ht2:tg j≠2:=by
       intro h2;have hw:=hok j hjm;rw [h2] at hw
       obtain ⟨v,hncv,hget,hbd⟩:=hw
       have:=(hsave_not v true 1 hncv hget hbd).1;omega
     have ht3:tg j=3->decide (q11 n gs o (p+1) j)=false:=by
       intro h3;simp only [decide_eq_false_iff_not];intro hjlive
       have hw:=hok j hjm;rw [h3] at hw
       obtain ⟨v,hncv,hget,hbd⟩:=hw
       have:=(hsave_not v false 2 hncv hget hbd).2.2.2 hjlive;omega
     set tg': ℕ->ℕ:=fun a =>
       if a=n+p then (if tg j=3 then 2 else 0)
       else if a=j then 0
       else tg a
     have hok':∀ a ∈ liveList gs n o (p+1),yf n gs f (p+1) a (tg' a):=by
       intro a ha
       simp only [tg']
       by_cases hanp:a=n+p
       . subst hanp;simp only [↓reduceIte]
         by_cases h3:tg j=3
         . simp only [h3,↓reduceIte]
           have hw:=hok j hjm;rw [h3] at hw
           obtain ⟨v,hncv,hget,hbd⟩:=hw
           obtain ⟨_,hout_c,hbd1,_⟩:=hsave_not v false 2 hncv hget hbd
           exact ⟨v,hncv,hout_c,by omega⟩
         . simp only [h3,↓reduceIte];trivial
       . simp only [hanp,↓reduceIte]
         by_cases haj:a=j
         . simp only [haj,↓reduceIte];trivial
         . simp only [haj,↓reduceIte]
           have ha0:a ∈ liveList gs n o p:=by
             rcases (hstep a).1 ha with rfl | ⟨h1,_⟩
             . exact absurd rfl hanp
             . exact h1
           exact vv hg ((qw _ _ _ _ _).1 ha0).1 (hok a ha0)
     have IH:=ih (p+1) (by omega) tg' hok'
     have hp1:(liveList gs n o p).Perm (j::(liveList gs n o p).erase j):=List.perm_cons_erase hjm
     have hnr:((liveList gs n o p).erase j).Nodup:=hnd0.erase j
     have hp2:(liveList gs n o (p+1)).Perm
         ((n+p)::qk (decide (q11 n gs o (p+1) j)) j ((liveList gs n o p).erase j)):=by
       refine (List.perm_ext_iff_of_nodup (vy _ _ _ _) ?_).2 ?_
       . refine List.nodup_cons.2 ⟨?_,q36 _ _ _ hnr (by simp [hnd0.mem_erase_iff])⟩
         rw [wa];rintro (⟨_,h⟩ | h)
         . exact hnew j hjm h.symm
         . exact hnew _ (List.mem_of_mem_erase h) rfl
       . intro a
         rw [hstep a,lMM,wa,hnd0.mem_erase_iff,hinp,List.mem_singleton]
         simp only [decide_eq_true_eq]
         constructor
         . rintro (h | ⟨h1,h2⟩)
           . exact Or.inl h
           . by_cases haj:a=j
             . exact Or.inr (Or.inl ⟨haj ▸ h2 haj,haj⟩)
             . exact Or.inr (Or.inr ⟨haj,h1⟩)
         . rintro (h | ⟨h1,rfl⟩ | ⟨h1,h2⟩)
           . exact Or.inl h
           . exact Or.inr ⟨hjm,fun _ => h1⟩
           . exact Or.inr ⟨h2,fun h => absurd h h1⟩
     have hmap_rest:((liveList gs n o p).erase j).map (fun a => (val gs n a,tg' a)) =
         ((liveList gs n o p).erase j).map (fun a => (val gs n a,tg a)):=by
       apply List.map_congr_left
       intro a ha
       have h1:a≠j:=(hnd0.mem_erase_iff.1 ha).1
       have h2:a≠n+p:=hnew a (List.mem_of_mem_erase ha)
       simp [tg',h1,h2]
     have hmap_kept:(qk (decide (q11 n gs o (p+1) j)) j ((liveList gs n o p).erase j)).map (fun a => (val gs n a,tg' a)) =
         qk (decide (q11 n gs o (p+1) j)) (val gs n j,0) (((liveList gs n o p).erase j).map fun a => (val gs n a,tg a)):=by
       rw [wd,hmap_rest]
       have hjne:j≠n+p:=by omega
       simp [tg',hjne]
     have IH':=Z19.perm (hp2.map fun a => (val gs n a,tg' a)) IH
     rw [lMC,hmap_kept,hval] at IH'
     have htgnp:tg' (n+p)=(if tg j=3 then 2 else 0):=by simp [tg']
     rw [htgnp] at IH'
     refine Z19.perm (hp1.map fun a => (val gs n a,tg a)).symm ?_
     refine Z19.uNot (decide (q11 n gs o (p+1) j)) ht1 ht2 ht3
       (hval ▸ hnz) (hval ▸ hno) (fun e => hnd j hjm (hval ▸ e.symm)) ?_ IH'
     intro x hx
     obtain ⟨a,ha,rfl⟩:=List.mem_map.1 hx
     exact hval ▸ hnd a (List.mem_of_mem_erase ha)
   ·
     have hjk:j≠k:=by
       intro e;subst e
       apply hm.hndup p hplt j hj
       funext x;rw [hvg x,hinp]
       rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
     have hjm:=hin j (by simp [hinp])
     have hkm:=hin k (by simp [hinp])
     have hke:k ∈ (liveList gs n o p).erase j:=(hnd0.mem_erase_iff).2 ⟨fun e => hjk e.symm,hkm⟩
     have hnr:((liveList gs n o p).erase j).Nodup:=hnd0.erase j
     have hnr2:(((liveList gs n o p).erase j).erase k).Nodup:=hnr.erase k
     have hp1:(liveList gs n o p).Perm (j::k::((liveList gs n o p).erase j).erase k):=
       (List.perm_cons_erase hjm).trans ((List.perm_cons_erase hke).cons j)
     have hmr:∀ a,a ∈ ((liveList gs n o p).erase j).erase k ↔ a≠k/\a≠j/\a ∈ liveList gs n o p:=by
       intro a;rw [hnr.mem_erase_iff,hnd0.mem_erase_iff]
     have hp2:(liveList gs n o (p+1)).Perm
         ((n+p)::qk (decide (q11 n gs o (p+1) j)) j
           (qk (decide (q11 n gs o (p+1) k)) k
             (((liveList gs n o p).erase j).erase k))):=by
       refine (List.perm_ext_iff_of_nodup (vy _ _ _ _) ?_).2 ?_
       . refine List.nodup_cons.2 ⟨?_,q36 _ _ _ (q36 _ _ _ hnr2 ?_) ?_⟩
         . rw [wa,wa]
           rintro (⟨_,h⟩ | ⟨_,h⟩ | h)
           . exact hnew j hjm h.symm
           . exact hnew k hkm h.symm
           . exact hnew _ ((hmr _).1 h).2.2 rfl
         . rw [hmr];simp
         . rw [wa,hmr]
           rintro (⟨_,h⟩ | h)
           . exact hjk h
           . exact h.2.1 rfl
       . intro a
         rw [hstep a,lMM,wa,wa,hmr a]
         simp only [decide_eq_true_eq,hinp,lMM,List.not_mem_nil,or_false]
         constructor
         . rintro (h | ⟨h1,h2⟩)
           . exact Or.inl h
           . by_cases haj:a=j
             . exact Or.inr (Or.inl ⟨haj ▸ h2 (Or.inl haj),haj⟩)
             . by_cases hak:a=k
               . exact Or.inr (Or.inr (Or.inl ⟨hak ▸ h2 (Or.inr hak),hak⟩))
               . exact Or.inr (Or.inr (Or.inr ⟨hak,haj,h1⟩))
         . rintro (h | ⟨h1,rfl⟩ | ⟨h1,rfl⟩ | ⟨h1,h2,h3⟩)
           . exact Or.inl h
           . exact Or.inr ⟨hjm,fun _ => h1⟩
           . exact Or.inr ⟨hkm,fun _ => h1⟩
           . exact Or.inr ⟨h3,fun h => by rcases h with h | h <;> contradiction⟩
     rcases hop with hop | hop
     ·
       have hval:val gs n (n+p)=meetF (val gs n j) (val gs n k):=by
         funext x;rw [hvg x,hop,hinp];simp [GateOp.eval]
       have hand_const:∀ (u w_other: ℕ) (hu:u ∈ g.inputs) (hult:u < n+p)
           (hval_u:∀ x,val gs n (n+p) x=(val gs n u x&&val gs n w_other x))
           (v:Fi n) (c:Bl) (B: ℕ),
           (∃ x y,f (Function.update x v false)≠f (Function.update y v false)) ->
           (v3 n gs v p).1.getD u (Sum.inl false)=Sum.inl c ->
           (v3 n gs v p).2.length+(gs.drop p).length<=(elim n (gs.drop p) (v3 n gs v p)).2.length+B ->
           (v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length+1 <=
             (elim n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B /\
           (c=false ->
             2<=B /\
             (v3 n gs v (p+1)).1.getD (n+p) (Sum.inl false)=Sum.inl false /\
             (q11 n gs o (p+1) u->3<=B)) /\
           (c=true->q11 n gs o (p+1) u->2<=B):=by
         intro u wo hu hult hvalu v c B hncv hget hbd
         have hsucc:=q30 n gs v p g hg
         have hfl:=vb n gs v p (by omega)
         have hfl1:=vb n gs v (p+1) (by omega)
         have h0:(v3 n gs v (p+1)).2.length=(v3 n gs v p).2.length:=by
           rw [hsucc];exact vs n _ g hgn u hu c hget
         have heq_e:elim n (gs.drop (p+1)) (v3 n gs v (p+1))=elim n (gs.drop p) (v3 n gs v p):=by
           rw [zj,zj]
         have hdl:(gs.drop p).length=(gs.drop (p+1)).length+1:=by rw [hdrop];simp
         have hbd1:(v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length+1 <=
             (elim n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B:=by
           rw [heq_e,h0];omega
         have hu_c1:(v3 n gs v (p+1)).1.getD u (Sum.inl false)=Sum.inl c:=by
           rw [hsucc];simp only [qa];rw [q8 _ _ _ _ (by omega)];exact hget
         refine ⟨hbd1,?_,?_⟩
         . intro hcf;subst hcf
           have hout_f:(v3 n gs v (p+1)).1.getD (n+p) (Sum.inl false)=Sum.inl false:=by
             rw [hsucc];simp only [qa];rw [z2 _ _ _ _ hfl,hop,hinp]
             rw [hinp] at hu;simp only [lMM,List.not_mem_nil,or_false] at hu
             rcases hu with rfl | rfl
             . simp only [lMC,List.map_nil,hget,qg]
               cases (v3 n gs v p).1.getD k (Sum.inl false) <;> simp [ko]
             . simp only [lMC,List.map_nil,hget,qg]
               cases (v3 n gs v p).1.getD j (Sum.inl false) <;> simp [ko]
           have hnp_live:n+p ∈ liveList gs n o (p+1):=(hstep (n+p)).2 (Or.inl rfl)
           have hread_np:=zr hm (by omega) hnp_live hncv hout_f
           have hkill1:=zt n (n+p) (gs.drop (p+1)) (v3 n gs v (p+1)) hdrop_nok
             (by omega) ⟨false,hout_f⟩ hread_np
           refine ⟨by omega,hout_f,?_⟩
           intro hulive
           have hu_live1:u ∈ liveList gs n o (p+1):=(qw _ _ _ _ _).2 ⟨by omega,hulive⟩
           have hread_u:=zr hm (by omega) hu_live1 hncv hu_c1
           have hdisj:=q22 hm hplt hult hvalu
           have hkill2:=k3 n u (n+p) (gs.drop (p+1)) (v3 n gs v (p+1))
             hdrop_nok (by omega) (by omega) ⟨false,hu_c1⟩ ⟨false,hout_f⟩ hread_u hread_np hdisj
           omega
         . intro hct hulive;subst hct
           have hu_live1:u ∈ liveList gs n o (p+1):=(qw _ _ _ _ _).2 ⟨by omega,hulive⟩
           have hread_u:=zr hm (by omega) hu_live1 hncv hu_c1
           have hkill1:=zt n u (gs.drop (p+1)) (v3 n gs v (p+1)) hdrop_nok
             (by omega) ⟨true,hu_c1⟩ hread_u
           omega
       have hval_j:∀ x,val gs n (n+p) x=(val gs n j x&&val gs n k x):=fun x => congrFun hval x
       have hval_k:∀ x,val gs n (n+p) x=(val gs n k x&&val gs n j x):=fun x => by
         rw [hval_j x,Bool.and_comm]
       have hta1:tg j≠1:=by
         intro h1;have hw:=hok j hjm;rw [h1] at hw
         obtain ⟨v,hncv,hget,hbd⟩:=hw
         have:=(hand_const j k (by simp [hinp]) hj hval_j v false 1 hncv hget hbd).2.1 rfl
         omega
       have htb1:tg k≠1:=by
         intro h1;have hw:=hok k hkm;rw [h1] at hw
         obtain ⟨v,hncv,hget,hbd⟩:=hw
         have:=(hand_const k j (by simp [hinp]) hk hval_k v false 1 hncv hget hbd).2.1 rfl
         omega
       have hta_save:tg j=1\/tg j=2\/tg j=3->decide (q11 n gs o (p+1) j)=false:=by
         intro h123;simp only [decide_eq_false_iff_not];intro hjlive
         rcases h123 with h1 | h2 | h3
         . exact hta1 h1
         . have hw:=hok j hjm;rw [h2] at hw
           obtain ⟨v,hncv,hget,hbd⟩:=hw
           have:=(hand_const j k (by simp [hinp]) hj hval_j v true 1 hncv hget hbd).2.2 rfl hjlive;omega
         . have hw:=hok j hjm;rw [h3] at hw
           obtain ⟨v,hncv,hget,hbd⟩:=hw
           have:=((hand_const j k (by simp [hinp]) hj hval_j v false 2 hncv hget hbd).2.1 rfl).2.2 hjlive;omega
       have htb_save:tg k=1\/tg k=2\/tg k=3->decide (q11 n gs o (p+1) k)=false:=by
         intro h123;simp only [decide_eq_false_iff_not];intro hklive
         rcases h123 with h1 | h2 | h3
         . exact htb1 h1
         . have hw:=hok k hkm;rw [h2] at hw
           obtain ⟨v,hncv,hget,hbd⟩:=hw
           have:=(hand_const k j (by simp [hinp]) hk hval_k v true 1 hncv hget hbd).2.2 rfl hklive;omega
         . have hw:=hok k hkm;rw [h3] at hw
           obtain ⟨v,hncv,hget,hbd⟩:=hw
           have:=((hand_const k j (by simp [hinp]) hk hval_k v false 2 hncv hget hbd).2.1 rfl).2.2 hklive;omega
       set tg': ℕ->ℕ:=fun a =>
         if a=n+p then (if tg j=3\/tg k=3 then 1 else 0)
         else if a=j\/a=k then 0
         else tg a
       have hok':∀ a ∈ liveList gs n o (p+1),yf n gs f (p+1) a (tg' a):=by
         intro a ha
         simp only [tg']
         by_cases hanp:a=n+p
         . subst hanp;simp only [↓reduceIte]
           by_cases h3:tg j=3\/tg k=3
           . simp only [h3,↓reduceIte]
             rcases h3 with hj3 | hk3
             . have hw:=hok j hjm;rw [hj3] at hw
               obtain ⟨v,hncv,hget,hbd⟩:=hw
               have hh:=hand_const j k (by simp [hinp]) hj hval_j v false 2 hncv hget hbd
               exact ⟨v,hncv,(hh.2.1 rfl).2.1,by omega⟩
             . have hw:=hok k hkm;rw [hk3] at hw
               obtain ⟨v,hncv,hget,hbd⟩:=hw
               have hh:=hand_const k j (by simp [hinp]) hk hval_k v false 2 hncv hget hbd
               exact ⟨v,hncv,(hh.2.1 rfl).2.1,by omega⟩
           . simp only [h3,↓reduceIte];trivial
         . simp only [hanp,↓reduceIte]
           by_cases hajk:a=j\/a=k
           . simp only [hajk,↓reduceIte];trivial
           . simp only [hajk,↓reduceIte]
             have ha0:a ∈ liveList gs n o p:=by
               rcases (hstep a).1 ha with rfl | ⟨h1,_⟩
               . exact absurd rfl hanp
               . exact h1
             exact vv hg ((qw _ _ _ _ _).1 ha0).1 (hok a ha0)
       have IH:=ih (p+1) (by omega) tg' hok'
       have hmap_rest:(((liveList gs n o p).erase j).erase k).map (fun a => (val gs n a,tg' a)) =
           (((liveList gs n o p).erase j).erase k).map (fun a => (val gs n a,tg a)):=by
         apply List.map_congr_left
         intro a ha
         have ⟨h1,h2,h3⟩:=(hmr a).1 ha
         have h4:a≠n+p:=hnew a h3
         simp [tg',h1,h2,h4]
       have hmap_kept:(qk (decide (q11 n gs o (p+1) j)) j
           (qk (decide (q11 n gs o (p+1) k)) k (((liveList gs n o p).erase j).erase k))).map
             (fun a => (val gs n a,tg' a)) =
           qk (decide (q11 n gs o (p+1) j)) (val gs n j,0)
             (qk (decide (q11 n gs o (p+1) k)) (val gs n k,0)
               ((((liveList gs n o p).erase j).erase k).map fun a => (val gs n a,tg a))):=by
         rw [wd,wd,hmap_rest]
         have hjne:j≠n+p:=by omega
         have hkne:k≠n+p:=by omega
         simp [tg',hjne,hkne]
       have IH':=Z19.perm (hp2.map fun a => (val gs n a,tg' a)) IH
       rw [lMC,hmap_kept,hval] at IH'
       have htgnp:tg' (n+p)=(if tg j=3\/tg k=3 then 1 else 0):=by simp [tg']
       rw [htgnp] at IH'
       have hjle3:=q12 (hok j hjm)
       have hkle3:=q12 (hok k hkm)
       refine Z19.perm (hp1.map fun a => (val gs n a,tg a)).symm ?_
       refine Z19.bAnd (decide (q11 n gs o (p+1) j)) (decide (q11 n gs o (p+1) k))
         hta1 htb1 (fun h => hta_save (by omega)) (fun h => htb_save (by omega))
         (hval ▸ hnz) (hval ▸ hno)
         (fun e => hnd j hjm (hval ▸ e.symm)) (fun e => hnd k hkm (hval ▸ e.symm)) ?_ IH'
       intro x hx
       obtain ⟨a,ha,rfl⟩:=List.mem_map.1 hx
       exact hval ▸ hnd a ((hmr a).1 ha).2.2
     ·
       have hval:val gs n (n+p)=joinF (val gs n j) (val gs n k):=by
         funext x;rw [hvg x,hop,hinp];simp [GateOp.eval]
       have hor_const:∀ (u: ℕ) (hu:u ∈ g.inputs) (hult:u < n+p)
           (v:Fi n) (c:Bl) (B: ℕ),
           (∃ x y,f (Function.update x v false)≠f (Function.update y v false)) ->
           (v3 n gs v p).1.getD u (Sum.inl false)=Sum.inl c ->
           (v3 n gs v p).2.length+(gs.drop p).length<=(elim n (gs.drop p) (v3 n gs v p)).2.length+B ->
           (v3 n gs v (p+1)).1.getD u (Sum.inl false)=Sum.inl c /\
           (v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length+1 <=
             (elim n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B /\
           (c=true->2<=B) /\
           (c=false->q11 n gs o (p+1) u->2<=B):=by
         intro u hu hult v c B hncv hget hbd
         have hsucc:=q30 n gs v p g hg
         have hfl:=vb n gs v p (by omega)
         have hfl1:=vb n gs v (p+1) (by omega)
         have h0:(v3 n gs v (p+1)).2.length=(v3 n gs v p).2.length:=by
           rw [hsucc];exact vs n _ g hgn u hu c hget
         have heq_e:elim n (gs.drop (p+1)) (v3 n gs v (p+1))=elim n (gs.drop p) (v3 n gs v p):=by
           rw [zj,zj]
         have hdl:(gs.drop p).length=(gs.drop (p+1)).length+1:=by rw [hdrop];simp
         have hbd1:(v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length+1 <=
             (elim n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B:=by
           rw [heq_e,h0];omega
         have hu_c1:(v3 n gs v (p+1)).1.getD u (Sum.inl false)=Sum.inl c:=by
           rw [hsucc];simp only [qa];rw [q8 _ _ _ _ (by omega)];exact hget
         refine ⟨hu_c1,hbd1,?_,?_⟩
         . intro hct;subst hct
           have hout_t:(v3 n gs v (p+1)).1.getD (n+p) (Sum.inl false)=Sum.inl true:=by
             rw [hsucc];simp only [qa];rw [z2 _ _ _ _ hfl,hop,hinp]
             rw [hinp] at hu;simp only [lMM,List.not_mem_nil,or_false] at hu
             rcases hu with rfl | rfl
             . simp only [lMC,List.map_nil,hget,qg]
               cases (v3 n gs v p).1.getD k (Sum.inl false) <;> simp [ji]
             . simp only [lMC,List.map_nil,hget,qg]
               cases (v3 n gs v p).1.getD j (Sum.inl false) <;> simp [ji]
           have hnp_live:n+p ∈ liveList gs n o (p+1):=(hstep (n+p)).2 (Or.inl rfl)
           have hread_np:=zr hm (by omega) hnp_live hncv hout_t
           have hkill1:=zt n (n+p) (gs.drop (p+1)) (v3 n gs v (p+1)) hdrop_nok
             (by omega) ⟨true,hout_t⟩ hread_np
           omega
         . intro hcf hulive;subst hcf
           have hu_live1:u ∈ liveList gs n o (p+1):=(qw _ _ _ _ _).2 ⟨by omega,hulive⟩
           have hread_u:=zr hm (by omega) hu_live1 hncv hu_c1
           have hkill1:=zt n u (gs.drop (p+1)) (v3 n gs v (p+1)) hdrop_nok
             (by omega) ⟨false,hu_c1⟩ hread_u
           omega
       have hta2:tg j≠2:=by
         intro h2;have hw:=hok j hjm;rw [h2] at hw
         obtain ⟨v,hncv,hget,hbd⟩:=hw
         have:=(hor_const j (by simp [hinp]) hj v true 1 hncv hget hbd).2.2.1 rfl;omega
       have htb2:tg k≠2:=by
         intro h2;have hw:=hok k hkm;rw [h2] at hw
         obtain ⟨v,hncv,hget,hbd⟩:=hw
         have:=(hor_const k (by simp [hinp]) hk v true 1 hncv hget hbd).2.2.1 rfl;omega
       have hta1:tg j=1->decide (q11 n gs o (p+1) j)=false:=by
         intro h1;simp only [decide_eq_false_iff_not];intro hjlive
         have hw:=hok j hjm;rw [h1] at hw
         obtain ⟨v,hncv,hget,hbd⟩:=hw
         have:=(hor_const j (by simp [hinp]) hj v false 1 hncv hget hbd).2.2.2 rfl hjlive;omega
       have htb1:tg k=1->decide (q11 n gs o (p+1) k)=false:=by
         intro h1;simp only [decide_eq_false_iff_not];intro hklive
         have hw:=hok k hkm;rw [h1] at hw
         obtain ⟨v,hncv,hget,hbd⟩:=hw
         have:=(hor_const k (by simp [hinp]) hk v false 1 hncv hget hbd).2.2.2 rfl hklive;omega
       set tg': ℕ->ℕ:=fun a =>
         if a=n+p then 0
         else if a=j then (if tg j=3 then 1 else 0)
         else if a=k then (if tg k=3 then 1 else 0)
         else tg a
       have hok':∀ a ∈ liveList gs n o (p+1),yf n gs f (p+1) a (tg' a):=by
         intro a ha
         simp only [tg']
         by_cases hanp:a=n+p
         . simp [hanp,yf]
         . simp only [hanp,↓reduceIte]
           by_cases haj:a=j
           . rw [haj];simp only [↓reduceIte]
             by_cases hj3:tg j=3
             . simp only [hj3,↓reduceIte]
               have hw:=hok j hjm;rw [hj3] at hw
               obtain ⟨v,hncv,hget,hbd⟩:=hw
               have hh:=hor_const j (by simp [hinp]) hj v false 2 hncv hget hbd
               exact ⟨v,hncv,hh.1,by omega⟩
             . simp only [hj3,↓reduceIte];trivial
           . simp only [haj,↓reduceIte]
             by_cases hak:a=k
             . rw [hak];simp only [↓reduceIte]
               by_cases hk3:tg k=3
               . simp only [hk3,↓reduceIte]
                 have hw:=hok k hkm;rw [hk3] at hw
                 obtain ⟨v,hncv,hget,hbd⟩:=hw
                 have hh:=hor_const k (by simp [hinp]) hk v false 2 hncv hget hbd
                 exact ⟨v,hncv,hh.1,by omega⟩
               . simp only [hk3,↓reduceIte];trivial
             . simp only [hak,↓reduceIte]
               have ha0:a ∈ liveList gs n o p:=by
                 rcases (hstep a).1 ha with rfl | ⟨h1,_⟩
                 . exact absurd rfl hanp
                 . exact h1
               exact vv hg ((qw _ _ _ _ _).1 ha0).1 (hok a ha0)
       have IH:=ih (p+1) (by omega) tg' hok'
       have hmap_rest:(((liveList gs n o p).erase j).erase k).map (fun a => (val gs n a,tg' a)) =
           (((liveList gs n o p).erase j).erase k).map (fun a => (val gs n a,tg a)):=by
         apply List.map_congr_left
         intro a ha
         have ⟨h1,h2,h3⟩:=(hmr a).1 ha
         have h4:a≠n+p:=hnew a h3
         simp [tg',h1,h2,h4]
       have hmap_kept:(qk (decide (q11 n gs o (p+1) j)) j
           (qk (decide (q11 n gs o (p+1) k)) k (((liveList gs n o p).erase j).erase k))).map
             (fun a => (val gs n a,tg' a)) =
           qk (decide (q11 n gs o (p+1) j)) (val gs n j,if tg j=3 then 1 else 0)
             (qk (decide (q11 n gs o (p+1) k)) (val gs n k,if tg k=3 then 1 else 0)
               ((((liveList gs n o p).erase j).erase k).map fun a => (val gs n a,tg a))):=by
         rw [wd,wd,hmap_rest]
         have hjne:j≠n+p:=by omega
         have hkne:k≠n+p:=by omega
         have hkj:k≠j:=fun e => hjk e.symm
         simp [tg',hjne,hkne,hkj]
       have IH':=Z19.perm (hp2.map fun a => (val gs n a,tg' a)) IH
       rw [lMC,hmap_kept,hval] at IH'
       have htgnp:tg' (n+p)=0:=by simp [tg']
       rw [htgnp] at IH'
       refine Z19.perm (hp1.map fun a => (val gs n a,tg a)).symm ?_
       refine Z19.bOr (decide (q11 n gs o (p+1) j)) (decide (q11 n gs o (p+1) k))
         hta2 htb2 hta1 htb1
         (hval ▸ hnz) (hval ▸ hno)
         (fun e => hnd j hjm (hval ▸ e.symm)) (fun e => hnd k hkm (hval ▸ e.symm)) ?_ IH'
       intro x hx
       obtain ⟨a,ha,rfl⟩:=List.mem_map.1 hx
       exact hval ▸ hnd a ((hmr a).1 ha).2.2
lemma q133 {n: ℕ} {gs:Ls Gate} {o: ℕ} {f:BFn n}
   (hev:∀ x,val gs n o x=f x) (v:Fi n)
   (hdep:∃ x:Fi n->Bl,f (Function.update x v (!x v))≠f x):
   (v: ℕ) ∈ liveList gs n o 0:=by
 rw [qw]
 refine ⟨by omega,?_⟩
 by_contra hnl
 have hnr: ¬ wn n gs o (v: ℕ):=by
   intro hr
   rcases q66 hr with heq | ⟨q,g,hg,hin,hrq⟩
   . exact hnl (Or.inl heq)
   . exact hnl (Or.inr ⟨q,nZL q,g,hg,hin,hrq⟩)
 obtain ⟨x,hx⟩:=hdep
 apply hx
 rw [← hev,← hev]
 have hagree:∀ (p: ℕ),∀ i < n+p,wn n gs o i ->
     (q3 (gs.take p) (List.ofFn (Function.update x v (!x v)))).getD i false =
     (q3 (gs.take p) (List.ofFn x)).getD i false:=by
   intro p
   induction p with
   | zero =>
     intro i hi hr
     simp only [List.take_zero,q3,List.foldl_nil]
     have hlt:i < n:=by omega
     have hne:(⟨i,hlt⟩:Fi n)≠v:=fun e => hnr (by simpa [← e] using hr)
     simp [hlt,fUN hne]
   | succ p ih =>
     intro i hi hr
     by_cases hp:p < gs.length
     . have htake:gs.take (p+1)=gs.take p++[gs[p]]:=List.take_succ_eq_append_getElem hp
       rw [htake,zd,zd]
       have hlen1:(q3 (gs.take p) (List.ofFn (Function.update x v (!x v)))).length=n+p:=by
         rw [qu];simp [List.length_take,Nat.min_eq_left (by omega:p<=gs.length)]
       have hlen2:(q3 (gs.take p) (List.ofFn x)).length=n+p:=by
         rw [qu];simp [List.length_take,Nat.min_eq_left (by omega:p<=gs.length)]
       by_cases hip:i=n+p
       . subst hip
         show (q3 (gs.take p) _++[_]).getD (n+p) false=(q3 (gs.take p) _++[_]).getD (n+p) false
         rw [z2 _ _ _ _ hlen1,z2 _ _ _ _ hlen2]
         congr 1
         apply List.map_congr_left
         intro a ha
         have hra:wn n gs o a:=q33 (List.getElem?_eq_getElem hp) hr ha
         by_cases halt:a < n+p
         . exact ih a halt hra
         . rw [lGD _ _ (by omega),lGD _ _ (by omega)]
       . show (q3 (gs.take p) _++[_]).getD i false=(q3 (gs.take p) _++[_]).getD i false
         rw [q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
         exact ih i (by omega) hr
     . have htake:gs.take (p+1)=gs.take p:=by
         rw [List.take_of_length_le (by omega),List.take_of_length_le (by omega)]
       rw [htake]
       by_cases hlt:i < n+p
       . exact ih i hlt hr
       . have hl1:(q3 (gs.take p) (List.ofFn (Function.update x v (!x v)))).length=n+gs.length:=by
           rw [qu,List.take_of_length_le (by omega)];simp
         have hl2:(q3 (gs.take p) (List.ofFn x)).length=n+gs.length:=by
           rw [qu,List.take_of_length_le (by omega)];simp
         rw [lGD _ _ (by omega),lGD _ _ (by omega)]
 have ho_lt:o < n+gs.length:=by
   by_contra hge
   have hfalse:∀ y:Fi n->Bl,val gs n o y=false:=fun y =>
     lGD _ _ (by rw [qu];simp;omega)
   exact hx (by rw [← hev,← hev,hfalse,hfalse])
 have h:=hagree gs.length o ho_lt (q34 n gs o)
 rw [List.take_length] at h
 exact h
open Classical in
lemma q88 {n: ℕ} (f:BFn n) (cap: ℕ) (initTags:Fi n->ℕ)
   (hnc:∃ y y':Fi n->Bl,f y≠f y')
   (hdep:∀ v:Fi n,∃ x:Fi n->Bl,f (Function.update x v (!x v))≠f x)
   (htag:∀ v:Fi n,initTags v=0 \/
     (initTags v=1/\(∃ x y,f (Function.update x v false)≠f (Function.update y v false)) /\
       ∀ s',HCsz n (fun x => f (Function.update x v false)) s'->cap - 1<=s') \/
     (initTags v=3/\(∃ x y,f (Function.update x v false)≠f (Function.update y v false)) /\
       ∀ s',HCsz n (fun x => f (Function.update x v false)) s'->cap - 2<=s'))
   (s: ℕ) (hs:s<=cap) (hc:HCsz n f s):
   ∃ s',s'<=cap /\
     Z19 (invF (n:=n)) meetF joinF (fun _ => false) (fun _ => true) f s'
       (List.ofFn fun i:Fi n => ((fun x:Fi n->Bl => x i),initTags i)):=by
 obtain ⟨gs,o,hm,hlen⟩:=q56 n f s hnc hc
 have hlive0:liveList gs n o 0=List.range n:=by
   have hsub:=(List.filter_sublist (l:=List.range (n+0)) (p:=fun a => decide (q11 n gs o 0 a)))
   simp only [nAZ] at hsub
   refine List.Sublist.eq_of_length hsub ?_
   have hperm:(List.range n).Perm (liveList gs n o 0):=by
     refine (List.perm_ext_iff_of_nodup List.nodup_range (vy gs n o 0)).2 ?_
     intro a
     rw [List.mem_range]
     constructor
     . intro ha;exact q133 hm.hev ⟨a,ha⟩ (hdep ⟨a,ha⟩)
     . intro ha;exact by simpa using ((qw gs n o 0 a).1 ha).1
   exact hperm.length_eq.symm
 set tg: ℕ->ℕ:=fun a => if h:a < n then initTags ⟨a,h⟩ else 0
 have hok0:∀ a ∈ liveList gs n o 0,yf n gs f 0 a (tg a):=by
   intro a ha
   rw [hlive0,List.mem_range] at ha
   have hta:tg a=initTags ⟨a,ha⟩:=by simp [tg,ha]
   rw [hta]
   rcases htag ⟨a,ha⟩ with h0 | ⟨h1,hnc0,hlb⟩ | ⟨h3,hnc0,hlb⟩
   . rw [h0];trivial
   . rw [h1]
     have hbd:=(wz n f gs o ⟨a,ha⟩ (cap - 1) hm.hcl hm.hev hnc0 hlb).2
     refine ⟨⟨a,ha⟩,hnc0,?_,?_⟩
     . simp [v3,elim,wf,ha]
     . simp only [v3,List.take_zero,List.drop_zero,List.length_nil,zero_add]
       have hzero:elim n [] (wf n ⟨a,ha⟩,[])=(wf n ⟨a,ha⟩,[]):=rfl
       rw [hzero];simp only [List.length_nil,zero_add];omega
   . rw [h3]
     have hbd:=(wz n f gs o ⟨a,ha⟩ (cap - 2) hm.hcl hm.hev hnc0 hlb).2
     refine ⟨⟨a,ha⟩,hnc0,?_,?_⟩
     . simp [v3,elim,wf,ha]
     . simp only [v3,List.take_zero,List.drop_zero,List.length_nil,zero_add]
       have hzero:elim n [] (wf n ⟨a,ha⟩,[])=(wf n ⟨a,ha⟩,[]):=rfl
       rw [hzero];simp only [List.length_nil,zero_add];omega
 have htr:=q123 n f gs o hm gs.length 0 (by omega) tg hok0
 refine ⟨gs.length,by omega,?_⟩
 have heq:(liveList gs n o 0).map (fun a => (val gs n a,tg a)) =
     List.ofFn fun i:Fi n => ((fun x:Fi n->Bl => x i),initTags i):=by
   rw [hlive0]
   apply List.ext_getElem
   . simp
   . intro i h1 h2
     have hi:i < n:=by simpa using h2
     simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
     exact Prod.ext (q172 gs n ⟨i,hi⟩) (by simp [tg,hi])
 rw [← heq]
 exact htr
def zm {α:Type} (x:Nat) (f:Nat->α): α:=
 match x with
 | 0 => f 0
 | n+1 => f (Nat.succ n)
lemma v5 {α:Type} (x:Nat) (f:Nat->α):zm x f=f x:=by
 cases x <;> rfl
structure Cfg where
 k:Nat
 sh0:Nat
 sh1:Nat
 shTT:Nat
 all1v:Nat
 goalv:Nat
 lok:Nat
 m0all:Nat
 m0:Nat
 a29_0:Nat
 b5_0:Nat
 m1:Nat
 m12:Nat
 a29_1:Nat
 b5_1:Nat
def q76 (sw:Nat × Nat × Nat × Nat) (w:Nat):Nat:=
 let (d,m01,m10,mEq):=sw
 Nat.lor (Nat.lor (Nat.land w mEq) (Nat.shiftRight (Nat.land w m01) d))
         (Nat.shiftLeft (Nat.land w m10) d)
def ym:Ls (Nat × Nat × Nat × Nat)->Nat->Nat
 | [],w => w
 | sw::rest,w => ym rest (q76 sw w)
def q72 (sh:Nat):Ls (Nat × Nat)->Ls (Nat × Nat)
 | [] => []
 | (w,tg)::rest => zm (Nat.shiftRight w sh) fun v => (v,tg)::q72 sh rest
def wx (g:Ls (Nat × Nat × Nat × Nat)):Ls (Nat × Nat)->Ls (Nat × Nat)
 | [] => []
 | (w,tg)::rest => zm (ym g w) fun v => (v,tg)::wx g rest
def M128:Nat:=0x9e3779b97f4a7c15f39cc0605cedc835
def q211:Nat:=0x517cc1b727220a95b3650d1e9a87c3f1
def q210:Nat:=0xbf58476d1ce4e5b994d049bb133111eb
def q209:Nat:=0x2545f4914f6cdd1d6c62272e07bb0142
def q208 (salt w tg:Nat):Nat:=
 let s:=match tg with
   | 0 => salt
   | 1 => Nat.xor salt q211
   | 2 => Nat.xor salt q210
   | _ => Nat.xor salt q209
 zm (Nat.xor (Nat.xor w (Nat.shiftRight w 61)) s) fun x =>
 Nat.shiftRight (Nat.mul x (Nat.xor x M128)) 104
def q199 (salt:Nat):Nat->Ls (Nat × Nat)->Nat
 | acc,[] => acc
 | acc,(w,tg)::rest => zm (Nat.add acc (q208 salt w tg)) fun acc' => q199 salt acc' rest
def q75 (salt:Nat) (ws:Ls (Nat × Nat)):Nat:=Nat.land (q199 salt 0 ws) 0xFFFFFF
def q205 (T i:Nat):Nat:=Nat.land (Nat.shiftRight T (Nat.mul 24 i)) 0xFFFFFF
def q192 (T i:Nat):Nat:=Nat.land (Nat.shiftRight T (Nat.mul 32 i)) 0xFFFFFFFF
def q167 (T h:Nat):Nat->Nat->Nat->Nat
 | 0,lo,_ => lo
 | fuel+1,lo,hi =>
   if Nat.ble (Nat.add lo 2) hi then
     zm (Nat.div (Nat.add lo hi) 2) fun mid =>
     if Nat.ble (q205 T mid) h then q167 T h fuel mid hi else q167 T h fuel lo mid
   else lo
def q85 (NN FL HT:Nat->Nat) (s h:Nat):Nat:=
 let n:=NN s
 if Nat.beq n 0 then 999999
 else
   let ht:=HT s
   zm (q167 ht h (FL s) 0 n) fun j =>
   if Nat.beq (q205 ht j) h then j else 999999
def twEq (a b:Nat × Nat):Bl:=Nat.beq a.1 b.1&&Nat.beq a.2 b.2
def jy (x:Nat × Nat):Ls (Nat × Nat)->Option (Ls (Nat × Nat))
 | [] => none
 | a::rest =>
   if twEq x a then some rest
   else match jy x rest with
     | none => none
     | some r => some (a::r)
def jk:Ls (Nat × Nat)->Ls (Nat × Nat)->Bl
 | [],[] => true
 | a::as,bs => match jy a bs with
   | none => false
   | some bs' => jk as bs'
 | _,_ => false
def twLt (a b:Nat × Nat):Bl:=
 if Nat.beq a.1 b.1 then Nat.blt a.2 b.2 else Nat.blt a.1 b.1
def q62 (x:Nat × Nat):Ls (Nat × Nat)->Ls (Nat × Nat)
 | [] => [x]
 | a::rest => if twLt x a then x::a::rest else a::q62 x rest
def q125:Ls (Nat × Nat)->Ls (Nat × Nat)
 | [] => []
 | a::rest => q62 a (q125 rest)
def q158:Ls (Nat × Nat)->Ls (Nat × Nat)->Bl
 | [],_ => false
 | _,[] => false
 | a::as,b::bs =>
   if twEq a b then q158 as bs else twLt a b
def q69 (g:Ls (Nat × Nat × Nat × Nat)) (ws:Ls (Nat × Nat)):Ls (Nat × Nat):=
 let ws':=q125 (wx g ws)
 if q158 ws' ws then ws' else ws
def q35:Ls (Ls (Nat × Nat × Nat × Nat))->Ls (Nat × Nat)->Ls (Nat × Nat)
 | [],ws => ws
 | g::rest,ws => q35 rest (q69 g ws)
def q186 (gens:Ls (Ls (Nat × Nat × Nat × Nat))) (ws:Ls (Nat × Nat)):Ls (Nat × Nat):=
 let s0:=q125 ws
 match gens with
 | [] => s0
 | [g] => q69 g s0
 | _ => q35 gens (q35 gens s0)
def qi (m0 w0:Nat):Nat:=
 zm (Nat.land w0 m0) fun a =>
 zm (Nat.land (Nat.shiftRight w0 1) m0) fun b =>
 zm (Nat.land (Nat.shiftRight w0 2) m0) fun c =>
 zm (Nat.xor m0 (Nat.land (Nat.shiftRight w0 3) m0)) fun nd =>
 zm (Nat.xor m0 (Nat.land (Nat.shiftRight w0 4) m0)) fun ne =>
 zm (Nat.xor m0 (Nat.land (Nat.shiftRight w0 5) m0)) fun nf =>
 Nat.sub (Nat.add (Nat.add (Nat.land nd b) (Nat.land nd c)) (Nat.add (Nat.land a ne) (Nat.land a nf)))
         (Nat.land (Nat.land a nd) (Nat.land (Nat.lor b c) (Nat.lor ne nf)))
def yg (sh1 m1 m12 w:Nat):Nat:=
 zm (Nat.shiftRight w sh1) fun w0 =>
 zm (Nat.land w0 m1) fun a =>
 zm (Nat.land (Nat.shiftRight w0 1) m1) fun b =>
 zm (Nat.land (Nat.shiftRight w0 2) m1) fun c =>
 zm (Nat.land (Nat.shiftRight w0 3) m1) fun d =>
 zm (Nat.land (Nat.shiftRight w0 4) m1) fun e =>
 zm (Nat.land (Nat.shiftRight w0 5) m1) fun f =>
 zm (Nat.xor m1 d) fun nd =>
 zm (Nat.xor m1 e) fun ne =>
 zm (Nat.xor m1 f) fun nf =>
 zm (Nat.xor m1 a) fun na =>
 zm (Nat.xor m1 b) fun nb =>
 zm (Nat.xor m1 c) fun nc =>
 zm (Nat.sub (Nat.add (Nat.add (Nat.land nd b) (Nat.land nd c)) (Nat.add (Nat.land a ne) (Nat.land a nf)))
                (Nat.land (Nat.land a nd) (Nat.land (Nat.lor b c) (Nat.lor ne nf)))) fun v1 =>
 zm (Nat.sub (Nat.add (Nat.add (Nat.land d nb) (Nat.land d nc)) (Nat.add (Nat.land na e) (Nat.land na f)))
                (Nat.land (Nat.land na d) (Nat.land (Nat.lor nb nc) (Nat.lor e f)))) fun v2 =>
 zm (Nat.lor v1 v2) fun u =>
 zm (Nat.land u m12) fun hi =>
 Nat.lor hi (Nat.lor (Nat.lor (Nat.land v1 (Nat.shiftRight v1 1)) (Nat.land v2 (Nat.shiftRight v2 1)))
                     (Nat.land (Nat.land u m1) (Nat.xor m1 (Nat.shiftRight hi 1))))
inductive PList where
 | nil:PList
 | cons (w tg alo ahi nahi cw uw a0 v0w v1w postC postU postV0 postV1:Nat) (tail:PList):PList
def kt (c:Cfg):Ls (Nat × Nat)->Nat × Nat × Nat × Nat × PList
 | [] => (0,0,0,0,PList.nil)
 | (w,tg)::rest =>
   let (pC,pU,pV0,pV1,tl):=kt c rest
   let alo:=Nat.land w c.lok
   let ahi:=Nat.land (Nat.shiftRight w c.k) c.lok
   let nahi:=Nat.xor c.lok ahi
   let cw:=Nat.xor alo ahi
   let uw:=Nat.land cw ahi
   let a0:=Nat.land (Nat.shiftRight w c.sh0) c.m0all
   let v0w:=qi c.m0 a0
   let v1w:=yg c.sh1 c.m1 c.m12 w
   (Nat.lor cw pC,Nat.lor uw pU,Nat.add v0w pV0,Nat.add v1w pV1,
    PList.cons w tg alo ahi nahi cw uw a0 v0w v1w pC pU pV0 pV1 tl)
def q164:Ls (Nat × Nat)->Nat
 | [] => 0
 | _::rest => Nat.add 1 (q164 rest)
def yz (x:Nat):Ls (Nat × Nat)->Bl
 | [] => false
 | (a,_)::rest => if Nat.beq x a then true else yz x rest
def qx:Ls (Nat × Nat)->Ls (Nat × Nat)->Ls (Nat × Nat)
 | [],ys => ys
 | a::xs,ys => qx xs (a::ys)
def Z11:PList->Ls (Nat × Nat)
 | PList.nil => []
 | PList.cons w tg _ _ _ _ _ _ _ _ _ _ _ _ tl => (w,tg)::Z11 tl
def qj (all1v:Nat) (ws:Ls (Nat × Nat)) (w:Nat):Bl:=
 !(Nat.beq w 0)&&!(Nat.beq w all1v)&&!(yz w ws)
def qb (c:Cfg) (v0Acc v0w:Nat):Bl:=
 Nat.beq (Nat.land (Nat.add (Nat.add v0Acc v0w) c.a29_0) c.b5_0) c.b5_0
def z3 (c:Cfg) (v1Tot:Nat):Bl:=
 Nat.beq (Nat.land (Nat.add v1Tot c.a29_1) c.b5_1) c.b5_1
def ke (c:Cfg) (ws:Ls (Nat × Nat)) (onSurv:Ls (Nat × Nat)->Bl)
   (a ta alo nahi a0:Nat) (pre:Ls (Nat × Nat)):Nat->Nat->Ls (Nat × Nat)->PList->Bl
 | _,_,_,PList.nil => false
 | pmU,pmV0,mid,PList.cons b tb blo _ nbhi _ ub b0 v0b _ _ postU postV0 _ post =>
   let missU:=Nat.xor c.lok (Nat.lor pmU postU)
   let orHit:=
     !(Nat.beq ta 2)&&!(Nat.beq tb 2) &&
     Nat.beq (Nat.land missU (Nat.lor alo blo)) 0 &&
     qb c (Nat.add pmV0 postV0) (qi c.m0 (Nat.lor a0 b0)) &&
     (let w:=Nat.lor a b;qj c.all1v ws w&&onSurv ((w,0)::qx pre (qx mid (Z11 post))))
   if orHit then true
   else
     let andHit:=
       !(Nat.beq ta 1)&&!(Nat.beq tb 1) &&
       Nat.beq (Nat.land missU (Nat.lor nahi nbhi)) 0 &&
       qb c (Nat.add pmV0 postV0) (qi c.m0 (Nat.land a0 b0)) &&
       (let w:=Nat.land a b;let wt:=if Nat.beq ta 3||Nat.beq tb 3 then 1 else 0;
        qj c.all1v ws w&&onSurv ((w,wt)::qx pre (qx mid (Z11 post))))
     if andHit then true
     else ke c ws onSurv a ta alo nahi a0 pre
       (Nat.lor pmU ub) (Nat.add pmV0 v0b) ((b,tb)::mid) post
def q98 (c:Cfg) (ws:Ls (Nat × Nat)) (onSurv:Ls (Nat × Nat)->Bl):
   Nat->Nat->Ls (Nat × Nat)->PList->Bl
 | _,_,_,PList.nil => false
 | preU,preV0,pre,PList.cons a ta alo _ nahi _ ua a0 v0a _ _ _ _ _ suf =>
   if ke c ws onSurv a ta alo nahi a0 pre preU preV0 [] suf then true
   else q98 c ws onSurv (Nat.lor preU ua) (Nat.add preV0 v0a) ((a,ta)::pre) suf
def vx (c:Cfg) (ws:Ls (Nat × Nat)) (onSurv:Ls (Nat × Nat)->Bl)
   (a ta alo nahi a0 v0a:Nat) (pre:Ls (Nat × Nat)):Nat->Nat->Ls (Nat × Nat)->PList->Bl
 | _,_,_,PList.nil => false
 | pmU,pmV0,mid,PList.cons b tb blo _ nbhi _ ub b0 v0b _ _ postU postV0 _ post =>
   let missU:=Nat.xor c.lok (Nat.lor pmU postU)
   let orHit:=
     if Nat.beq ta 2||Nat.beq tb 2 then false
     else
       let okOrA:=Nat.beq (Nat.land missU alo) 0
       let okOrB:=Nat.beq (Nat.land missU blo) 0
       if okOrA then
         let w:=Nat.lor a b
         let rV0:=Nat.add pmV0 postV0
         let v0w:=qi c.m0 (Nat.lor a0 b0)
         if okOrB&&qj c.all1v ws w&&onSurv ((w,0)::qx pre (qx mid (Z11 post))) then true
         else if !(Nat.beq ta 1)&&qb c (Nat.add rV0 v0a) v0w&&qj c.all1v ws w &&
                 onSurv ((w,0)::(a,if Nat.beq ta 3 then 1 else 0)::qx pre (qx mid (Z11 post))) then true
         else !(Nat.beq tb 1)&&okOrB&&qb c (Nat.add rV0 v0b) v0w&&qj c.all1v ws w &&
              onSurv ((w,0)::(b,if Nat.beq tb 3 then 1 else 0)::qx pre (qx mid (Z11 post)))
       else if okOrB&&!(Nat.beq tb 1) then
         let w:=Nat.lor a b
         let rV0:=Nat.add pmV0 postV0
         qb c (Nat.add rV0 v0b) (qi c.m0 (Nat.lor a0 b0))&&qj c.all1v ws w &&
         onSurv ((w,0)::(b,if Nat.beq tb 3 then 1 else 0)::qx pre (qx mid (Z11 post)))
       else false
   if orHit then true
   else
     let andHit:=
       if Nat.beq ta 1||Nat.beq tb 1 then false
       else
         let okAndA:=Nat.beq (Nat.land missU nahi) 0
         let okAndB:=Nat.beq (Nat.land missU nbhi) 0
         if okAndA then
           let w:=Nat.land a b
           let wt:=if Nat.beq ta 3||Nat.beq tb 3 then 1 else 0
           let rV0:=Nat.add pmV0 postV0
           let v0w:=qi c.m0 (Nat.land a0 b0)
           if okAndB&&qj c.all1v ws w&&onSurv ((w,wt)::qx pre (qx mid (Z11 post))) then true
           else if Nat.beq ta 0&&qb c (Nat.add rV0 v0a) v0w&&qj c.all1v ws w &&
                   onSurv ((w,wt)::(a,0)::qx pre (qx mid (Z11 post))) then true
           else Nat.beq tb 0&&okAndB&&qb c (Nat.add rV0 v0b) v0w&&qj c.all1v ws w &&
                onSurv ((w,wt)::(b,0)::qx pre (qx mid (Z11 post)))
         else if okAndB&&Nat.beq tb 0 then
           let w:=Nat.land a b
           let wt:=if Nat.beq ta 3 then 1 else 0
           let rV0:=Nat.add pmV0 postV0
           qb c (Nat.add rV0 v0b) (qi c.m0 (Nat.land a0 b0))&&qj c.all1v ws w &&
           onSurv ((w,wt)::(b,0)::qx pre (qx mid (Z11 post)))
         else false
     if andHit then true
     else vx c ws onSurv a ta alo nahi a0 v0a pre
       (Nat.lor pmU ub) (Nat.add pmV0 v0b) ((b,tb)::mid) post
def js (c:Cfg) (ws:Ls (Nat × Nat)) (onSurv:Ls (Nat × Nat)->Bl):
   Nat->Nat->Ls (Nat × Nat)->PList->Bl
 | _,_,_,PList.nil => false
 | preU,preV0,pre,PList.cons a ta alo _ nahi _ ua a0 v0a _ _ _ _ _ suf =>
   if vx c ws onSurv a ta alo nahi a0 v0a pre preU preV0 [] suf then true
   else js c ws onSurv (Nat.lor preU ua) (Nat.add preV0 v0a) ((a,ta)::pre) suf
def we (c:Cfg) (ws:Ls (Nat × Nat))
   (a ta alo nahi a0 v0a:Nat):Nat->Nat->PList->Bl
 | _,_,PList.nil => false
 | pmU,pmV0,PList.cons b tb blo _ nbhi _ ub b0 v0b _ _ postU postV0 _ post =>
   let missU:=Nat.xor c.lok (Nat.lor pmU postU)
   let orHit:=
     if Nat.beq ta 2||Nat.beq tb 2 then false
     else
       let okOrA:=Nat.beq (Nat.land missU alo) 0
       let okOrB:=Nat.beq (Nat.land missU blo) 0
       if okOrA then
         let w:=Nat.lor a b
         let rV0:=Nat.add pmV0 postV0
         let v0w:=qi c.m0 (Nat.lor a0 b0)
         (okOrB&&qj c.all1v ws w) ||
         (!(Nat.beq ta 1)&&qb c (Nat.add rV0 v0a) v0w&&qj c.all1v ws w) ||
         (!(Nat.beq tb 1)&&okOrB&&qb c (Nat.add rV0 v0b) v0w&&qj c.all1v ws w)
       else if okOrB&&!(Nat.beq tb 1) then
         qb c (Nat.add (Nat.add pmV0 postV0) v0b) (qi c.m0 (Nat.lor a0 b0))&&qj c.all1v ws (Nat.lor a b)
       else false
   if orHit then true
   else
     let andHit:=
       if Nat.beq ta 1||Nat.beq tb 1 then false
       else
         let okAndA:=Nat.beq (Nat.land missU nahi) 0
         let okAndB:=Nat.beq (Nat.land missU nbhi) 0
         if okAndA then
           let w:=Nat.land a b
           let rV0:=Nat.add pmV0 postV0
           let v0w:=qi c.m0 (Nat.land a0 b0)
           (okAndB&&qj c.all1v ws w) ||
           (Nat.beq ta 0&&qb c (Nat.add rV0 v0a) v0w&&qj c.all1v ws w) ||
           (Nat.beq tb 0&&okAndB&&qb c (Nat.add rV0 v0b) v0w&&qj c.all1v ws w)
         else if okAndB&&Nat.beq tb 0 then
           qb c (Nat.add (Nat.add pmV0 postV0) v0b) (qi c.m0 (Nat.land a0 b0))&&qj c.all1v ws (Nat.land a b)
         else false
     if andHit then true
     else we c ws a ta alo nahi a0 v0a (Nat.lor pmU ub) (Nat.add pmV0 v0b) post
def q26 (c:Cfg) (ws:Ls (Nat × Nat)):Nat->Nat->PList->Bl
 | _,_,PList.nil => false
 | preU,preV0,PList.cons a ta alo _ nahi _ ua a0 v0a _ _ _ _ _ suf =>
   if we c ws a ta alo nahi a0 v0a preU preV0 suf then true
   else q26 c ws (Nat.lor preU ua) (Nat.add preV0 v0a) suf
def w7 (c:Cfg) (ws:Ls (Nat × Nat)) (onSurv:Ls (Nat × Nat)->Bl):
   Nat->Nat->Ls (Nat × Nat)->PList->Bl
 | _,_,_,PList.nil => false
 | preU,preV0,pre,PList.cons a ta alo _ _ cw ua a0 v0a _ _ postU postV0 _ suf =>
   let hit:=
     !(Nat.beq ta 1)&&!(Nat.beq ta 2) &&
     (let uw:=Nat.land cw alo;
      Nat.beq (Nat.lor (Nat.lor preU postU) uw) c.lok &&
      qb c (Nat.add preV0 postV0) (qi c.m0 (Nat.xor a0 c.m0all)) &&
      (let w:=Nat.xor a c.all1v;let wt:=if Nat.beq ta 3 then 2 else 0;
       qj c.all1v ws w&&onSurv ((w,wt)::qx pre (Z11 suf))))
   if hit then true
   else w7 c ws onSurv (Nat.lor preU ua) (Nat.add preV0 v0a) ((a,ta)::pre) suf
def kd (c:Cfg) (ws:Ls (Nat × Nat)) (hasUp:Bl) (onSurv:Ls (Nat × Nat)->Bl)
   (a ta alo ahi nahi a0 v0a:Nat) (pre:Ls (Nat × Nat)):
   Nat->Nat->Nat->Nat->Ls (Nat × Nat)->PList->Bl
 | _,_,_,_,_,PList.nil => false
 | pmC,pmU,pmV0,pmV1,mid,PList.cons b tb blo bhi nbhi cb ub b0 v0b v1b postC postU postV0 postV1 post =>
   let rC:=Nat.lor pmC postC
   let rV1:=Nat.add pmV1 postV1
   let missU:=Nat.xor c.lok (Nat.lor pmU postU)
   let orHit:=
     if Nat.beq ta 2||Nat.beq tb 2 then false
     else
       let w:=Nat.lor a b
       let cw:=Nat.xor (Nat.lor alo blo) (Nat.lor ahi bhi)
       if hasUp then
         let okA:=Nat.beq (Nat.land missU alo) 0
         let okB:=Nat.beq (Nat.land missU blo) 0
         let rV0:=Nat.add pmV0 postV0
         let v0w:=qi c.m0 (Nat.lor a0 b0)
         if Nat.beq (Nat.lor rC cw) c.lok&&((okA&&okB)||z3 c (Nat.add rV1 (yg c.sh1 c.m1 c.m12 w))) &&
            qj c.all1v ws w&&onSurv ((w,0)::qx pre (qx mid (Z11 post))) then true
         else if !(Nat.beq ta 1)&&okA&&qb c (Nat.add rV0 v0a) v0w&&qj c.all1v ws w &&
                 onSurv ((w,0)::(a,if Nat.beq ta 3 then 1 else 0)::qx pre (qx mid (Z11 post))) then true
         else !(Nat.beq tb 1)&&okB&&qb c (Nat.add rV0 v0b) v0w&&qj c.all1v ws w &&
              onSurv ((w,0)::(b,if Nat.beq tb 3 then 1 else 0)::qx pre (qx mid (Z11 post)))
       else
         Nat.beq (Nat.lor rC cw) c.lok&&z3 c (Nat.add rV1 (yg c.sh1 c.m1 c.m12 w)) &&
         qj c.all1v ws w&&onSurv ((w,0)::qx pre (qx mid (Z11 post)))
   if orHit then true
   else
     let andHit:=
       if Nat.beq ta 1||Nat.beq tb 1 then false
       else
         let w:=Nat.land a b
         let wt:=if Nat.beq ta 3||Nat.beq tb 3 then 1 else 0
         let cw:=Nat.xor (Nat.land alo blo) (Nat.land ahi bhi)
         if hasUp then
           let okA:=Nat.beq (Nat.land missU nahi) 0
           let okB:=Nat.beq (Nat.land missU nbhi) 0
           let rV0:=Nat.add pmV0 postV0
           let v0w:=qi c.m0 (Nat.land a0 b0)
           if Nat.beq (Nat.lor rC cw) c.lok&&((okA&&okB)||z3 c (Nat.add rV1 (yg c.sh1 c.m1 c.m12 w))) &&
              qj c.all1v ws w&&onSurv ((w,wt)::qx pre (qx mid (Z11 post))) then true
           else if Nat.beq ta 0&&okA&&qb c (Nat.add rV0 v0a) v0w&&qj c.all1v ws w &&
                   onSurv ((w,wt)::(a,0)::qx pre (qx mid (Z11 post))) then true
           else Nat.beq tb 0&&okB&&qb c (Nat.add rV0 v0b) v0w&&qj c.all1v ws w &&
                onSurv ((w,wt)::(b,0)::qx pre (qx mid (Z11 post)))
         else
           Nat.beq (Nat.lor rC cw) c.lok&&z3 c (Nat.add rV1 (yg c.sh1 c.m1 c.m12 w)) &&
           qj c.all1v ws w&&onSurv ((w,wt)::qx pre (qx mid (Z11 post)))
     if andHit then true
     else kd c ws hasUp onSurv a ta alo ahi nahi a0 v0a pre
       (Nat.lor pmC cb) (Nat.lor pmU ub) (Nat.add pmV0 v0b) (Nat.add pmV1 v1b) ((b,tb)::mid) post
def q96 (c:Cfg) (ws:Ls (Nat × Nat)) (hasUp:Bl) (onSurv:Ls (Nat × Nat)->Bl):
   Nat->Nat->Nat->Nat->Ls (Nat × Nat)->PList->Bl
 | _,_,_,_,_,PList.nil => false
 | preC,preU,preV0,preV1,pre,PList.cons a ta alo ahi nahi ca ua a0 v0a v1a _ _ _ _ suf =>
   if kd c ws hasUp onSurv a ta alo ahi nahi a0 v0a pre preC preU preV0 preV1 [] suf then true
   else q96 c ws hasUp onSurv (Nat.lor preC ca) (Nat.lor preU ua) (Nat.add preV0 v0a) (Nat.add preV1 v1a) ((a,ta)::pre) suf
def w6 (c:Cfg) (ws:Ls (Nat × Nat)) (onSurv:Ls (Nat × Nat)->Bl):
   Nat->Nat->Nat->Nat->Ls (Nat × Nat)->PList->Bl
 | _,_,_,_,_,PList.nil => false
 | preC,preU,preV0,preV1,pre,PList.cons a ta alo _ _ ca ua a0 v0a v1a postC postU postV0 postV1 suf =>
   let hit:=
     if Nat.beq ta 1||Nat.beq ta 2 then false
     else
       let w:=Nat.xor a c.all1v
       let wt:=if Nat.beq ta 3 then 2 else 0
       let uw:=Nat.land ca alo
       let rC:=Nat.lor preC postC
       let rU:=Nat.lor preU postU
       let rV0:=Nat.add preV0 postV0
       let rV1:=Nat.add preV1 postV1
       (Nat.beq (Nat.lor rC ca) c.lok &&
        (Nat.beq (Nat.lor rU uw) c.lok||z3 c (Nat.add rV1 v1a)) &&
        qj c.all1v ws w&&onSurv ((w,wt)::qx pre (Z11 suf))) ||
       (Nat.beq ta 0&&Nat.beq (Nat.lor rU ca) c.lok &&
        qb c (Nat.add rV0 v0a) (qi c.m0 (Nat.xor a0 c.m0all)) &&
        qj c.all1v ws w&&onSurv ((w,0)::(a,0)::qx pre (Z11 suf)))
   if hit then true
   else w6 c ws onSurv (Nat.lor preC ca) (Nat.lor preU ua) (Nat.add preV0 v0a) (Nat.add preV1 v1a) ((a,ta)::pre) suf
def kc (c:Cfg) (ws:Ls (Nat × Nat)) (hasUp:Bl) (totV0:Nat) (onSurv:Ls (Nat × Nat)->Bl)
   (a ta alo ahi nahi ca a0 v1a:Nat) (pre:Ls (Nat × Nat)):
   Nat->Nat->Nat->Ls (Nat × Nat)->PList->Bl
 | _,_,_,_,PList.nil => false
 | pmC,pmU,pmV1,mid,PList.cons b tb blo bhi nbhi cb ub b0 _ v1b postC postU _ postV1 post =>
   let rC:=Nat.lor pmC postC
   let rV1:=Nat.add pmV1 postV1
   let missU:=Nat.xor c.lok (Nat.lor pmU postU)
   let rest:=qx pre (qx mid (Z11 post))
   let orHit:=
     if Nat.beq ta 2||Nat.beq tb 2 then false
     else
       let w:=Nat.lor a b
       let cw:=Nat.xor (Nat.lor alo blo) (Nat.lor ahi bhi)
       let v1w:=yg c.sh1 c.m1 c.m12 w
       let ta':=if Nat.beq ta 3 then 1 else 0
       let tb':=if Nat.beq tb 3 then 1 else 0
       if hasUp then
         let okA:=Nat.beq (Nat.land missU alo) 0
         let okB:=Nat.beq (Nat.land missU blo) 0
         (Nat.beq (Nat.lor rC cw) c.lok&&qj c.all1v ws w&&onSurv ((w,0)::rest)) ||
         (!(Nat.beq ta 1)&&Nat.beq (Nat.lor (Nat.lor rC ca) cw) c.lok&&(okA||z3 c (Nat.add (Nat.add rV1 v1a) v1w))&&qj c.all1v ws w&&onSurv ((w,0)::(a,ta')::rest)) ||
         (!(Nat.beq tb 1)&&Nat.beq (Nat.lor (Nat.lor rC cb) cw) c.lok&&(okB||z3 c (Nat.add (Nat.add rV1 v1b) v1w))&&qj c.all1v ws w&&onSurv ((w,0)::(b,tb')::rest)) ||
         (!(Nat.beq ta 1)&&!(Nat.beq tb 1)&&qb c totV0 (qi c.m0 (Nat.lor a0 b0))&&qj c.all1v ws w&&onSurv ((w,0)::(a,ta')::(b,tb')::rest))
       else
         (Nat.beq (Nat.lor rC cw) c.lok&&qj c.all1v ws w&&onSurv ((w,0)::rest)) ||
         (!(Nat.beq ta 1)&&Nat.beq (Nat.lor (Nat.lor rC ca) cw) c.lok&&z3 c (Nat.add (Nat.add rV1 v1a) v1w)&&qj c.all1v ws w&&onSurv ((w,0)::(a,ta')::rest)) ||
         (!(Nat.beq tb 1)&&Nat.beq (Nat.lor (Nat.lor rC cb) cw) c.lok&&z3 c (Nat.add (Nat.add rV1 v1b) v1w)&&qj c.all1v ws w&&onSurv ((w,0)::(b,tb')::rest))
   if orHit then true
   else
     let andHit:=
       if Nat.beq ta 1||Nat.beq tb 1 then false
       else
         let w:=Nat.land a b
         let wt:=if Nat.beq ta 3||Nat.beq tb 3 then 1 else 0
         let cw:=Nat.xor (Nat.land alo blo) (Nat.land ahi bhi)
         let v1w:=yg c.sh1 c.m1 c.m12 w
         if hasUp then
           let okA:=Nat.beq (Nat.land missU nahi) 0
           let okB:=Nat.beq (Nat.land missU nbhi) 0
           (Nat.beq (Nat.lor rC cw) c.lok&&qj c.all1v ws w&&onSurv ((w,wt)::rest)) ||
           (Nat.beq ta 0&&Nat.beq (Nat.lor (Nat.lor rC ca) cw) c.lok&&(okA||z3 c (Nat.add (Nat.add rV1 v1a) v1w))&&qj c.all1v ws w&&onSurv ((w,wt)::(a,0)::rest)) ||
           (Nat.beq tb 0&&Nat.beq (Nat.lor (Nat.lor rC cb) cw) c.lok&&(okB||z3 c (Nat.add (Nat.add rV1 v1b) v1w))&&qj c.all1v ws w&&onSurv ((w,wt)::(b,0)::rest)) ||
           (Nat.beq ta 0&&Nat.beq tb 0&&qb c totV0 (qi c.m0 (Nat.land a0 b0))&&qj c.all1v ws w&&onSurv ((w,0)::ws))
         else
           (Nat.beq (Nat.lor rC cw) c.lok&&qj c.all1v ws w&&onSurv ((w,wt)::rest)) ||
           (Nat.beq ta 0&&Nat.beq (Nat.lor (Nat.lor rC ca) cw) c.lok&&z3 c (Nat.add (Nat.add rV1 v1a) v1w)&&qj c.all1v ws w&&onSurv ((w,wt)::(a,0)::rest)) ||
           (Nat.beq tb 0&&Nat.beq (Nat.lor (Nat.lor rC cb) cw) c.lok&&z3 c (Nat.add (Nat.add rV1 v1b) v1w)&&qj c.all1v ws w&&onSurv ((w,wt)::(b,0)::rest))
     if andHit then true
     else kc c ws hasUp totV0 onSurv a ta alo ahi nahi ca a0 v1a pre
       (Nat.lor pmC cb) (Nat.lor pmU ub) (Nat.add pmV1 v1b) ((b,tb)::mid) post
def q94 (c:Cfg) (ws:Ls (Nat × Nat)) (hasUp:Bl) (totV0:Nat) (onSurv:Ls (Nat × Nat)->Bl):
   Nat->Nat->Nat->Ls (Nat × Nat)->PList->Bl
 | _,_,_,_,PList.nil => false
 | preC,preU,preV1,pre,PList.cons a ta alo ahi nahi ca ua a0 _ v1a _ _ _ _ suf =>
   if kc c ws hasUp totV0 onSurv a ta alo ahi nahi ca a0 v1a pre preC preU preV1 [] suf then true
   else q94 c ws hasUp totV0 onSurv (Nat.lor preC ca) (Nat.lor preU ua) (Nat.add preV1 v1a) ((a,ta)::pre) suf
def w5 (c:Cfg) (ws:Ls (Nat × Nat)) (onSurv:Ls (Nat × Nat)->Bl):
   Nat->Ls (Nat × Nat)->PList->Bl
 | _,_,PList.nil => false
 | preC,pre,PList.cons a ta _ _ _ ca _ _ _ _ postC _ _ _ suf =>
   let hit:=
     !(Nat.beq ta 1)&&!(Nat.beq ta 2) &&
     (let w:=Nat.xor a c.all1v;let wt:=if Nat.beq ta 3 then 2 else 0;
      qj c.all1v ws w &&
      ((Nat.beq (Nat.lor (Nat.lor preC postC) ca) c.lok&&onSurv ((w,wt)::qx pre (Z11 suf))) ||
       (Nat.beq ta 0&&onSurv ((w,0)::ws))))
   if hit then true
   else w5 c ws onSurv (Nat.lor preC ca) ((a,ta)::pre) suf
def k9 (c:Cfg) (ws:Ls (Nat × Nat)) (onSurv:Ls (Nat × Nat)->Bl)
   (a ta alo ahi ca:Nat) (pre:Ls (Nat × Nat)):Nat->Ls (Nat × Nat)->PList->Bl
 | _,_,PList.nil => false
 | pmC,mid,PList.cons b tb blo bhi _ cb _ _ _ _ postC _ _ _ post =>
   let rC:=Nat.lor pmC postC
   let rest:=qx pre (qx mid (Z11 post))
   let orHit:=
     !(Nat.beq ta 2)&&!(Nat.beq tb 2) &&
     (let w:=Nat.lor a b
      let cw:=Nat.xor (Nat.lor alo blo) (Nat.lor ahi bhi)
      let ta':=if Nat.beq ta 3 then 1 else 0
      let tb':=if Nat.beq tb 3 then 1 else 0
      qj c.all1v ws w &&
      ((Nat.beq (Nat.lor rC cw) c.lok&&onSurv ((w,0)::rest)) ||
       (!(Nat.beq ta 1)&&Nat.beq (Nat.lor (Nat.lor rC ca) cw) c.lok&&onSurv ((w,0)::(a,ta')::rest)) ||
       (!(Nat.beq tb 1)&&Nat.beq (Nat.lor (Nat.lor rC cb) cw) c.lok&&onSurv ((w,0)::(b,tb')::rest)) ||
       (!(Nat.beq ta 1)&&!(Nat.beq tb 1)&&onSurv ((w,0)::(a,ta')::(b,tb')::rest))))
   if orHit then true
   else
     let andHit:=
       !(Nat.beq ta 1)&&!(Nat.beq tb 1) &&
       (let w:=Nat.land a b
        let wt:=if Nat.beq ta 3||Nat.beq tb 3 then 1 else 0
        let cw:=Nat.xor (Nat.land alo blo) (Nat.land ahi bhi)
        qj c.all1v ws w &&
        ((Nat.beq (Nat.lor rC cw) c.lok&&onSurv ((w,wt)::rest)) ||
         (Nat.beq ta 0&&Nat.beq (Nat.lor (Nat.lor rC ca) cw) c.lok&&onSurv ((w,wt)::(a,0)::rest)) ||
         (Nat.beq tb 0&&Nat.beq (Nat.lor (Nat.lor rC cb) cw) c.lok&&onSurv ((w,wt)::(b,0)::rest)) ||
         (Nat.beq ta 0&&Nat.beq tb 0&&onSurv ((w,0)::ws))))
     if andHit then true
     else k9 c ws onSurv a ta alo ahi ca pre (Nat.lor pmC cb) ((b,tb)::mid) post
def q92 (c:Cfg) (ws:Ls (Nat × Nat)) (onSurv:Ls (Nat × Nat)->Bl):
   Nat->Ls (Nat × Nat)->PList->Bl
 | _,_,PList.nil => false
 | preC,pre,PList.cons a ta alo ahi _ ca _ _ _ _ _ _ _ _ suf =>
   if k9 c ws onSurv a ta alo ahi ca pre preC [] suf then true
   else q92 c ws onSurv (Nat.lor preC ca) ((a,ta)::pre) suf
def j6 (c:Cfg) (ws:Ls (Nat × Nat)):Bl:=
 match ws with
 | [(a,_)] => Nat.beq (Nat.xor a c.all1v) c.goalv
 | [(a,_),(b,_)] => Nat.beq (Nat.lor a b) c.goalv||Nat.beq (Nat.land a b) c.goalv
 | _ => false
def Z110 (c:Cfg) (s:Nat) (ws:Ls (Nat × Nat)) (onSurv:Ls (Nat × Nat)->Bl):Bl:=
 if Nat.beq s 0 then j6 c ws
 else
   let len:=q164 ws
   let slack:=Nat.sub (Nat.add s 2) len
   let (_,totU,totV0,totV1,pl):=kt c ws
   let hasUp:=Nat.beq totU c.lok
   match slack with
   | 0 => hasUp&&q98 c ws onSurv 0 0 [] pl
   | 1 =>
     let hasSym1:=z3 c totV1
     if hasSym1 then w7 c ws onSurv 0 0 [] pl||q96 c ws hasUp onSurv 0 0 0 0 [] pl
     else hasUp&&js c ws onSurv 0 0 [] pl
   | 2 => w6 c ws onSurv 0 0 0 0 [] pl||q94 c ws hasUp totV0 onSurv 0 0 0 [] pl
   | _ => w5 c ws onSurv 0 [] pl||q92 c ws onSurv 0 [] pl
def Z33 (c:Cfg) (s:Nat) (ws:Ls (Nat × Nat)):Bl:=
 if Nat.beq s 0 then j6 c ws
 else
   let len:=q164 ws
   let slack:=Nat.sub (Nat.add s 2) len
   let (_,totU,totV0,totV1,pl):=kt c ws
   let hasUp:=Nat.beq totU c.lok
   match slack with
   | 0 => hasUp&&q98 c ws (fun _ => true) 0 0 [] pl
   | 1 =>
     let hasSym1:=z3 c totV1
     if hasSym1 then w7 c ws (fun _ => true) 0 0 [] pl||q96 c ws hasUp (fun _ => true) 0 0 0 0 [] pl
     else hasUp&&q26 c ws 0 0 pl
   | 2 => w6 c ws (fun _ => true) 0 0 0 0 [] pl||q94 c ws hasUp totV0 (fun _ => true) 0 0 0 [] pl
   | _ => w5 c ws (fun _ => true) 0 [] pl||q92 c ws (fun _ => true) 0 [] pl
def q42 (pid:Nat):Nat->Nat->Nat × Nat
 | 0,j => (0,j)
 | fuel+1,j =>
   let t:=Nat.div (Nat.mul (Nat.add j 1) j) 2
   if Nat.ble t pid then q42 pid fuel (Nat.add j 1)
   else (Nat.sub pid (Nat.div (Nat.mul j (Nat.sub j 1)) 2),j)
def jw:Nat->Ls (Nat × Nat)->Nat × Nat
 | _,[] => (0,0)
 | 0,a::_ => a
 | k+1,_::rest => jw k rest
def q38:Nat->Ls (Nat × Nat)->Ls (Nat × Nat)
 | _,[] => []
 | 0,_::rest => rest
 | k+1,a::rest => a::q38 k rest
def q203 (all1v code:Nat) (ws:Ls (Nat × Nat)):Ls (Nat × Nat):=
 if Nat.ble code 32 then
   zm (Nat.sub code 1) fun c =>
   zm (Nat.shiftRight c 1) fun i =>
   let save:=Nat.beq (Nat.land c 1) 1
   let (a,ta):=jw i ws
   let wt:=if Nat.beq ta 3 then 2 else 0
   zm (Nat.xor a all1v) fun w =>
   let r:=q38 i ws
   if save then (w,wt)::(a,0)::r else (w,wt)::r
 else
   zm (Nat.sub code 33) fun rem =>
   let kb:=Nat.beq (Nat.land rem 1) 1
   let ka:=Nat.beq (Nat.land (Nat.shiftRight rem 1) 1) 1
   let conj:=Nat.beq (Nat.land (Nat.shiftRight rem 2) 1) 1
   let (i,j):=q42 (Nat.shiftRight rem 3) 16 1
   let (a,ta):=jw i ws
   let (b,tb):=jw j ws
   let r:=q38 i (q38 j ws)
   if conj then
     let wt:=if Nat.beq ta 3||Nat.beq tb 3 then 1 else 0
     zm (Nat.land a b) fun w =>
     let r1:=if kb then (b,0)::r else r
     let r2:=if ka then (a,0)::r1 else r1
     (w,wt)::r2
   else
     zm (Nat.lor a b) fun w =>
     let r1:=if kb then (b,if Nat.beq tb 3 then 1 else 0)::r else r
     let r2:=if ka then (a,if Nat.beq ta 3 then 1 else 0)::r1 else r1
     (w,0)::r2
def q120 (all1v:Nat) (xs:Ls (Nat × Nat)) (PT:Nat->Nat):Nat->Nat->Nat->Ls (Nat × Nat)
 | 0,_,_ => xs
 | d+1,s,j =>
   zm (q192 (PT s) j) fun e =>
   zm (Nat.land e 1023) fun code =>
   if Nat.beq code 0 then xs
   else zm (Nat.land (Nat.shiftRight e 10) 8191) fun pidx =>
     q203 all1v code (q120 all1v xs PT d (Nat.add s 1) pidx)
def Rgen (all1v cap:Nat) (xs:Ls (Nat × Nat)) (PT:Nat->Nat) (s j:Nat):Ls (Nat × Nat):=
 q120 all1v xs PT (Nat.sub cap s) s j
def vm (salt:Nat) (Rtt:Nat->Nat->Ls (Nat × Nat)) (NN FL HT:Nat->Nat)
   (s:Nat):Ls (Ls (Nat × Nat × Nat × Nat))->Ls (Nat × Nat)->Bl
 | [],ztt =>
   zm (q75 salt ztt) fun h =>
   zm (q85 NN FL HT s h) fun j =>
   !(Nat.beq j 999999)&&jk ztt (Rtt s j)
 | g::rest,ztt =>
   zm (q75 salt ztt) fun h =>
   zm (q85 NN FL HT s h) fun j =>
   if !(Nat.beq j 999999)&&jk ztt (Rtt s j) then true
   else vm salt Rtt NN FL HT s rest (wx g ztt)
def Z45 (shTT salt:Nat) (path:Ls (Ls (Nat × Nat × Nat × Nat)))
   (Rtt:Nat->Nat->Ls (Nat × Nat)) (NN FL HT:Nat->Nat)
   (s:Nat) (zs:Ls (Nat × Nat)):Bl:=
 vm salt Rtt NN FL HT s path (q72 shTT zs)
def Z41 (shTT salt:Nat) (gens:Ls (Ls (Nat × Nat × Nat × Nat)))
   (aut:Nat->Ls (Nat × Nat × Nat × Nat))
   (Rtt:Nat->Nat->Ls (Nat × Nat)) (NN FL HT PT:Nat->Nat)
   (s:Nat) (zs:Ls (Nat × Nat)):Bl:=
 let zsc:=q186 gens (q72 shTT zs)
 zm (q75 salt zsc) fun h =>
 zm (q85 NN FL HT s h) fun j =>
 if Nat.beq j 999999 then false
 else
   zm (Nat.shiftRight (q192 (PT s) j) 23) fun aidx =>
   jk zsc (wx (aut aidx) (Rtt s j))
def bar (cfg:Cfg) (findFn:Nat->Ls (Nat × Nat)->Bl) (R:Nat->Nat->Ls (Nat × Nat)):Nat->Nat->Bl
 | 0,i => match R 0 i with
   | [(w,_)] => !(Nat.beq w cfg.goalv)
   | _ => true
 | s+1,i =>
   let ws:=R (Nat.add s 1) i
   !(Z110 cfg s ws fun zs =>
       !(findFn s zs)&&(Nat.beq s 0||Z33 cfg (Nat.sub s 1) zs))
def span (f:Nat->Bl):Nat->Nat->Bl
 | 0,_ => true
 | n+1,i => f i&&span f n (Nat.add i 1)
def q1 (n r:Nat):Fi n->Bl:=fun i => r.testBit i.val
def q146 {n:Nat} (x:Fi n->Bl):Nat:=
 (List.finRange n).foldr (fun i acc => if x i then acc|||(1 <<< i.val) else acc) 0
lemma qp {m:Nat} (hm:m≠0):(1:Nat).testBit m=false:=by
 cases m with
 | zero => contradiction
 | succ k => simp [Nat.testBit_succ]
lemma z7 {x m:Nat} (h:x.testBit m=true):
   (x / 2 ^ m) % 2=1:=by
 rw [Nat.testBit_eq_decide_div_mod_eq] at h
 exact of_decide_eq_true h
lemma z5 {x m:Nat} (h:x.testBit m=false):
   (x / 2 ^ m) % 2=0:=by
 rw [Nat.testBit_eq_decide_div_mod_eq] at h
 have:=of_decide_eq_false h
 omega
lemma zg {x m:Nat} (h:x.testBit m=true): 2 ^ m<=x:=by
 have h1:=z7 h
 have h2: 1<=x / 2 ^ m:=by generalize x / 2 ^ m=q at h1 ⊢;omega
 have h3:=Nat.mul_le_mul_right (2 ^ m) h2
 have h4:=Nat.div_mul_le_self x (2 ^ m)
 omega
lemma vz {y m:Nat} (h:y.testBit m=false):
   y % 2 ^ (m+1) < 2 ^ m:=by
 have h0:(y / 2 ^ m) % 2=0:=z5 h
 have h1:y % 2 ^ (m+1) / 2 ^ m=(y / 2 ^ m) % 2:=by
   rw [Nat.pow_succ,Nat.mod_mul_right_div_self]
 have h2:y % 2 ^ (m+1) / 2 ^ m=0:=by rw [h1,h0]
 exact (Nat.div_eq_zero_iff.1 h2).resolve_left (Nat.ne_of_gt (n2P m))
lemma vk {y m:Nat} (h:y.testBit m=false) (k:Nat):
   (y+2 ^ m).testBit k=if k=m then true else y.testBit k:=by
 by_cases hkm:k=m
 . subst hkm
   have h0:=z5 h
   rw [Nat.testBit_eq_decide_div_mod_eq,Nat.add_div_right _ (n2P k)]
   simp;omega
 . simp only [hkm,↓reduceIte]
   by_cases hlt:k < m
   . have hdv: 2 ^ m=2 ^ k*2 ^ (m - k):=by
       rw [← Nat.pow_add,Nat.add_sub_cancel' (le_of_lt hlt)]
     have hge: 1<=m - k:=by omega
     have hev: 2 ^ (m - k) % 2=0:=by
       obtain ⟨q,hq⟩:=Nat.exists_eq_add_of_le' hge
       rw [hq,Nat.pow_succ];omega
     rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq,hdv,
         Nat.mul_comm (2 ^ k),Nat.add_mul_div_right _ _ (n2P k)]
     have:(y / 2 ^ k+2 ^ (m - k)) % 2=(y / 2 ^ k) % 2:=by omega
     rw [this]
   . have hge:m+1<=k:=by omega
     have hrem:y % 2 ^ (m+1)+2 ^ m < 2 ^ (m+1):=by
       have hltm:=vz h
       have hpw: 2 ^ (m+1)=2 ^ m*2:=Nat.pow_succ 2 m
       omega
     have hdiv1:(y+2 ^ m) / 2 ^ (m+1)=y / 2 ^ (m+1):=by
       have hd:y=2 ^ (m+1)*(y / 2 ^ (m+1))+y % 2 ^ (m+1):=
         (Nat.div_add_mod y (2 ^ (m+1))).symm
       conv_lhs => rw [hd,nAA]
       rw [Nat.mul_add_div (n2P (m+1)),Nat.div_eq_of_lt hrem,nAZ]
     have hpow: 2 ^ k=2 ^ (m+1)*2 ^ (k - (m+1)):=by
       rw [← Nat.pow_add,Nat.add_sub_cancel' hge]
     rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq,hpow,
         ← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,hdiv1]
lemma qs {y m:Nat} (h:y.testBit m=false):
   y+2 ^ m=y^^^2 ^ m:=by
 apply nEQ;intro k
 rw [vk h,nTX,Nat.testBit_two_pow]
 by_cases hkm:k=m
 . subst hkm;simp [h]
 . simp [hkm,Ne.symm hkm]
lemma jl {n:Nat} (x:Fi n->Bl) (k:Nat):
   (q146 x).testBit k=if h:k < n then x ⟨k,h⟩ else false:=by
 have hgen:∀ (l:Ls (Fi n)),l.Nodup ->
     (l.foldr (fun i acc => if x i then acc|||(1 <<< i.val) else acc) 0).testBit k =
     if h:k < n then (if ⟨k,h⟩ ∈ l then x ⟨k,h⟩ else false) else false:=by
   intro l hnd
   induction l with
   | nil => simp
   | cons a t ih =>
     obtain ⟨hat,hndt⟩:=List.nodup_cons.1 hnd
     simp only [lFC]
     have iht:=ih hndt
     by_cases hxa:x a=true
     . simp only [hxa,↓reduceIte,nTO,Nat.testBit_shiftLeft,iht]
       by_cases hk:k < n
       . simp only [hk,↓reduceDIte,lMM]
         by_cases heq:(⟨k,hk⟩:Fi n)=a
         . subst heq;simp [hxa]
         . have hne:k≠a.val:=fun e => heq (Fin.ext e)
           have h0:(decide (a.val<=k)&&(1:Nat).testBit (k - a.val))=false:=by
             cases hle:decide (a.val<=k)
             . simp
             . have hle':a.val<=k:=of_decide_eq_true hle
               simp [qp (by omega:k - a.val≠0)]
           simp [heq,h0]
       . have hne:a.val < k:=by omega
         simp [hk,qp (by omega:k - a.val≠0)]
     . simp only [hxa,bFT,↓reduceIte,iht]
       by_cases hk:k < n
       . simp only [hk,↓reduceDIte,lMM]
         by_cases heq:(⟨k,hk⟩:Fi n)=a
         . rw [heq];simp [hat,hxa]
         . simp [heq]
       . simp [hk]
 have h:=hgen (List.finRange n) (List.nodup_finRange n)
 simpa [q146,List.mem_finRange] using h
lemma q178 {n:Nat} (x:Fi n->Bl):q146 x < 2 ^ n:=by
 apply Nat.lt_pow_two_of_testBit
 intro k hk
 rw [jl]
 simp [show ¬ k < n by omega]
lemma q57 {n:Nat} (x:Fi n->Bl):q1 n (q146 x)=x:=by
 funext i
 simp [q1,jl,i.isLt]
def encL {n:Nat} (rows:Ls Nat) (f:BFn n):Nat:=
 rows.foldr (fun r acc => acc*2+if f (q1 n r) then 1 else 0) 0
def encTT (n:Nat) (f:BFn n):Nat:=encL (List.range (2 ^ n)) f
lemma z8 {n:Nat} (rows:Ls Nat) (f:BFn n) (i:Nat):
   (encL rows f).testBit i=match rows[i]? with | some r => f (q1 n r) | none => false:=by
 induction rows generalizing i with
 | nil => simp [encL]
 | cons r rest ih =>
   have hcons:encL (r::rest) f=encL rest f*2+if f (q1 n r) then 1 else 0:=rfl
   rw [hcons]
   cases i with
   | zero =>
     cases h:f (q1 n r) <;> simp [h,Nat.testBit_zero]
   | succ k =>
     rw [Nat.testBit_succ]
     have hd:(encL rest f*2+if f (q1 n r) then 1 else 0) / 2=encL rest f:=by
       cases h:f (q1 n r) <;> simp only [h,↓reduceIte,bFT] <;> omega
     rw [hd]
     exact ih k
lemma q39 {n:Nat} (rows:Ls Nat):encL (n:=n) rows (fun _ => false)=0:=by
 apply nEQ;intro i
 rw [z8];cases rows[i]? <;> simp
lemma q177 {n:Nat} (rows:Ls Nat):encL (n:=n) rows (fun _ => true)=2 ^ rows.length - 1:=by
 apply nEQ;intro i
 rw [z8,nTB]
 by_cases hi:i < rows.length
 . rw [List.getElem?_eq_getElem hi];simp [hi]
 . rw [List.getElem?_eq_none (by omega)];simp [hi]
lemma q160 {n:Nat} (rows:Ls Nat) (f:BFn n):
   encL rows (invF f)=Nat.xor (encL rows f) (2 ^ rows.length - 1):=by
 apply nEQ;intro i
 rw [nXO,nTX,z8,z8,nTB]
 by_cases hi:i < rows.length
 . rw [List.getElem?_eq_getElem hi];simp [hi,invF]
 . rw [List.getElem?_eq_none (by omega)];simp [hi]
lemma q143 {n:Nat} (rows:Ls Nat) (f g:BFn n):
   encL rows (meetF f g)=Nat.land (encL rows f) (encL rows g):=by
 apply nEQ;intro i
 rw [nLA,nTA,z8,z8,z8]
 cases rows[i]? <;> simp [meetF]
lemma q144 {n:Nat} (rows:Ls Nat) (f g:BFn n):
   encL rows (joinF f g)=Nat.lor (encL rows f) (encL rows g):=by
 apply nEQ;intro i
 rw [nLO,nTO,z8,z8,z8]
 cases rows[i]? <;> simp [joinF]
lemma vr {n:Nat} (f:BFn n) (r:Nat):
   (encTT n f).testBit r=if r < 2 ^ n then f (q1 n r) else false:=by
 unfold encTT;rw [z8]
 by_cases hr:r < 2 ^ n
 . rw [List.getElem?_eq_getElem (by simp [hr])];simp [hr]
 . rw [List.getElem?_eq_none (by simp;omega)];simp [hr]
lemma yc {n:Nat}:Function.Injective (encTT n):=by
 intro f g h
 funext x
 have h1:=congrArg (fun m => m.testBit (q146 x)) h
 rw [vr,vr] at h1
 simp only [q178 x,↓reduceIte,q57] at h1
 exact h1
lemma q116 {n:Nat} (pre:Ls Nat) (f:BFn n):
   Nat.shiftRight (encL (pre++List.range (2 ^ n)) f) pre.length=encTT n f:=by
 apply nEQ;intro i
 change ((encL (pre++List.range (2 ^ n)) f) >>> pre.length).testBit i=(encTT n f).testBit i
 rw [Nat.shiftRight_eq_div_pow,Nat.testBit_div_two_pow,z8,vr]
 rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel]
 by_cases hi:i < 2 ^ n
 . rw [List.getElem?_eq_getElem (by simp [hi])];simp [hi]
 . rw [List.getElem?_eq_none (by simp;omega)];simp [hi]
lemma q89 {n:Nat} (pre:Ls Nat):
   Function.Injective (encL (n:=n) (pre++List.range (2 ^ n))):=by
 intro f g h
 apply yc
 rw [← q116 pre f,← q116 pre g,h]
def yh {n:Nat} (i j:Fi n) (x:Fi n->Bl):Fi n->Bl:=
 fun k => x (if k=i then j else if k=j then i else k)
lemma q104 {n:Nat} (i j:Fi n) (x:Fi n->Bl):
   yh i j (yh i j x)=x:=by
 funext k;unfold yh
 by_cases h1:k=i
 . rw [h1];by_cases h2:j=i <;> simp [h2]
 . by_cases h2:k=j
   . rw [h2];simp [Ne.symm h1]
   . simp [h1,h2]
def yu (i j r:Nat):Nat:=
 let bi:=r.testBit i
 let bj:=r.testBit j
 if bi==bj then r else Nat.xor r (Nat.lor (1 <<< i) (1 <<< j))
lemma q162 {n i j r:Nat} (hi:i < n) (hj:j < n) (hr:r < 2 ^ n):
   yu i j r < 2 ^ n:=by
 unfold yu;dsimp only
 split
 . exact hr
 . apply Nat.lt_pow_two_of_testBit
   intro k hk
   rw [nXO,nTX,nLO,nTO,
       Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
   have hr0:r.testBit k=false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega) hk))
   simp [hr0,qp (by omega:k - i≠0),qp (by omega:k - j≠0)]
lemma z9 {n i j r:Nat} (hi:i < n) (hj:j < n):
   q1 n (yu i j r)=yh ⟨i,hi⟩ ⟨j,hj⟩ (q1 n r):=by
 funext k
 simp only [q1,yh,yu]
 by_cases heq:r.testBit i=r.testBit j
 . simp only [heq,beq_self_eq_true,↓reduceIte]
   by_cases hki:k=⟨i,hi⟩
   . rw [hki];simp [heq]
   . by_cases hkj:k=⟨j,hj⟩
     . rw [hkj];split <;> simp [heq]
     . simp [hki,hkj]
 . have hbeq:(r.testBit i==r.testBit j)=false:=beq_false_of_ne heq
   simp only [hbeq,bFT,↓reduceIte,nXO,nTX,nLO,
     nTO,Nat.testBit_shiftLeft]
   by_cases hki:k=⟨i,hi⟩
   . subst hki
     simp only [↓reduceIte,Nat.le_refl,decide_true,Nat.sub_self,Nat.testBit_one_zero]
     cases h1:r.testBit i <;> cases h2:r.testBit j <;> simp_all
   . by_cases hkj:k=⟨j,hj⟩
     . subst hkj
       simp only [hki,↓reduceIte,Nat.le_refl,decide_true,Nat.sub_self,Nat.testBit_one_zero]
       cases h1:r.testBit i <;> cases h2:r.testBit j <;> simp_all
     . have h1:k.val≠i:=fun e => hki (Fin.ext e)
       have h2:k.val≠j:=fun e => hkj (Fin.ext e)
       have hb:∀ m,k.val≠m->(decide (m<=k.val)&&(1:Nat).testBit (k.val - m))=false:=by
         intro m hne
         cases hle:decide (m<=k.val)
         . simp
         . have hle':m<=k.val:=of_decide_eq_true hle
           simp [qp (by omega:k.val - m≠0)]
       simp [hki,hkj,hb i h1,hb j h2]
def w9 (n i j:Nat):Nat × Nat × Nat × Nat:=
 let d:=2 ^ j - 2 ^ i
 let N:=2 ^ n
 let m01:=(List.range N).foldr (fun x acc => acc*2+if !(x.testBit i)&&x.testBit j then 1 else 0) 0
 let m10:=(List.range N).foldr (fun x acc => acc*2+if x.testBit i&&!(x.testBit j) then 1 else 0) 0
 let mEq:=(List.range N).foldr (fun x acc => acc*2+if x.testBit i==x.testBit j then 1 else 0) 0
 (d,m01,m10,mEq)
lemma jx (N:Nat) (P:Nat->Bl) (r:Nat):
   ((List.range N).foldr (fun x acc => acc*2+if P x then 1 else 0) 0).testBit r =
   if r < N then P r else false:=by
 have hgen:∀ (l:Ls Nat) (r:Nat),
     (l.foldr (fun x acc => acc*2+if P x then 1 else 0) 0).testBit r =
     match l[r]? with | some x => P x | none => false:=by
   intro l
   induction l with
   | nil => intro r;simp
   | cons a t ih =>
     intro r;simp only [lFC]
     cases r with
     | zero => cases h:P a <;> simp [h,Nat.testBit_zero]
     | succ k =>
       rw [Nat.testBit_succ]
       have hd:((t.foldr (fun x acc => acc*2+if P x then 1 else 0) 0)*2+if P a then 1 else 0) / 2
           = t.foldr (fun x acc => acc*2+if P x then 1 else 0) 0:=by
         cases P a <;> simp only [↓reduceIte,bFT] <;> omega
       rw [hd];exact ih k
 rw [hgen]
 by_cases hr:r < N
 . rw [List.getElem?_eq_getElem (by simp [hr])];simp [hr]
 . rw [List.getElem?_eq_none (by simp;omega)];simp [hr]
lemma j3 {n i j:Nat} (hij:i < j) (hjn:j < n) (g:BFn n):
   q76 (w9 n i j) (encTT n g) =
     encTT n (fun x => g (yh ⟨i,by omega⟩ ⟨j,hjn⟩ x)):=by
 have hi:i < n:=by omega
 have hpow: 2 ^ i < 2 ^ j:=Nat.pow_lt_pow_right (by omega) hij
 have hsub_bit:∀ x m,x.testBit m=true->x - 2 ^ m+2 ^ m=x/\(x - 2 ^ m).testBit m=false:=by
   intro x m hm
   have hle: 2 ^ m<=x:=zg hm
   refine ⟨Nat.sub_add_cancel hle,?_⟩
   rw [Nat.testBit_eq_decide_div_mod_eq]
   have hd:(x - 2 ^ m) / 2 ^ m=x / 2 ^ m - 1:=by
     have h1:x=(x - 2 ^ m)+2 ^ m:=(Nat.sub_add_cancel hle).symm
     have h2:((x - 2 ^ m)+2 ^ m) / 2 ^ m=(x - 2 ^ m) / 2 ^ m+1:=
       Nat.add_div_right (x - 2 ^ m) (n2P m)
     rw [← h1] at h2;rw [h2];simp
   have hm1:=z7 hm
   rw [hd];simp;generalize x / 2 ^ m=q at hm1 ⊢;omega
 have hsw_val:∀ (a b:Nat),a < b->b < n->∀ x < 2 ^ n,
     (x.testBit a=false->x.testBit b=true->x - (2 ^ b - 2 ^ a)=yu a b x) /\
     (x.testBit a=true->x.testBit b=false->x+(2 ^ b - 2 ^ a)=yu a b x):=by
   intro a b hab hbn x _
   have hpa: 2 ^ a < 2 ^ b:=Nat.pow_lt_pow_right (by omega) hab
   have hsh:∀ (m k:Nat),(decide (m<=k)&&(1:Nat).testBit (k - m))=decide (m=k):=by
     intro m k
     by_cases hmk:m=k
     . subst hmk;simp
     . cases hle:decide (m<=k)
       . simp [hmk]
       . have hle':m<=k:=of_decide_eq_true hle
         simp [hmk,qp (by omega:k - m≠0)]
   constructor
   . intro ha0 hb1
     have ⟨hsub_eq,hsub0⟩:=hsub_bit x b hb1
     have hsub_a0:(x - 2 ^ b).testBit a=false:=by
       have h2:=qs hsub0
       rw [hsub_eq] at h2
       have htb:=congrArg (fun z => z.testBit a) h2
       rw [nTX,Nat.testBit_two_pow,ha0] at htb
       have hba:b≠a:=by omega
       simp [hba] at htb;exact htb
     have h2:x - (2 ^ b - 2 ^ a)=(x - 2 ^ b)+2 ^ a:=by
       conv_lhs => rw [← hsub_eq]
       rw [Nat.add_sub_assoc (Nat.sub_le _ _),Nat.sub_sub_self (le_of_lt hpa)]
     rw [h2]
     apply nEQ;intro k
     have h1:x=(x - 2 ^ b)^^^2 ^ b:=by rw [← qs hsub0,hsub_eq]
     have h3:(x - 2 ^ b)+2 ^ a=(x - 2 ^ b)^^^2 ^ a:=qs hsub_a0
     unfold yu;dsimp only
     simp only [ha0,hb1]
     change ((x - 2 ^ b)+2 ^ a).testBit k=(Nat.xor x (Nat.lor (1 <<< a) (1 <<< b))).testBit k
     rw [h3]
     conv_rhs => rw [h1]
     rw [nXO,nLO,nTX,nTX,nTX,
         nTO,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,Nat.testBit_two_pow,
         Nat.testBit_two_pow,hsh a k,hsh b k]
     by_cases hka:a=k <;> by_cases hkb:b=k <;> try omega
     . subst hka;simp [show b≠a by omega]
     . subst hkb;simp [show a≠b by omega]
     . simp [hka,hkb]
   . intro ha1 hb0
     have ⟨hsub_eq,hsub0⟩:=hsub_bit x a ha1
     have hsub_b0:(x - 2 ^ a).testBit b=false:=by
       have h2:=qs hsub0
       rw [hsub_eq] at h2
       have htb:=congrArg (fun z => z.testBit b) h2
       rw [nTX,Nat.testBit_two_pow,hb0] at htb
       have hab':a≠b:=by omega
       simp [hab'] at htb;exact htb
     have h2:x+(2 ^ b - 2 ^ a)=(x - 2 ^ a)+2 ^ b:=by
       conv_lhs => rw [← hsub_eq]
       rw [nAA,Nat.add_sub_cancel' (le_of_lt hpa)]
     rw [h2]
     apply nEQ;intro k
     have h1:x=(x - 2 ^ a)^^^2 ^ a:=by rw [← qs hsub0,hsub_eq]
     have h3:(x - 2 ^ a)+2 ^ b=(x - 2 ^ a)^^^2 ^ b:=qs hsub_b0
     unfold yu;dsimp only
     simp only [ha1,hb0]
     change ((x - 2 ^ a)+2 ^ b).testBit k=(Nat.xor x (Nat.lor (1 <<< a) (1 <<< b))).testBit k
     rw [h3]
     conv_rhs => rw [h1]
     rw [nXO,nLO,nTX,nTX,nTX,
         nTO,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,Nat.testBit_two_pow,
         Nat.testBit_two_pow,hsh a k,hsh b k]
     by_cases hka:a=k <;> by_cases hkb:b=k <;> try omega
     . subst hka;simp [show b≠a by omega]
     . subst hkb;simp [show a≠b by omega]
     . simp [hka,hkb]
 have hodd_ji:(2 ^ (j - i) - 1) % 2=1:=by
   have hge: 1<=j - i:=by omega
   have hev: 2 ^ (j - i) % 2=0:=by
     obtain ⟨m,hm⟩:=Nat.exists_eq_add_of_le' hge
     rw [hm,Nat.pow_succ];omega
   have hpos: 2<=2 ^ (j - i):=by
     have:=Nat.pow_le_pow_right (by omega: 0 < 2) hge;simpa using this
   omega
 have hflip_add_i:∀ r,(r+(2 ^ j - 2 ^ i)).testBit i=!(r.testBit i):=by
   intro r
   have hdv: 2 ^ j - 2 ^ i=2 ^ i*(2 ^ (j - i) - 1):=by
     rw [Nat.mul_sub,Nat.mul_one,← Nat.pow_add,Nat.add_sub_cancel' (le_of_lt hij)]
   have h1:(r+(2 ^ j - 2 ^ i)) / 2 ^ i=r / 2 ^ i+(2 ^ (j - i) - 1):=by
     rw [hdv,Nat.mul_comm,Nat.add_mul_div_right _ _ (n2P i)]
   rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq,h1]
   generalize r / 2 ^ i=q;generalize 2 ^ (j - i) - 1=c at hodd_ji ⊢
   cases hq:decide (q % 2=1)
   . have:q % 2=0:=by have:=of_decide_eq_false hq;omega
     simp;omega
   . have:q % 2=1:=of_decide_eq_true hq
     simp;omega
 have hflip_sub_i:∀ r,2 ^ j - 2 ^ i<=r->(r - (2 ^ j - 2 ^ i)).testBit i=!(r.testBit i):=by
   intro r hle
   have hdv: 2 ^ j - 2 ^ i=2 ^ i*(2 ^ (j - i) - 1):=by
     rw [Nat.mul_sub,Nat.mul_one,← Nat.pow_add,Nat.add_sub_cancel' (le_of_lt hij)]
   have h1:(r - (2 ^ j - 2 ^ i)) / 2 ^ i=r / 2 ^ i - (2 ^ (j - i) - 1):=by
     have h2:r=(r - (2 ^ j - 2 ^ i))+(2 ^ j - 2 ^ i):=(Nat.sub_add_cancel hle).symm
     have h3:((r - (2 ^ j - 2 ^ i))+2 ^ i*(2 ^ (j - i) - 1)) / 2 ^ i
         = (r - (2 ^ j - 2 ^ i)) / 2 ^ i+(2 ^ (j - i) - 1):=by
       rw [Nat.mul_comm (2 ^ i),Nat.add_mul_div_right _ _ (n2P i)]
     rw [← hdv,← h2] at h3;rw [h3,Nat.add_sub_cancel]
   have hle_div: 2 ^ (j - i) - 1<=r / 2 ^ i:=by
     rw [hdv] at hle
     exact (Nat.le_div_iff_mul_le (n2P i)).2 (by rw [Nat.mul_comm];exact hle)
   rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq,h1]
   generalize r / 2 ^ i=q at hle_div ⊢;generalize 2 ^ (j - i) - 1=c at hodd_ji hle_div ⊢
   cases hq:decide (q % 2=1)
   . have:q % 2=0:=by have:=of_decide_eq_false hq;omega
     simp;omega
   . have:q % 2=1:=of_decide_eq_true hq
     simp;omega
 have hshl_tb:∀ (x d k:Nat),(Nat.shiftLeft x d).testBit k=(decide (d<=k)&&x.testBit (k - d)):=by
   intro x d k
   change (x <<< d).testBit k=_
   rw [Nat.testBit_shiftLeft]
 apply nEQ
 intro r
 unfold q76 w9
 simp only [nLO,nLA,Nat.shiftRight_eq,Nat.shiftRight_eq_div_pow,
   nTO,nTA,Nat.testBit_div_two_pow,hshl_tb,
   jx,vr]
 by_cases hr:r < 2 ^ n
 . simp only [hr,↓reduceIte]
   have hsw:=hsw_val i j hij hjn r hr
   cases hri:r.testBit i <;> cases hrj:r.testBit j
   ·
     have h00_eq:yh ⟨i,hi⟩ ⟨j,hjn⟩ (q1 n r)=q1 n r:=by
       rw [← z9 hi hjn];unfold yu;simp [hri,hrj]
     rw [h00_eq]
     have hmid:(r+(2 ^ j - 2 ^ i)).testBit i=true:=by rw [hflip_add_i,hri];rfl
     have hsub_i: 2 ^ j - 2 ^ i<=r->(r - (2 ^ j - 2 ^ i)).testBit i=true:=by
       intro hle;rw [hflip_sub_i r hle,hri];rfl
     have hsub_j: 2 ^ j - 2 ^ i<=r->(r - (2 ^ j - 2 ^ i)).testBit j=true:=by
       intro hle
       have h1:(r - (2 ^ j - 2 ^ i))+2 ^ j=r+2 ^ i:=by omega
       have hle_div: 1<=r / 2 ^ j:=by
         have hne0:r / 2 ^ j≠0:=by
           intro hz
           have hlt:r < 2 ^ j:=(Nat.div_eq_zero_iff.1 hz).resolve_left (Nat.ne_of_gt (n2P j))
           have hlt2:r - (2 ^ j - 2 ^ i) < 2 ^ i:=by omega
           have hbi:(r - (2 ^ j - 2 ^ i)).testBit i=false:=Nat.testBit_lt_two_pow hlt2
           have:=hsub_i hle;rw [hbi] at this;cases this
         generalize r / 2 ^ j=q at hne0 ⊢;omega
       have hsub_div:(r - (2 ^ j - 2 ^ i)) / 2 ^ j=r / 2 ^ j - 1:=by
         have h2:(r+2 ^ i) / 2 ^ j=r / 2 ^ j:=by
           have hrem:r % 2 ^ j+2 ^ i < 2 ^ j:=by
             have hm0:(r % 2 ^ j).testBit i=false:=by rw [Nat.testBit_mod_two_pow];simp [hij,hri]
             have hlt1:r % 2 ^ j < 2 ^ j:=Nat.mod_lt r (n2P j)
             apply Nat.lt_pow_two_of_testBit;intro k hk
             rw [vk hm0]
             have hne:k≠i:=by omega
             simp only [hne,↓reduceIte]
             exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by omega) hk))
           have hdiv:r=2 ^ j*(r / 2 ^ j)+r % 2 ^ j:=(Nat.div_add_mod r (2 ^ j)).symm
           conv_lhs => rw [hdiv,nAA]
           rw [Nat.mul_add_div (n2P j),Nat.div_eq_of_lt hrem,nAZ]
         have h3:((r - (2 ^ j - 2 ^ i))+2 ^ j) / 2 ^ j=(r - (2 ^ j - 2 ^ i)) / 2 ^ j+1:=
           Nat.add_div_right _ (n2P j)
         rw [h1,h2] at h3;omega
       have hrj0:=z5 hrj
       rw [Nat.testBit_eq_decide_div_mod_eq,hsub_div];simp
       generalize r / 2 ^ j=q at hle_div hrj0 ⊢;omega
     have hterm1:((if r+(2 ^ j - 2 ^ i) < 2 ^ n then g (q1 n (r+(2 ^ j - 2 ^ i))) else false) &&
         (if r+(2 ^ j - 2 ^ i) < 2 ^ n then !((r+(2 ^ j - 2 ^ i)).testBit i)&&(r+(2 ^ j - 2 ^ i)).testBit j else false))=false:=by
       split <;> simp [hmid]
     have hterm2:(decide (2 ^ j - 2 ^ i<=r) &&
         ((if r - (2 ^ j - 2 ^ i) < 2 ^ n then g (q1 n (r - (2 ^ j - 2 ^ i))) else false) &&
          (if r - (2 ^ j - 2 ^ i) < 2 ^ n then (r - (2 ^ j - 2 ^ i)).testBit i&&!((r - (2 ^ j - 2 ^ i)).testBit j) else false)))=false:=by
       by_cases hle: 2 ^ j - 2 ^ i<=r
       . simp [hle,show r - (2 ^ j - 2 ^ i) < 2 ^ n by omega,hsub_j hle]
       . simp [hle]
     rw [hterm1,hterm2];simp
   ·
     have hle_j: 2 ^ j<=r:=zg hrj
     have hle: 2 ^ j - 2 ^ i<=r:=le_trans (Nat.sub_le _ _) hle_j
     have hsw_eq:r - (2 ^ j - 2 ^ i)=yu i j r:=hsw.1 hri hrj
     have hsw_lt:r - (2 ^ j - 2 ^ i) < 2 ^ n:=by omega
     have hsw_i:(r - (2 ^ j - 2 ^ i)).testBit i=true:=by
       rw [hsw_eq];have:=congrFun (z9 hi hjn (r:=r)) ⟨i,hi⟩
       simpa [q1,yh,hrj] using this
     have hsw_j:(r - (2 ^ j - 2 ^ i)).testBit j=false:=by
       rw [hsw_eq];have:=congrFun (z9 hi hjn (r:=r)) ⟨j,hjn⟩
       simpa [q1,yh,show (⟨j,hjn⟩:Fi n)≠⟨i,hi⟩ by intro e;have:=congrArg Fin.val e;simp at this;omega,hri] using this
     have hmid_i:(r+(2 ^ j - 2 ^ i)).testBit i=true:=by rw [hflip_add_i,hri];rfl
     have hterm1:((if r+(2 ^ j - 2 ^ i) < 2 ^ n then g (q1 n (r+(2 ^ j - 2 ^ i))) else false) &&
         (if r+(2 ^ j - 2 ^ i) < 2 ^ n then !((r+(2 ^ j - 2 ^ i)).testBit i)&&(r+(2 ^ j - 2 ^ i)).testBit j else false))=false:=by
       split <;> simp [hmid_i]
     rw [hterm1]
     simp [hle,hsw_lt,hsw_i,hsw_j]
     rw [hsw_eq,z9 hi hjn]
   ·
     have hsw_eq:r+(2 ^ j - 2 ^ i)=yu i j r:=hsw.2 hri hrj
     have hsw_lt:r+(2 ^ j - 2 ^ i) < 2 ^ n:=by rw [hsw_eq];exact q162 hi hjn hr
     have hsw_i:(r+(2 ^ j - 2 ^ i)).testBit i=false:=by
       rw [hsw_eq];have:=congrFun (z9 hi hjn (r:=r)) ⟨i,hi⟩
       simpa [q1,yh,hrj] using this
     have hsw_j:(r+(2 ^ j - 2 ^ i)).testBit j=true:=by
       rw [hsw_eq];have:=congrFun (z9 hi hjn (r:=r)) ⟨j,hjn⟩
       simpa [q1,yh,show (⟨j,hjn⟩:Fi n)≠⟨i,hi⟩ by intro e;have:=congrArg Fin.val e;simp at this;omega,hri] using this
     have hsub_i: 2 ^ j - 2 ^ i<=r->(r - (2 ^ j - 2 ^ i)).testBit i=false:=by
       intro hle;rw [hflip_sub_i r hle,hri];rfl
     have hterm2:(decide (2 ^ j - 2 ^ i<=r) &&
         ((if r - (2 ^ j - 2 ^ i) < 2 ^ n then g (q1 n (r - (2 ^ j - 2 ^ i))) else false) &&
          (if r - (2 ^ j - 2 ^ i) < 2 ^ n then (r - (2 ^ j - 2 ^ i)).testBit i&&!((r - (2 ^ j - 2 ^ i)).testBit j) else false)))=false:=by
       by_cases hle: 2 ^ j - 2 ^ i<=r
       . simp [hle,show r - (2 ^ j - 2 ^ i) < 2 ^ n by omega,hsub_i hle]
       . simp [hle]
     rw [hterm2]
     simp [hsw_lt,hsw_i,hsw_j]
     rw [hsw_eq,z9 hi hjn]
   ·
     have h11_eq:yh ⟨i,hi⟩ ⟨j,hjn⟩ (q1 n r)=q1 n r:=by
       rw [← z9 hi hjn];unfold yu;simp [hri,hrj]
     rw [h11_eq]
     have hmid_j:(r+(2 ^ j - 2 ^ i)).testBit j=false:=by
       have hle_i: 2 ^ i<=r:=zg hri
       have hsub_rem:(r - 2 ^ i) / 2 ^ j=r / 2 ^ j:=by
         have hm1:(r % 2 ^ j).testBit i=true:=by rw [Nat.testBit_mod_two_pow];simp [hij,hri]
         have hmod_i: 2 ^ i<=r % 2 ^ j:=zg hm1
         have hdiv:r=2 ^ j*(r / 2 ^ j)+r % 2 ^ j:=(Nat.div_add_mod r (2 ^ j)).symm
         have hsub:r - 2 ^ i=2 ^ j*(r / 2 ^ j)+(r % 2 ^ j - 2 ^ i):=by omega
         have hlt:r % 2 ^ j - 2 ^ i < 2 ^ j:=lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt r (n2P j))
         rw [hsub,Nat.mul_add_div (n2P j),Nat.div_eq_of_lt hlt,nAZ]
       have h1:r+(2 ^ j - 2 ^ i)=(r - 2 ^ i)+2 ^ j:=by omega
       rw [Nat.testBit_eq_decide_div_mod_eq,h1,Nat.add_div_right _ (n2P j),hsub_rem]
       have hr1:=z7 hrj
       simp;omega
     have hsub_i: 2 ^ j - 2 ^ i<=r->(r - (2 ^ j - 2 ^ i)).testBit i=false:=by
       intro hle;rw [hflip_sub_i r hle,hri];rfl
     have hterm1:((if r+(2 ^ j - 2 ^ i) < 2 ^ n then g (q1 n (r+(2 ^ j - 2 ^ i))) else false) &&
         (if r+(2 ^ j - 2 ^ i) < 2 ^ n then !((r+(2 ^ j - 2 ^ i)).testBit i)&&(r+(2 ^ j - 2 ^ i)).testBit j else false))=false:=by
       split <;> simp [hmid_j]
     have hterm2:(decide (2 ^ j - 2 ^ i<=r) &&
         ((if r - (2 ^ j - 2 ^ i) < 2 ^ n then g (q1 n (r - (2 ^ j - 2 ^ i))) else false) &&
          (if r - (2 ^ j - 2 ^ i) < 2 ^ n then (r - (2 ^ j - 2 ^ i)).testBit i&&!((r - (2 ^ j - 2 ^ i)).testBit j) else false)))=false:=by
       by_cases hle: 2 ^ j - 2 ^ i<=r
       . simp [hle,show r - (2 ^ j - 2 ^ i) < 2 ^ n by omega,hsub_i hle]
       . simp [hle]
     rw [hterm1,hterm2];simp
 ·
   have hge1: ¬ (r+(2 ^ j - 2 ^ i) < 2 ^ n):=by omega
   simp only [hr,hge1,↓reduceIte,Bool.and_false,Bool.false_or]
   by_cases hle: 2 ^ j - 2 ^ i<=r
   . by_cases hlt2:r - (2 ^ j - 2 ^ i) < 2 ^ n
     . have hsub_j:(r - (2 ^ j - 2 ^ i)).testBit j=true:=by
         have hge_q: 2 ^ (n - j) - 1<=(r - (2 ^ j - 2 ^ i)) / 2 ^ j:=by
           have h1: 2 ^ j*(2 ^ (n - j) - 1)=2 ^ n - 2 ^ j:=by
             rw [Nat.mul_sub,Nat.mul_one,← Nat.pow_add,Nat.add_sub_cancel' (le_of_lt hjn)]
           have h2: 2 ^ n - 2 ^ j<=r - (2 ^ j - 2 ^ i):=
             le_trans (Nat.sub_le_sub_left (Nat.sub_le _ _) _) (Nat.sub_le_sub_right (by omega: 2 ^ n<=r) _)
           exact (Nat.le_div_iff_mul_le (n2P j)).2 (by rw [Nat.mul_comm,h1];exact h2)
         have hlt_q:(r - (2 ^ j - 2 ^ i)) / 2 ^ j < 2 ^ (n - j):=by
           have h1: 2 ^ n=2 ^ j*2 ^ (n - j):=by
             rw [← Nat.pow_add,Nat.add_sub_cancel' (le_of_lt hjn)]
           exact (Nat.div_lt_iff_lt_mul (n2P j)).2 (by rw [Nat.mul_comm,← h1];exact hlt2)
         have heq_q:(r - (2 ^ j - 2 ^ i)) / 2 ^ j=2 ^ (n - j) - 1:=by omega
         rw [Nat.testBit_eq_decide_div_mod_eq,heq_q]
         have hge1': 1<=n - j:=by omega
         have hev: 2 ^ (n - j) % 2=0:=by
           obtain ⟨m,hm⟩:=Nat.exists_eq_add_of_le' hge1'
           rw [hm,Nat.pow_succ];omega
         have hpos: 2<=2 ^ (n - j):=by
           have:=Nat.pow_le_pow_right (by omega: 0 < 2) hge1';simpa using this
         simp;omega
       simp [hle,hlt2,hsub_j]
     . simp [hle,hlt2]
   . simp [hle]
def q163 (n:Nat) (ps:Ls (Nat × Nat)):Ls (Nat × Nat × Nat × Nat):=
 ps.map fun p => w9 n p.1 p.2
def kq (n:Nat) (ps:Ls (Nat × Nat)):Bl:=
 ps.all fun p => decide (p.1 < p.2)&&decide (p.2 < n)
def zc {n:Nat}:Ls (Nat × Nat)->(Fi n->Bl)->(Fi n->Bl)
 | [],x => x
 | (i,j)::rest,x =>
   if h:i < n/\j < n then yh ⟨i,h.1⟩ ⟨j,h.2⟩ (zc rest x)
   else zc rest x
lemma wv {n:Nat} (ps:Ls (Nat × Nat)) (x:Fi n->Bl):
   zc ps.reverse (zc ps x)=x:=by
 have hcomp:∀ (a b:Ls (Nat × Nat)) (y:Fi n->Bl),
     zc (a++b) y=zc a (zc b y):=by
   intro a;induction a with
   | nil => intro b y;rfl
   | cons p t ih =>
     intro b y;rcases p with ⟨i,j⟩
     simp only [lCA,zc];split <;> rw [ih]
 induction ps generalizing x with
 | nil => rfl
 | cons p t ih =>
   rcases p with ⟨i,j⟩
   simp only [lRC,hcomp,zc]
   split
   . rename_i h
     rw [q104,ih]
   . exact ih x
lemma jm {n:Nat} (ps:Ls (Nat × Nat)) (hv:kq n ps=true) (g:BFn n):
   ym (q163 n ps) (encTT n g)=encTT n (fun x => g (zc ps x)):=by
 induction ps generalizing g with
 | nil => rfl
 | cons p rest ih =>
   rcases p with ⟨i,j⟩
   simp only [kq,List.all_cons,bAT,decide_eq_true_eq] at hv
   obtain ⟨⟨hij,hjn⟩,hrest⟩:=hv
   change ym (w9 n i j::q163 n rest) (encTT n g)=_
   simp only [ym]
   rw [j3 hij hjn g,ih hrest]
   congr 1;funext x
   have hlt:i < n/\j < n:=by omega
   simp only [zc]
   split
   . rfl
   . contradiction
def vh {n:Nat} (f:BFn n) (sws:Ls (Nat × Nat × Nat × Nat)):Prop:=
 ∃ π:(Fi n->Bl)->(Fi n->Bl),
   Function.Bijective π/\(∀ x,f (π x)=f x) /\
   ∀ g:BFn n,ym sws (encTT n g)=encTT n (fun x => g (π x))
lemma kw {n:Nat} (f:BFn n) (ps:Ls (Nat × Nat))
   (hv:kq n ps=true)
   (hfix:ym (q163 n ps) (encTT n f)=encTT n f):
   vh f (q163 n ps):=by
 refine ⟨zc ps,?_,?_,fun g => jm ps hv g⟩
 . constructor
   . intro x y h
     have:=congrArg (zc ps.reverse) h
     simpa [wv] using this
   . intro y
     refine ⟨zc ps.reverse y,?_⟩
     have:=wv ps.reverse y
     simpa using this
 . intro x
   rw [jm ps hv f] at hfix
   exact congrFun (yc hfix) x
lemma q138 {n:Nat} (f:BFn n):vh f []:=
 ⟨id,Function.bijective_id,fun _ => rfl,fun _ => rfl⟩
lemma wp {n:Nat} {f:BFn n} {s:Nat} {ws:Ls (BFn n × Nat)}
   (π:(Fi n->Bl)->(Fi n->Bl)) (hbij:Function.Bijective π) (hfix:∀ x,f (π x)=f x)
   (h:Z19 (invF (n:=n)) meetF joinF (fun _ => false) (fun _ => true) f s ws):
   Z19 (invF (n:=n)) meetF joinF (fun _ => false) (fun _ => true) f s
     (ws.map fun p => ((fun x => p.1 (π x)),p.2)):=by
 let φ:BFn n->BFn n:=fun g x => g (π x)
 have hφ:Function.Injective φ:=by
   intro g1 g2 heq;funext y
   obtain ⟨x,rfl⟩:=hbij.2 y
   exact congrFun heq x
 exact @Z19.map (BFn n) (BFn n) φ hφ
   invF meetF joinF (fun _ => false) (fun _ => true) f
   invF meetF joinF (fun _ => false) (fun _ => true) f
   rfl rfl (funext hfix) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) s ws h
def z6 (x i:Nat):Nat:=(x / 64 ^ i) % 64
lemma q185 (i:Nat): 64 ^ i=2 ^ (6*i):=by
 rw [show (64:Nat)=2 ^ 6 by decide,← Nat.pow_mul]
lemma qo (x i k:Nat):
   (z6 x i).testBit k=if k < 6 then x.testBit (6*i+k) else false:=by
 unfold z6
 rw [q185,show (64:Nat)=2 ^ 6 by decide,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
 by_cases hk:k < 6
 . simp [hk,nAC]
 . simp [hk]
lemma wg {x y:Nat} (h:∀ i,z6 x i=z6 y i):x=y:=by
 apply nEQ;intro k
 have h1:=congrArg (fun z => z.testBit (k % 6)) (h (k / 6))
 have hm:k % 6 < 6:=Nat.mod_lt k (by decide)
 rw [qo,qo] at h1
 simp only [hm,↓reduceIte,Nat.div_add_mod] at h1
 exact h1
lemma z1 (x i:Nat):z6 (x / 64) i=z6 x (i+1):=by
 unfold z6
 rw [Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm (64 ^ i) 64]
lemma q24:∀ {x y:Nat},(∀ i,z6 y i<=z6 x i)->y<=x:=by
 intro x y h
 induction hn:x+y using Nat.strong_induction_on generalizing x y with
 | _ n ih =>
   have h0:y % 64<=x % 64:=by simpa [z6] using h 0
   by_cases hq:x / 64+y / 64 < x+y
   . have hdiv:y / 64<=x / 64:=
       ih (x / 64+y / 64) (by omega) (fun i => by rw [z1,z1];exact h (i+1)) rfl
     omega
   . omega
lemma q25 {x y:Nat} (h:∀ j,z6 x j+z6 y j < 64) (i:Nat):
   z6 (x+y) i=z6 x i+z6 y i:=by
 induction i generalizing x y with
 | zero =>
   have h0:x % 64+y % 64 < 64:=by simpa [z6] using h 0
   simp only [z6,Nat.pow_zero,Nat.div_one]
   omega
 | succ i ih =>
   have h0:x % 64+y % 64 < 64:=by simpa [z6] using h 0
   have hdiv:(x+y) / 64=x / 64+y / 64:=by omega
   rw [← z1,hdiv,← z1,← z1]
   exact ih (fun j => by rw [z1,z1];exact h (j+1))
lemma q188 {x y:Nat} (h:∀ j,z6 y j<=z6 x j) (i:Nat):
   z6 (x - y) i=z6 x i - z6 y i:=by
 induction i generalizing x y with
 | zero =>
   have h0:y % 64<=x % 64:=by simpa [z6] using h 0
   have hle:y<=x:=q24 h
   simp only [z6,Nat.pow_zero,Nat.div_one]
   omega
 | succ i ih =>
   have h0:y % 64<=x % 64:=by simpa [z6] using h 0
   have hle:y<=x:=q24 h
   have hdiv:(x - y) / 64=x / 64 - y / 64:=by omega
   rw [← z1,hdiv,← z1,← z1]
   exact ih (fun j => by rw [z1,z1];exact h (j+1))
lemma v9 (x y i:Nat):z6 (Nat.land x y) i=Nat.land (z6 x i) (z6 y i):=by
 apply nEQ;intro k
 rw [nLA,nLA,nTA,qo,qo,qo]
 by_cases hk:k < 6 <;> simp [hk,nTA]
lemma wb (x y i:Nat):z6 (Nat.lor x y) i=Nat.lor (z6 x i) (z6 y i):=by
 apply nEQ;intro k
 rw [nLO,nLO,nTO,qo,qo,qo]
 by_cases hk:k < 6 <;> simp [hk,nTO]
lemma q110 (x y i:Nat):z6 (Nat.xor x y) i=Nat.xor (z6 x i) (z6 y i):=by
 apply nEQ;intro k
 rw [nXO,nXO,nTX,qo,qo,qo]
 by_cases hk:k < 6 <;> simp [hk,nTX]
def qe (m val:Nat):Nat:=
 match m with
 | 0 => 0
 | m'+1 => val+64*qe m' val
lemma v0 (m val i:Nat) (hv:val < 64):
   z6 (qe m val) i=if i < m then val else 0:=by
 induction m generalizing i with
 | zero => simp [qe,z6]
 | succ m ih =>
   cases i with
   | zero => simp only [qe,z6,Nat.pow_zero,Nat.div_one,Nat.zero_lt_succ,↓reduceIte];omega
   | succ k =>
     rw [← z1]
     have hd:qe (m+1) val / 64=qe m val:=by simp only [qe];omega
     rw [hd,ih k]
     by_cases h:k < m <;> simp [h,show k+1 < m+1 ↔ k < m by omega]
def v6 (a b c d e f:Bl):Nat:=
 let nd:=!d;let ne:=!e;let nf:=!f
 (if nd&&b then 1 else 0)+(if nd&&c then 1 else 0) +
 (if a&&ne then 1 else 0)+(if a&&nf then 1 else 0) -
 (if (a&&nd)&&((b||c)&&(ne||nf)) then 1 else 0)
def zq (a b c d e f:Bl):Nat:=
 max (v6 a b c d e f) (v6 (!a) (!b) (!c) (!d) (!e) (!f))
lemma q122:v6 true true true false false false=3:=by decide
lemma yr:∀ a b c d e f:Bl,v6 a b c d e f<=3:=by decide
lemma q52:∀ a b c d e f:Bl,zq a b c d e f<=3:=by decide
lemma k7:∀ a b c d e f:Bl,v6 a b c d e f<=zq a b c d e f:=by decide
lemma jp:∀ a b c d e f:Bl,zq (!a) (!b) (!c) (!d) (!e) (!f)=zq a b c d e f:=by decide
lemma w4:∀ a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2:Bl,
   v6 (a1||a2) (b1||b2) (c1||c2) (d1||d2) (e1||e2) (f1||f2) <=
     v6 a1 b1 c1 d1 e1 f1+v6 a2 b2 c2 d2 e2 f2:=by decide
lemma kl:∀ a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2:Bl,
   v6 (a1&&a2) (b1&&b2) (c1&&c2) (d1&&d2) (e1&&e2) (f1&&f2) <=
     v6 a1 b1 c1 d1 e1 f1+v6 a2 b2 c2 d2 e2 f2:=by decide
lemma q14 (a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2:Bl):
   zq (a1||a2) (b1||b2) (c1||c2) (d1||d2) (e1||e2) (f1||f2) <=
     zq a1 b1 c1 d1 e1 f1+zq a2 b2 c2 d2 e2 f2:=by
 unfold zq
 have h1:=w4 a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2
 have h2:=kl (!a1) (!b1) (!c1) (!d1) (!e1) (!f1) (!a2) (!b2) (!c2) (!d2) (!e2) (!f2)
 simp only [Bool.not_or]
 omega
lemma je (a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2:Bl):
   zq (a1&&a2) (b1&&b2) (c1&&c2) (d1&&d2) (e1&&e2) (f1&&f2) <=
     zq a1 b1 c1 d1 e1 f1+zq a2 b2 c2 d2 e2 f2:=by
 unfold zq
 have h1:=kl a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2
 have h2:=w4 (!a1) (!b1) (!c1) (!d1) (!e1) (!f1) (!a2) (!b2) (!c2) (!d2) (!e2) (!f2)
 simp only [Bool.not_and]
 omega
lemma wc (w s m i:Nat):
   z6 (Nat.land (Nat.shiftRight w s) (qe m 1)) i =
     if i < m then (if w.testBit (6*i+s) then 1 else 0) else 0:=by
 rw [v9,v0 m 1 i (by decide)]
 by_cases hi:i < m
 . simp only [hi,↓reduceIte]
   apply nEQ;intro k
   rw [nLA,nTA,qo]
   cases k with
   | zero =>
     simp only [Nat.zero_lt_succ,↓reduceIte,nAZ,Nat.testBit_one_zero,bATR]
     change (w >>> s).testBit (6*i)=_
     rw [nTS,nAC s (6*i)]
     cases h:w.testBit (6*i+s) <;> simp [h]
   | succ k' =>
     rw [qp (by omega),Bool.and_false]
     cases w.testBit (6*i+s) <;> simp [qp (by omega:k'+1≠0)]
 . simp [hi,nLA]
lemma yy (m w0 i:Nat):
   z6 (qi (qe m 1) w0) i =
     if i < m then
       v6 (w0.testBit (6*i)) (w0.testBit (6*i+1)) (w0.testBit (6*i+2))
               (w0.testBit (6*i+3)) (w0.testBit (6*i+4)) (w0.testBit (6*i+5))
     else 0:=by
 unfold qi
 simp only [v5]
 have hbit:∀ s j,z6 (Nat.land (Nat.shiftRight w0 s) (qe m 1)) j =
     if j < m then (if w0.testBit (6*j+s) then 1 else 0) else 0:=fun s j => wc w0 s m j
 have hbit0:∀ j,z6 (Nat.land w0 (qe m 1)) j =
     if j < m then (if w0.testBit (6*j) then 1 else 0) else 0:=fun j => by
   have:=hbit 0 j;simpa using this
 have hxor:∀ s j,z6 (Nat.xor (qe m 1) (Nat.land (Nat.shiftRight w0 s) (qe m 1))) j =
     if j < m then (if !(w0.testBit (6*j+s)) then 1 else 0) else 0:=by
   intro s j
   rw [q110,v0 m 1 j (by decide),hbit s j]
   by_cases hj:j < m
   . simp only [hj,↓reduceIte];cases w0.testBit (6*j+s) <;> decide
   . simp [hj]
 set a:=Nat.land w0 (qe m 1)
 set b:=Nat.land (Nat.shiftRight w0 1) (qe m 1)
 set c:=Nat.land (Nat.shiftRight w0 2) (qe m 1)
 set nd:=Nat.xor (qe m 1) (Nat.land (Nat.shiftRight w0 3) (qe m 1))
 set ne:=Nat.xor (qe m 1) (Nat.land (Nat.shiftRight w0 4) (qe m 1))
 set nf:=Nat.xor (qe m 1) (Nat.land (Nat.shiftRight w0 5) (qe m 1))
 have h_and_b:∀ bx by_:Bl,
     Nat.land (if bx then 1 else 0) (if by_ then 1 else 0)=if bx&&by_ then 1 else 0:=by
   intro bx by_;cases bx <;> cases by_ <;> decide
 have h_or_b:∀ bx by_:Bl,
     Nat.lor (if bx then 1 else 0) (if by_ then 1 else 0)=if bx||by_ then 1 else 0:=by
   intro bx by_;cases bx <;> cases by_ <;> decide
 have hL:∀ j,z6 (Nat.land nd b) j=if j < m then (if !(w0.testBit (6*j+3))&&w0.testBit (6*j+1) then 1 else 0) else 0:=by
   intro j;rw [v9,hxor 3 j,hbit 1 j];by_cases hj:j < m
   . simp only [hj,↓reduceIte];exact h_and_b _ _
   . simp [hj]
 have hL2:∀ j,z6 (Nat.land nd c) j=if j < m then (if !(w0.testBit (6*j+3))&&w0.testBit (6*j+2) then 1 else 0) else 0:=by
   intro j;rw [v9,hxor 3 j,hbit 2 j];by_cases hj:j < m
   . simp only [hj,↓reduceIte];exact h_and_b _ _
   . simp [hj]
 have hL3:∀ j,z6 (Nat.land a ne) j=if j < m then (if w0.testBit (6*j)&&!(w0.testBit (6*j+4)) then 1 else 0) else 0:=by
   intro j;rw [v9,hbit0 j,hxor 4 j];by_cases hj:j < m
   . simp only [hj,↓reduceIte];exact h_and_b _ _
   . simp [hj]
 have hL4:∀ j,z6 (Nat.land a nf) j=if j < m then (if w0.testBit (6*j)&&!(w0.testBit (6*j+5)) then 1 else 0) else 0:=by
   intro j;rw [v9,hbit0 j,hxor 5 j];by_cases hj:j < m
   . simp only [hj,↓reduceIte];exact h_and_b _ _
   . simp [hj]
 have hSub:∀ j,z6 (Nat.land (Nat.land a nd) (Nat.land (Nat.lor b c) (Nat.lor ne nf))) j =
     if j < m then (if (w0.testBit (6*j)&&!(w0.testBit (6*j+3))) &&
       ((w0.testBit (6*j+1)||w0.testBit (6*j+2)) &&
        (!(w0.testBit (6*j+4))||!(w0.testBit (6*j+5)))) then 1 else 0) else 0:=by
   intro j
   rw [v9 (Nat.land a nd),v9 a nd,v9 (Nat.lor b c),wb b c,wb ne nf,
       hbit0 j,hxor 3 j,hbit 1 j,hbit 2 j,hxor 4 j,hxor 5 j]
   by_cases hj:j < m
   . simp only [hj,↓reduceIte,h_and_b,h_or_b]
   . simp [hj]
 have hSum1:∀ j,z6 (Nat.add (Nat.land nd b) (Nat.land nd c)) j =
     z6 (Nat.land nd b) j+z6 (Nat.land nd c) j:=fun j =>
   q25 (fun l => by rw [hL l,hL2 l];by_cases hl:l < m <;> simp [hl] <;> split <;> split <;> omega) j
 have hSum2:∀ j,z6 (Nat.add (Nat.land a ne) (Nat.land a nf)) j =
     z6 (Nat.land a ne) j+z6 (Nat.land a nf) j:=fun j =>
   q25 (fun l => by rw [hL3 l,hL4 l];by_cases hl:l < m <;> simp [hl] <;> split <;> split <;> omega) j
 have hSumAll:∀ j,z6 (Nat.add (Nat.add (Nat.land nd b) (Nat.land nd c)) (Nat.add (Nat.land a ne) (Nat.land a nf))) j =
     z6 (Nat.land nd b) j+z6 (Nat.land nd c) j+(z6 (Nat.land a ne) j+z6 (Nat.land a nf) j):=by
   intro j
   have hlt:∀ l,z6 (Nat.add (Nat.land nd b) (Nat.land nd c)) l+z6 (Nat.add (Nat.land a ne) (Nat.land a nf)) l < 64:=by
     intro l;rw [hSum1 l,hSum2 l,hL l,hL2 l,hL3 l,hL4 l]
     by_cases hl:l < m <;> simp [hl] <;> split <;> split <;> split <;> split <;> omega
   change z6 (_+_) j=_
   rw [q25 hlt j,hSum1 j,hSum2 j]
 have hSubLe:∀ j,z6 (Nat.land (Nat.land a nd) (Nat.land (Nat.lor b c) (Nat.lor ne nf))) j <=
     z6 (Nat.add (Nat.add (Nat.land nd b) (Nat.land nd c)) (Nat.add (Nat.land a ne) (Nat.land a nf))) j:=by
   intro j;rw [hSumAll j,hSub j,hL j,hL2 j,hL3 j,hL4 j]
   by_cases hj:j < m
   . simp only [hj,↓reduceIte]
     cases w0.testBit (6*j) <;> cases w0.testBit (6*j+1) <;> cases w0.testBit (6*j+2) <;>
       cases w0.testBit (6*j+3) <;> cases w0.testBit (6*j+4) <;> cases w0.testBit (6*j+5) <;> decide
   . simp [hj]
 change z6 (_ - _) i=_
 rw [q188 hSubLe i,hSumAll i,hSub i,hL i,hL2 i,hL3 i,hL4 i]
 by_cases hi:i < m
 . simp only [hi,↓reduceIte,v6]
   omega
 . simp [hi]
lemma q51:∀ v1 v2:Nat,v1<=3->v2<=3 ->
   let u:=Nat.lor v1 v2
   let hi:=Nat.land u 2
   Nat.lor hi (Nat.lor (Nat.lor (Nat.land v1 (Nat.shiftRight v1 1)) (Nat.land v2 (Nat.shiftRight v2 1)))
                       (Nat.land (Nat.land u 1) (Nat.xor 1 (Nat.shiftRight hi 1))))=max v1 v2:=by
 intro v1 v2 h1 h2
 interval_cases v1 <;> interval_cases v2 <;> decide
lemma ya {v:Nat} (hv:∀ j,z6 v j<=3) (i:Nat):
   z6 (Nat.land v (Nat.shiftRight v 1)) i=Nat.land (z6 v i) (Nat.shiftRight (z6 v i) 1):=by
 apply nEQ;intro k
 rw [nLA,nLA,nTA,qo,qo]
 by_cases hk:k < 6
 . simp only [hk,↓reduceIte,nTA]
   change (v.testBit (6*i+k)&&(v >>> 1).testBit (6*i+k)) =
     (v.testBit (6*i+k)&&((z6 v i) >>> 1).testBit k)
   rw [nTS,nTS,qo]
   by_cases hk5:k < 5
   . have hk1: 1+k < 6:=by omega
     simp only [hk1,↓reduceIte]
     have: 1+(6*i+k)=6*i+(1+k):=by omega
     rw [this]
   . have hk_eq:k=5:=by omega
     subst hk_eq
     have hvi:z6 v i < 4:=by have:=hv i;omega
     have htb5:(z6 v i).testBit 5=false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le hvi (by decide))
     rw [qo] at htb5
     simp only [show 5 < 6 by decide,↓reduceIte] at htb5
     simp [htb5]
 . simp [hk]
lemma jv {hi:Nat} (hhi:∀ j,z6 hi j=0\/z6 hi j=2) (i:Nat):
   z6 (Nat.land (Nat.shiftRight hi 1) (qe m 1)) i =
     if i < m then Nat.shiftRight (z6 hi i) 1 else 0:=by
 rw [v9,v0 m 1 i (by decide)]
 by_cases hm:i < m
 . simp only [hm,↓reduceIte]
   apply nEQ;intro k
   rw [nLA,nTA,qo]
   cases k with
   | zero =>
     simp only [Nat.zero_lt_succ,↓reduceIte,nAZ,Nat.testBit_one_zero,bATR]
     change (hi >>> 1).testBit (6*i)=((z6 hi i) >>> 1).testBit 0
     rw [nTS,nTS,qo]
     simp [nAC]
   | succ k' =>
     rw [qp (by omega),Bool.and_false]
     rcases hhi i with h0 | h2
     . rw [h0];simp
     . rw [h2];change false=((2 >>> 1:Nat).testBit (k'+1));simp [qp (by omega:k'+1≠0)]
 . simp [hm,nLA]
lemma kh (sh1 m w i:Nat):
   z6 (yg sh1 (qe m 1) (qe m 2) w) i =
     if i < m then
       zq (w.testBit (sh1+6*i)) (w.testBit (sh1+6*i+1)) (w.testBit (sh1+6*i+2))
               (w.testBit (sh1+6*i+3)) (w.testBit (sh1+6*i+4)) (w.testBit (sh1+6*i+5))
     else 0:=by
 unfold yg
 simp only [v5]
 set w0:=Nat.shiftRight w sh1
 have hw0:∀ k,w0.testBit k=w.testBit (sh1+k):=fun k => by
   change (w >>> sh1).testBit k=_;rw [nTS,nAC]
 set a:=Nat.land w0 (qe m 1)
 set b:=Nat.land (Nat.shiftRight w0 1) (qe m 1)
 set c:=Nat.land (Nat.shiftRight w0 2) (qe m 1)
 set d:=Nat.land (Nat.shiftRight w0 3) (qe m 1)
 set e:=Nat.land (Nat.shiftRight w0 4) (qe m 1)
 set f:=Nat.land (Nat.shiftRight w0 5) (qe m 1)
 set nd:=Nat.xor (qe m 1) d
 set ne:=Nat.xor (qe m 1) e
 set nf:=Nat.xor (qe m 1) f
 set na:=Nat.xor (qe m 1) a
 set nb:=Nat.xor (qe m 1) b
 set nc:=Nat.xor (qe m 1) c
 set v1:=Nat.sub (Nat.add (Nat.add (Nat.land nd b) (Nat.land nd c)) (Nat.add (Nat.land a ne) (Nat.land a nf)))
                   (Nat.land (Nat.land a nd) (Nat.land (Nat.lor b c) (Nat.lor ne nf)))
 set v2:=Nat.sub (Nat.add (Nat.add (Nat.land d nb) (Nat.land d nc)) (Nat.add (Nat.land na e) (Nat.land na f)))
                   (Nat.land (Nat.land na d) (Nat.land (Nat.lor nb nc) (Nat.lor e f)))
 have hv1_eq:v1=qi (qe m 1) w0:=by
   unfold qi;simp only [v5];rfl
 have hv1:∀ j,z6 v1 j=if j < m then
     v6 (w0.testBit (6*j)) (w0.testBit (6*j+1)) (w0.testBit (6*j+2))
             (w0.testBit (6*j+3)) (w0.testBit (6*j+4)) (w0.testBit (6*j+5)) else 0:=by
   intro j;rw [hv1_eq,yy]
 have hv2_eq:v2=qi (qe m 1) (Nat.xor w0 (2 ^ (6*m) - 1)):=by
   have hbit_inv:∀ s,s < 6->Nat.land (Nat.shiftRight (Nat.xor w0 (2 ^ (6*m) - 1)) s) (qe m 1) =
       Nat.xor (qe m 1) (Nat.land (Nat.shiftRight w0 s) (qe m 1)):=by
     intro s hs
     apply wg;intro j
     rw [wc,q110,v0 m 1 j (by decide),wc]
     by_cases hj:j < m
     . have hlt: 6*j+s < 6*m:=by omega
       simp only [hj,↓reduceIte,nXO,nTX,nTB,hlt,decide_true]
       cases w0.testBit (6*j+s) <;> decide
     . simp [hj]
   have hbit_inv0:Nat.land (Nat.xor w0 (2 ^ (6*m) - 1)) (qe m 1) =
       Nat.xor (qe m 1) (Nat.land w0 (qe m 1)):=by
     have:=hbit_inv 0 (by decide);simpa using this
   have hxor_inv:∀ x,Nat.xor (qe m 1) (Nat.xor (qe m 1) x)=x:=by
     intro x;apply nEQ;intro k
     rw [nXO,nXO,nTX,nTX]
     cases (qe m 1).testBit k <;> cases x.testBit k <;> decide
   unfold qi;simp only [v5]
   rw [hbit_inv0,hbit_inv 1 (by decide),hbit_inv 2 (by decide),
       hbit_inv 3 (by decide),hbit_inv 4 (by decide),hbit_inv 5 (by decide),
       hxor_inv,hxor_inv,hxor_inv]
 have hv2:∀ j,z6 v2 j=if j < m then
     v6 (!(w0.testBit (6*j))) (!(w0.testBit (6*j+1))) (!(w0.testBit (6*j+2)))
             (!(w0.testBit (6*j+3))) (!(w0.testBit (6*j+4))) (!(w0.testBit (6*j+5))) else 0:=by
   intro j;rw [hv2_eq,yy]
   by_cases hj:j < m
   . simp only [hj,↓reduceIte,nXO,nTX,nTB]
     simp only [show 6*j < 6*m by omega,show 6*j+1 < 6*m by omega,
       show 6*j+2 < 6*m by omega,show 6*j+3 < 6*m by omega,
       show 6*j+4 < 6*m by omega,show 6*j+5 < 6*m by omega,
       decide_true,bBT]
   . simp [hj]
 have hv1_le3:∀ j,z6 v1 j<=3:=fun j => by
   rw [hv1 j];split;exact yr _ _ _ _ _ _;omega
 have hv2_le3:∀ j,z6 v2 j<=3:=fun j => by
   rw [hv2 j];split;exact yr _ _ _ _ _ _;omega
 set u:=Nat.lor v1 v2
 set hi:=Nat.land u (qe m 2)
 have hhi_lane:∀ j,z6 hi j=if j < m then Nat.land (Nat.lor (z6 v1 j) (z6 v2 j)) 2 else 0:=by
   intro j;rw [v9,wb,v0 m 2 j (by decide)]
   by_cases hj:j < m <;> simp [hj,nLA]
 have hhi02:∀ j,z6 hi j=0\/z6 hi j=2:=by
   intro j;rw [hhi_lane j]
   split
   . have h1:=hv1_le3 j;have h2:=hv2_le3 j
     generalize z6 v1 j=x at h1;generalize z6 v2 j=y at h2
     interval_cases x <;> interval_cases y <;> decide
   . left;rfl
 have hlast:z6 (Nat.land (Nat.land u (qe m 1)) (Nat.xor (qe m 1) (Nat.shiftRight hi 1))) i =
     if i < m then Nat.land (Nat.land (Nat.lor (z6 v1 i) (z6 v2 i)) 1) (Nat.xor 1 (Nat.shiftRight (z6 hi i) 1)) else 0:=by
   have hrew:Nat.land (Nat.land u (qe m 1)) (Nat.xor (qe m 1) (Nat.shiftRight hi 1)) =
       Nat.land (Nat.land u (qe m 1)) (Nat.xor (qe m 1) (Nat.land (Nat.shiftRight hi 1) (qe m 1))):=by
     apply nEQ;intro k
     simp only [nLA,nXO,nTA,nTX]
     cases (qe m 1).testBit k <;> simp
   rw [hrew,v9,v9,wb,q110,v0 m 1 i (by decide),
       jv (m:=m) hhi02 i]
   by_cases hm:i < m <;> simp [hm,nLA]
 rw [wb,wb,wb,ya hv1_le3 i,
     ya hv2_le3 i,hlast,hhi_lane i]
 by_cases hm:i < m
 . simp only [hm,↓reduceIte]
   have hmain:=q51 (z6 v1 i) (z6 v2 i) (hv1_le3 i) (hv2_le3 i)
   simp only at hmain
   rw [hmain,hv1 i,hv2 i]
   simp only [hm,↓reduceIte,hw0,zq]
   have ha1:sh1+(6*i+1)=sh1+6*i+1:=by omega
   have ha2:sh1+(6*i+2)=sh1+6*i+2:=by omega
   have ha3:sh1+(6*i+3)=sh1+6*i+3:=by omega
   have ha4:sh1+(6*i+4)=sh1+6*i+4:=by omega
   have ha5:sh1+(6*i+5)=sh1+6*i+5:=by omega
   rw [ha1,ha2,ha3,ha4,ha5]
 . simp only [hm,↓reduceIte,hv1 i,hv2 i];decide
lemma q47 {α:Type} (f: α->Nat) (m:Nat)
   (hf:∀ x i,z6 (f x) i<=(if i < m then 3 else 0))
   (xs:Ls α) (hlen:xs.length<=11) (i:Nat):
   z6 (xs.foldr (fun x acc => Nat.add (f x) acc) 0) i=(xs.map fun x => z6 (f x) i).sum /\
   (xs.map fun x => z6 (f x) i).sum<=if i < m then 3*xs.length else 0:=by
 induction xs generalizing i with
 | nil => simp [z6]
 | cons a t ih =>
   simp only [lLC] at hlen
   have ih_all:∀ j,z6 (t.foldr (fun x acc => Nat.add (f x) acc) 0) j =
       (t.map fun x => z6 (f x) j).sum /\
       (t.map fun x => z6 (f x) j).sum<=if j < m then 3*t.length else 0:=
     fun j => ih (by omega) j
   have hlt:∀ j,z6 (f a) j+z6 (t.foldr (fun x acc => Nat.add (f x) acc) 0) j < 64:=by
     intro j
     have h1:=hf a j
     have ⟨h2,h3⟩:=ih_all j
     rw [h2]
     by_cases hj:j < m <;> simp only [hj,↓reduceIte] at h1 h3 <;> omega
   simp only [lFC,lMC,List.sum_cons,lLC]
   have hadd:=q25 hlt i
   have hfa:=hf a i
   have ⟨h2,h3⟩:=ih_all i
   refine ⟨?_,?_⟩
   . change z6 (_+_) i=_;rw [hadd,h2]
   . by_cases hi:i < m <;> simp only [hi,↓reduceIte] at hfa h3 ⊢ <;> omega
lemma ky (S m:Nat)
   (hS_bound:∀ i,z6 S i<=if i < m then 33 else 0)
   (hS_ge3:∀ i < m,3<=z6 S i):
   Nat.beq (Nat.land (Nat.add S (qe m 29)) (qe m 32)) (qe m 32)=true:=by
 rw [Nat.beq_eq]
 apply wg;intro i
 have hlt:∀ j,z6 S j+z6 (qe m 29) j < 64:=by
   intro j;rw [v0 m 29 j (by decide)]
   have hb:=hS_bound j
   by_cases hj:j < m <;> simp only [hj,↓reduceIte] at hb ⊢ <;> omega
 rw [v9]
 change Nat.land (z6 (S+qe m 29) i) (z6 (qe m 32) i)=z6 (qe m 32) i
 rw [q25 hlt i,v0 m 29 i (by decide),v0 m 32 i (by decide)]
 by_cases hi:i < m
 . simp only [hi,↓reduceIte]
   have hb:=hS_bound i;simp only [hi,↓reduceIte] at hb
   have hge:=hS_ge3 i hi
   have h1: 32<=z6 S i+29:=by omega
   have h2:z6 S i+29 < 64:=by omega
   generalize z6 S i+29=v at h1 h2
   interval_cases v <;> decide
 . simp [hi,nLA]
def j5 (rp:Nat):Nat->Nat->Ls Nat
 | 0,_ => []
 | m+1,idx => Nat.land (Nat.shiftRight rp (Nat.mul 7 idx)) 127::j5 rp m (Nat.add idx 1)
lemma q32 (rp m idx:Nat):(j5 rp m idx).length=m:=by
 induction m generalizing idx with
 | zero => rfl
 | succ m ih => simp [j5,ih]
def q106 (rp shTT:Nat):Ls Nat:=j5 rp shTT 0
def Z16 (n rp shTT:Nat):Ls Nat:=q106 rp shTT++List.range (2 ^ n)
lemma jj (rp shTT:Nat):(q106 rp shTT).length=shTT:=
 q32 rp shTT 0
lemma zl (n rp shTT:Nat):(Z16 n rp shTT).length=shTT+2 ^ n:=by
 simp [Z16,jj]
structure CfgOk (n:Nat) (f:BFn n) (rp:Nat) (c:Cfg):Prop where
 sh0_eq:c.sh0=2*c.k
 sh0_le:c.sh0<=c.sh1
 sh1_le:c.sh1<=c.shTT
 p0_dvd:(c.sh1 - c.sh0) % 6=0
 p1_dvd:(c.shTT - c.sh1) % 6=0
 all1v_eq:c.all1v=2 ^ (c.shTT+2 ^ n) - 1
 goalv_eq:c.goalv=encL (Z16 n rp c.shTT) f
 lok_eq:c.lok=2 ^ c.k - 1
 m0all_eq:c.m0all=2 ^ (6*((c.sh1 - c.sh0) / 6)) - 1
 m0_eq:c.m0=qe ((c.sh1 - c.sh0) / 6) 1
 a29_0_eq:c.a29_0=qe ((c.sh1 - c.sh0) / 6) 29
 b5_0_eq:c.b5_0=qe ((c.sh1 - c.sh0) / 6) 32
 m1_eq:c.m1=qe ((c.shTT - c.sh1) / 6) 1
 m12_eq:c.m12=qe ((c.shTT - c.sh1) / 6) 2
 a29_1_eq:c.a29_1=qe ((c.shTT - c.sh1) / 6) 29
 b5_1_eq:c.b5_1=qe ((c.shTT - c.sh1) / 6) 32
 cov_ok:∀ i < c.k,
   f (q1 n ((Z16 n rp c.shTT).getD i 0))=false /\
   f (q1 n ((Z16 n rp c.shTT).getD (c.k+i) 0))=true
 p0_ok:∀ i < (c.sh1 - c.sh0) / 6,
   f (q1 n ((Z16 n rp c.shTT).getD (c.sh0+6*i) 0))=true /\
   f (q1 n ((Z16 n rp c.shTT).getD (c.sh0+6*i+1) 0))=true /\
   f (q1 n ((Z16 n rp c.shTT).getD (c.sh0+6*i+2) 0))=true /\
   f (q1 n ((Z16 n rp c.shTT).getD (c.sh0+6*i+3) 0))=false /\
   f (q1 n ((Z16 n rp c.shTT).getD (c.sh0+6*i+4) 0))=false /\
   f (q1 n ((Z16 n rp c.shTT).getD (c.sh0+6*i+5) 0))=false
 p1_ok:∀ i < (c.shTT - c.sh1) / 6,
   f (q1 n ((Z16 n rp c.shTT).getD (c.sh1+6*i) 0))=true /\
   f (q1 n ((Z16 n rp c.shTT).getD (c.sh1+6*i+1) 0))=true /\
   f (q1 n ((Z16 n rp c.shTT).getD (c.sh1+6*i+2) 0))=true /\
   f (q1 n ((Z16 n rp c.shTT).getD (c.sh1+6*i+3) 0))=false /\
   f (q1 n ((Z16 n rp c.shTT).getD (c.sh1+6*i+4) 0))=false /\
   f (q1 n ((Z16 n rp c.shTT).getD (c.sh1+6*i+5) 0))=false
def w3 (n:Nat) (f:BFn n) (rp:Nat) (c:Cfg):Bl:=
 let np0:=(c.sh1 - c.sh0) / 6
 let np1:=(c.shTT - c.sh1) / 6
 Nat.beq c.sh0 (2*c.k) &&
 Nat.ble c.sh0 c.sh1 &&
 Nat.ble c.sh1 c.shTT &&
 Nat.beq ((c.sh1 - c.sh0) % 6) 0 &&
 Nat.beq ((c.shTT - c.sh1) % 6) 0 &&
 Nat.beq c.all1v (2 ^ (c.shTT+2 ^ n) - 1) &&
 Nat.beq c.goalv (encL (Z16 n rp c.shTT) f) &&
 Nat.beq c.lok (2 ^ c.k - 1) &&
 Nat.beq c.m0all (2 ^ (6*np0) - 1) &&
 Nat.beq c.m0 (qe np0 1) &&
 Nat.beq c.a29_0 (qe np0 29) &&
 Nat.beq c.b5_0 (qe np0 32) &&
 Nat.beq c.m1 (qe np1 1) &&
 Nat.beq c.m12 (qe np1 2) &&
 Nat.beq c.a29_1 (qe np1 29) &&
 Nat.beq c.b5_1 (qe np1 32) &&
 Nat.beq (Nat.land c.goalv c.lok) 0 &&
 Nat.beq (Nat.land (Nat.shiftRight c.goalv c.k) c.lok) c.lok &&
 Nat.beq (Nat.land (Nat.shiftRight c.goalv c.sh0) c.m0all) (qe np0 7) &&
 Nat.beq (Nat.land (Nat.shiftRight c.goalv c.sh1) (2 ^ (6*np1) - 1)) (qe np1 7)
lemma qm {n:Nat} (rows:Ls Nat) (f:BFn n) {idx:Nat} (h:idx < rows.length):
   (encL rows f).testBit idx=f (q1 n (rows.getD idx 0)):=by
 rw [z8,List.getElem?_eq_getElem h,List.getD_eq_getElem _ _ h]
lemma jn (n:Nat) (f:BFn n) (rp:Nat) (c:Cfg)
   (h:w3 n f rp c=true):CfgOk n f rp c:=by
 unfold w3 at h
 simp only [bAT,Nat.beq_eq,Nat.ble_eq] at h
 rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsh0,h01⟩,h1t⟩,hp0d⟩,hp1d⟩,hall1⟩,hgoal⟩,hlok⟩,hm0all⟩,
   hm0⟩,ha29_0⟩,hb5_0⟩,hm1⟩,hm12⟩,ha29_1⟩,hb5_1⟩,hcov0⟩,hcov1⟩,hp0m⟩,hp1m⟩
 have hlen:(Z16 n rp c.shTT).length=c.shTT+2 ^ n:=zl n rp c.shTT
 have hbit_goal:∀ idx < c.shTT,c.goalv.testBit idx=f (q1 n ((Z16 n rp c.shTT).getD idx 0)):=by
   intro idx hidx
   rw [hgoal,qm _ _ (by rw [hlen];exact Nat.lt_add_right (2 ^ n) hidx)]
 have hlane7:∀ (sh m:Nat),sh+6*m<=c.shTT ->
     Nat.land (Nat.shiftRight c.goalv sh) (2 ^ (6*m) - 1)=qe m 7 ->
     ∀ i < m,
       f (q1 n ((Z16 n rp c.shTT).getD (sh+6*i) 0))=true /\
       f (q1 n ((Z16 n rp c.shTT).getD (sh+6*i+1) 0))=true /\
       f (q1 n ((Z16 n rp c.shTT).getD (sh+6*i+2) 0))=true /\
       f (q1 n ((Z16 n rp c.shTT).getD (sh+6*i+3) 0))=false /\
       f (q1 n ((Z16 n rp c.shTT).getD (sh+6*i+4) 0))=false /\
       f (q1 n ((Z16 n rp c.shTT).getD (sh+6*i+5) 0))=false:=by
   intro sh m hbound heq i hi
   have htb:∀ off < 6,f (q1 n ((Z16 n rp c.shTT).getD (sh+6*i+off) 0))=(7:Nat).testBit off:=by
     intro off hoff
     have h1:=congrArg (fun z => z6 z i) heq
     rw [v0 m 7 i (by decide)] at h1
     simp only [hi,↓reduceIte] at h1
     have h2:=congrArg (fun z => z.testBit off) h1
     rw [qo] at h2
     simp only [hoff,↓reduceIte,nLA,nTA,nTB,
       show 6*i+off < 6*m by omega,decide_true,bATR] at h2
     change (c.goalv >>> sh).testBit (6*i+off)=_ at h2
     rw [nTS,← nAA] at h2
     rw [← hbit_goal (sh+6*i+off) (by omega)]
     exact h2
   exact ⟨by simpa using htb 0 (by decide),htb 1 (by decide),htb 2 (by decide),
          htb 3 (by decide),htb 4 (by decide),htb 5 (by decide)⟩
 refine ⟨hsh0,h01,h1t,hp0d,hp1d,hall1,hgoal,hlok,hm0all,hm0,ha29_0,hb5_0,hm1,hm12,ha29_1,hb5_1,?_,?_,?_⟩
 . intro i hi
   constructor
   . have h1:=congrArg (fun z => z.testBit i) hcov0
     rw [nLA,nTA,hlok,nTB,nZT] at h1
     simp only [hi,decide_true,bATR] at h1
     rw [← hbit_goal i (by omega)];exact h1
   . have h1:=congrArg (fun z => z.testBit i) hcov1
     rw [nLA,nTA,hlok,nTB] at h1
     simp only [hi,decide_true,bATR] at h1
     change (c.goalv >>> c.k).testBit i=true at h1
     rw [nTS] at h1
     rw [← hbit_goal (c.k+i) (by omega)];exact h1
 . apply hlane7 c.sh0 ((c.sh1 - c.sh0) / 6) (by omega)
   rw [← hm0all];exact hp0m
 . apply hlane7 c.sh1 ((c.shTT - c.sh1) / 6) (by omega) hp1m
def Z3 {α:Type} (ws:Ls (α × Nat)):Prop:=∀ p ∈ ws,p.2<=3
lemma Z3.perm {α:Type} {xs ys:Ls (α × Nat)} (hp:xs.Perm ys)
   (h:Z3 xs):Z3 ys:=
 fun p hm => h p (hp.symm.subset hm)
lemma Z19.inv_zero {α:Type} {inv: α->α} {meet join: α->α->α} {zero one goal: α}
   {ws:Ls (α × Nat)} (h:Z19 inv meet join zero one goal 0 ws):
   ∃ tg,ws=[(goal,tg)]:=by
 generalize hs:(0:Nat)=s at h
 induction h with
 | done tg => exact ⟨tg,rfl⟩
 | perm hp _ ih =>
   obtain ⟨tg,rfl⟩:=ih hs
   exact ⟨tg,List.perm_singleton.1 hp.symm⟩
 | uNot _ _ _ _ _ _ _ _ _ => cases hs
 | bOr _ _ _ _ _ _ _ _ _ _ _ _ => cases hs
 | bAnd _ _ _ _ _ _ _ _ _ _ _ _ => cases hs
lemma Z19.inv_succ {α:Type} {inv: α->α} {meet join: α->α->α} {zero one goal: α}
   {s:Nat} {ws:Ls (α × Nat)} (h:Z19 inv meet join zero one goal (s+1) ws):
   (∃ a ta r save,ws.Perm ((a,ta)::r) /\
     ta≠1/\ta≠2/\(ta=3->save=false) /\
     inv a≠zero/\inv a≠one/\inv a≠a/\(∀ x ∈ r,x.1≠inv a) /\
     Z19 inv meet join zero one goal s ((inv a,if ta=3 then 2 else 0)::qk save (a,0) r)) \/
   (∃ a ta b tb r ka kb,ws.Perm ((a,ta)::(b,tb)::r) /\
     ta≠2/\tb≠2/\(ta=1->ka=false)/\(tb=1->kb=false) /\
     join a b≠zero/\join a b≠one/\join a b≠a/\join a b≠b/\(∀ x ∈ r,x.1≠join a b) /\
     Z19 inv meet join zero one goal s
       ((join a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r))) \/
   (∃ a ta b tb r ka kb,ws.Perm ((a,ta)::(b,tb)::r) /\
     ta≠1/\tb≠1/\(ta≠0->ka=false)/\(tb≠0->kb=false) /\
     meet a b≠zero/\meet a b≠one/\meet a b≠a/\meet a b≠b/\(∀ x ∈ r,x.1≠meet a b) /\
     Z19 inv meet join zero one goal s
       ((meet a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r))):=by
 generalize hs:s+1=s' at h
 induction h with
 | done _ => cases hs
 | perm hp _ ih =>
   rcases ih hs with ⟨a,ta,r,save,hp',rest⟩ | ⟨a,ta,b,tb,r,ka,kb,hp',rest⟩ | ⟨a,ta,b,tb,r,ka,kb,hp',rest⟩
   . exact Or.inl ⟨a,ta,r,save,hp.symm.trans hp',rest⟩
   . exact Or.inr (Or.inl ⟨a,ta,b,tb,r,ka,kb,hp.symm.trans hp',rest⟩)
   . exact Or.inr (Or.inr ⟨a,ta,b,tb,r,ka,kb,hp.symm.trans hp',rest⟩)
 | @uNot s0 a ta r save h1 h2 h3 h4 h5 h6 h7 hsub _ =>
   cases hs
   exact Or.inl ⟨a,ta,r,save,lPR _,h1,h2,h3,h4,h5,h6,h7,hsub⟩
 | @bOr s0 a ta b tb r ka kb h1 h2 h3 h4 h5 h6 h7 h8 h9 hsub _ =>
   cases hs
   exact Or.inr (Or.inl ⟨a,ta,b,tb,r,ka,kb,lPR _,h1,h2,h3,h4,h5,h6,h7,h8,h9,hsub⟩)
 | @bAnd s0 a ta b tb r ka kb h1 h2 h3 h4 h5 h6 h7 h8 h9 hsub _ =>
   cases hs
   exact Or.inr (Or.inr ⟨a,ta,b,tb,r,ka,kb,lPR _,h1,h2,h3,h4,h5,h6,h7,h8,h9,hsub⟩)
lemma q68 {α:Type} {ws:Ls α} {a: α} {r:Ls α} (hp:ws.Perm (a::r)):
   ∃ pre suf,ws=pre++a::suf/\r.Perm (pre++suf):=by
 have hmem:a ∈ ws:=hp.symm.subset (by simp)
 obtain ⟨pre,suf,hws⟩:=List.append_of_mem hmem
 refine ⟨pre,suf,hws,?_⟩
 rw [hws] at hp
 exact (List.perm_cons a).1 (hp.symm.trans lPM)
lemma q67 {α:Type} {ws:Ls α} {a b: α} {r:Ls α} (hp:ws.Perm (a::b::r)):
   (∃ pre mid suf,ws=pre++a::mid++b::suf/\r.Perm (pre++mid++suf)) \/
   (∃ pre mid suf,ws=pre++b::mid++a::suf/\r.Perm (pre++mid++suf)):=by
 obtain ⟨p1,s1,hws,hbr⟩:=q68 hp
 have hmem:b ∈ p1++s1:=hbr.subset (by simp)
 rcases List.mem_append.1 hmem with hbp | hbs
 . obtain ⟨pre,mid,hp1⟩:=List.append_of_mem hbp
   right
   refine ⟨pre,mid,s1,by rw [hws,hp1,lAA,lCA],?_⟩
   rw [hp1,lAA] at hbr
   have hmid:(pre++b::(mid++s1)).Perm (b::(pre++(mid++s1))):=lPM
   have h1:=(List.perm_cons b).1 (hbr.trans hmid)
   simpa [lAA] using h1
 . obtain ⟨mid,suf,hs1⟩:=List.append_of_mem hbs
   left
   refine ⟨p1,mid,suf,by simp [hws,hs1,lAA],?_⟩
   rw [hs1] at hbr
   have hmid:((p1++mid)++b::suf).Perm (b::((p1++mid)++suf)):=lPM
   rw [← lAA] at hbr
   exact (List.perm_cons b).1 (hbr.trans hmid)
lemma z4 {α:Type} (k:Bl) (a: α) (r:Ls α) (x: α):
   x ∈ qk k a r ↔ (k=true/\x=a)\/x ∈ r:=by
 cases k <;> simp [qk]
lemma yd {n:Nat} {f:BFn n} {s:Nat} {ws:Ls (BFn n × Nat)}
   (h:Z19 (invF (n:=n)) meetF joinF (fun _ => false) (fun _ => true) f s ws)
   (u v:Fi n->Bl) (hu:f u=false) (hv:f v=true):
   ∃ p ∈ ws,p.1 u≠p.1 v:=by
 induction h with
 | done tg => exact ⟨(f,tg),by simp,by simp [hu,hv]⟩
 | perm hp _ ih =>
   obtain ⟨p,hm,hne⟩:=ih
   exact ⟨p,hp.subset hm,hne⟩
 | @uNot s a ta r save _ _ _ _ _ _ _ _ ih =>
   obtain ⟨p,hm,hne⟩:=ih
   rcases List.mem_cons.1 hm with rfl | hm2
   . exact ⟨(a,ta),by simp,fun e => hne (by dsimp only at e;simp [invF,e])⟩
   . rcases (z4 _ _ _ _).1 hm2 with ⟨_,rfl⟩ | hm3
     . exact ⟨(a,ta),by simp,hne⟩
     . exact ⟨p,by simp [hm3],hne⟩
 | @bOr s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ _ ih =>
   obtain ⟨p,hm,hne⟩:=ih
   rcases List.mem_cons.1 hm with rfl | hm2
   . by_cases ha:a u=a v
     . exact ⟨(b,tb),by simp,fun hb => hne (by dsimp only at hb;simp [joinF,ha,hb])⟩
     . exact ⟨(a,ta),by simp,ha⟩
   . rcases (z4 _ _ _ _).1 hm2 with ⟨_,rfl⟩ | hm3
     . exact ⟨(a,ta),by simp,hne⟩
     . rcases (z4 _ _ _ _).1 hm3 with ⟨_,rfl⟩ | hm4
       . exact ⟨(b,tb),by simp,hne⟩
       . exact ⟨p,by simp [hm4],hne⟩
 | @bAnd s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ _ ih =>
   obtain ⟨p,hm,hne⟩:=ih
   rcases List.mem_cons.1 hm with rfl | hm2
   . by_cases ha:a u=a v
     . exact ⟨(b,tb),by simp,fun hb => hne (by dsimp only at hb;simp [meetF,ha,hb])⟩
     . exact ⟨(a,ta),by simp,ha⟩
   . rcases (z4 _ _ _ _).1 hm2 with ⟨_,rfl⟩ | hm3
     . exact ⟨(a,ta),by simp,hne⟩
     . rcases (z4 _ _ _ _).1 hm3 with ⟨_,rfl⟩ | hm4
       . exact ⟨(b,tb),by simp,hne⟩
       . exact ⟨p,by simp [hm4],hne⟩
lemma zk {n:Nat} {a b:BFn n} {ta tb t0 t1 t2:Nat} {r:Ls (BFn n × Nat)}
   {ka kb:Bl} {u v:Fi n->Bl}
   (h:∃ p ∈ (joinF a b,t0)::qk ka (a,t1) (qk kb (b,t2) r),p.1 u=false/\p.1 v=true):
   ∃ p ∈ (a,ta)::(b,tb)::r,p.1 u=false/\p.1 v=true:=by
 obtain ⟨p,hm,hu,hv⟩:=h
 rcases List.mem_cons.1 hm with rfl | hm2
 . simp only [joinF,Bool.or_eq_false_iff,bOT] at hu hv
   rcases hv with hva | hvb
   . exact ⟨(a,ta),by simp,hu.1,hva⟩
   . exact ⟨(b,tb),by simp,hu.2,hvb⟩
 . rcases (z4 _ _ _ _).1 hm2 with ⟨_,rfl⟩ | hm3
   . exact ⟨(a,ta),by simp,hu,hv⟩
   . rcases (z4 _ _ _ _).1 hm3 with ⟨_,rfl⟩ | hm4
     . exact ⟨(b,tb),by simp,hu,hv⟩
     . exact ⟨p,by simp [hm4],hu,hv⟩
lemma za {n:Nat} {a b:BFn n} {ta tb t0 t1 t2:Nat} {r:Ls (BFn n × Nat)}
   {ka kb:Bl} {u v:Fi n->Bl}
   (h:∃ p ∈ (meetF a b,t0)::qk ka (a,t1) (qk kb (b,t2) r),p.1 u=false/\p.1 v=true):
   ∃ p ∈ (a,ta)::(b,tb)::r,p.1 u=false/\p.1 v=true:=by
 obtain ⟨p,hm,hu,hv⟩:=h
 rcases List.mem_cons.1 hm with rfl | hm2
 . simp only [meetF,Bool.and_eq_false_iff,bAT] at hu hv
   rcases hu with hua | hub
   . exact ⟨(a,ta),by simp,hua,hv.1⟩
   . exact ⟨(b,tb),by simp,hub,hv.2⟩
 . rcases (z4 _ _ _ _).1 hm2 with ⟨_,rfl⟩ | hm3
   . exact ⟨(a,ta),by simp,hu,hv⟩
   . rcases (z4 _ _ _ _).1 hm3 with ⟨_,rfl⟩ | hm4
     . exact ⟨(b,tb),by simp,hu,hv⟩
     . exact ⟨p,by simp [hm4],hu,hv⟩
lemma qf {n:Nat} {f:BFn n} {s:Nat} {ws:Ls (BFn n × Nat)}
   (h:Z19 (invF (n:=n)) meetF joinF (fun _ => false) (fun _ => true) f s ws)
   (hlen:ws.length=s+1):
   ∀ u v:Fi n->Bl,f u=false->f v=true->∃ p ∈ ws,p.1 u=false/\p.1 v=true:=by
 induction h with
 | done tg => intro u v hu hv;exact ⟨(f,tg),by simp,hu,hv⟩
 | perm hp _ ih =>
   intro u v hu hv
   obtain ⟨p,hm,h1,h2⟩:=ih (by rw [hp.length_eq];exact hlen) u v hu hv
   exact ⟨p,hp.subset hm,h1,h2⟩
 | @uNot s a ta r save _ _ _ _ _ _ _ hsub _ =>
   have hle:=hsub.len_le
   cases save <;> simp [qk] at hlen hle <;> omega
 | @bOr s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ hsub ih =>
   have hle:=hsub.len_le
   cases ka <;> cases kb <;> simp [qk] at hlen hle <;> try omega
   intro u v hu hv
   exact zk (ka:=false) (kb:=false) (ih (by simp [qk];omega) u v hu hv)
 | @bAnd s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ hsub ih =>
   have hle:=hsub.len_le
   cases ka <;> cases kb <;> simp [qk] at hlen hle <;> try omega
   intro u v hu hv
   exact za (ka:=false) (kb:=false) (ih (by simp [qk];omega) u v hu hv)
lemma kk {n:Nat} {f:BFn n} {s:Nat} {ws:Ls (BFn n × Nat)}
   (h:Z19 (invF (n:=n)) meetF joinF (fun _ => false) (fun _ => true) f s ws)
   (hlen:ws.length=s+1)
   (r0 r1 r2 r3 r4 r5:Fi n->Bl)
   (h0:f r0=true) (h1:f r1=true) (h2:f r2=true)
   (h3:f r3=false) (h4:f r4=false) (h5:f r5=false):
   3<=(ws.map fun p => v6 (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum:=by
 induction h with
 | done tg => simp [h0,h1,h2,h3,h4,h5,q122]
 | perm hp _ ih =>
   rw [← (hp.map _).sum_eq]
   exact ih (by rw [hp.length_eq];exact hlen)
 | @uNot s a ta r save _ _ _ _ _ _ _ hsub _ =>
   have hle:=hsub.len_le
   cases save <;> simp [qk] at hlen hle <;> omega
 | @bOr s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ hsub ih =>
   have hle:=hsub.len_le
   cases ka <;> cases kb <;> simp [qk] at hlen hle <;> try omega
   have hih:=ih (by simp [qk];omega)
   simp only [qk,bFT,↓reduceIte,lMC,List.sum_cons,joinF] at hih ⊢
   have hsub6:=w4 (a r0) (a r1) (a r2) (a r3) (a r4) (a r5)
     (b r0) (b r1) (b r2) (b r3) (b r4) (b r5)
   omega
 | @bAnd s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ hsub ih =>
   have hle:=hsub.len_le
   cases ka <;> cases kb <;> simp [qk] at hlen hle <;> try omega
   have hih:=ih (by simp [qk];omega)
   simp only [qk,bFT,↓reduceIte,lMC,List.sum_cons,meetF] at hih ⊢
   have hsub6:=kl (a r0) (a r1) (a r2) (a r3) (a r4) (a r5)
     (b r0) (b r1) (b r2) (b r3) (b r4) (b r5)
   omega
lemma qh {n:Nat} {f:BFn n} {s:Nat} {ws:Ls (BFn n × Nat)}
   (h:Z19 (invF (n:=n)) meetF joinF (fun _ => false) (fun _ => true) f s ws)
   (hlen:ws.length=s):
   (∀ u v:Fi n->Bl,f u=false->f v=true->∃ p ∈ ws,p.1 u=false/\p.1 v=true) \/
   (∀ r0 r1 r2 r3 r4 r5:Fi n->Bl,
     f r0=true->f r1=true->f r2=true->f r3=false->f r4=false->f r5=false ->
     3<=(ws.map fun p => zq (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum):=by
 induction h with
 | done tg => simp at hlen
 | perm hp _ ih =>
   rcases ih (by rw [hp.length_eq];exact hlen) with hcov | hsym
   . left;intro u v hu hv
     obtain ⟨p,hm,h1,h2⟩:=hcov u v hu hv
     exact ⟨p,hp.subset hm,h1,h2⟩
   . right;intro r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5
     rw [← (hp.map _).sum_eq]
     exact hsym r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5
 | @uNot s a ta r save _ _ _ _ _ _ _ hsub _ =>
   have hle:=hsub.len_le
   cases save
   . right
     intro r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5
     have hv:=kk hsub (by simp [qk] at hlen ⊢;omega) r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5
     have hle_s:∀ l:Ls (BFn n × Nat),
         (l.map fun p => v6 (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum <=
         (l.map fun p => zq (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum:=by
       intro l;induction l with
       | nil => simp
       | cons x t iht =>
         simp only [lMC,List.sum_cons]
         have:=k7 (x.1 r0) (x.1 r1) (x.1 r2) (x.1 r3) (x.1 r4) (x.1 r5)
         omega
     have hs:=le_trans hv (hle_s _)
     simp only [qk,bFT,↓reduceIte,lMC,List.sum_cons,invF,jp] at hs ⊢
     exact hs
   . simp [qk] at hlen hle;omega
 | @bOr s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ hsub ih =>
   have hle:=hsub.len_le
   cases ka <;> cases kb
   . rcases ih (by simp [qk] at hlen ⊢;omega) with hcov | hsym
     . left;intro u v hu hv
       exact zk (ka:=false) (kb:=false) (hcov u v hu hv)
     . right;intro r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5
       have h1:=hsym r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5
       simp only [qk,bFT,↓reduceIte,lMC,List.sum_cons,joinF] at h1 ⊢
       have hsub6:=q14 (a r0) (a r1) (a r2) (a r3) (a r4) (a r5)
         (b r0) (b r1) (b r2) (b r3) (b r4) (b r5)
       omega
   . left;intro u v hu hv
     exact zk (ka:=false) (kb:=true) (qf hsub (by simp [qk] at hlen ⊢;omega) u v hu hv)
   . left;intro u v hu hv
     exact zk (ka:=true) (kb:=false) (qf hsub (by simp [qk] at hlen ⊢;omega) u v hu hv)
   . simp [qk] at hlen hle;omega
 | @bAnd s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ hsub ih =>
   have hle:=hsub.len_le
   cases ka <;> cases kb
   . rcases ih (by simp [qk] at hlen ⊢;omega) with hcov | hsym
     . left;intro u v hu hv
       exact za (ka:=false) (kb:=false) (hcov u v hu hv)
     . right;intro r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5
       have h1:=hsym r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5
       simp only [qk,bFT,↓reduceIte,lMC,List.sum_cons,meetF] at h1 ⊢
       have hsub6:=je (a r0) (a r1) (a r2) (a r3) (a r4) (a r5)
         (b r0) (b r1) (b r2) (b r3) (b r4) (b r5)
       omega
   . left;intro u v hu hv
     exact za (ka:=false) (kb:=true) (qf hsub (by simp [qk] at hlen ⊢;omega) u v hu hv)
   . left;intro u v hu hv
     exact za (ka:=true) (kb:=false) (qf hsub (by simp [qk] at hlen ⊢;omega) u v hu hv)
   . simp [qk] at hlen hle;omega
abbrev aR (n rp:Nat) (c:Cfg):=Z16 n rp c.shTT
abbrev TR {n:Nat} (f:BFn n):=Z19 (invF (n:=n)) meetF joinF (fun _ => false) (fun _ => true) f
lemma qz {a b:Nat} (h:a=b):Nat.beq a b=true:=Eq.mpr Nat.beq_eq h
lemma q0 (a:Nat):Nat.beq a a=true:=Eq.mpr Nat.beq_eq rfl
lemma q2 {a b:Nat} (h:a≠b):Nat.beq a b=false:=by
 cases hb:Nat.beq a b
 . rfl
 . exact absurd (Eq.mp Nat.beq_eq hb) h
lemma y3 {a b:Nat} (h:Nat.beq a b=false):a≠b:=
 fun e => by subst e;rw [q0] at h;cases h
lemma zh {a b:Nat}:(Nat.beq a b=false) ↔ a≠b:=
 ⟨y3,q2⟩
lemma q4 {b e:Bl} (h:e=true):(if b=true then true else e)=true:=by
 cases b <;> simp [h]
lemma q5 {b e:Bl} (h:b=true):(if b=true then true else e)=true:=by
 rw [h];rfl
lemma v8 (a b:Nat):Nat.add a b=a+b:=rfl
def encWs {n:Nat} (rows:Ls Nat) (ws:Ls (BFn n × Nat)):Ls (Nat × Nat):=
 ws.map fun p => (encL rows p.1,p.2)
abbrev eW {n:Nat} (rp:Nat) (c:Cfg) (ws:Ls (BFn n × Nat)):=encWs (aR n rp c) ws
abbrev eL {n:Nat} (rp:Nat) (c:Cfg) (g:BFn n):=encL (aR n rp c) g
lemma q41 {n rp:Nat} {c:Cfg} (a b:BFn n):eL rp c (joinF a b)=Nat.lor (eL rp c a) (eL rp c b):=q144 _ a b
lemma q40 {n rp:Nat} {c:Cfg} (a b:BFn n):eL rp c (meetF a b)=Nat.land (eL rp c a) (eL rp c b):=q143 _ a b
def Z21 (n:Nat) (ws:Ls (BFn n × Nat)):Ls (Nat × Nat):=
 ws.map fun p => (encTT n p.1,p.2)
lemma qy {n:Nat} (rows:Ls Nat) (p:BFn n × Nat) (ws:Ls (BFn n × Nat)):
   encWs rows (p::ws)=(encL rows p.1,p.2)::encWs rows ws:=rfl
lemma kj {n:Nat} (rows:Ls Nat) (xs ys:Ls (BFn n × Nat)):
   encWs rows (xs++ys)=encWs rows xs++encWs rows ys:=lMA
lemma q49 {n:Nat} (p:BFn n × Nat) (ws:Ls (BFn n × Nat)):
   Z21 n (p::ws)=(encTT n p.1,p.2)::Z21 n ws:=rfl
lemma q18 (xs ys:Ls (Nat × Nat)):qx xs ys=xs.reverse++ys:=by
 induction xs generalizing ys with
 | nil => rfl
 | cons a t ih => simp [qx,ih,lAA]
lemma q187 (ws:Ls (Nat × Nat)):q164 ws=ws.length:=by
 induction ws with
 | nil => rfl
 | cons _ t ih => simp [q164,ih,v8];omega
lemma wh (x:Nat) (ws:Ls (Nat × Nat)):
   yz x ws=false ↔ ∀ p ∈ ws,p.1≠x:=by
 induction ws with
 | nil => simp [yz]
 | cons a t ih =>
   rcases a with ⟨w,tg⟩
   simp only [yz,lMM,forall_eq_or_imp]
   by_cases h:x=w
   . subst h;simp [q0]
   . simp [q2 h,ih,Ne.symm h]
lemma jo {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   (ws:Ls (BFn n × Nat)) (g:BFn n)
   (h0:g≠fun _ => false) (h1:g≠fun _ => true) (hmem:∀ p ∈ ws,p.1≠g):
   qj c.all1v (eW rp c ws) (eL rp c g)=true:=by
 have hinj:=q89 (n:=n) (q106 rp c.shTT)
 have hlen:(aR n rp c).length=c.shTT+2 ^ n:=zl n rp c.shTT
 have hne0:eL rp c g≠0:=fun e => by
   rw [← q39 (n:=n) (aR n rp c)] at e;exact h0 (hinj e)
 have hne1:eL rp c g≠c.all1v:=fun e => by
   rw [hc.all1v_eq,← hlen,← q177 (n:=n) (aR n rp c)] at e;exact h1 (hinj e)
 have hnc:yz (eL rp c g) (eW rp c ws)=false:=by
   rw [wh]
   intro p hp;rcases List.mem_map.1 hp with ⟨q,hq,rfl⟩
   exact fun e => hmem q hq (hinj e)
 unfold qj
 simp [q2 hne0,q2 hne1,hnc]
lemma qc {n:Nat} (rows:Ls Nat) (a b:BFn n):
   encL rows (joinF a b)=Nat.lor (encL rows a) (encL rows b):=q144 rows a b
lemma q9 {n:Nat} (rows:Ls Nat) (a b:BFn n):
   encL rows (meetF a b)=Nat.land (encL rows a) (encL rows b):=q143 rows a b
lemma q145 {n:Nat} (rows:Ls Nat) (a:BFn n):
   encL rows (invF a)=Nat.xor (encL rows a) (2 ^ rows.length - 1):=q160 rows a
lemma qv {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (a:BFn n):
   eL rp c (invF a)=Nat.xor (eL rp c a) c.all1v:=by
 unfold eL;rw [q160,zl,← hc.all1v_eq]
def wi (c:Cfg) (w:Nat):Nat:=Nat.land w c.lok
def q63 (c:Cfg) (w:Nat):Nat:=Nat.land (Nat.shiftRight w c.k) c.lok
def k1 (c:Cfg) (w:Nat):Nat:=Nat.xor c.lok (q63 c w)
def wC (c:Cfg) (w:Nat):Nat:=Nat.xor (wi c w) (q63 c w)
def wU (c:Cfg) (w:Nat):Nat:=Nat.land (wC c w) (q63 c w)
def wA0 (c:Cfg) (w:Nat):Nat:=Nat.land (Nat.shiftRight w c.sh0) c.m0all
def wV0 (c:Cfg) (w:Nat):Nat:=qi c.m0 (wA0 c w)
def wV1 (c:Cfg) (w:Nat):Nat:=yg c.sh1 c.m1 c.m12 w
def yx (c:Cfg) (ws:Ls (Nat × Nat)):Nat:=ws.foldr (fun p acc => Nat.lor (wC c p.1) acc) 0
def v4 (c:Cfg) (ws:Ls (Nat × Nat)):Nat:=ws.foldr (fun p acc => Nat.lor (wU c p.1) acc) 0
def zf (c:Cfg) (ws:Ls (Nat × Nat)):Nat:=ws.foldr (fun p acc => Nat.add (wV0 c p.1) acc) 0
def va (c:Cfg) (ws:Ls (Nat × Nat)):Nat:=ws.foldr (fun p acc => Nat.add (wV1 c p.1) acc) 0
lemma qq (a b d:Nat):Nat.lor (Nat.lor a b) d=Nat.lor a (Nat.lor b d):=by
 apply nEQ;intro i;simp [nLO,nTO,Bool.or_assoc]
lemma q7 (a b:Nat):Nat.lor a b=Nat.lor b a:=by
 apply nEQ;intro i;simp [nLO,nTO,Bool.or_comm]
lemma q108 (a b:Nat):Nat.land a b=Nat.land b a:=by
 apply nEQ;intro i;simp [nLA,nTA,Bool.and_comm]
lemma q46 (a:Nat):Nat.lor 0 a=a:=by
 apply nEQ;intro i;simp [nLO,nTO]
lemma qt (a b:Nat):Nat.add a b=Nat.add b a:=nAC a b
lemma y9 (a b d:Nat):Nat.add (Nat.add a b) d=Nat.add a (Nat.add b d):=nAA a b d
lemma yp (c:Cfg) (p:Nat × Nat) (ws:Ls (Nat × Nat)):yx c (p::ws)=Nat.lor (wC c p.1) (yx c ws):=rfl
lemma vo (c:Cfg) (p:Nat × Nat) (ws:Ls (Nat × Nat)):v4 c (p::ws)=Nat.lor (wU c p.1) (v4 c ws):=rfl
lemma k0 (c:Cfg) (p:Nat × Nat) (ws:Ls (Nat × Nat)):zf c (p::ws)=Nat.add (wV0 c p.1) (zf c ws):=rfl
lemma w1 (c:Cfg) (p:Nat × Nat) (ws:Ls (Nat × Nat)):va c (p::ws)=Nat.add (wV1 c p.1) (va c ws):=rfl
lemma vc (c:Cfg) (xs ys:Ls (Nat × Nat)):yx c (xs++ys)=Nat.lor (yx c xs) (yx c ys):=by
 induction xs with | nil => simp [yx,q46] | cons a t ih => simp only [lCA,yx,lFC] at ih ⊢;rw [ih,qq]
lemma zu (c:Cfg) (xs ys:Ls (Nat × Nat)):v4 c (xs++ys)=Nat.lor (v4 c xs) (v4 c ys):=by
 induction xs with | nil => simp [v4,q46] | cons a t ih => simp only [lCA,v4,lFC] at ih ⊢;rw [ih,qq]
lemma zy (c:Cfg) (xs ys:Ls (Nat × Nat)):zf c (xs++ys)=Nat.add (zf c xs) (zf c ys):=by
 induction xs with | nil => simp [zf,v8] | cons a t ih => simp only [lCA,zf,lFC,v8] at ih ⊢;omega
lemma y6 (c:Cfg) (xs ys:Ls (Nat × Nat)):va c (xs++ys)=Nat.add (va c xs) (va c ys):=by
 induction xs with | nil => simp [va,v8] | cons a t ih => simp only [lCA,va,lFC,v8] at ih ⊢;omega
lemma yo (c:Cfg) {xs ys:Ls (Nat × Nat)} (hp:xs.Perm ys):yx c xs=yx c ys:=by
 induction hp with
 | nil => rfl | cons _ _ ih => simp only [yx,lFC] at ih ⊢;rw [ih]
 | swap x y l => simp only [yx,lFC];rw [← qq,q7 (wC c y.1),qq]
 | trans _ _ ih1 ih2 => exact ih1.trans ih2
lemma y0 (c:Cfg) {xs ys:Ls (Nat × Nat)} (hp:xs.Perm ys):v4 c xs=v4 c ys:=by
 induction hp with
 | nil => rfl | cons _ _ ih => simp only [v4,lFC] at ih ⊢;rw [ih]
 | swap x y l => simp only [v4,lFC];rw [← qq,q7 (wU c y.1),qq]
 | trans _ _ ih1 ih2 => exact ih1.trans ih2
lemma vu (c:Cfg) {xs ys:Ls (Nat × Nat)} (hp:xs.Perm ys):zf c xs=zf c ys:=by
 induction hp with
 | nil => rfl | cons _ _ ih => simp only [zf,lFC] at ih ⊢;rw [ih]
 | swap _ _ _ => simp only [zf,lFC,v8];omega
 | trans _ _ ih1 ih2 => exact ih1.trans ih2
lemma kz (c:Cfg) {xs ys:Ls (Nat × Nat)} (hp:xs.Perm ys):va c xs=va c ys:=by
 induction hp with
 | nil => rfl | cons _ _ ih => simp only [va,lFC] at ih ⊢;rw [ih]
 | swap _ _ _ => simp only [va,lFC,v8];omega
 | trans _ _ ih1 ih2 => exact ih1.trans ih2
lemma q149 (c:Cfg) (ws:Ls (Nat × Nat)) (i:Nat):
   (yx c ws).testBit i=ws.any (fun p => (wC c p.1).testBit i):=by
 induction ws with
 | nil => simp [yx]
 | cons _ _ ih => simp only [yx,lFC,nLO,nTO,List.any_cons] at ih ⊢;rw [ih]
lemma q148 (c:Cfg) (ws:Ls (Nat × Nat)) (i:Nat):
   (v4 c ws).testBit i=ws.any (fun p => (wU c p.1).testBit i):=by
 induction ws with
 | nil => simp [v4]
 | cons _ _ ih => simp only [v4,lFC,nLO,nTO,List.any_cons] at ih ⊢;rw [ih]
lemma zw {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (w i:Nat):
   (wi c w).testBit i=if i < c.k then w.testBit i else false:=by
 unfold wi;rw [nLA,nTA,hc.lok_eq,nTB]
 by_cases hi:i < c.k <;> simp [hi]
lemma vl {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (w i:Nat):
   (q63 c w).testBit i=if i < c.k then w.testBit (c.k+i) else false:=by
 unfold q63;rw [nLA,nTA,hc.lok_eq,nTB]
 change ((w >>> c.k).testBit i&&decide (i < c.k))=_
 rw [nTS];by_cases hi:i < c.k <;> simp [hi]
lemma q13 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (w i:Nat):
   (k1 c w).testBit i=if i < c.k then !(w.testBit (c.k+i)) else false:=by
 unfold k1;rw [nXO,nTX,hc.lok_eq,nTB,vl hc]
 by_cases hi:i < c.k <;> simp [hi]
lemma vp {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (w i:Nat):
   (wC c w).testBit i=if i < c.k then (w.testBit i ^^ w.testBit (c.k+i)) else false:=by
 unfold wC;rw [nXO,nTX,zw hc,vl hc]
 by_cases hi:i < c.k <;> simp [hi]
lemma vd {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (w i:Nat):
   (wU c w).testBit i=if i < c.k then (!(w.testBit i)&&w.testBit (c.k+i)) else false:=by
 unfold wU;rw [nLA,nTA,vp hc,vl hc]
 by_cases hi:i < c.k
 . simp only [hi,↓reduceIte];cases w.testBit i <;> cases w.testBit (c.k+i) <;> decide
 . simp [hi]
lemma q197 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (a:Nat):
   wC c (Nat.xor a c.all1v)=wC c a:=by
 have h2n:=n2P n
 have hk_le: 2*c.k<=c.shTT+2 ^ n:=by have:=hc.sh0_eq;have:=hc.sh0_le;have:=hc.sh1_le;omega
 apply nEQ;intro i
 rw [vp hc,vp hc]
 by_cases hi:i < c.k
 . simp only [hi,↓reduceIte,nXO,nTX,hc.all1v_eq,nTB,
     show i < c.shTT+2 ^ n by omega,show c.k+i < c.shTT+2 ^ n by omega,decide_true,bBT]
   cases a.testBit i <;> cases a.testBit (c.k+i) <;> decide
 . simp [hi]
lemma q168 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (a:Nat):
   wU c (Nat.xor a c.all1v)=Nat.land (wC c a) (wi c a):=by
 have h2n:=n2P n
 have hk_le: 2*c.k<=c.shTT+2 ^ n:=by have:=hc.sh0_eq;have:=hc.sh0_le;have:=hc.sh1_le;omega
 apply nEQ;intro i
 rw [vd hc,nLA,nTA,vp hc,zw hc]
 by_cases hi:i < c.k
 . simp only [hi,↓reduceIte,nXO,nTX,hc.all1v_eq,nTB,
     show i < c.shTT+2 ^ n by omega,show c.k+i < c.shTT+2 ^ n by omega,decide_true,bBT]
   cases a.testBit i <;> cases a.testBit (c.k+i) <;> decide
 . simp [hi]
lemma q78 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (a:Nat):
   Nat.lor (wU c (Nat.xor a c.all1v)) (wU c a)=wC c a:=by
 rw [q168 hc];apply nEQ;intro i
 rw [nLO,nLA,nTO,nTA,vp hc,zw hc,vd hc]
 by_cases hi:i < c.k
 . simp only [hi,↓reduceIte];cases a.testBit i <;> cases a.testBit (c.k+i) <;> decide
 . simp [hi]
lemma q169 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (a b:Nat):
   wC c (Nat.lor a b)=Nat.xor (Nat.lor (wi c a) (wi c b)) (Nat.lor (q63 c a) (q63 c b)):=by
 apply nEQ;intro i
 rw [vp hc,nXO,nLO,nLO,nLO,
     nTX,nTO,nTO,nTO,nTO,
     zw hc,zw hc,vl hc,vl hc]
 by_cases hi:i < c.k <;> simp [hi]
lemma q121 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (a b:Nat):
   wC c (Nat.land a b)=Nat.xor (Nat.land (wi c a) (wi c b)) (Nat.land (q63 c a) (q63 c b)):=by
 apply nEQ;intro i
 rw [vp hc,nXO,nLA,nLA,nLA,
     nTX,nTA,nTA,nTA,nTA,
     zw hc,zw hc,vl hc,vl hc]
 by_cases hi:i < c.k <;> simp [hi]
lemma q170 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (a:Nat):
   wA0 c (Nat.xor a c.all1v)=Nat.xor (wA0 c a) c.m0all:=by
 have h2n:=n2P n
 have hbound:c.sh0+6*((c.sh1 - c.sh0) / 6)<=c.shTT+2 ^ n:=by
   have:=hc.sh0_le;have:=hc.sh1_le;have:=hc.p0_dvd;omega
 apply nEQ;intro i;unfold wA0
 simp only [nLA,nXO,nTA,nTX,hc.m0all_eq,nTB]
 change (((a^^^c.all1v) >>> c.sh0).testBit i&&decide (i < 6*((c.sh1 - c.sh0) / 6))) =
   (((a >>> c.sh0).testBit i&&decide (i < 6*((c.sh1 - c.sh0) / 6))) ^^ decide (i < 6*((c.sh1 - c.sh0) / 6)))
 rw [nTS,nTS,nTX,hc.all1v_eq,nTB]
 by_cases hi:i < 6*((c.sh1 - c.sh0) / 6)
 . simp [hi,show c.sh0+i < c.shTT+2 ^ n by omega]
 . simp [hi]
lemma q198 (c:Cfg) (a b:Nat):wA0 c (Nat.lor a b)=Nat.lor (wA0 c a) (wA0 c b):=by
 apply nEQ;intro i;unfold wA0
 simp only [nLA,nLO,nTA,nTO]
 change (((a|||b) >>> c.sh0).testBit i&&c.m0all.testBit i) =
   (((a >>> c.sh0).testBit i&&c.m0all.testBit i)||((b >>> c.sh0).testBit i&&c.m0all.testBit i))
 rw [nTS,nTS,nTS,nTO]
 cases a.testBit (c.sh0+i) <;> cases b.testBit (c.sh0+i) <;> cases c.m0all.testBit i <;> decide
lemma q171 (c:Cfg) (a b:Nat):wA0 c (Nat.land a b)=Nat.land (wA0 c a) (wA0 c b):=by
 apply nEQ;intro i;unfold wA0
 simp only [nLA,nTA]
 change (((a&&&b) >>> c.sh0).testBit i&&c.m0all.testBit i) =
   (((a >>> c.sh0).testBit i&&c.m0all.testBit i)&&((b >>> c.sh0).testBit i&&c.m0all.testBit i))
 rw [nTS,nTS,nTS,nTA]
 cases a.testBit (c.sh0+i) <;> cases b.testBit (c.sh0+i) <;> cases c.m0all.testBit i <;> decide
lemma q200 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (a:Nat):
   wV1 c (Nat.xor a c.all1v)=wV1 c a:=by
 have h2n:=n2P n
 have hbound:c.sh1+6*((c.shTT - c.sh1) / 6)<=c.shTT+2 ^ n:=by
   have:=hc.sh1_le;have:=hc.p1_dvd;omega
 apply wg;intro i;unfold wV1
 rw [hc.m1_eq,hc.m12_eq,kh,kh]
 by_cases hi:i < (c.shTT - c.sh1) / 6
 . simp only [hi,↓reduceIte,nXO,nTX,hc.all1v_eq,nTB,
     show c.sh1+6*i < c.shTT+2 ^ n by omega,show c.sh1+6*i+1 < c.shTT+2 ^ n by omega,
     show c.sh1+6*i+2 < c.shTT+2 ^ n by omega,show c.sh1+6*i+3 < c.shTT+2 ^ n by omega,
     show c.sh1+6*i+4 < c.shTT+2 ^ n by omega,show c.sh1+6*i+5 < c.shTT+2 ^ n by omega,
     decide_true,bBT,jp]
 . simp [hi]
lemma y4 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   (rU a b:Nat) (hchild:Nat.lor rU (wU c (Nat.lor a b))=c.lok):
   Nat.land (Nat.xor c.lok rU) (wi c a)=0/\Nat.land (Nat.xor c.lok rU) (wi c b)=0:=by
 constructor <;> (
   apply nEQ;intro i;
   have h1:=congrArg (fun z => z.testBit i) hchild;
   rw [nLA,nXO,nTA,nTX,nZT,
       hc.lok_eq,nTB,zw hc];
   rw [nLO,nTO,vd hc,hc.lok_eq,nTB] at h1;
   by_cases hi:i < c.k
   . simp only [hi,↓reduceIte,decide_true,Bool.true_bne,nLO,nTO] at h1 ⊢
     revert h1;cases rU.testBit i <;> cases a.testBit i <;> cases b.testBit i <;>
       cases a.testBit (c.k+i) <;> cases b.testBit (c.k+i) <;> decide
   . simp [hi])
lemma q10 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   (rU a b:Nat) (hchild:Nat.lor rU (Nat.lor (wU c a) (wU c (Nat.lor a b)))=c.lok):
   Nat.land (Nat.xor c.lok rU) (wi c a)=0:=by
 apply nEQ;intro i
 have h1:=congrArg (fun z => z.testBit i) hchild
 rw [nLA,nXO,nTA,nTX,nZT,
     hc.lok_eq,nTB,zw hc]
 rw [nLO,nLO,nTO,nTO,vd hc,vd hc,
     hc.lok_eq,nTB] at h1
 by_cases hi:i < c.k
 . simp only [hi,↓reduceIte,decide_true,Bool.true_bne,nLO,nTO] at h1 ⊢
   revert h1;cases rU.testBit i <;> cases a.testBit i <;> cases b.testBit i <;>
     cases a.testBit (c.k+i) <;> cases b.testBit (c.k+i) <;> decide
 . simp [hi]
lemma vw {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   (rU a b:Nat) (hchild:Nat.lor rU (wU c (Nat.land a b))=c.lok):
   Nat.land (Nat.xor c.lok rU) (k1 c a)=0/\Nat.land (Nat.xor c.lok rU) (k1 c b)=0:=by
 constructor <;> (
   apply nEQ;intro i;
   have h1:=congrArg (fun z => z.testBit i) hchild;
   rw [nLA,nXO,nTA,nTX,nZT,
       hc.lok_eq,nTB,q13 hc];
   rw [nLO,nTO,vd hc,hc.lok_eq,nTB] at h1;
   by_cases hi:i < c.k
   . simp only [hi,↓reduceIte,decide_true,Bool.true_bne,nLA,nTA] at h1 ⊢
     revert h1;cases rU.testBit i <;> cases a.testBit i <;> cases b.testBit i <;>
       cases a.testBit (c.k+i) <;> cases b.testBit (c.k+i) <;> decide
   . simp [hi])
lemma jb {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   (rU a b:Nat) (hchild:Nat.lor rU (Nat.lor (wU c a) (wU c (Nat.land a b)))=c.lok):
   Nat.land (Nat.xor c.lok rU) (k1 c a)=0:=by
 apply nEQ;intro i
 have h1:=congrArg (fun z => z.testBit i) hchild
 rw [nLA,nXO,nTA,nTX,nZT,
     hc.lok_eq,nTB,q13 hc]
 rw [nLO,nLO,nTO,nTO,vd hc,vd hc,
     hc.lok_eq,nTB] at h1
 by_cases hi:i < c.k
 . simp only [hi,↓reduceIte,decide_true,Bool.true_bne,nLA,nTA] at h1 ⊢
   revert h1;cases rU.testBit i <;> cases a.testBit i <;> cases b.testBit i <;>
     cases a.testBit (c.k+i) <;> cases b.testBit (c.k+i) <;> decide
 . simp [hi]
lemma wk {m x y:Nat} (hx:Nat.land m x=0) (hy:Nat.land m y=0):
   Nat.land m (Nat.lor x y)=0:=by
 apply nEQ;intro i
 have h1:=congrArg (fun z => z.testBit i) hx
 have h2:=congrArg (fun z => z.testBit i) hy
 simp only [nLA,nLO,nTA,nTO,nZT] at h1 h2 ⊢
 revert h1 h2;cases m.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> decide
lemma zz {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {ws:Ls (BFn n × Nat)}
   (hcov:∀ u v:Fi n->Bl,f u=false->f v=true->∃ p ∈ ws,p.1 u≠p.1 v):
   yx c (eW rp c ws)=c.lok:=by
 have h2n:=n2P n
 have hlen:=zl n rp c.shTT
 have hk_le: 2*c.k<=c.shTT:=by have:=hc.sh0_eq;have:=hc.sh0_le;have:=hc.sh1_le;omega
 apply nEQ;intro i
 rw [q149,hc.lok_eq,nTB]
 by_cases hi:i < c.k
 . simp only [hi,decide_true,lAN]
   obtain ⟨hu,hv⟩:=hc.cov_ok i hi
   obtain ⟨p,hp,hne⟩:=hcov _ _ hu hv
   refine ⟨(eL rp c p.1,p.2),List.mem_map.2 ⟨p,hp,rfl⟩,?_⟩
   rw [vp hc,if_pos hi,qm _ _ (by rw [hlen];omega),
       qm _ _ (by rw [hlen];omega)]
   cases h1:p.1 (q1 n ((aR n rp c).getD i 0)) <;>
     cases h2:p.1 (q1 n ((aR n rp c).getD (c.k+i) 0)) <;> simp_all
 . simp only [hi,decide_false]
   rw [Bool.eq_false_iff];intro h;obtain ⟨q,_,htb⟩:=List.any_eq_true.1 h
   rw [vp hc,if_neg hi] at htb;cases htb
lemma q6 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {ws:Ls (BFn n × Nat)}
   (hcov:∀ u v:Fi n->Bl,f u=false->f v=true->∃ p ∈ ws,p.1 u=false/\p.1 v=true):
   v4 c (eW rp c ws)=c.lok:=by
 have h2n:=n2P n
 have hlen:=zl n rp c.shTT
 have hk_le: 2*c.k<=c.shTT:=by have:=hc.sh0_eq;have:=hc.sh0_le;have:=hc.sh1_le;omega
 apply nEQ;intro i
 rw [q148,hc.lok_eq,nTB]
 by_cases hi:i < c.k
 . simp only [hi,decide_true,lAN]
   obtain ⟨hu,hv⟩:=hc.cov_ok i hi
   obtain ⟨p,hp,hpu,hpv⟩:=hcov _ _ hu hv
   refine ⟨(eL rp c p.1,p.2),List.mem_map.2 ⟨p,hp,rfl⟩,?_⟩
   rw [vd hc,if_pos hi,qm _ _ (by rw [hlen];omega),
       qm _ _ (by rw [hlen];omega),hpu,hpv];rfl
 . simp only [hi,decide_false]
   rw [Bool.eq_false_iff];intro h;obtain ⟨q,_,htb⟩:=List.any_eq_true.1 h
   rw [vd hc,if_neg hi] at htb;cases htb
lemma q112 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (g:BFn n) (i:Nat):
   z6 (wV0 c (eL rp c g)) i =
     if i < (c.sh1 - c.sh0) / 6 then
       let rows:=aR n rp c
       v6 (g (q1 n (rows.getD (c.sh0+6*i) 0)))
               (g (q1 n (rows.getD (c.sh0+6*i+1) 0)))
               (g (q1 n (rows.getD (c.sh0+6*i+2) 0)))
               (g (q1 n (rows.getD (c.sh0+6*i+3) 0)))
               (g (q1 n (rows.getD (c.sh0+6*i+4) 0)))
               (g (q1 n (rows.getD (c.sh0+6*i+5) 0)))
     else 0:=by
 have h2n:=n2P n
 have hlen:=zl n rp c.shTT
 have hbound:c.sh0+6*((c.sh1 - c.sh0) / 6)<=c.shTT:=by
   have:=hc.sh0_le;have:=hc.sh1_le;have:=hc.p0_dvd;omega
 unfold wV0;rw [hc.m0_eq,yy]
 by_cases hi:i < (c.sh1 - c.sh0) / 6
 . simp only [hi,↓reduceIte]
   have htb:∀ off < 6,(wA0 c (eL rp c g)).testBit (6*i+off) =
       g (q1 n ((aR n rp c).getD (c.sh0+6*i+off) 0)):=by
     intro off hoff;unfold wA0
     rw [nLA,nTA,hc.m0all_eq,nTB]
     simp only [show 6*i+off < 6*((c.sh1 - c.sh0) / 6) by omega,decide_true,bATR]
     change ((eL rp c g) >>> c.sh0).testBit (6*i+off)=_
     rw [nTS,← nAA,qm _ _ (by rw [hlen];omega)]
   rw [show 6*i=6*i+0 by omega,htb 0 (by decide),htb 1 (by decide),htb 2 (by decide),
       htb 3 (by decide),htb 4 (by decide),htb 5 (by decide)]
   simp only [nAZ]
 . simp [hi]
lemma q111 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c) (g:BFn n) (i:Nat):
   z6 (wV1 c (eL rp c g)) i =
     if i < (c.shTT - c.sh1) / 6 then
       let rows:=aR n rp c
       zq (g (q1 n (rows.getD (c.sh1+6*i) 0)))
               (g (q1 n (rows.getD (c.sh1+6*i+1) 0)))
               (g (q1 n (rows.getD (c.sh1+6*i+2) 0)))
               (g (q1 n (rows.getD (c.sh1+6*i+3) 0)))
               (g (q1 n (rows.getD (c.sh1+6*i+4) 0)))
               (g (q1 n (rows.getD (c.sh1+6*i+5) 0)))
     else 0:=by
 have h2n:=n2P n
 have hlen:=zl n rp c.shTT
 have hbound:c.sh1+6*((c.shTT - c.sh1) / 6)<=c.shTT:=by
   have:=hc.sh1_le;have:=hc.p1_dvd;omega
 unfold wV1;rw [hc.m1_eq,hc.m12_eq,kh]
 by_cases hi:i < (c.shTT - c.sh1) / 6
 . simp only [hi,↓reduceIte]
   rw [qm _ _ (by rw [hlen];omega),qm _ _ (by rw [hlen];omega),
       qm _ _ (by rw [hlen];omega),qm _ _ (by rw [hlen];omega),
       qm _ _ (by rw [hlen];omega),qm _ _ (by rw [hlen];omega)]
 . simp [hi]
lemma zi {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {s:Nat} {g:BFn n} {tg:Nat} {r:Ls (BFn n × Nat)}
   (hs:s<=10)
   (htr:TR f s ((g,tg)::r))
   (hlen:((g,tg)::r).length=s+1):
   qb c (zf c (eW rp c r)) (wV0 c (eL rp c g))=true:=by
 set rows:=aR n rp c
 set m:=(c.sh1 - c.sh0) / 6
 have hsum:Nat.add (zf c (encWs rows r)) (wV0 c (encL rows g))=zf c (encWs rows ((g,tg)::r)):=by
   simp only [encWs,lMC,zf,lFC,v8];omega
 unfold qb;rw [hsum,hc.a29_0_eq,hc.b5_0_eq]
 have hf_le:∀ (p:Nat × Nat) (i:Nat),z6 (wV0 c p.1) i<=if i < m then 3 else 0:=by
   intro p i;unfold wV0;rw [hc.m0_eq,yy];split;exact yr _ _ _ _ _ _;omega
 have hls:=fun i => q47 (fun p:Nat × Nat => wV0 c p.1) m hf_le (encWs rows ((g,tg)::r)) (by rw [encWs,lLM,hlen];omega) i
 apply ky _ m
 . intro i;have ⟨h1,h2⟩:=hls i
   change z6 ((encWs rows ((g,tg)::r)).foldr (fun p acc => Nat.add (wV0 c p.1) acc) 0) i<=_
   have hle_e:(encWs rows ((g,tg)::r)).length=s+1:=by rw [encWs,lLM,hlen]
   rw [h1];rw [hle_e] at h2
   by_cases hi:i < m <;> simp only [hi,↓reduceIte] at h2 ⊢ <;> omega
 . intro i hi;have ⟨h1,_⟩:=hls i
   change 3<=z6 ((encWs rows ((g,tg)::r)).foldr (fun p acc => Nat.add (wV0 c p.1) acc) 0) i
   rw [h1]
   have hmap:((encWs rows ((g,tg)::r)).map fun p => z6 (wV0 c p.1) i) =
       ((g,tg)::r).map fun p =>
         v6 (p.1 (q1 n (rows.getD (c.sh0+6*i) 0)))
                 (p.1 (q1 n (rows.getD (c.sh0+6*i+1) 0)))
                 (p.1 (q1 n (rows.getD (c.sh0+6*i+2) 0)))
                 (p.1 (q1 n (rows.getD (c.sh0+6*i+3) 0)))
                 (p.1 (q1 n (rows.getD (c.sh0+6*i+4) 0)))
                 (p.1 (q1 n (rows.getD (c.sh0+6*i+5) 0))):=by
     simp only [encWs,lMMp];apply List.map_congr_left
     intro p _;dsimp only [Function.comp];rw [q112 hc p.1 i,if_pos hi]
   rw [hmap]
   obtain ⟨h0,h1',h2',h3',h4',h5'⟩:=hc.p0_ok i hi
   exact kk htr hlen _ _ _ _ _ _ h0 h1' h2' h3' h4' h5'
lemma vt {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {ws:Ls (BFn n × Nat)} (hlen:ws.length<=11)
   (hsym:∀ r0 r1 r2 r3 r4 r5:Fi n->Bl,
     f r0=true->f r1=true->f r2=true->f r3=false->f r4=false->f r5=false ->
     3<=(ws.map fun p => zq (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum):
   z3 c (va c (eW rp c ws))=true:=by
 set rows:=aR n rp c
 set m:=(c.shTT - c.sh1) / 6
 unfold z3;rw [hc.a29_1_eq,hc.b5_1_eq]
 have hf_le:∀ (p:Nat × Nat) (i:Nat),z6 (wV1 c p.1) i<=if i < m then 3 else 0:=by
   intro p i;unfold wV1;rw [hc.m1_eq,hc.m12_eq,kh];split;exact q52 _ _ _ _ _ _;omega
 have hls:=fun i => q47 (fun p:Nat × Nat => wV1 c p.1) m hf_le (encWs rows ws) (by rw [encWs,lLM];omega) i
 apply ky _ m
 . intro i;have ⟨h1,h2⟩:=hls i
   change z6 ((encWs rows ws).foldr (fun p acc => Nat.add (wV1 c p.1) acc) 0) i<=_
   have hle_e:(encWs rows ws).length=ws.length:=lLM _
   rw [h1];rw [hle_e] at h2
   by_cases hi:i < m <;> simp only [hi,↓reduceIte] at h2 ⊢ <;> omega
 . intro i hi;have ⟨h1,_⟩:=hls i
   change 3<=z6 ((encWs rows ws).foldr (fun p acc => Nat.add (wV1 c p.1) acc) 0) i
   rw [h1]
   have hmap:((encWs rows ws).map fun p => z6 (wV1 c p.1) i) =
       ws.map fun p =>
         zq (p.1 (q1 n (rows.getD (c.sh1+6*i) 0)))
                 (p.1 (q1 n (rows.getD (c.sh1+6*i+1) 0)))
                 (p.1 (q1 n (rows.getD (c.sh1+6*i+2) 0)))
                 (p.1 (q1 n (rows.getD (c.sh1+6*i+3) 0)))
                 (p.1 (q1 n (rows.getD (c.sh1+6*i+4) 0)))
                 (p.1 (q1 n (rows.getD (c.sh1+6*i+5) 0))):=by
     simp only [encWs,lMMp];apply List.map_congr_left
     intro p _;dsimp only [Function.comp];rw [q111 hc p.1 i,if_pos hi]
   rw [hmap]
   obtain ⟨h0,h1',h2',h3',h4',h5'⟩:=hc.p1_ok i hi
   exact hsym _ _ _ _ _ _ h0 h1' h2' h3' h4' h5'
abbrev PN (c:Cfg) (w tg:Nat) (l2:Ls (Nat × Nat)) (pl2:PList):PList:=
 PList.cons w tg (wi c w) (q63 c w) (k1 c w) (wC c w) (wU c w) (wA0 c w) (wV0 c w) (wV1 c w)
   (yx c l2) (v4 c l2) (zf c l2) (va c l2) pl2
inductive Z1 (c:Cfg):PList->Ls (Nat × Nat)->Prop where
 | nil:Z1 c PList.nil []
 | cons (w tg:Nat) (tl:PList) (rest:Ls (Nat × Nat)):
     Z1 c tl rest ->
     Z1 c
       (PN c w tg rest tl)
       ((w,tg)::rest)
lemma q82 (c:Cfg) (ws:Ls (Nat × Nat)):
   ∃ pl,kt c ws=(yx c ws,v4 c ws,zf c ws,va c ws,pl)/\Z1 c pl ws:=by
 induction ws with
 | nil => exact ⟨PList.nil,rfl,Z1.nil⟩
 | cons p rest ih =>
   rcases p with ⟨w,tg⟩;obtain ⟨tl,htl,hsp⟩:=ih
   refine ⟨_,?_,Z1.cons w tg tl rest hsp⟩;simp only [kt,htl];rfl
lemma Z1.Z11 {c:Cfg} {pl:PList} {ws:Ls (Nat × Nat)} (h:Z1 c pl ws):
   Z11 pl=ws:=by
 induction h with | nil => rfl | cons _ _ _ _ _ ih => exact congrArg _ ih
lemma q84 (c:Cfg) (ws:Ls (Nat × Nat)) (a ta alo nahi a0 v0a:Nat)
   (pre mid:Ls (Nat × Nat)) (pmU pmV0:Nat) (pl:PList):
   we c ws a ta alo nahi a0 v0a pmU pmV0 pl =
     vx c ws (fun _ => true) a ta alo nahi a0 v0a pre pmU pmV0 mid pl:=by
 induction pl generalizing pmU pmV0 mid with
 | nil => rfl
 | cons b tb blo bhi nbhi cb ub b0 v0b v1b postC postU postV0 postV1 post ih =>
   simp only [we,vx]
   have hor:
     (if (ta.beq 2||tb.beq 2)=true then false
      else
        let okOrA:=((c.lok.xor (pmU.lor postU)).land alo).beq 0
        let okOrB:=((c.lok.xor (pmU.lor postU)).land blo).beq 0
        if okOrA=true then
          let w:=a.lor b;let rV0:=pmV0.add postV0;let v0w:=qi c.m0 (a0.lor b0)
          okOrB&&qj c.all1v ws w||!ta.beq 1&&qb c (rV0.add v0a) v0w&&qj c.all1v ws w ||
            !tb.beq 1&&okOrB&&qb c (rV0.add v0b) v0w&&qj c.all1v ws w
        else if (okOrB&&!tb.beq 1)=true then
          qb c ((pmV0.add postV0).add v0b) (qi c.m0 (a0.lor b0))&&qj c.all1v ws (a.lor b)
        else false) =
     (if (ta.beq 2||tb.beq 2)=true then false
      else
        let okOrA:=((c.lok.xor (pmU.lor postU)).land alo).beq 0
        let okOrB:=((c.lok.xor (pmU.lor postU)).land blo).beq 0
        if okOrA=true then
          let w:=a.lor b;let rV0:=pmV0.add postV0;let v0w:=qi c.m0 (a0.lor b0)
          if (okOrB&&qj c.all1v ws w&&true)=true then true
          else if (!ta.beq 1&&qb c (rV0.add v0a) v0w&&qj c.all1v ws w&&true)=true then true
          else !tb.beq 1&&okOrB&&qb c (rV0.add v0b) v0w&&qj c.all1v ws w&&true
        else if (okOrB&&!tb.beq 1)=true then
          qb c ((pmV0.add postV0).add v0b) (qi c.m0 (a0.lor b0))&&qj c.all1v ws (a.lor b)&&true
        else false):=by
     split
     . rfl
     . dsimp only;split
       . cases ((c.lok.xor (pmU.lor postU)).land blo).beq 0 <;> cases qj c.all1v ws (a.lor b) <;>
         cases ta.beq 1 <;> cases tb.beq 1 <;>
         cases qb c ((pmV0.add postV0).add v0a) (qi c.m0 (a0.lor b0)) <;>
         cases qb c ((pmV0.add postV0).add v0b) (qi c.m0 (a0.lor b0)) <;> rfl
       . split <;> simp
   have hand:
     (if (ta.beq 1||tb.beq 1)=true then false
      else
        let okAndA:=((c.lok.xor (pmU.lor postU)).land nahi).beq 0
        let okAndB:=((c.lok.xor (pmU.lor postU)).land nbhi).beq 0
        if okAndA=true then
          let w:=a.land b;let rV0:=pmV0.add postV0;let v0w:=qi c.m0 (a0.land b0)
          okAndB&&qj c.all1v ws w||ta.beq 0&&qb c (rV0.add v0a) v0w&&qj c.all1v ws w ||
            tb.beq 0&&okAndB&&qb c (rV0.add v0b) v0w&&qj c.all1v ws w
        else if (okAndB&&tb.beq 0)=true then
          qb c ((pmV0.add postV0).add v0b) (qi c.m0 (a0.land b0))&&qj c.all1v ws (a.land b)
        else false) =
     (if (ta.beq 1||tb.beq 1)=true then false
      else
        let okAndA:=((c.lok.xor (pmU.lor postU)).land nahi).beq 0
        let okAndB:=((c.lok.xor (pmU.lor postU)).land nbhi).beq 0
        if okAndA=true then
          let w:=a.land b;let rV0:=pmV0.add postV0;let v0w:=qi c.m0 (a0.land b0)
          if (okAndB&&qj c.all1v ws w&&true)=true then true
          else if (ta.beq 0&&qb c (rV0.add v0a) v0w&&qj c.all1v ws w&&true)=true then true
          else tb.beq 0&&okAndB&&qb c (rV0.add v0b) v0w&&qj c.all1v ws w&&true
        else if (okAndB&&tb.beq 0)=true then
          qb c ((pmV0.add postV0).add v0b) (qi c.m0 (a0.land b0))&&qj c.all1v ws (a.land b)&&true
        else false):=by
     split
     . rfl
     . dsimp only;split
       . cases ((c.lok.xor (pmU.lor postU)).land nbhi).beq 0 <;> cases qj c.all1v ws (a.land b) <;>
         cases ta.beq 0 <;> cases tb.beq 0 <;>
         cases qb c ((pmV0.add postV0).add v0a) (qi c.m0 (a0.land b0)) <;>
         cases qb c ((pmV0.add postV0).add v0b) (qi c.m0 (a0.land b0)) <;> rfl
       . split <;> simp
   rw [hor,hand,ih ((b,tb)::mid) (Nat.lor pmU ub) (Nat.add pmV0 v0b)]
lemma q140 (c:Cfg) (ws:Ls (Nat × Nat)) (preU preV0:Nat) (pre:Ls (Nat × Nat)) (pl:PList):
   q26 c ws preU preV0 pl=js c ws (fun _ => true) preU preV0 pre pl:=by
 induction pl generalizing preU preV0 pre with
 | nil => rfl
 | cons a ta alo ahi nahi ca ua a0 v0a v1a postC postU postV0 postV1 suf ih =>
   simp only [q26,js,q84 c ws a ta alo nahi a0 v0a pre [] preU preV0 suf]
   split;rfl;exact ih _ _ _
lemma wu (c:Cfg) (s:Nat) (ws:Ls (Nat × Nat)):
   Z33 c s ws=Z110 c s ws (fun _ => true):=by
 unfold Z33 Z110
 split
 . rfl
 . cases kt c ws with
   | mk totC r1 => cases r1 with
   | mk totU r2 => cases r2 with
   | mk totV0 r3 => cases r3 with
   | mk totV1 pl =>
     dsimp only
     cases Nat.sub (Nat.add s 2) (q164 ws) with
     | zero => rfl
     | succ d =>
       cases d with
       | zero =>
         cases z3 c totV1
         . simp only [bFT,↓reduceIte];rw [q140 c ws 0 0 []]
         . rfl
       | succ d2 => cases d2 <;> rfl
lemma y8 {α:Type} (x: α) (a b:Ls α):(x::a++b).Perm (a++x::b):=
 List.perm_middle.symm
lemma v7 {α:Type} (p:Ls α) (x: α) (a b:Ls α):
   (p++x::a++b).Perm (p++a++x::b):=by
 simpa [lAA] using (lPM (a:=x) (l₁:=a) (l₂:=b)).symm.append_left p
lemma q130 (c:Cfg) (ws:Ls (Nat × Nat)) (onSurv:Ls (Nat × Nat)->Bl)
   (l1 l2 pre:Ls (Nat × Nat)) (a ta preU preV0:Nat) (pl:PList)
   (hsp:Z1 c pl (l1++(a,ta)::l2))
   (hU:preU=v4 c pre) (hV0:preV0=zf c pre)
   (hstep:∀ pl2,Z1 c pl2 l2 ->
     w7 c ws onSurv (v4 c (pre++l1)) (zf c (pre++l1)) (l1.reverse++pre)
       (PN c a ta l2 pl2)=true):
   w7 c ws onSurv preU preV0 pre pl=true:=by
 induction l1 generalizing pre preU preV0 pl with
 | nil =>
   cases hsp with | cons _ _ tl _ htl => rw [hU,hV0];simpa using hstep tl htl
 | cons x t ih =>
   cases hsp with
   | cons w tg tl _ htl =>
     unfold w7;dsimp only;apply q4
     apply ih ((w,tg)::pre) _ _ tl htl
       (by rw [hU];exact q7 _ _) (by rw [hV0];exact qt _ _)
     intro pl2 hpl2
     have hp:((w,tg)::(pre++t)).Perm (pre++(w,tg)::t):=List.perm_middle.symm
     rw [lCA,y0 c hp,vu c hp]
     simpa [lRC,lAA] using hstep pl2 hpl2
lemma q128 (c:Cfg) (ws:Ls (Nat × Nat)) (onSurv:Ls (Nat × Nat)->Bl)
   (l1 l2 pre:Ls (Nat × Nat)) (a ta preC preU preV0 preV1:Nat) (pl:PList)
   (hsp:Z1 c pl (l1++(a,ta)::l2))
   (hC:preC=yx c pre) (hU:preU=v4 c pre) (hV0:preV0=zf c pre) (hV1:preV1=va c pre)
   (hstep:∀ pl2,Z1 c pl2 l2 ->
     w6 c ws onSurv (yx c (pre++l1)) (v4 c (pre++l1)) (zf c (pre++l1)) (va c (pre++l1)) (l1.reverse++pre)
       (PN c a ta l2 pl2)=true):
   w6 c ws onSurv preC preU preV0 preV1 pre pl=true:=by
 induction l1 generalizing pre preC preU preV0 preV1 pl with
 | nil =>
   cases hsp with | cons _ _ tl _ htl => rw [hC,hU,hV0,hV1];simpa using hstep tl htl
 | cons x t ih =>
   cases hsp with
   | cons w tg tl _ htl =>
     unfold w6;dsimp only;apply q4
     apply ih ((w,tg)::pre) _ _ _ _ tl htl
       (by rw [hC];exact q7 _ _) (by rw [hU];exact q7 _ _)
       (by rw [hV0];exact qt _ _) (by rw [hV1];exact qt _ _)
     intro pl2 hpl2
     have hp:((w,tg)::(pre++t)).Perm (pre++(w,tg)::t):=List.perm_middle.symm
     rw [lCA,yo c hp,y0 c hp,vu c hp,kz c hp]
     simpa [lRC,lAA] using hstep pl2 hpl2
lemma q126 (c:Cfg) (ws:Ls (Nat × Nat)) (onSurv:Ls (Nat × Nat)->Bl)
   (l1 l2 pre:Ls (Nat × Nat)) (a ta preC:Nat) (pl:PList)
   (hsp:Z1 c pl (l1++(a,ta)::l2)) (hC:preC=yx c pre)
   (hstep:∀ pl2,Z1 c pl2 l2 ->
     w5 c ws onSurv (yx c (pre++l1)) (l1.reverse++pre)
       (PN c a ta l2 pl2)=true):
   w5 c ws onSurv preC pre pl=true:=by
 induction l1 generalizing pre preC pl with
 | nil => cases hsp with | cons _ _ tl _ htl => rw [hC];simpa using hstep tl htl
 | cons x t ih =>
   cases hsp with
   | cons w tg tl _ htl =>
     unfold w5;dsimp only;apply q4
     apply ih ((w,tg)::pre) _ tl htl (by rw [hC];exact q7 _ _)
     intro pl2 hpl2
     have hp:((w,tg)::(pre++t)).Perm (pre++(w,tg)::t):=List.perm_middle.symm
     rw [lCA,yo c hp]
     simpa [lRC,lAA] using hstep pl2 hpl2
lemma q132 (c:Cfg) (ws:Ls (Nat × Nat)) (onSurv:Ls (Nat × Nat)->Bl)
   (a ta:Nat) (pre m1 m2 mid:Ls (Nat × Nat)) (b tb pmU pmV0:Nat) (pl:PList)
   (hsp:Z1 c pl (m1++(b,tb)::m2))
   (hU:pmU=v4 c (pre++mid)) (hV0:pmV0=zf c (pre++mid))
   (hstep:∀ pl2,Z1 c pl2 m2 ->
     ke c ws onSurv a ta (wi c a) (k1 c a) (wA0 c a) pre
       (v4 c (pre++mid++m1)) (zf c (pre++mid++m1)) (m1.reverse++mid)
       (PN c b tb m2 pl2)=true):
   ke c ws onSurv a ta (wi c a) (k1 c a) (wA0 c a) pre pmU pmV0 mid pl=true:=by
 induction m1 generalizing mid pmU pmV0 pl with
 | nil => cases hsp with | cons _ _ tl _ htl => rw [hU,hV0];simpa using hstep tl htl
 | cons x t ih =>
   cases hsp with
   | cons w tg tl _ htl =>
     unfold ke;dsimp only;apply q4;apply q4
     apply ih ((w,tg)::mid) _ _ tl htl
       (by rw [hU,zu,zu,vo,qq,q7 (v4 c mid)])
       (by rw [hV0,zy,zy,k0,y9,qt (zf c mid)])
     intro pl2 hpl2
     have hp:(pre++((w,tg)::mid)++t).Perm (pre++mid++(w,tg)::t):=by
       simpa [lAA] using v7 pre (w,tg) mid t
     rw [y0 c hp,vu c hp]
     simpa [lRC,lAA] using hstep pl2 hpl2
lemma q97 (c:Cfg) (ws:Ls (Nat × Nat)) (onSurv:Ls (Nat × Nat)->Bl)
   (l1 mid l2 pre:Ls (Nat × Nat)) (a ta b tb preU preV0:Nat) (pl:PList)
   (hsp:Z1 c pl (l1++(a,ta)::mid++(b,tb)::l2))
   (hU:preU=v4 c pre) (hV0:preV0=zf c pre)
   (hstep:∀ pl2,Z1 c pl2 l2 ->
     ke c ws onSurv a ta (wi c a) (k1 c a) (wA0 c a) (l1.reverse++pre)
       (v4 c (pre++l1++mid)) (zf c (pre++l1++mid)) mid.reverse
       (PN c b tb l2 pl2)=true):
   q98 c ws onSurv preU preV0 pre pl=true:=by
 induction l1 generalizing pre preU preV0 pl with
 | nil =>
   cases hsp with
   | cons _ _ tl _ htl =>
     unfold q98;apply q5
     apply q132 c ws onSurv a ta pre mid l2 [] b tb preU preV0 tl htl (by simp [hU]) (by simp [hV0])
     intro pl2 hpl2;simpa using hstep pl2 hpl2
 | cons x t ih =>
   cases hsp with
   | cons w tg tl _ htl =>
     unfold q98;apply q4
     apply ih ((w,tg)::pre) _ _ tl htl
       (by rw [hU];exact q7 _ _) (by rw [hV0];exact qt _ _)
     intro pl2 hpl2
     have hp:(((w,tg)::pre)++t++mid).Perm (pre++((w,tg)::t)++mid):=by
       simpa [lAA] using y8 (w,tg) pre (t++mid)
     rw [y0 c hp,vu c hp]
     simpa [lRC,lAA] using hstep pl2 hpl2
lemma q105 (c:Cfg) (ws:Ls (Nat × Nat)) (onSurv:Ls (Nat × Nat)->Bl)
   (a ta:Nat) (pre m1 m2 mid:Ls (Nat × Nat)) (b tb pmU pmV0:Nat) (pl:PList)
   (hsp:Z1 c pl (m1++(b,tb)::m2))
   (hU:pmU=v4 c (pre++mid)) (hV0:pmV0=zf c (pre++mid))
   (hstep:∀ pl2,Z1 c pl2 m2 ->
     vx c ws onSurv a ta (wi c a) (k1 c a) (wA0 c a) (wV0 c a) pre
       (v4 c (pre++mid++m1)) (zf c (pre++mid++m1)) (m1.reverse++mid)
       (PN c b tb m2 pl2)=true):
   vx c ws onSurv a ta (wi c a) (k1 c a) (wA0 c a) (wV0 c a) pre pmU pmV0 mid pl=true:=by
 induction m1 generalizing mid pmU pmV0 pl with
 | nil => cases hsp with | cons _ _ tl _ htl => rw [hU,hV0];simpa using hstep tl htl
 | cons x t ih =>
   cases hsp with
   | cons w tg tl _ htl =>
     unfold vx;dsimp only;apply q4;apply q4
     apply ih ((w,tg)::mid) _ _ tl htl
       (by rw [hU,zu,zu,vo,qq,q7 (v4 c mid)])
       (by rw [hV0,zy,zy,k0,y9,qt (zf c mid)])
     intro pl2 hpl2
     have hp:(pre++((w,tg)::mid)++t).Perm (pre++mid++(w,tg)::t):=by
       simpa [lAA] using v7 pre (w,tg) mid t
     rw [y0 c hp,vu c hp]
     simpa [lRC,lAA] using hstep pl2 hpl2
lemma q65 (c:Cfg) (ws:Ls (Nat × Nat)) (onSurv:Ls (Nat × Nat)->Bl)
   (l1 mid l2 pre:Ls (Nat × Nat)) (a ta b tb preU preV0:Nat) (pl:PList)
   (hsp:Z1 c pl (l1++(a,ta)::mid++(b,tb)::l2))
   (hU:preU=v4 c pre) (hV0:preV0=zf c pre)
   (hstep:∀ pl2,Z1 c pl2 l2 ->
     vx c ws onSurv a ta (wi c a) (k1 c a) (wA0 c a) (wV0 c a) (l1.reverse++pre)
       (v4 c (pre++l1++mid)) (zf c (pre++l1++mid)) mid.reverse
       (PN c b tb l2 pl2)=true):
   js c ws onSurv preU preV0 pre pl=true:=by
 induction l1 generalizing pre preU preV0 pl with
 | nil =>
   cases hsp with
   | cons _ _ tl _ htl =>
     unfold js;apply q5
     apply q105 c ws onSurv a ta pre mid l2 [] b tb preU preV0 tl htl (by simp [hU]) (by simp [hV0])
     intro pl2 hpl2;simpa using hstep pl2 hpl2
 | cons x t ih =>
   cases hsp with
   | cons w tg tl _ htl =>
     unfold js;apply q4
     apply ih ((w,tg)::pre) _ _ tl htl
       (by rw [hU];exact q7 _ _) (by rw [hV0];exact qt _ _)
     intro pl2 hpl2
     have hp:(((w,tg)::pre)++t++mid).Perm (pre++((w,tg)::t)++mid):=by
       simpa [lAA] using y8 (w,tg) pre (t++mid)
     rw [y0 c hp,vu c hp]
     simpa [lRC,lAA] using hstep pl2 hpl2
lemma q131 (c:Cfg) (ws:Ls (Nat × Nat)) (hasUp:Bl) (onSurv:Ls (Nat × Nat)->Bl)
   (a ta:Nat) (pre m1 m2 mid:Ls (Nat × Nat)) (b tb pmC pmU pmV0 pmV1:Nat) (pl:PList)
   (hsp:Z1 c pl (m1++(b,tb)::m2))
   (hC:pmC=yx c (pre++mid)) (hU:pmU=v4 c (pre++mid))
   (hV0:pmV0=zf c (pre++mid)) (hV1:pmV1=va c (pre++mid))
   (hstep:∀ pl2,Z1 c pl2 m2 ->
     kd c ws hasUp onSurv a ta (wi c a) (q63 c a) (k1 c a) (wA0 c a) (wV0 c a) pre
       (yx c (pre++mid++m1)) (v4 c (pre++mid++m1)) (zf c (pre++mid++m1)) (va c (pre++mid++m1)) (m1.reverse++mid)
       (PN c b tb m2 pl2)=true):
   kd c ws hasUp onSurv a ta (wi c a) (q63 c a) (k1 c a) (wA0 c a) (wV0 c a) pre pmC pmU pmV0 pmV1 mid pl=true:=by
 induction m1 generalizing mid pmC pmU pmV0 pmV1 pl with
 | nil => cases hsp with | cons _ _ tl _ htl => rw [hC,hU,hV0,hV1];simpa using hstep tl htl
 | cons x t ih =>
   cases hsp with
   | cons w tg tl _ htl =>
     unfold kd;dsimp only;apply q4;apply q4
     apply ih ((w,tg)::mid) _ _ _ _ tl htl
       (by rw [hC,vc,vc,yp,qq,q7 (yx c mid)])
       (by rw [hU,zu,zu,vo,qq,q7 (v4 c mid)])
       (by rw [hV0,zy,zy,k0,y9,qt (zf c mid)])
       (by rw [hV1,y6,y6,w1,y9,qt (va c mid)])
     intro pl2 hpl2
     have hp:(pre++((w,tg)::mid)++t).Perm (pre++mid++(w,tg)::t):=by
       simpa [lAA] using v7 pre (w,tg) mid t
     rw [yo c hp,y0 c hp,vu c hp,kz c hp]
     simpa [lRC,lAA] using hstep pl2 hpl2
lemma q95 (c:Cfg) (ws:Ls (Nat × Nat)) (hasUp:Bl) (onSurv:Ls (Nat × Nat)->Bl)
   (l1 mid l2 pre:Ls (Nat × Nat)) (a ta b tb preC preU preV0 preV1:Nat) (pl:PList)
   (hsp:Z1 c pl (l1++(a,ta)::mid++(b,tb)::l2))
   (hC:preC=yx c pre) (hU:preU=v4 c pre) (hV0:preV0=zf c pre) (hV1:preV1=va c pre)
   (hstep:∀ pl2,Z1 c pl2 l2 ->
     kd c ws hasUp onSurv a ta (wi c a) (q63 c a) (k1 c a) (wA0 c a) (wV0 c a) (l1.reverse++pre)
       (yx c (pre++l1++mid)) (v4 c (pre++l1++mid)) (zf c (pre++l1++mid)) (va c (pre++l1++mid)) mid.reverse
       (PN c b tb l2 pl2)=true):
   q96 c ws hasUp onSurv preC preU preV0 preV1 pre pl=true:=by
 induction l1 generalizing pre preC preU preV0 preV1 pl with
 | nil =>
   cases hsp with
   | cons _ _ tl _ htl =>
     unfold q96;apply q5
     apply q131 c ws hasUp onSurv a ta pre mid l2 [] b tb preC preU preV0 preV1 tl htl
       (by simp [hC]) (by simp [hU]) (by simp [hV0]) (by simp [hV1])
     intro pl2 hpl2;simpa using hstep pl2 hpl2
 | cons x t ih =>
   cases hsp with
   | cons w tg tl _ htl =>
     unfold q96;apply q4
     apply ih ((w,tg)::pre) _ _ _ _ tl htl
       (by rw [hC];exact q7 _ _) (by rw [hU];exact q7 _ _)
       (by rw [hV0];exact qt _ _) (by rw [hV1];exact qt _ _)
     intro pl2 hpl2
     have hp:(((w,tg)::pre)++t++mid).Perm (pre++((w,tg)::t)++mid):=by
       simpa [lAA] using y8 (w,tg) pre (t++mid)
     rw [yo c hp,y0 c hp,vu c hp,kz c hp]
     simpa [lRC,lAA] using hstep pl2 hpl2
lemma q129 (c:Cfg) (ws:Ls (Nat × Nat)) (hasUp:Bl) (totV0:Nat) (onSurv:Ls (Nat × Nat)->Bl)
   (a ta:Nat) (pre m1 m2 mid:Ls (Nat × Nat)) (b tb pmC pmU pmV1:Nat) (pl:PList)
   (hsp:Z1 c pl (m1++(b,tb)::m2))
   (hC:pmC=yx c (pre++mid)) (hU:pmU=v4 c (pre++mid)) (hV1:pmV1=va c (pre++mid))
   (hstep:∀ pl2,Z1 c pl2 m2 ->
     kc c ws hasUp totV0 onSurv a ta (wi c a) (q63 c a) (k1 c a) (wC c a) (wA0 c a) (wV1 c a) pre
       (yx c (pre++mid++m1)) (v4 c (pre++mid++m1)) (va c (pre++mid++m1)) (m1.reverse++mid)
       (PN c b tb m2 pl2)=true):
   kc c ws hasUp totV0 onSurv a ta (wi c a) (q63 c a) (k1 c a) (wC c a) (wA0 c a) (wV1 c a) pre pmC pmU pmV1 mid pl=true:=by
 induction m1 generalizing mid pmC pmU pmV1 pl with
 | nil => cases hsp with | cons _ _ tl _ htl => rw [hC,hU,hV1];simpa using hstep tl htl
 | cons x t ih =>
   cases hsp with
   | cons w tg tl _ htl =>
     unfold kc;dsimp only;apply q4;apply q4
     apply ih ((w,tg)::mid) _ _ _ tl htl
       (by rw [hC,vc,vc,yp,qq,q7 (yx c mid)])
       (by rw [hU,zu,zu,vo,qq,q7 (v4 c mid)])
       (by rw [hV1,y6,y6,w1,y9,qt (va c mid)])
     intro pl2 hpl2
     have hp:(pre++((w,tg)::mid)++t).Perm (pre++mid++(w,tg)::t):=by
       simpa [lAA] using v7 pre (w,tg) mid t
     rw [yo c hp,y0 c hp,kz c hp]
     simpa [lRC,lAA] using hstep pl2 hpl2
lemma q93 (c:Cfg) (ws:Ls (Nat × Nat)) (hasUp:Bl) (totV0:Nat) (onSurv:Ls (Nat × Nat)->Bl)
   (l1 mid l2 pre:Ls (Nat × Nat)) (a ta b tb preC preU preV1:Nat) (pl:PList)
   (hsp:Z1 c pl (l1++(a,ta)::mid++(b,tb)::l2))
   (hC:preC=yx c pre) (hU:preU=v4 c pre) (hV1:preV1=va c pre)
   (hstep:∀ pl2,Z1 c pl2 l2 ->
     kc c ws hasUp totV0 onSurv a ta (wi c a) (q63 c a) (k1 c a) (wC c a) (wA0 c a) (wV1 c a) (l1.reverse++pre)
       (yx c (pre++l1++mid)) (v4 c (pre++l1++mid)) (va c (pre++l1++mid)) mid.reverse
       (PN c b tb l2 pl2)=true):
   q94 c ws hasUp totV0 onSurv preC preU preV1 pre pl=true:=by
 induction l1 generalizing pre preC preU preV1 pl with
 | nil =>
   cases hsp with
   | cons _ _ tl _ htl =>
     unfold q94;apply q5
     apply q129 c ws hasUp totV0 onSurv a ta pre mid l2 [] b tb preC preU preV1 tl htl
       (by simp [hC]) (by simp [hU]) (by simp [hV1])
     intro pl2 hpl2;simpa using hstep pl2 hpl2
 | cons x t ih =>
   cases hsp with
   | cons w tg tl _ htl =>
     unfold q94;apply q4
     apply ih ((w,tg)::pre) _ _ _ tl htl
       (by rw [hC];exact q7 _ _) (by rw [hU];exact q7 _ _)
       (by rw [hV1];exact qt _ _)
     intro pl2 hpl2
     have hp:(((w,tg)::pre)++t++mid).Perm (pre++((w,tg)::t)++mid):=by
       simpa [lAA] using y8 (w,tg) pre (t++mid)
     rw [yo c hp,y0 c hp,kz c hp]
     simpa [lRC,lAA] using hstep pl2 hpl2
lemma q127 (c:Cfg) (ws:Ls (Nat × Nat)) (onSurv:Ls (Nat × Nat)->Bl)
   (a ta:Nat) (pre m1 m2 mid:Ls (Nat × Nat)) (b tb pmC:Nat) (pl:PList)
   (hsp:Z1 c pl (m1++(b,tb)::m2)) (hC:pmC=yx c (pre++mid))
   (hstep:∀ pl2,Z1 c pl2 m2 ->
     k9 c ws onSurv a ta (wi c a) (q63 c a) (wC c a) pre
       (yx c (pre++mid++m1)) (m1.reverse++mid)
       (PN c b tb m2 pl2)=true):
   k9 c ws onSurv a ta (wi c a) (q63 c a) (wC c a) pre pmC mid pl=true:=by
 induction m1 generalizing mid pmC pl with
 | nil => cases hsp with | cons _ _ tl _ htl => rw [hC];simpa using hstep tl htl
 | cons x t ih =>
   cases hsp with
   | cons w tg tl _ htl =>
     unfold k9;dsimp only;apply q4;apply q4
     apply ih ((w,tg)::mid) _ tl htl
       (by rw [hC,vc,vc,yp,qq,q7 (yx c mid)])
     intro pl2 hpl2
     have hp:(pre++((w,tg)::mid)++t).Perm (pre++mid++(w,tg)::t):=by
       simpa [lAA] using v7 pre (w,tg) mid t
     rw [yo c hp]
     simpa [lRC,lAA] using hstep pl2 hpl2
lemma q91 (c:Cfg) (ws:Ls (Nat × Nat)) (onSurv:Ls (Nat × Nat)->Bl)
   (l1 mid l2 pre:Ls (Nat × Nat)) (a ta b tb preC:Nat) (pl:PList)
   (hsp:Z1 c pl (l1++(a,ta)::mid++(b,tb)::l2)) (hC:preC=yx c pre)
   (hstep:∀ pl2,Z1 c pl2 l2 ->
     k9 c ws onSurv a ta (wi c a) (q63 c a) (wC c a) (l1.reverse++pre)
       (yx c (pre++l1++mid)) mid.reverse
       (PN c b tb l2 pl2)=true):
   q92 c ws onSurv preC pre pl=true:=by
 induction l1 generalizing pre preC pl with
 | nil =>
   cases hsp with
   | cons _ _ tl _ htl =>
     unfold q92;apply q5
     apply q127 c ws onSurv a ta pre mid l2 [] b tb preC tl htl (by simp [hC])
     intro pl2 hpl2;simpa using hstep pl2 hpl2
 | cons x t ih =>
   cases hsp with
   | cons w tg tl _ htl =>
     unfold q92;apply q4
     apply ih ((w,tg)::pre) _ tl htl (by rw [hC];exact q7 _ _)
     intro pl2 hpl2
     have hp:(((w,tg)::pre)++t++mid).Perm (pre++((w,tg)::t)++mid):=by
       simpa [lAA] using y8 (w,tg) pre (t++mid)
     rw [yo c hp]
     simpa [lRC,lAA] using hstep pl2 hpl2
lemma q81 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {ws:Ls (BFn n × Nat)}
   (htr:TR f 1 ws):
   j6 c (eW rp c ws)=true:=by
 set rows:=aR n rp c
 have hlen_rows:=zl n rp c.shTT
 rcases htr.inv_succ with
   ⟨a,ta,r,save,hperm,_,_,_,_,_,_,_,hsub⟩ |
   ⟨a,ta,b,tb,r,ka,kb,hperm,_,_,_,_,_,_,_,_,_,hsub⟩ |
   ⟨a,ta,b,tb,r,ka,kb,hperm,_,_,_,_,_,_,_,_,_,hsub⟩
 . obtain ⟨tg,heq⟩:=hsub.inv_zero
   cases save <;> simp only [qk,List.cons.injEq,Prod.mk.injEq,bFT,↓reduceIte] at heq
   . obtain ⟨⟨hinv,_⟩,rfl⟩:=heq
     rw [List.perm_singleton.1 hperm];simp only [encWs,lMC,List.map_nil,j6,Nat.beq_eq]
     rw [← qv hc,hinv,hc.goalv_eq]
   . cases heq.2
 . obtain ⟨tg,heq⟩:=hsub.inv_zero
   cases ka <;> cases kb <;> simp only [qk,List.cons.injEq,Prod.mk.injEq,bFT,↓reduceIte] at heq
   . obtain ⟨⟨hj,_⟩,rfl⟩:=heq
     rcases List.perm_pair.1 hperm with rfl | rfl <;>
       simp only [encWs,lMC,List.map_nil,j6,bOT,Nat.beq_eq]
     . left;rw [← qc,hj,hc.goalv_eq]
     . left;rw [q7,← qc,hj,hc.goalv_eq]
   all_goals cases heq.2
 . obtain ⟨tg,heq⟩:=hsub.inv_zero
   cases ka <;> cases kb <;> simp only [qk,List.cons.injEq,Prod.mk.injEq,bFT,↓reduceIte] at heq
   . obtain ⟨⟨hm,_⟩,rfl⟩:=heq
     rcases List.perm_pair.1 hperm with rfl | rfl <;>
       simp only [encWs,lMC,List.map_nil,j6,bOT,Nat.beq_eq]
     . right;rw [← q9,hm,hc.goalv_eq]
     . right;rw [q108,← q9,hm,hc.goalv_eq]
   all_goals cases heq.2
lemma jc {α:Type} {a w: α} {ta:Nat} {r:Ls (α × Nat)} {save:Bl}
   (h:Z3 ((a,ta)::r)):Z3 ((w,if ta=3 then 2 else 0)::qk save (a,0) r):=by
 intro p hp
 rcases List.mem_cons.1 hp with rfl | hp2
 . dsimp only;split <;> omega
 . rcases (z4 _ _ _ _).1 hp2 with ⟨_,rfl⟩ | hp3
   . dsimp only;omega
   . exact h p (List.mem_cons_of_mem _ hp3)
lemma k5 {α:Type} {a b w: α} {ta tb:Nat} {r:Ls (α × Nat)} {ka kb:Bl}
   (h:Z3 ((a,ta)::(b,tb)::r)):
   Z3 ((w,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r)):=by
 intro p hp
 rcases List.mem_cons.1 hp with rfl | hp2
 . dsimp only;omega
 . rcases (z4 _ _ _ _).1 hp2 with ⟨_,rfl⟩ | hp3
   . dsimp only;split <;> omega
   . rcases (z4 _ _ _ _).1 hp3 with ⟨_,rfl⟩ | hp4
     . dsimp only;split <;> omega
     . exact h p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp4))
lemma yw {α:Type} {a b w: α} {ta tb:Nat} {r:Ls (α × Nat)} {ka kb:Bl}
   (h:Z3 ((a,ta)::(b,tb)::r)):
   Z3 ((w,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r)):=by
 intro p hp
 rcases List.mem_cons.1 hp with rfl | hp2
 . dsimp only;split <;> omega
 . rcases (z4 _ _ _ _).1 hp2 with ⟨_,rfl⟩ | hp3
   . dsimp only;omega
   . rcases (z4 _ _ _ _).1 hp3 with ⟨_,rfl⟩ | hp4
     . dsimp only;omega
     . exact h p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp4))
lemma kv {n:Nat} (a b:BFn n):joinF a b=joinF b a:=by funext x;simp [joinF,Bool.or_comm]
lemma ku {n:Nat} (a b:BFn n):meetF a b=meetF b a:=by funext x;simp [meetF,Bool.and_comm]
lemma q137 {α:Type} (ka kb:Bl) (a b: α) (r:Ls α):
   (qk ka a (qk kb b r)).Perm (qk kb b (qk ka a r)):=by
 cases ka <;> cases kb <;> simp only [qk,bFT,↓reduceIte]
 . exact lPR _
 . exact lPR _
 . exact lPR _
 . exact List.Perm.swap _ _ _
lemma ql {α:Type} (l1 mid l2:Ls α) (a b: α):
   (l1++a::mid++b::l2).Perm (a::b::(l1++mid++l2)):=by
 have h1:(l1++a::(mid++b::l2)).Perm (a::(l1++mid++b::l2)):=by
   simpa [lAA] using (lPM (a:=a) (l₁:=l1) (l₂:=mid++b::l2))
 have h2:(l1++mid++b::l2).Perm (b::(l1++mid++l2)):=
   lPM (a:=b) (l₁:=l1++mid) (l₂:=l2)
 simpa [lAA] using h1.trans (lPC a h2)
lemma q135 (a b d:Nat):Nat.lor (Nat.lor d b) a=Nat.lor a (Nat.lor b d):=by
 rw [q7 _ a,q7 d b]
lemma jq {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {s:Nat} {a b:BFn n} {t:Nat} {r:Ls (BFn n × Nat)}
   (h:TR f s ((joinF a b,t)::r)):
   Nat.lor (yx c (eW rp c r))
     (Nat.xor (Nat.lor (wi c (eL rp c a)) (wi c (eL rp c b)))
              (Nat.lor (q63 c (eL rp c a)) (q63 c (eL rp c b))))=c.lok:=by
 have h0:=zz hc (yd h)
 simp only [qy,yp,qc,q169 hc] at h0
 rw [q7];exact h0
lemma wq {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {s:Nat} {a b:BFn n} {t:Nat} {r:Ls (BFn n × Nat)}
   (h:TR f s ((meetF a b,t)::r)):
   Nat.lor (yx c (eW rp c r))
     (Nat.xor (Nat.land (wi c (eL rp c a)) (wi c (eL rp c b)))
              (Nat.land (q63 c (eL rp c a)) (q63 c (eL rp c b))))=c.lok:=by
 have h0:=zz hc (yd h)
 simp only [qy,yp,q9,q121 hc] at h0
 rw [q7];exact h0
lemma zx {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {s:Nat} {w x:BFn n} {tw tx:Nat} {r:Ls (BFn n × Nat)}
   (h:TR f s ((w,tw)::(x,tx)::r)):
   Nat.lor (Nat.lor (yx c (eW rp c r)) (wC c (eL rp c x)))
     (wC c (eL rp c w))=c.lok:=by
 have h0:=zz hc (yd h)
 simp only [qy,yp] at h0
 rw [q135];exact h0
lemma zp {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {a b:BFn n} {t1 t2:Nat} {r:Ls (BFn n × Nat)}
   (h:∀ u v,f u=false->f v=true->∃ p ∈ (joinF a b,t1)::(a,t2)::r,p.1 u=false/\p.1 v=true):
   Nat.land (Nat.xor c.lok (v4 c (eW rp c r))) (wi c (eL rp c a))=0:=by
 apply q10 hc _ _ (eL rp c b)
 have h0:=q6 hc h
 simp only [qy,vo,qc] at h0
 rw [q7 (v4 c _),q7 (wU c (encL _ a)),qq];exact h0
lemma zn {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {a b:BFn n} {t1 t2:Nat} {r:Ls (BFn n × Nat)}
   (h:∀ u v,f u=false->f v=true->∃ p ∈ (meetF a b,t1)::(a,t2)::r,p.1 u=false/\p.1 v=true):
   Nat.land (Nat.xor c.lok (v4 c (eW rp c r))) (k1 c (eL rp c a))=0:=by
 apply jb hc _ _ (eL rp c b)
 have h0:=q6 hc h
 simp only [qy,vo,q9] at h0
 rw [q7 (v4 c _),q7 (wU c (encL _ a)),qq];exact h0
lemma yj {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {w x:BFn n} {tw tx:Nat} {r:Ls (BFn n × Nat)} (hlen:((w,tw)::(x,tx)::r).length<=11)
   (hsym:∀ r0 r1 r2 r3 r4 r5:Fi n->Bl,
     f r0=true->f r1=true->f r2=true->f r3=false->f r4=false->f r5=false ->
     3<=(((w,tw)::(x,tx)::r).map fun p => zq (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum):
   z3 c (Nat.add (Nat.add (va c (eW rp c r)) (wV1 c (eL rp c x)))
     (yg c.sh1 c.m1 c.m12 (eL rp c w)))=true:=by
 have h1:=vt hc hlen hsym
 simp only [qy,w1] at h1
 have heq:Nat.add (Nat.add (va c (eW rp c r)) (wV1 c (eL rp c x)))
     (wV1 c (eL rp c w)) =
     Nat.add (wV1 c (eL rp c w))
       (Nat.add (wV1 c (eL rp c x)) (va c (eW rp c r))):=by
   simp only [v8];omega
 rw [show yg c.sh1 c.m1 c.m12 (eL rp c w)=wV1 c (eL rp c w) from rfl,heq]
 exact h1
lemma k2 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {a b:BFn n} {t:Nat} {r:Ls (BFn n × Nat)}
   (h:∀ u v,f u=false->f v=true->∃ p ∈ (joinF a b,t)::r,p.1 u=false/\p.1 v=true):
   Nat.lor (v4 c (eW rp c r)) (wU c (Nat.lor (eL rp c a) (eL rp c b)))=c.lok:=by
 have h0:=q6 hc h
 simp only [qy,vo,qc] at h0;rw [q7];exact h0
lemma yt {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {a b:BFn n} {t:Nat} {r:Ls (BFn n × Nat)}
   (h:∀ u v,f u=false->f v=true->∃ p ∈ (meetF a b,t)::r,p.1 u=false/\p.1 v=true):
   Nat.lor (v4 c (eW rp c r)) (wU c (Nat.land (eL rp c a) (eL rp c b)))=c.lok:=by
 have h0:=q6 hc h
 simp only [qy,vo,q9] at h0;rw [q7];exact h0
lemma kr {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {s:Nat} (hs:s<=10) {a b:BFn n} {t:Nat} {r:Ls (BFn n × Nat)}
   (htr:TR f s ((joinF a b,t)::r))
   (hlen:((joinF a b,t)::r).length=s+1):
   qb c (zf c (eW rp c r)) (qi c.m0 (Nat.lor (wA0 c (eL rp c a)) (wA0 c (eL rp c b))))=true:=by
 have h0:=zi hc hs htr hlen
 unfold wV0 at h0;rw [q41,q198] at h0;exact h0
lemma k8 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {s:Nat} (hs:s<=10) {a b:BFn n} {t:Nat} {r:Ls (BFn n × Nat)}
   (htr:TR f s ((meetF a b,t)::r))
   (hlen:((meetF a b,t)::r).length=s+1):
   qb c (zf c (eW rp c r)) (qi c.m0 (Nat.land (wA0 c (eL rp c a)) (wA0 c (eL rp c b))))=true:=by
 have h0:=zi hc hs htr hlen
 unfold wV0 at h0;rw [q40,q171] at h0;exact h0
lemma vq {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {s:Nat} (hs:s<=10) {a b x:BFn n} {t tx:Nat} {r:Ls (BFn n × Nat)}
   (htr:TR f s ((joinF a b,t)::(x,tx)::r))
   (hlen:((joinF a b,t)::(x,tx)::r).length=s+1):
   qb c (Nat.add (zf c (eW rp c r)) (wV0 c (eL rp c x)))
     (qi c.m0 (Nat.lor (wA0 c (eL rp c a)) (wA0 c (eL rp c b))))=true:=by
 have h0:=zi hc hs htr hlen
 simp only [qy,k0] at h0
 rw [qt] at h0;unfold wV0 at h0;rw [q41,q198] at h0;exact h0
lemma vf {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {s:Nat} (hs:s<=10) {a b x:BFn n} {t tx:Nat} {r:Ls (BFn n × Nat)}
   (htr:TR f s ((meetF a b,t)::(x,tx)::r))
   (hlen:((meetF a b,t)::(x,tx)::r).length=s+1):
   qb c (Nat.add (zf c (eW rp c r)) (wV0 c (eL rp c x)))
     (qi c.m0 (Nat.land (wA0 c (eL rp c a)) (wA0 c (eL rp c b))))=true:=by
 have h0:=zi hc hs htr hlen
 simp only [qy,k0] at h0
 rw [qt] at h0;unfold wV0 at h0;rw [q40,q171] at h0;exact h0
lemma q16 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {s:Nat} (hs:s<=10) {a:BFn n} {t:Nat} {r:Ls (BFn n × Nat)}
   (htr:TR f s ((invF a,t)::r))
   (hlen:((invF a,t)::r).length=s+1):
   qb c (zf c (eW rp c r)) (qi c.m0 (Nat.xor (wA0 c (eL rp c a)) c.m0all))=true:=by
 have h0:=zi hc hs htr hlen
 unfold wV0 at h0;rw [qv hc,q170 hc] at h0;exact h0
lemma q15 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {s:Nat} (hs:s<=10) {a:BFn n} {t tx:Nat} {r:Ls (BFn n × Nat)}
   (htr:TR f s ((invF a,t)::(a,tx)::r))
   (hlen:((invF a,t)::(a,tx)::r).length=s+1):
   qb c (Nat.add (zf c (eW rp c r)) (wV0 c (eL rp c a)))
     (qi c.m0 (Nat.xor (wA0 c (eL rp c a)) c.m0all))=true:=by
 have h0:=zi hc hs htr hlen
 simp only [qy,k0] at h0
 rw [qt] at h0;unfold wV0 at h0;rw [qv hc,q170 hc] at h0;exact h0
lemma jf {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {w:BFn n} {t:Nat} {r:Ls (BFn n × Nat)} (hlen:((w,t)::r).length<=11)
   (hsym:∀ r0 r1 r2 r3 r4 r5:Fi n->Bl,f r0=true->f r1=true->f r2=true->f r3=false->f r4=false->f r5=false ->
     3<=(((w,t)::r).map fun p => zq (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum):
   z3 c (Nat.add (va c (eW rp c r)) (yg c.sh1 c.m1 c.m12 (eL rp c w)))=true:=by
 have h0:=vt hc hlen hsym
 simp only [qy,w1] at h0;rw [qt] at h0;exact h0
lemma q17 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {s:Nat} (hs:s<=10) {ws_b:Ls (BFn n × Nat)}
   (htags:Z3 ws_b)
   (htr:TR f (s+1) ws_b)
   (onSurv:Ls (Nat × Nat)->Bl)
   (hon:∀ zs_b,Z3 zs_b ->
     TR f s zs_b ->
     onSurv (eW rp c zs_b)=true):
   Z110 c s (eW rp c ws_b) onSurv=true:=by
 cases s with
 | zero => unfold Z110;simp only [q0,↓reduceIte];exact q81 hc htr
 | succ s' =>
   have hs_nz:Nat.beq (s'+1) 0=false:=q2 (Nat.succ_ne_zero s')
   unfold Z110;simp only [hs_nz,bFT,↓reduceIte]
   obtain ⟨pl,hprep,hsp⟩:=q82 c (eW rp c ws_b)
   rw [hprep];dsimp only;rw [q187,show (eW rp c ws_b).length=ws_b.length from lLM _]
   have hws_len_le:ws_b.length<=s'+3:=htr.len_le
   have hun_split:∀ {a ta r save},ws_b.Perm ((a,ta)::r) ->
       ta≠1->ta≠2->(ta=3->save=false) ->
       invF a≠(fun _ => false)->invF a≠(fun _ => true)->invF a≠a->(∀ x ∈ r,x.1≠invF a) ->
       TR f (s'+1) ((invF a,if ta=3 then 2 else 0)::qk save (a,0) r) ->
       ∃ l1 l2,ws_b=l1++(a,ta)::l2/\(save=true->ta=0) /\
         qj c.all1v (eW rp c ws_b) (eL rp c (invF a))=true /\
         Z3 ((invF a,if ta=3 then 2 else 0)::qk save (a,0) (l1++l2)) /\
         TR f (s'+1)
           ((invF a,if ta=3 then 2 else 0)::qk save (a,0) (l1++l2)):=by
     intro a ta r save hp h1 h2 h3 h0 h1' hna hnr hsub
     have hvw:=jo hc ws_b (invF a) h0 h1' fun p hpm => by
       rcases List.mem_cons.1 (hp.subset hpm) with rfl | hpm2;exact hna.symm;exact hnr p hpm2
     have htags':=htags.perm hp
     have hta_le:ta<=3:=htags' (a,ta) (by simp)
     have hsave0:save=true->ta=0:=fun hst => by
       have hne3:ta≠3:=fun e => by rw [h3 e] at hst;cases hst
       omega
     obtain ⟨l1,l2,hws,hrp⟩:=q68 hp
     have hkp:((invF a,if ta=3 then 2 else 0)::qk save (a,0) r).Perm
         ((invF a,if ta=3 then 2 else 0)::qk save (a,0) (l1++l2)):=
       lPC _ (by cases save <;> simp only [qk,bFT,↓reduceIte];exact hrp;exact hrp.cons _)
     exact ⟨l1,l2,hws,hsave0,hvw,(jc htags').perm hkp,Z19.perm hkp hsub⟩
   have hor_split:∀ {a ta b tb r ka kb},ws_b.Perm ((a,ta)::(b,tb)::r) ->
       ta≠2->tb≠2->(ta=1->ka=false)->(tb=1->kb=false) ->
       joinF a b≠(fun _ => false)->joinF a b≠(fun _ => true)->joinF a b≠a->joinF a b≠b->(∀ x ∈ r,x.1≠joinF a b) ->
       TR f (s'+1)
         ((joinF a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r)) ->
       ∃ l1 mid l2 a' ta' b' tb' ka' kb',ws_b=l1++(a',ta')::mid++(b',tb')::l2 /\
         ta'≠2/\tb'≠2/\(ta'=1->ka'=false)/\(tb'=1->kb'=false) /\
         qj c.all1v (eW rp c ws_b) (eL rp c (joinF a' b'))=true /\
         Z3 ((joinF a' b',0)::qk ka' (a',if ta'=3 then 1 else 0) (qk kb' (b',if tb'=3 then 1 else 0) (l1++mid++l2))) /\
         TR f (s'+1)
           ((joinF a' b',0)::qk ka' (a',if ta'=3 then 1 else 0) (qk kb' (b',if tb'=3 then 1 else 0) (l1++mid++l2))):=by
     intro a ta b tb r ka kb hp hta htb hka hkb h0 h1 hna hnb hnr hsub
     have hvw:=jo hc ws_b (joinF a b) h0 h1 fun p hpm => by
       rcases List.mem_cons.1 (hp.subset hpm) with rfl | hpm2;exact hna.symm
       rcases List.mem_cons.1 hpm2 with rfl | hpm3;exact hnb.symm;exact hnr p hpm3
     have htags':=htags.perm hp
     rcases q67 hp with ⟨l1,mid,l2,hws,hrp⟩ | ⟨l1,mid,l2,hws,hrp⟩
     . have hkp:((joinF a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r)).Perm
           ((joinF a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) (l1++mid++l2))):=
         lPC _ (by cases ka <;> cases kb <;> simp only [qk,bFT,↓reduceIte];exact hrp;exact hrp.cons _;exact hrp.cons _;exact (hrp.cons _).cons _)
       exact ⟨l1,mid,l2,a,ta,b,tb,ka,kb,hws,hta,htb,hka,hkb,hvw,(k5 htags').perm hkp,Z19.perm hkp hsub⟩
     . have hkp:((joinF a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r)).Perm
           ((joinF b a,0)::qk kb (b,if tb=3 then 1 else 0) (qk ka (a,if ta=3 then 1 else 0) (l1++mid++l2))):=by
         rw [kv b a];apply lPC;refine (q137 ka kb _ _ r).trans ?_
         cases kb <;> cases ka <;> simp only [qk,bFT,↓reduceIte];exact hrp;exact hrp.cons _;exact hrp.cons _;exact (hrp.cons _).cons _
       rw [kv a b] at hvw
       exact ⟨l1,mid,l2,b,tb,a,ta,kb,ka,hws,htb,hta,hkb,hka,hvw,(k5 htags').perm hkp,Z19.perm hkp hsub⟩
   have hand_split:∀ {a ta b tb r ka kb},ws_b.Perm ((a,ta)::(b,tb)::r) ->
       ta≠1->tb≠1->(ta≠0->ka=false)->(tb≠0->kb=false) ->
       meetF a b≠(fun _ => false)->meetF a b≠(fun _ => true)->meetF a b≠a->meetF a b≠b->(∀ x ∈ r,x.1≠meetF a b) ->
       TR f (s'+1)
         ((meetF a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r)) ->
       ∃ l1 mid l2 a' ta' b' tb' ka' kb',ws_b=l1++(a',ta')::mid++(b',tb')::l2 /\
         ta'≠1/\tb'≠1/\(ta'≠0->ka'=false)/\(tb'≠0->kb'=false) /\
         qj c.all1v (eW rp c ws_b) (eL rp c (meetF a' b'))=true /\
         Z3 ((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::qk ka' (a',0) (qk kb' (b',0) (l1++mid++l2))) /\
         TR f (s'+1)
           ((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::qk ka' (a',0) (qk kb' (b',0) (l1++mid++l2))):=by
     intro a ta b tb r ka kb hp hta htb hka hkb h0 h1 hna hnb hnr hsub
     have hvw:=jo hc ws_b (meetF a b) h0 h1 fun p hpm => by
       rcases List.mem_cons.1 (hp.subset hpm) with rfl | hpm2;exact hna.symm
       rcases List.mem_cons.1 hpm2 with rfl | hpm3;exact hnb.symm;exact hnr p hpm3
     have htags':=htags.perm hp
     rcases q67 hp with ⟨l1,mid,l2,hws,hrp⟩ | ⟨l1,mid,l2,hws,hrp⟩
     . have hkp:((meetF a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r)).Perm
           ((meetF a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) (l1++mid++l2))):=
         lPC _ (by cases ka <;> cases kb <;> simp only [qk,bFT,↓reduceIte];exact hrp;exact hrp.cons _;exact hrp.cons _;exact (hrp.cons _).cons _)
       exact ⟨l1,mid,l2,a,ta,b,tb,ka,kb,hws,hta,htb,hka,hkb,hvw,(yw htags').perm hkp,Z19.perm hkp hsub⟩
     . have hkp:((meetF a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r)).Perm
           ((meetF b a,if tb=3\/ta=3 then 1 else 0)::qk kb (b,0) (qk ka (a,0) (l1++mid++l2))):=by
         have hcond:(if tb=3\/ta=3 then 1 else 0)=(if ta=3\/tb=3 then 1 else 0):=by
           by_cases h1:ta=3 <;> by_cases h2:tb=3 <;> simp [h1,h2]
         rw [ku b a,hcond]
         apply lPC;refine (q137 ka kb _ _ r).trans ?_
         cases kb <;> cases ka <;> simp only [qk,bFT,↓reduceIte];exact hrp;exact hrp.cons _;exact hrp.cons _;exact (hrp.cons _).cons _
       rw [ku a b] at hvw
       exact ⟨l1,mid,l2,b,tb,a,ta,kb,ka,hws,htb,hta,hkb,hka,hvw,(yw htags').perm hkp,Z19.perm hkp hsub⟩
   have hacc_rest:∀ (l1 mid l2:Ls (BFn n × Nat)),
       Nat.lor (yx c ([]++eW rp c l1++eW rp c mid)) (yx c (eW rp c l2))=yx c (eW rp c (l1++mid++l2)) /\
       Nat.lor (v4 c ([]++eW rp c l1++eW rp c mid)) (v4 c (eW rp c l2))=v4 c (eW rp c (l1++mid++l2)) /\
       Nat.add (zf c ([]++eW rp c l1++eW rp c mid)) (zf c (eW rp c l2))=zf c (eW rp c (l1++mid++l2)) /\
       Nat.add (va c ([]++eW rp c l1++eW rp c mid)) (va c (eW rp c l2))=va c (eW rp c (l1++mid++l2)) /\
       qx ((eW rp c l1).reverse++[]) (qx (eW rp c mid).reverse (eW rp c l2))=eW rp c (l1++mid++l2):=by
     intro l1 mid l2
     refine ⟨?_,?_,?_,?_,?_⟩
     . rw [← vc];simp [encWs,lAA]
     . rw [← zu];simp [encWs,lAA]
     . rw [← zy];simp [encWs,lAA]
     . rw [← y6];simp [encWs,lAA]
     . simp [q18,encWs,lAA]
   generalize hsl:Nat.sub (Nat.add (s'+1) 2) ws_b.length=slack
   cases slack with
   | zero =>
     have hlen:ws_b.length=s'+3:=by simp at hsl;omega
     have hup:v4 c (eW rp c ws_b)=c.lok:=q6 hc (qf htr hlen)
     simp only [hup,q0,bTA]
     rcases htr.inv_succ with
       ⟨a,ta,r,save,hp,_,_,_,_,_,_,_,hsub⟩ |
       ⟨a,ta,b,tb,r,ka,kb,hp,hta,htb,hka,hkb,h0,h1,hna,hnb,hnr,hsub⟩ |
       ⟨a,ta,b,tb,r,ka,kb,hp,hta,htb,hka,hkb,h0,h1,hna,hnb,hnr,hsub⟩
     . have hle:=hsub.len_le;have hp_len:=hp.length_eq
       cases save <;> simp [qk] at hlen hle hp_len <;> omega
     . obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,hta',htb',_,_,hvw,htc,hsub'⟩:=
         hor_split hp hta htb hka hkb h0 h1 hna hnb hnr hsub
       have hle:=hsub'.len_le;have hl_eq:l1.length+mid.length+l2.length+2=s'+3:=by have:=congrArg List.length hws;simp at this;omega
       cases ka' <;> cases kb' <;> simp only [qk,bFT,↓reduceIte,lLC,lLA] at hle <;> try omega
       simp only [qk,bFT,↓reduceIte] at htc hsub'
       have hsp':Z1 c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
         simpa [hws,encWs,lAA] using hsp
       apply q97 c (eW rp c ws_b) onSurv (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 0 pl hsp' rfl rfl
       intro pl2 hpl2;unfold ke;dsimp only;rw [hpl2.Z11]
       obtain ⟨_,hU,hV0,_,hR⟩:=hacc_rest l1 mid l2;rw [hU,hV0,hR]
       apply q5
       have hch_len:((joinF a' b',0)::(l1++mid++l2)).length=s'+2:=by simp;omega
       have hch_up:=k2 hc (qf hsub' hch_len)
       have ⟨hm1,hm2⟩:=y4 hc _ _ _ hch_up
       have hval0:=kr hc hs hsub' hch_len
       have hsurv:=hon _ htc hsub'
       simp only [q2 hta',q2 htb',bNF,wk hm1 hm2,q0,hval0,← qc,hvw,bTA]
       exact hsurv
     . obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,hta',htb',_,_,hvw,htc,hsub'⟩:=
         hand_split hp hta htb hka hkb h0 h1 hna hnb hnr hsub
       have hle:=hsub'.len_le;have hl_eq:l1.length+mid.length+l2.length+2=s'+3:=by have:=congrArg List.length hws;simp at this;omega
       cases ka' <;> cases kb' <;> simp only [qk,bFT,↓reduceIte,lLC,lLA] at hle <;> try omega
       simp only [qk,bFT,↓reduceIte] at htc hsub'
       have hsp':Z1 c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
         simpa [hws,encWs,lAA] using hsp
       apply q97 c (eW rp c ws_b) onSurv (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 0 pl hsp' rfl rfl
       intro pl2 hpl2;unfold ke;dsimp only;rw [hpl2.Z11]
       obtain ⟨_,hU,hV0,_,hR⟩:=hacc_rest l1 mid l2;rw [hU,hV0,hR]
       apply q4;apply q5
       have hch_len:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(l1++mid++l2)).length=s'+2:=by simp;omega
       have hch_up:=yt hc (qf hsub' hch_len)
       have ⟨hm1,hm2⟩:=vw hc _ _ _ hch_up
       have hval0:=k8 hc hs hsub' hch_len
       have hsurv:=hon _ htc hsub'
       have hwt:(if (ta'.beq 3||tb'.beq 3)=true then 1 else 0)=(if ta'=3\/tb'=3 then 1 else 0):=by simp [bOT,Nat.beq_eq]
       simp only [q2 hta',q2 htb',bNF,wk hm1 hm2,q0,hval0,← q9,hvw,hwt,bTA]
       exact hsurv
   | succ slack' =>
     cases slack' with
     | zero =>
       have hlen:ws_b.length=s'+2:=by simp at hsl;omega
       have hlen11:ws_b.length<=11:=by omega
       cases hsym1:z3 c (va c (eW rp c ws_b))
       . have hno_sym: ¬ (∀ r0 r1 r2 r3 r4 r5:Fi n->Bl,f r0=true->f r1=true->f r2=true->f r3=false->f r4=false->f r5=false ->
             3<=(ws_b.map fun p => zq (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum):=
           fun h => by rw [vt hc hlen11 h] at hsym1;cases hsym1
         have hup:v4 c (eW rp c ws_b)=c.lok:=q6 hc ((qh htr hlen).resolve_right hno_sym)
         simp only [bFT,↓reduceIte,hup,q0,bTA]
         rcases htr.inv_succ with
           ⟨a,ta,r,save,hp,_,_,_,_,_,_,_,hsub⟩ |
           ⟨a,ta,b,tb,r,ka,kb,hp,hta,htb,hka,hkb,h0,h1,hna,hnb,hnr,hsub⟩ |
           ⟨a,ta,b,tb,r,ka,kb,hp,hta,htb,hka,hkb,h0,h1,hna,hnb,hnr,hsub⟩
         . exfalso;have hle:=hsub.len_le;have hp_len:=hp.length_eq
           cases save
           . apply hno_sym;intro r0 r1 r2 r3 r4 r5 h0' h1' h2' h3' h4' h5'
             have hv:=kk hsub (by simp [qk] at hlen hp_len ⊢;omega) r0 r1 r2 r3 r4 r5 h0' h1' h2' h3' h4' h5'
             have hle_s:∀ l:Ls (BFn n × Nat),(l.map fun p => v6 (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum <=
                 (l.map fun p => zq (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum:=by
               intro l;induction l with | nil => simp | cons x t iht => simp only [lMC,List.sum_cons];have:=k7 (x.1 r0) (x.1 r1) (x.1 r2) (x.1 r3) (x.1 r4) (x.1 r5);omega
             have hs1:=le_trans hv (hle_s _)
             simp only [qk,bFT,↓reduceIte,lMC,List.sum_cons,invF,jp] at hs1
             rw [(hp.map _).sum_eq];exact hs1
           . simp [qk] at hlen hle hp_len;omega
         . obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,hta',htb',hka',hkb',hvw,htc,hsub'⟩:=
             hor_split hp hta htb hka hkb h0 h1 hna hnb hnr hsub
           have hle:=hsub'.len_le;have hl_eq:l1.length+mid.length+l2.length+2=s'+2:=by have:=congrArg List.length hws;simp at this;omega
           have hsp':Z1 c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
             simpa [hws,encWs,lAA] using hsp
           apply q65 c (eW rp c ws_b) onSurv (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 0 pl hsp' rfl rfl
           intro pl2 hpl2;unfold vx;dsimp only;rw [hpl2.Z11]
           obtain ⟨_,hU,hV0,_,hR⟩:=hacc_rest l1 mid l2;rw [hU,hV0,hR]
           apply q5
           simp only [q2 hta',q2 htb',bOS,bFT,↓reduceIte]
           cases ka' <;> cases kb'
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have hch_len:((joinF a' b',0)::(l1++mid++l2)).length=s'+1:=by simp;omega
             have hch_up_p:=(qh hsub' hch_len).resolve_right fun hcs => hno_sym fun r0 r1 r2 r3 r4 r5 h0' h1' h2' h3' h4' h5' => by
               have h1s:=hcs r0 r1 r2 r3 r4 r5 h0' h1' h2' h3' h4' h5'
               rw [hws,((ql l1 mid l2 _ _).map _).sum_eq]
               simp only [lMC,List.sum_cons,joinF] at h1s ⊢
               have:=q14 (a' r0) (a' r1) (a' r2) (a' r3) (a' r4) (a' r5) (b' r0) (b' r1) (b' r2) (b' r3) (b' r4) (b' r5);omega
             have hch_up:=k2 hc hch_up_p
             have ⟨hm1,hm2⟩:=y4 hc _ _ _ hch_up
             have hsurv:=hon _ htc hsub'
             simp only [hm1,hm2,q0,↓reduceIte];apply q5
             simp only [bTA,← qc,hvw];exact hsurv
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have htb1:tb'≠1:=fun e => by have:=hkb' e;cases this
             have hch_len:((joinF a' b',0)::(b',if tb'=3 then 1 else 0)::(l1++mid++l2)).length=s'+2:=by simp;omega
             have hm2:Nat.land (Nat.xor c.lok (v4 c (eW rp c (l1++mid++l2)))) (wi c (eL rp c b'))=0:=by
               have h0:=qf hsub' hch_len;rw [kv] at h0;exact zp hc h0
             have hval0:=vq hc hs hsub' hch_len
             have hsurv:=hon _ htc hsub'
             have htb3:(if tb'.beq 3=true then 1 else 0)=(if tb'=3 then 1 else 0):=by simp [Nat.beq_eq]
             have hokB:Nat.beq (Nat.land (Nat.xor c.lok (v4 c (eW rp c (l1++mid++l2)))) (wi c (eL rp c b'))) 0=true:=qz hm2
             split
             . apply q4;apply q4
               simp only [q2 htb1,bNF,hokB,hval0,← qc,hvw,bTA,htb3];exact hsurv
             . simp only [hokB,q2 htb1,bNF,bTA,↓reduceIte,hval0,← qc,hvw,htb3];exact hsurv
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have hta1:ta'≠1:=fun e => by have:=hka' e;cases this
             have hch_len:((joinF a' b',0)::(a',if ta'=3 then 1 else 0)::(l1++mid++l2)).length=s'+2:=by simp;omega
             have hm1:=zp hc (qf hsub' hch_len)
             have hval0:=vq hc hs hsub' hch_len
             have hsurv:=hon _ htc hsub'
             have hta3:(if ta'.beq 3=true then 1 else 0)=(if ta'=3 then 1 else 0):=by simp [Nat.beq_eq]
             simp only [hm1,q0,↓reduceIte]
             apply q4;apply q5
             simp only [q2 hta1,bNF,hval0,← qc,hvw,bTA,hta3];exact hsurv
           . simp only [qk,↓reduceIte,lLC,lLA] at hle;omega
         . obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,hta',htb',hka',hkb',hvw,htc,hsub'⟩:=
             hand_split hp hta htb hka hkb h0 h1 hna hnb hnr hsub
           have hle:=hsub'.len_le;have hl_eq:l1.length+mid.length+l2.length+2=s'+2:=by have:=congrArg List.length hws;simp at this;omega
           have hsp':Z1 c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
             simpa [hws,encWs,lAA] using hsp
           apply q65 c (eW rp c ws_b) onSurv (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 0 pl hsp' rfl rfl
           intro pl2 hpl2;unfold vx;dsimp only;rw [hpl2.Z11]
           obtain ⟨_,hU,hV0,_,hR⟩:=hacc_rest l1 mid l2;rw [hU,hV0,hR]
           apply q4;apply q5
           have hwt:(if (ta'.beq 3||tb'.beq 3)=true then 1 else 0)=(if ta'=3\/tb'=3 then 1 else 0):=by simp [bOT,Nat.beq_eq]
           simp only [q2 hta',q2 htb',bOS,bFT,↓reduceIte]
           cases ka' <;> cases kb'
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have hch_len:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(l1++mid++l2)).length=s'+1:=by simp;omega
             have hch_up_p:=(qh hsub' hch_len).resolve_right fun hcs => hno_sym fun r0 r1 r2 r3 r4 r5 h0' h1' h2' h3' h4' h5' => by
               have h1s:=hcs r0 r1 r2 r3 r4 r5 h0' h1' h2' h3' h4' h5'
               rw [hws,((ql l1 mid l2 _ _).map _).sum_eq]
               simp only [lMC,List.sum_cons,meetF] at h1s ⊢
               have:=je (a' r0) (a' r1) (a' r2) (a' r3) (a' r4) (a' r5) (b' r0) (b' r1) (b' r2) (b' r3) (b' r4) (b' r5);omega
             have hch_up:=yt hc hch_up_p
             have ⟨hm1,hm2⟩:=vw hc _ _ _ hch_up
             have hsurv:=hon _ htc hsub'
             simp only [hm1,hm2,q0,↓reduceIte];apply q5
             simp only [bTA,← q9,hvw,hwt];exact hsurv
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have htb0:tb'=0:=Classical.byContradiction fun hne => by have:=hkb' hne;cases this
             have hch_len:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(b',0)::(l1++mid++l2)).length=s'+2:=by simp;omega
             have hm2:Nat.land (Nat.xor c.lok (v4 c (eW rp c (l1++mid++l2)))) (k1 c (eL rp c b'))=0:=by
               have h0:=qf hsub' hch_len;rw [ku] at h0;exact zn hc h0
             have hval0:=vf hc hs hsub' hch_len
             have hsurv:=hon _ htc hsub'
             have hokB:Nat.beq (Nat.land (Nat.xor c.lok (v4 c (eW rp c (l1++mid++l2)))) (k1 c (eL rp c b'))) 0=true:=qz hm2
             have hwt0:(if ta'.beq 3=true then 1 else 0)=(if ta'=3\/tb'=3 then 1 else 0):=by subst htb0;simp [Nat.beq_eq]
             split
             . apply q4;apply q4
               rw [hwt];simp only [qz htb0,hokB,hval0,← q9,hvw,bTA];exact hsurv
             . rw [hwt0];simp only [hokB,qz htb0,bTA,↓reduceIte,hval0,← q9,hvw];exact hsurv
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have hta0:ta'=0:=Classical.byContradiction fun hne => by have:=hka' hne;cases this
             have hch_len:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(a',0)::(l1++mid++l2)).length=s'+2:=by simp;omega
             have hm1:=zn hc (qf hsub' hch_len)
             have hval0:=vf hc hs hsub' hch_len
             have hsurv:=hon _ htc hsub'
             simp only [hm1,q0,↓reduceIte]
             apply q4;apply q5
             rw [hwt];simp only [qz hta0,hval0,← q9,hvw,bTA];exact hsurv
           . simp only [qk,↓reduceIte,lLC,lLA] at hle;omega
       ·
         simp only [↓reduceIte,bOT]
         rcases htr.inv_succ with
           ⟨a,ta,r,save,hp,hta1,hta2,hta3,h0,h1,hna,hnr,hsub⟩ |
           ⟨a,ta,b,tb,r,ka,kb,hp,hta,htb,hka,hkb,h0,h1,hna,hnb,hnr,hsub⟩ |
           ⟨a,ta,b,tb,r,ka,kb,hp,hta,htb,hka,hkb,h0,h1,hna,hnb,hnr,hsub⟩
         . left
           obtain ⟨l1,l2,hws,_,hvw,htc,hsub'⟩:=hun_split hp hta1 hta2 hta3 h0 h1 hna hnr hsub
           have hle:=hsub'.len_le;have hl_eq:l1.length+l2.length+1=s'+2:=by have:=congrArg List.length hws;simp at this;omega
           cases save
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have hch_len:((invF a,if ta=3 then 2 else 0)::(l1++l2)).length=s'+2:=by simp;omega
             have hch_up:Nat.lor (v4 c (eW rp c (l1++l2))) (Nat.land (wC c (eL rp c a)) (wi c (eL rp c a)))=c.lok:=by
               have h0u:=q6 hc (qf hsub' hch_len)
               simp only [qy,vo,qv hc,q168 hc] at h0u
               rw [q7];exact h0u
             have hval0:=q16 hc hs hsub' hch_len
             have hsurv:=hon _ htc hsub'
             have hsp':Z1 c pl (eW rp c l1++(eL rp c a,ta)::eW rp c l2):=by simpa [hws,encWs] using hsp
             apply q130 c (eW rp c ws_b) onSurv (eW rp c l1) (eW rp c l2) [] (eL rp c a) ta 0 0 pl hsp' rfl rfl
             intro pl2 hpl2;unfold w7;dsimp only;rw [hpl2.Z11,q18];apply q5
             have h1u:Nat.lor (v4 c ([]++eW rp c l1)) (v4 c (eW rp c l2))=v4 c (eW rp c (l1++l2)):=by rw [← zu];simp [encWs]
             have h1v:Nat.add (zf c ([]++eW rp c l1)) (zf c (eW rp c l2))=zf c (eW rp c (l1++l2)):=by rw [← zy];simp [encWs]
             have hta3b:(if ta.beq 3=true then 2 else 0)=(if ta=3 then 2 else 0):=by simp [Nat.beq_eq]
             simp only [h1u,h1v,lANil,lRR,← kj,q2 hta1,q2 hta2,
               bNF,hch_up,q0,hval0,← qv hc,hvw,hta3b,bTA]
             exact hsurv
           . simp only [qk,↓reduceIte,lLC,lLA] at hle;omega
         . right
           obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,hta',htb',hka',hkb',hvw,htc,hsub'⟩:=
             hor_split hp hta htb hka hkb h0 h1 hna hnb hnr hsub
           have hle:=hsub'.len_le;have hl_eq:l1.length+mid.length+l2.length+2=s'+2:=by have:=congrArg List.length hws;simp at this;omega
           have hsp':Z1 c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
             simpa [hws,encWs,lAA] using hsp
           apply q95 c (eW rp c ws_b) (Nat.beq (v4 c (eW rp c ws_b)) c.lok) onSurv
             (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 0 0 0 pl hsp' rfl rfl rfl rfl
           intro pl2 hpl2;unfold kd;dsimp only;rw [hpl2.Z11]
           obtain ⟨hC,hU,hV0,hV1,hR⟩:=hacc_rest l1 mid l2;rw [hC,hU,hV0,hV1,hR]
           apply q5
           simp only [q2 hta',q2 htb',bOS,bFT,↓reduceIte]
           cases ka' <;> cases kb'
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have hch_len:((joinF a' b',0)::(l1++mid++l2)).length=s'+1:=by simp;omega
             have hcov:=jq hc hsub'
             have hsurv:=hon _ htc hsub'
             rcases qh hsub' hch_len with hcu | hcs
             . have hws_up:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv => by
                 obtain ⟨p,hpm,h1u,h2v⟩:=zk (t1:=0) (t2:=0) (ka:=false) (kb:=false) (hcu u v hu hv)
                 exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
               have hch_up:=k2 hc hcu
               have ⟨hm1,hm2⟩:=y4 hc _ _ _ hch_up
               simp only [hws_up,q0,↓reduceIte];apply q5
               simp only [hcov,q0,hm1,hm2,bTA,bTOR,← qc,hvw];exact hsurv
             . have hcs':=jf hc (by omega:((joinF a' b',0)::(l1++mid++l2)).length<=11) hcs
               split
               . apply q5;simp only [hcov,q0,← qc,hcs',bOTR,bTA,hvw];exact hsurv
               . simp only [hcov,q0,← qc,hcs',bTA,hvw];exact hsurv
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have htb1:tb'≠1:=fun e => by have:=hkb' e;cases this
             have hch_len:((joinF a' b',0)::(b',if tb'=3 then 1 else 0)::(l1++mid++l2)).length=s'+2:=by simp;omega
             have hcu:=qf hsub' hch_len
             have hws_up:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv => by
               obtain ⟨p,hpm,h1u,h2v⟩:=zk (t1:=0) (ka:=false) (kb:=true) (hcu u v hu hv)
               exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
             have hm2:Nat.land (Nat.xor c.lok (v4 c (eW rp c (l1++mid++l2)))) (wi c (eL rp c b'))=0:=by
               rw [kv] at hcu;exact zp hc hcu
             have hval0:=vq hc hs hsub' hch_len
             have hsurv:=hon _ htc hsub'
             have htb3:(if tb'.beq 3=true then 1 else 0)=(if tb'=3 then 1 else 0):=by simp [Nat.beq_eq]
             simp only [hws_up,q0,↓reduceIte];apply q4;apply q4
             simp only [q2 htb1,bNF,hm2,q0,hval0,← qc,hvw,bTA,htb3];exact hsurv
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have hta1:ta'≠1:=fun e => by have:=hka' e;cases this
             have hch_len:((joinF a' b',0)::(a',if ta'=3 then 1 else 0)::(l1++mid++l2)).length=s'+2:=by simp;omega
             have hcu:=qf hsub' hch_len
             have hws_up:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv => by
               obtain ⟨p,hpm,h1u,h2v⟩:=zk (t2:=0) (ka:=true) (kb:=false) (hcu u v hu hv)
               exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
             have hm1:=zp hc hcu
             have hval0:=vq hc hs hsub' hch_len
             have hsurv:=hon _ htc hsub'
             have hta3:(if ta'.beq 3=true then 1 else 0)=(if ta'=3 then 1 else 0):=by simp [Nat.beq_eq]
             simp only [hws_up,q0,↓reduceIte];apply q4;apply q5
             simp only [q2 hta1,bNF,hm1,q0,hval0,← qc,hvw,bTA,hta3];exact hsurv
           . simp only [qk,↓reduceIte,lLC,lLA] at hle;omega
         . right
           obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,hta',htb',hka',hkb',hvw,htc,hsub'⟩:=
             hand_split hp hta htb hka hkb h0 h1 hna hnb hnr hsub
           have hle:=hsub'.len_le;have hl_eq:l1.length+mid.length+l2.length+2=s'+2:=by have:=congrArg List.length hws;simp at this;omega
           have hsp':Z1 c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
             simpa [hws,encWs,lAA] using hsp
           apply q95 c (eW rp c ws_b) (Nat.beq (v4 c (eW rp c ws_b)) c.lok) onSurv
             (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 0 0 0 pl hsp' rfl rfl rfl rfl
           intro pl2 hpl2;unfold kd;dsimp only;rw [hpl2.Z11]
           obtain ⟨hC,hU,hV0,hV1,hR⟩:=hacc_rest l1 mid l2;rw [hC,hU,hV0,hV1,hR]
           apply q4;apply q5
           have hwt:(if (ta'.beq 3||tb'.beq 3)=true then 1 else 0)=(if ta'=3\/tb'=3 then 1 else 0):=by simp [bOT,Nat.beq_eq]
           simp only [q2 hta',q2 htb',bOS,bFT,↓reduceIte]
           cases ka' <;> cases kb'
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have hch_len:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(l1++mid++l2)).length=s'+1:=by simp;omega
             have hcov:=wq hc hsub'
             have hsurv:=hon _ htc hsub'
             rcases qh hsub' hch_len with hcu | hcs
             . have hws_up:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv => by
                 obtain ⟨p,hpm,h1u,h2v⟩:=za (t1:=0) (t2:=0) (ka:=false) (kb:=false) (hcu u v hu hv)
                 exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
               have hch_up:=yt hc hcu
               have ⟨hm1,hm2⟩:=vw hc _ _ _ hch_up
               simp only [hws_up,q0,↓reduceIte];apply q5
               simp only [hcov,q0,hm1,hm2,bTA,bTOR,← q9,hvw,hwt];exact hsurv
             . have hcs':=jf hc (by omega:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(l1++mid++l2)).length<=11) hcs
               split
               . apply q5;simp only [hcov,q0,← q9,hcs',bOTR,bTA,hvw,hwt];exact hsurv
               . simp only [hcov,q0,← q9,hcs',bTA,hvw,hwt];exact hsurv
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have htb0:tb'=0:=Classical.byContradiction fun hne => by have:=hkb' hne;cases this
             have hch_len:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(b',0)::(l1++mid++l2)).length=s'+2:=by simp;omega
             have hcu:=qf hsub' hch_len
             have hws_up:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv => by
               obtain ⟨p,hpm,h1u,h2v⟩:=za (t1:=0) (ka:=false) (kb:=true) (hcu u v hu hv)
               exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
             have hm2:Nat.land (Nat.xor c.lok (v4 c (eW rp c (l1++mid++l2)))) (k1 c (eL rp c b'))=0:=by
               rw [ku] at hcu;exact zn hc hcu
             have hval0:=vf hc hs hsub' hch_len
             have hsurv:=hon _ htc hsub'
             simp only [hws_up,q0,↓reduceIte];apply q4;apply q4
             rw [hwt];simp only [qz htb0,hm2,q0,hval0,← q9,hvw,bTA];exact hsurv
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have hta0:ta'=0:=Classical.byContradiction fun hne => by have:=hka' hne;cases this
             have hch_len:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(a',0)::(l1++mid++l2)).length=s'+2:=by simp;omega
             have hcu:=qf hsub' hch_len
             have hws_up:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv => by
               obtain ⟨p,hpm,h1u,h2v⟩:=za (t2:=0) (ka:=true) (kb:=false) (hcu u v hu hv)
               exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
             have hm1:=zn hc hcu
             have hval0:=vf hc hs hsub' hch_len
             have hsurv:=hon _ htc hsub'
             simp only [hws_up,q0,↓reduceIte];apply q4;apply q5
             rw [hwt];simp only [qz hta0,hm1,q0,hval0,← q9,hvw,bTA];exact hsurv
           . simp only [qk,↓reduceIte,lLC,lLA] at hle;omega
     | succ slack'' =>
       cases slack'' with
       | zero =>
         have hlen:ws_b.length=s'+1:=by simp at hsl;omega
         simp only [bOT]
         rcases htr.inv_succ with
           ⟨a,ta,r,save,hp,hta1,hta2,hta3,h0,h1,hna,hnr,hsub⟩ |
           ⟨a,ta,b,tb,r,ka,kb,hp,hta,htb,hka,hkb,h0,h1,hna,hnb,hnr,hsub⟩ |
           ⟨a,ta,b,tb,r,ka,kb,hp,hta,htb,hka,hkb,h0,h1,hna,hnb,hnr,hsub⟩
         . left
           obtain ⟨l1,l2,hws,hsave0,hvw,htc,hsub'⟩:=hun_split hp hta1 hta2 hta3 h0 h1 hna hnr hsub
           have hl_eq:l1.length+l2.length+1=s'+1:=by have:=congrArg List.length hws;simp at this;omega
           have hsp':Z1 c pl (eW rp c l1++(eL rp c a,ta)::eW rp c l2):=by simpa [hws,encWs] using hsp
           apply q128 c (eW rp c ws_b) onSurv (eW rp c l1) (eW rp c l2) [] (eL rp c a) ta 0 0 0 0 pl hsp' rfl rfl rfl rfl
           intro pl2 hpl2;unfold w6;dsimp only;rw [hpl2.Z11,q18];apply q5
           have h1c:Nat.lor (yx c ([]++eW rp c l1)) (yx c (eW rp c l2))=yx c (eW rp c (l1++l2)):=by rw [← vc];simp [encWs]
           have h1u:Nat.lor (v4 c ([]++eW rp c l1)) (v4 c (eW rp c l2))=v4 c (eW rp c (l1++l2)):=by rw [← zu];simp [encWs]
           have h1v0:Nat.add (zf c ([]++eW rp c l1)) (zf c (eW rp c l2))=zf c (eW rp c (l1++l2)):=by rw [← zy];simp [encWs]
           have h1v1:Nat.add (va c ([]++eW rp c l1)) (va c (eW rp c l2))=va c (eW rp c (l1++l2)):=by rw [← y6];simp [encWs]
           simp only [h1c,h1u,h1v0,h1v1,lANil,lRR,q2 hta1,q2 hta2,
             bOS,bFT,↓reduceIte,bOT]
           cases save
           . left;simp only [qk,bFT,↓reduceIte] at htc hsub'
             have hch_len:((invF a,if ta=3 then 2 else 0)::(l1++l2)).length=s'+1:=by simp;omega
             have hcov:Nat.lor (yx c (eW rp c (l1++l2))) (wC c (eL rp c a))=c.lok:=by
               have hc0:=zz hc (yd hsub')
               simp only [qy,yp,qv hc,q197 hc] at hc0;rw [q7];exact hc0
             have hor_u:(Nat.beq (Nat.lor (v4 c (eW rp c (l1++l2))) (Nat.land (wC c (eL rp c a)) (wi c (eL rp c a)))) c.lok ||
                 z3 c (Nat.add (va c (eW rp c (l1++l2))) (wV1 c (eL rp c a))))=true:=by
               rcases qh hsub' hch_len with hcu | hcs
               . have h0u:=q6 hc hcu
                 simp only [qy,vo,qv hc,q168 hc] at h0u
                 rw [q7] at h0u;rw [h0u,q0];rfl
               . have h1s:=vt hc (by omega:((invF a,if ta=3 then 2 else 0)::(l1++l2)).length<=11) hcs
                 simp only [qy,w1,qv hc,q200 hc] at h1s
                 have hcomm:Nat.add (va c (eW rp c (l1++l2))) (wV1 c (eL rp c a)) =
                     Nat.add (wV1 c (eL rp c a)) (va c (eW rp c (l1++l2))):=by simp;omega
                 rw [hcomm,h1s];simp
             have hsurv:=hon _ htc hsub'
             have hta3b:(if ta.beq 3=true then 2 else 0)=(if ta=3 then 2 else 0):=by simp [Nat.beq_eq]
             simp only [hcov,q0,hor_u,← qv hc,hvw,hta3b,← kj,bTA];exact hsurv
           . right;have hta0:=hsave0 rfl;simp only [qk,↓reduceIte,hta0] at htc hsub'
             have h03:(if (0:Nat)=3 then 2 else 0)=0:=rfl
             rw [h03] at htc hsub'
             have hch_len:((invF a,0)::(a,0)::(l1++l2)).length=s'+2:=by simp;omega
             have hch_up:Nat.lor (v4 c (eW rp c (l1++l2))) (wC c (eL rp c a))=c.lok:=by
               have h0u:=q6 hc (qf hsub' hch_len)
               simp only [qy,vo,qv hc] at h0u
               rw [← qq,q78 hc,q7] at h0u;exact h0u
             have hval0:=q15 hc hs hsub' hch_len
             have hsurv:=hon _ htc hsub'
             simp only [hta0,q0,hch_up,hval0,← qv hc,hvw,← kj,bTA];exact hsurv
         . right
           obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,hta',htb',hka',hkb',hvw,htc,hsub'⟩:=
             hor_split hp hta htb hka hkb h0 h1 hna hnb hnr hsub
           have hl_eq:l1.length+mid.length+l2.length+2=s'+1:=by have:=congrArg List.length hws;simp at this;omega
           have hsp':Z1 c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
             simpa [hws,encWs,lAA] using hsp
           apply q93 c (eW rp c ws_b) (Nat.beq (v4 c (eW rp c ws_b)) c.lok) (zf c (eW rp c ws_b)) onSurv
             (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 0 0 pl hsp' rfl rfl rfl
           intro pl2 hpl2;unfold kc;dsimp only;rw [hpl2.Z11]
           obtain ⟨hC,hU,_,hV1,hR⟩:=hacc_rest l1 mid l2;rw [hC,hU,hV1,hR]
           apply q5
           have hta3b:(if ta'.beq 3=true then 1 else 0)=(if ta'=3 then 1 else 0):=by simp [Nat.beq_eq]
           have htb3b:(if tb'.beq 3=true then 1 else 0)=(if tb'=3 then 1 else 0):=by simp [Nat.beq_eq]
           simp only [q2 hta',q2 htb',bOS,bFT,↓reduceIte]
           cases ka' <;> cases kb'
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have hcov:=jq hc hsub';have hsurv:=hon _ htc hsub'
             split <;> simp only [hcov,q0,← qc,hvw,bTA,bOT]
             . left;left;left;exact hsurv
             . left;left;exact hsurv
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have htb1:tb'≠1:=fun e => by have:=hkb' e;cases this
             have hch_len:((joinF a' b',0)::(b',if tb'=3 then 1 else 0)::(l1++mid++l2)).length=s'+1:=by simp;omega
             have hcov:=zx hc hsub';rw [q41,q169 hc] at hcov
             have hsurv:=hon _ htc hsub'
             rcases qh hsub' hch_len with hcu | hcs
             . have hws_up:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv => by
                 obtain ⟨p,hpm,h1u,h2v⟩:=zk (t1:=0) (ka:=false) (kb:=true) (hcu u v hu hv)
                 exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
               have hm2:Nat.land (Nat.xor c.lok (v4 c (eW rp c (l1++mid++l2)))) (wi c (eL rp c b'))=0:=by
                 rw [kv] at hcu;exact zp hc hcu
               simp only [hws_up,q0,↓reduceIte,bOT];left;right
               simp only [q2 htb1,bNF,hcov,hm2,q0,bTOR,← qc,hvw,htb3b,bTA]
               exact hsurv
             . have h2s:=yj hc (by omega:((joinF a' b',0)::(b',if tb'=3 then 1 else 0)::(l1++mid++l2)).length<=11) hcs
               split <;> simp only [bOT]
               . left;right;simp only [q2 htb1,bNF,hcov,q0,← qc,h2s,bOTR,hvw,htb3b,bTA];exact hsurv
               . right;simp only [q2 htb1,bNF,hcov,q0,← qc,h2s,hvw,htb3b,bTA];exact hsurv
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have hta1:ta'≠1:=fun e => by have:=hka' e;cases this
             have hch_len:((joinF a' b',0)::(a',if ta'=3 then 1 else 0)::(l1++mid++l2)).length=s'+1:=by simp;omega
             have hcov:=zx hc hsub';rw [q41,q169 hc] at hcov
             have hsurv:=hon _ htc hsub'
             rcases qh hsub' hch_len with hcu | hcs
             . have hws_up:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv => by
                 obtain ⟨p,hpm,h1u,h2v⟩:=zk (t2:=0) (ka:=true) (kb:=false) (hcu u v hu hv)
                 exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
               have hm1:=zp hc hcu
               simp only [hws_up,q0,↓reduceIte,bOT];left;left;right
               simp only [q2 hta1,bNF,hcov,hm1,q0,bTOR,← qc,hvw,hta3b,bTA]
               exact hsurv
             . have h2s:=yj hc (by omega:((joinF a' b',0)::(a',if ta'=3 then 1 else 0)::(l1++mid++l2)).length<=11) hcs
               split <;> simp only [bOT]
               . left;left;right;simp only [q2 hta1,bNF,hcov,q0,← qc,h2s,bOTR,hvw,hta3b,bTA];exact hsurv
               . left;right;simp only [q2 hta1,bNF,hcov,q0,← qc,h2s,hvw,hta3b,bTA];exact hsurv
           . simp only [qk,↓reduceIte] at htc hsub'
             have hta1:ta'≠1:=fun e => by have:=hka' e;cases this
             have htb1:tb'≠1:=fun e => by have:=hkb' e;cases this
             have hch_len:((joinF a' b',0)::(a',if ta'=3 then 1 else 0)::(b',if tb'=3 then 1 else 0)::(l1++mid++l2)).length=s'+2:=by simp;omega
             have hws_up:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv => by
               obtain ⟨p,hpm,h1u,h2v⟩:=zk (ka:=true) (kb:=true) (qf hsub' hch_len u v hu hv)
               exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
             have htot_eq:zf c (eW rp c ((a',if ta'=3 then 1 else 0)::(b',if tb'=3 then 1 else 0)::(l1++mid++l2)))=zf c (eW rp c ws_b):=by
               have h1:zf c (eW rp c ws_b)=zf c (eW rp c ((a',ta')::(b',tb')::(l1++mid++l2))):=by
                 rw [hws];exact vu c ((ql l1 mid l2 _ _).map _)
               rw [h1];rfl
             have hval0:=kr hc hs hsub' hch_len;rw [htot_eq] at hval0
             have hsurv:=hon _ htc hsub'
             simp only [hws_up,q0,↓reduceIte,bOT];right
             simp only [q2 hta1,q2 htb1,bNF,hval0,← qc,hvw,hta3b,htb3b,bTA]
             exact hsurv
         . right
           obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,hta',htb',hka',hkb',hvw,htc,hsub'⟩:=
             hand_split hp hta htb hka hkb h0 h1 hna hnb hnr hsub
           have hl_eq:l1.length+mid.length+l2.length+2=s'+1:=by have:=congrArg List.length hws;simp at this;omega
           have hsp':Z1 c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
             simpa [hws,encWs,lAA] using hsp
           apply q93 c (eW rp c ws_b) (Nat.beq (v4 c (eW rp c ws_b)) c.lok) (zf c (eW rp c ws_b)) onSurv
             (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 0 0 pl hsp' rfl rfl rfl
           intro pl2 hpl2;unfold kc;dsimp only;rw [hpl2.Z11]
           obtain ⟨hC,hU,_,hV1,hR⟩:=hacc_rest l1 mid l2;rw [hC,hU,hV1,hR]
           apply q4;apply q5
           have hwt:(if (ta'.beq 3||tb'.beq 3)=true then 1 else 0)=(if ta'=3\/tb'=3 then 1 else 0):=by simp [bOT,Nat.beq_eq]
           have hwt_or:(if ta'.beq 3=true\/tb'.beq 3=true then 1 else 0)=(if ta'=3\/tb'=3 then 1 else 0):=by simp [Nat.beq_eq]
           simp only [q2 hta',q2 htb',bOS,bFT,↓reduceIte]
           cases ka' <;> cases kb'
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have hcov:=wq hc hsub';have hsurv:=hon _ htc hsub'
             split <;> simp only [hcov,q0,← q9,hvw,bTA,bOT,hwt_or]
             . left;left;left;exact hsurv
             . left;left;exact hsurv
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have htb0:tb'=0:=Classical.byContradiction fun hne => by have:=hkb' hne;cases this
             have hch_len:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(b',0)::(l1++mid++l2)).length=s'+1:=by simp;omega
             have hcov:=zx hc hsub';rw [q40,q121 hc] at hcov
             have hsurv:=hon _ htc hsub'
             rcases qh hsub' hch_len with hcu | hcs
             . have hws_up:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv => by
                 obtain ⟨p,hpm,h1u,h2v⟩:=za (t1:=0) (ka:=false) (kb:=true) (hcu u v hu hv)
                 exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
               have hm2:Nat.land (Nat.xor c.lok (v4 c (eW rp c (l1++mid++l2)))) (k1 c (eL rp c b'))=0:=by
                 rw [ku] at hcu;exact zn hc hcu
               simp only [hws_up,q0,↓reduceIte,bOT];left;right
               rw [hwt_or];simp only [qz htb0,hcov,hm2,q0,bTOR,← q9,hvw,bTA];exact hsurv
             . have h2s:=yj hc (by omega:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(b',0)::(l1++mid++l2)).length<=11) hcs
               split <;> simp only [bOT]
               . left;right;simp only [hwt_or,qz htb0,hcov,q0,← q9,h2s,bOTR,hvw,bTA];exact hsurv
               . right;simp only [hwt_or,qz htb0,hcov,q0,← q9,h2s,hvw,bTA];exact hsurv
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have hta0:ta'=0:=Classical.byContradiction fun hne => by have:=hka' hne;cases this
             have hch_len:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(a',0)::(l1++mid++l2)).length=s'+1:=by simp;omega
             have hcov:=zx hc hsub';rw [q40,q121 hc] at hcov
             have hsurv:=hon _ htc hsub'
             rcases qh hsub' hch_len with hcu | hcs
             . have hws_up:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv => by
                 obtain ⟨p,hpm,h1u,h2v⟩:=za (t2:=0) (ka:=true) (kb:=false) (hcu u v hu hv)
                 exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
               have hm1:=zn hc hcu
               simp only [hws_up,q0,↓reduceIte,bOT];left;left;right
               rw [hwt_or];simp only [qz hta0,hcov,hm1,q0,bTOR,← q9,hvw,bTA];exact hsurv
             . have h2s:=yj hc (by omega:((meetF a' b',if ta'=3\/tb'=3 then 1 else 0)::(a',0)::(l1++mid++l2)).length<=11) hcs
               split <;> simp only [bOT]
               . left;left;right;simp only [hwt_or,qz hta0,hcov,q0,← q9,h2s,bOTR,hvw,bTA];exact hsurv
               . left;right;simp only [hwt_or,qz hta0,hcov,q0,← q9,h2s,hvw,bTA];exact hsurv
           . have hta0:ta'=0:=Classical.byContradiction fun hne => by have:=hka' hne;cases this
             have htb0:tb'=0:=Classical.byContradiction fun hne => by have:=hkb' hne;cases this
             simp only [qk,↓reduceIte,hta0,htb0] at htc hsub'
             have h03:(if (0:Nat)=3\/(0:Nat)=3 then 1 else 0)=0:=by decide
             rw [h03] at htc hsub'
             have hch_len:((meetF a' b',0)::(a',0)::(b',0)::(l1++mid++l2)).length=s'+2:=by simp;omega
             have hws_up:v4 c (eW rp c ws_b)=c.lok:=q6 hc fun u v hu hv => by
               obtain ⟨p,hpm,h1u,h2v⟩:=za (ka:=true) (kb:=true) (qf hsub' hch_len u v hu hv)
               exact ⟨p,by rw [hws];exact (ql l1 mid l2 _ _).symm.subset hpm,h1u,h2v⟩
             have hch_perm:((meetF a' b',0)::(a',0)::(b',0)::(l1++mid++l2)).Perm ((meetF a' b',0)::ws_b):=by
               apply lPC;rw [hws,hta0,htb0];exact (ql l1 mid l2 _ _).symm
             have hval0:=k8 hc hs (Z19.perm hch_perm hsub') (by rw [← hch_perm.length_eq];exact hch_len)
             have hsurv:=hon _ (htc.perm hch_perm) (Z19.perm hch_perm hsub')
             simp only [hws_up,q0,↓reduceIte,bOT];right
             simp only [hta0,htb0,q0,hval0,← q9,hvw,bTA];exact hsurv
       | succ _ =>
         simp only [bOT]
         rcases htr.inv_succ with
           ⟨a,ta,r,save,hp,hta1,hta2,hta3,h0,h1,hna,hnr,hsub⟩ |
           ⟨a,ta,b,tb,r,ka,kb,hp,hta,htb,hka,hkb,h0,h1,hna,hnb,hnr,hsub⟩ |
           ⟨a,ta,b,tb,r,ka,kb,hp,hta,htb,hka,hkb,h0,h1,hna,hnb,hnr,hsub⟩
         . left
           obtain ⟨l1,l2,hws,hsave0,hvw,htc,hsub'⟩:=hun_split hp hta1 hta2 hta3 h0 h1 hna hnr hsub
           have hsp':Z1 c pl (eW rp c l1++(eL rp c a,ta)::eW rp c l2):=by simpa [hws,encWs] using hsp
           apply q126 c (eW rp c ws_b) onSurv (eW rp c l1) (eW rp c l2) [] (eL rp c a) ta 0 pl hsp' rfl
           intro pl2 hpl2;unfold w5;dsimp only;rw [hpl2.Z11,q18];apply q5
           have h1c:Nat.lor (yx c ([]++eW rp c l1)) (yx c (eW rp c l2))=yx c (eW rp c (l1++l2)):=by rw [← vc];simp [encWs]
           simp only [h1c,lANil,lRR,q2 hta1,q2 hta2,
             bNF,bTA,← qv hc,hvw,bOT]
           cases save
           . left;simp only [qk,bFT,↓reduceIte] at htc hsub'
             have hcov:Nat.lor (yx c (eW rp c (l1++l2))) (wC c (eL rp c a))=c.lok:=by
               have hc0:=zz hc (yd hsub')
               simp only [qy,yp,qv hc,q197 hc] at hc0;rw [q7];exact hc0
             have hsurv:=hon _ htc hsub'
             have hta3b:(if ta.beq 3=true then 2 else 0)=(if ta=3 then 2 else 0):=by simp [Nat.beq_eq]
             simp only [hcov,q0,bTA,hta3b,← kj];exact hsurv
           . right;have hta0:=hsave0 rfl;simp only [qk,↓reduceIte,hta0] at htc hsub'
             have h03:(if (0:Nat)=3 then 2 else 0)=0:=rfl;rw [h03] at htc hsub'
             have hch_perm:((invF a,0)::(a,0)::(l1++l2)).Perm ((invF a,0)::ws_b):=
               lPC _ (by rw [hws,hta0];exact List.perm_middle.symm)
             have hsurv:=hon _ (htc.perm hch_perm) (Z19.perm hch_perm hsub')
             simp only [hta0,q0,bTA];exact hsurv
         . right
           obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,hta',htb',hka',hkb',hvw,htc,hsub'⟩:=
             hor_split hp hta htb hka hkb h0 h1 hna hnb hnr hsub
           have hsp':Z1 c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
             simpa [hws,encWs,lAA] using hsp
           apply q91 c (eW rp c ws_b) onSurv (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 pl hsp' rfl
           intro pl2 hpl2;unfold k9;dsimp only;rw [hpl2.Z11]
           obtain ⟨hC,_,_,_,hR⟩:=hacc_rest l1 mid l2;rw [hC,hR]
           apply q5
           have hta3b:(if ta'.beq 3=true then 1 else 0)=(if ta'=3 then 1 else 0):=by simp [Nat.beq_eq]
           have htb3b:(if tb'.beq 3=true then 1 else 0)=(if tb'=3 then 1 else 0):=by simp [Nat.beq_eq]
           simp only [q2 hta',q2 htb',bNF,bTA,← qc,hvw,bOT]
           cases ka' <;> cases kb'
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             left;left;left;simp only [jq hc hsub',q0,bTA];exact hon _ htc hsub'
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have htb1:tb'≠1:=fun e => by have:=hkb' e;cases this
             have hcov:=zx hc hsub';rw [q41,q169 hc] at hcov
             left;right;simp only [q2 htb1,bNF,hcov,q0,htb3b,bTA];exact hon _ htc hsub'
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have hta1:ta'≠1:=fun e => by have:=hka' e;cases this
             have hcov:=zx hc hsub';rw [q41,q169 hc] at hcov
             left;left;right;simp only [q2 hta1,bNF,hcov,q0,hta3b,bTA];exact hon _ htc hsub'
           . simp only [qk,↓reduceIte] at htc hsub'
             have hta1:ta'≠1:=fun e => by have:=hka' e;cases this
             have htb1:tb'≠1:=fun e => by have:=hkb' e;cases this
             right;simp only [q2 hta1,q2 htb1,bNF,hta3b,htb3b,bTA];exact hon _ htc hsub'
         . right
           obtain ⟨l1,mid,l2,a',ta',b',tb',ka',kb',hws,hta',htb',hka',hkb',hvw,htc,hsub'⟩:=
             hand_split hp hta htb hka hkb h0 h1 hna hnb hnr hsub
           have hsp':Z1 c pl (eW rp c l1++(eL rp c a',ta')::eW rp c mid++(eL rp c b',tb')::eW rp c l2):=by
             simpa [hws,encWs,lAA] using hsp
           apply q91 c (eW rp c ws_b) onSurv (eW rp c l1) (eW rp c mid) (eW rp c l2) [] (eL rp c a') ta' (eL rp c b') tb' 0 pl hsp' rfl
           intro pl2 hpl2;unfold k9;dsimp only;rw [hpl2.Z11]
           obtain ⟨hC,_,_,_,hR⟩:=hacc_rest l1 mid l2;rw [hC,hR]
           apply q4;apply q5
           have hwt_or:(if ta'.beq 3=true\/tb'.beq 3=true then 1 else 0)=(if ta'=3\/tb'=3 then 1 else 0):=by simp [Nat.beq_eq]
           simp only [q2 hta',q2 htb',bNF,bTA,← q9,hvw,bOT,hwt_or]
           cases ka' <;> cases kb'
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             left;left;left;simp only [wq hc hsub',q0,bTA];exact hon _ htc hsub'
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have htb0:tb'=0:=Classical.byContradiction fun hne => by have:=hkb' hne;cases this
             have hcov:=zx hc hsub';rw [q40,q121 hc] at hcov
             left;right;simp only [qz htb0,q0,hcov,bTA];exact hon _ htc hsub'
           . simp only [qk,bFT,↓reduceIte] at htc hsub'
             have hta0:ta'=0:=Classical.byContradiction fun hne => by have:=hka' hne;cases this
             have hcov:=zx hc hsub';rw [q40,q121 hc] at hcov
             left;left;right;simp only [qz hta0,q0,hcov,bTA];exact hon _ htc hsub'
           . have hta0:ta'=0:=Classical.byContradiction fun hne => by have:=hka' hne;cases this
             have htb0:tb'=0:=Classical.byContradiction fun hne => by have:=hkb' hne;cases this
             simp only [qk,↓reduceIte,hta0,htb0] at htc hsub'
             have h03:(if (0:Nat)=3\/(0:Nat)=3 then 1 else 0)=0:=by decide
             rw [h03] at htc hsub'
             have hch_perm:((meetF a' b',0)::(a',0)::(b',0)::(l1++mid++l2)).Perm ((meetF a' b',0)::ws_b):=by
               apply lPC;rw [hws,hta0,htb0];exact (ql l1 mid l2 _ _).symm
             right;simp only [hta0,htb0,q0,bTA]
             exact hon _ (htc.perm hch_perm) (Z19.perm hch_perm hsub')
lemma wj {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   {s:Nat} (hs:s<=10) {ws_b:Ls (BFn n × Nat)}
   (htags:Z3 ws_b)
   (htr:TR f (s+1) ws_b):
   Z33 c s (eW rp c ws_b)=true:=by
 rw [wu]
 exact q17 hc hs htags htr (fun _ => true) (fun _ _ _ => rfl)
def ki {n:Nat}:Nat->Ls (BFn n × Nat)->BFn n × Nat
 | _,[] => ((fun _ => false),0)
 | 0,a::_ => a
 | k+1,_::rest => ki k rest
def yl {n:Nat}:Nat->Ls (BFn n × Nat)->Ls (BFn n × Nat)
 | _,[] => []
 | 0,_::rest => rest
 | k+1,a::rest => a::yl k rest
def q136 {n:Nat} (code:Nat) (ws:Ls (BFn n × Nat)):Ls (BFn n × Nat):=
 if Nat.ble code 32 then
   let c:=Nat.sub code 1;let i:=Nat.shiftRight c 1;let save:=Nat.beq (Nat.land c 1) 1
   let (a,ta):=ki i ws;let wt:=if Nat.beq ta 3 then 2 else 0
   let w:=invF a;let r:=yl i ws
   if save then (w,wt)::(a,0)::r else (w,wt)::r
 else
   let rem:=Nat.sub code 33
   let kb:=Nat.beq (Nat.land rem 1) 1
   let ka:=Nat.beq (Nat.land (Nat.shiftRight rem 1) 1) 1
   let conj:=Nat.beq (Nat.land (Nat.shiftRight rem 2) 1) 1
   let (i,j):=q42 (Nat.shiftRight rem 3) 16 1
   let (a,ta):=ki i ws;let (b,tb):=ki j ws
   let r:=yl i (yl j ws)
   if conj then
     let wt:=if Nat.beq ta 3||Nat.beq tb 3 then 1 else 0
     let r1:=if kb then (b,0)::r else r
     let r2:=if ka then (a,0)::r1 else r1
     (meetF a b,wt)::r2
   else
     let r1:=if kb then (b,if Nat.beq tb 3 then 1 else 0)::r else r
     let r2:=if ka then (a,if Nat.beq ta 3 then 1 else 0)::r1 else r1
     (joinF a b,0)::r2
def q31 {n:Nat} (xs_b:Ls (BFn n × Nat)) (PT:Nat->Nat):Nat->Nat->Nat->Ls (BFn n × Nat)
 | 0,_,_ => xs_b
 | d+1,s,j =>
   let e:=q192 (PT s) j;let code:=Nat.land e 1023
   if Nat.beq code 0 then xs_b
   else q136 code (q31 xs_b PT d (Nat.add s 1) (Nat.land (Nat.shiftRight e 10) 8191))
def RgenB {n:Nat} (cap:Nat) (xs_b:Ls (BFn n × Nat)) (PT:Nat->Nat) (s j:Nat):Ls (BFn n × Nat):=
 q31 xs_b PT (Nat.sub cap s) s j
lemma q27 {n:Nat} (rows:Ls Nat) (i:Nat) (ws:Ls (BFn n × Nat)):
   jw i (encWs rows ws)=(encL rows (ki i ws).1,(ki i ws).2):=by
 induction i generalizing ws with
 | zero => cases ws with | nil => simp [jw,ki,encWs,q39] | cons _ _ => rfl
 | succ k ih => cases ws with | nil => simp [jw,ki,encWs,q39] | cons _ t => exact ih t
lemma q28 {n:Nat} (rows:Ls Nat) (i:Nat) (ws:Ls (BFn n × Nat)):
   q38 i (encWs rows ws)=encWs rows (yl i ws):=by
 induction i generalizing ws with
 | zero => cases ws <;> rfl
 | succ k ih => cases ws with | nil => rfl | cons p t => simp only [qy,q38,yl,ih]
lemma q153 {n:Nat} (rows:Ls Nat) (code:Nat) (ws:Ls (BFn n × Nat)):
   q203 (2 ^ rows.length - 1) code (encWs rows ws)=encWs rows (q136 code ws):=by
 unfold q203 q136;simp only [v5]
 split
 . simp only [q27,q28];split <;> simp [encWs,q145]
 . simp only [q27,q28]
   split
   . cases Nat.beq (Nat.land (Nat.sub code 33) 1) 1 <;> cases Nat.beq (Nat.land (Nat.shiftRight (Nat.sub code 33) 1) 1) 1 <;> simp [encWs,q9]
   . cases Nat.beq (Nat.land (Nat.sub code 33) 1) 1 <;> cases Nat.beq (Nat.land (Nat.shiftRight (Nat.sub code 33) 1) 1) 1 <;> simp [encWs,qc]
lemma q119 {n:Nat} (rows:Ls Nat) (xs_b:Ls (BFn n × Nat)) (PT:Nat->Nat) (d s j:Nat):
   q120 (2 ^ rows.length - 1) (encWs rows xs_b) PT d s j=encWs rows (q31 xs_b PT d s j):=by
 induction d generalizing s j with
 | zero => rfl
 | succ d ih => simp only [q120,q31,v5];split;rfl;rw [ih,q153]
lemma q102 {n:Nat} (rows:Ls Nat) (cap:Nat) (xs_b:Ls (BFn n × Nat)) (PT:Nat->Nat) (s j:Nat):
   Rgen (2 ^ rows.length - 1) cap (encWs rows xs_b) PT s j=encWs rows (RgenB cap xs_b PT s j):=
 q119 rows xs_b PT (Nat.sub cap s) s j
lemma q150 {n:Nat} (cap:Nat) (xs_b:Ls (BFn n × Nat)) (PT:Nat->Nat) (s j:Nat):
   Rgen (2 ^ (2 ^ n) - 1) cap (Z21 n xs_b) PT s j=Z21 n (RgenB cap xs_b PT s j):=by
 have hlen:(List.range (2 ^ n)).length=2 ^ n:=List.length_range
 simpa [Z21,encWs,encTT,hlen] using q102 (List.range (2 ^ n)) cap xs_b PT s j
lemma wm {n:Nat} (i:Nat) (ws:Ls (BFn n × Nat)):(yl i ws).Sublist ws:=by
 induction i generalizing ws with
 | zero => cases ws with | nil => exact List.Sublist.slnil | cons a t => exact List.Sublist.cons a (List.Sublist.refl t)
 | succ k ih => cases ws with | nil => exact List.Sublist.slnil | cons a t => exact List.Sublist.cons_cons a (ih t)
lemma vj {α:Type} (b:Bl) (x: α × Nat) (l:Ls (α × Nat))
   (hx:x.2<=3) (hl:Z3 l):Z3 (if b then x::l else l):=by
 intro p hp;cases b
 . exact hl p hp
 . rcases List.mem_cons.1 hp with rfl | h'
   . exact hx
   . exact hl p h'
lemma vn {α:Type} (x: α × Nat) (l:Ls (α × Nat))
   (hx:x.2<=3) (hl:Z3 l):Z3 (x::l):=by
 intro p hp;rcases List.mem_cons.1 hp with rfl | h';exact hx;exact hl p h'
lemma q43 {n:Nat} (code:Nat) {ws:Ls (BFn n × Nat)} (h:Z3 ws):
   Z3 (q136 code ws):=by
 unfold q136
 have her:∀ i,Z3 (yl i ws):=fun i p hp => h p ((wm i ws).subset hp)
 have her2:∀ i j,Z3 (yl i (yl j ws)):=fun i j p hp => her j p ((wm i _).subset hp)
 split
 . dsimp only;split
   . exact vn _ _ (by split <;> omega) (vn _ _ (by omega) (her _))
   . exact vn _ _ (by split <;> omega) (her _)
 . dsimp only;split
   . exact vn _ _ (by split <;> omega)
       (vj _ _ _ (by omega) (vj _ _ _ (by omega) (her2 _ _)))
   . exact vn _ _ (by omega)
       (vj _ _ _ (by split <;> omega) (vj _ _ _ (by split <;> omega) (her2 _ _)))
lemma q59 {n:Nat} (cap:Nat) {xs_b:Ls (BFn n × Nat)} (h:Z3 xs_b)
   (PT:Nat->Nat) (s j:Nat):Z3 (RgenB cap xs_b PT s j):=by
 unfold RgenB;generalize Nat.sub cap s=d
 induction d generalizing s j with
 | zero => exact h
 | succ d ih => simp only [q31];split;exact h;exact q43 _ (ih _ _)
lemma q195 (T h fuel lo hi:Nat) (hlo:lo < hi):q167 T h fuel lo hi < hi:=by
 induction fuel generalizing lo hi with
 | zero => exact hlo
 | succ fuel ih =>
   simp only [q167,v5];split
   . rename_i hle;have hle':lo+2<=hi:=Eq.mp Nat.ble_eq hle
     have hdiv:Nat.div (Nat.add lo hi) 2=(lo+hi) / 2:=rfl
     have hmid_lt:Nat.div (Nat.add lo hi) 2 < hi:=by rw [hdiv];omega
     have hlo_lt_mid:lo < Nat.div (Nat.add lo hi) 2:=by rw [hdiv];omega
     split;exact ih _ hi hmid_lt;exact lt_trans (ih lo _ hlo_lt_mid) hmid_lt
   . exact hlo
lemma j8 (NN FL HT:Nat->Nat) (s h:Nat) (hne:q85 NN FL HT s h≠999999):
   q85 NN FL HT s h < NN s:=by
 unfold q85 at hne ⊢;simp only [v5] at hne ⊢
 cases hz:Nat.beq (NN s) 0
 . rw [hz] at hne;simp only [bFT,↓reduceIte] at hne ⊢
   have hpos: 0 < NN s:=by have:=y3 hz;omega
   cases hm:Nat.beq (q205 (HT s) (q167 (HT s) h (FL s) 0 (NN s))) h
   . rw [hm] at hne;simp only [bFT,↓reduceIte] at hne;exact absurd rfl hne
   . simp only [↓reduceIte];exact q195 (HT s) h (FL s) 0 (NN s) hpos
 . rw [hz] at hne;exact absurd rfl hne
lemma q181 (a b:Nat × Nat):twEq a b=true ↔ a=b:=by
 rcases a with ⟨a1,a2⟩;rcases b with ⟨b1,b2⟩;simp [twEq,Nat.beq_eq]
lemma q142 (x:Nat × Nat) (bs bs':Ls (Nat × Nat)) (h:jy x bs=some bs'):bs.Perm (x::bs'):=by
 induction bs generalizing bs' with
 | nil => simp [jy] at h
 | cons a t ih =>
   simp only [jy] at h;split at h
   . rename_i heq;cases h;rw [(q181 x a).1 heq]
   . cases he:jy x t with
     | none => rw [he] at h;cases h
     | some r => rw [he] at h;cases h;exact (lPC a (ih r he)).trans (List.Perm.swap x a r)
lemma y5 (xs ys:Ls (Nat × Nat)) (h:jk xs ys=true):xs.Perm ys:=by
 induction xs generalizing ys with
 | nil => cases ys with | nil => exact List.Perm.nil | cons _ _ => simp [jk] at h
 | cons a t ih =>
   simp only [jk] at h
   cases he:jy a ys with
   | none => rw [he] at h;cases h
   | some ys' => rw [he] at h;exact (lPC a (ih ys' h)).trans (q142 a ys ys' he).symm
lemma q113 (x:Nat × Nat) (xs:Ls (Nat × Nat)):(q62 x xs).Perm (x::xs):=by
 induction xs with | nil => exact lPR _ | cons a t ih => simp only [q62];split;exact lPR _;exact (lPC a ih).trans (List.Perm.swap x a t)
lemma q64 (xs:Ls (Nat × Nat)):(q125 xs).Perm xs:=by
 induction xs with | nil => exact List.Perm.nil | cons a t ih => exact (q113 a (q125 t)).trans (lPC a ih)
lemma kg {n:Nat} (rp shTT:Nat) (ws:Ls (BFn n × Nat)):
   q72 shTT (encWs (Z16 n rp shTT) ws)=Z21 n ws:=by
 induction ws with
 | nil => rfl
 | cons p t ih =>
   rcases p with ⟨g,tg⟩;simp only [qy,q49,q72,v5,ih]
   have hsh:=q116 (n:=n) (q106 rp shTT) g
   rw [jj rp shTT] at hsh;rw [Z16,hsh]
lemma yk {n:Nat} {f:BFn n} {g:Ls (Nat × Nat × Nat × Nat)} (hg:vh f g) (ws:Ls (BFn n × Nat)):
   ∃ π:(Fi n->Bl)->(Fi n->Bl),Function.Bijective π/\(∀ x,f (π x)=f x) /\
     wx g (Z21 n ws)=Z21 n (ws.map fun p => ((fun x => p.1 (π x)),p.2)):=by
 obtain ⟨π,hbij,hfix,happ⟩:=hg;refine ⟨π,hbij,hfix,?_⟩
 induction ws with | nil => rfl | cons p t ih => rcases p with ⟨h,tg⟩;simp only [q49,lMC,wx,v5,happ,ih]
lemma yv {α β:Type} {f: α->β} (hf:Function.Injective f):
   ∀ {xs ys:Ls α},(xs.map f).Perm (ys.map f)->xs.Perm ys
 | [],ys,hp => by cases ys with | nil => exact List.Perm.nil | cons _ _ => exact absurd hp.length_eq (by simp)
 | x::xs,ys,hp => by
   have hmem:f x ∈ ys.map f:=hp.subset (by simp)
   obtain ⟨y,hy,heq⟩:=List.mem_map.1 hmem
   have hxy:y=x:=hf heq;subst hxy
   obtain ⟨l1,l2,rfl⟩:=List.append_of_mem hy
   have hp2:(f y::xs.map f).Perm (f y::(l1++l2).map f):=
     hp.trans (by simpa [lMA] using (lPM (a:=f y) (l₁:=l1.map f) (l₂:=l2.map f)))
   exact (lPC y (yv hf (List.Perm.cons_inv hp2))).trans List.perm_middle.symm
lemma zv {n:Nat} (xs ys:Ls (BFn n × Nat)):(Z21 n xs).Perm (Z21 n ys) ↔ xs.Perm ys:=by
 constructor
 . intro hp
   have hinj:Function.Injective (fun p:BFn n × Nat => (encTT n p.1,p.2)):=fun ⟨_,_⟩ ⟨_,_⟩ e => by
     simp only [Prod.mk.injEq] at e;exact Prod.ext (yc e.1) e.2
   exact yv hinj hp
 . exact fun hp => hp.map _
lemma q19 {n:Nat} {f:BFn n} {g:Ls (Nat × Nat × Nat × Nat)} (hg:vh f g)
   (ws:Ls (Nat × Nat)) (ws_b:Ls (BFn n × Nat)) (hp:ws.Perm (Z21 n ws_b)):
   ∃ π:(Fi n->Bl)->(Fi n->Bl),Function.Bijective π/\(∀ x,f (π x)=f x) /\
     (q69 g ws).Perm (Z21 n (ws_b.map fun p => ((fun x => p.1 (π x)),p.2))):=by
 unfold q69;dsimp only;split
 . obtain ⟨π,hbij,hfix,hmg⟩:=yk hg ws_b;refine ⟨π,hbij,hfix,?_⟩
   have hmap_eq:∀ l,wx g l=l.map (fun p => (ym g p.1,p.2)):=fun l => by
     induction l with | nil => rfl | cons p t ih => simp [wx,v5,ih]
   have hmgp:(wx g ws).Perm (wx g (Z21 n ws_b)):=by rw [hmap_eq,hmap_eq];exact hp.map _
   exact (q64 _).trans (hmgp.trans (by rw [hmg]))
 . exact ⟨id,Function.bijective_id,fun _ => rfl,by simpa using hp⟩
lemma q20 {n:Nat} {f:BFn n} (gens:Ls (Ls (Nat × Nat × Nat × Nat)))
   (hgens:∀ g ∈ gens,vh f g) (ws:Ls (Nat × Nat)) (ws_b:Ls (BFn n × Nat)) (hp:ws.Perm (Z21 n ws_b)):
   ∃ π:(Fi n->Bl)->(Fi n->Bl),Function.Bijective π/\(∀ x,f (π x)=f x) /\
     (q35 gens ws).Perm (Z21 n (ws_b.map fun p => ((fun x => p.1 (π x)),p.2))):=by
 induction gens generalizing ws ws_b with
 | nil => exact ⟨id,Function.bijective_id,fun _ => rfl,by simpa [q35] using hp⟩
 | cons g rest ih =>
   obtain ⟨π1,hb1,hf1,hp1⟩:=q19 (hgens g (by simp)) ws ws_b hp
   obtain ⟨π2,hb2,hf2,hp2⟩:=ih (fun g' hm => hgens g' (List.mem_cons_of_mem g hm)) (q69 g ws) _ hp1
   exact ⟨π1 ∘ π2,hb1.comp hb2,fun x => by simp [hf1,hf2],by simpa [q35,lMMp,fCD] using hp2⟩
lemma q152 {n:Nat} {f:BFn n} (gens:Ls (Ls (Nat × Nat × Nat × Nat)))
   (hgens:∀ g ∈ gens,vh f g) (ws_b:Ls (BFn n × Nat)):
   ∃ π:(Fi n->Bl)->(Fi n->Bl),Function.Bijective π/\(∀ x,f (π x)=f x) /\
     (q186 gens (Z21 n ws_b)).Perm (Z21 n (ws_b.map fun p => ((fun x => p.1 (π x)),p.2))):=by
 unfold q186;have hs0:=q64 (Z21 n ws_b)
 cases gens with
 | nil => exact ⟨id,Function.bijective_id,fun _ => rfl,by simpa using hs0⟩
 | cons g rest =>
   cases rest with
   | nil => exact q19 (hgens g (by simp)) _ ws_b hs0
   | cons g2 rest2 =>
     obtain ⟨π1,hb1,hf1,hp1⟩:=q20 (g::g2::rest2) hgens _ ws_b hs0
     obtain ⟨π2,hb2,hf2,hp2⟩:=q20 (g::g2::rest2) hgens _ _ hp1
     exact ⟨π1 ∘ π2,hb1.comp hb2,fun x => by simp [hf1,hf2],by simpa [lMMp,fCD] using hp2⟩
def w2 {n:Nat} (f:BFn n) (rows:Ls Nat) (NN:Nat->Nat)
   (R_bfn:Nat->Nat->Ls (BFn n × Nat)) (findFn:Nat->Ls (Nat × Nat)->Bl):Prop:=
 ∀ s zs_b,findFn s (encWs rows zs_b)=true ->
   ∃ j < NN s,∃ π:(Fi n->Bl)->(Fi n->Bl),
     Function.Bijective π/\(∀ x,f (π x)=f x) /\
     (zs_b.map fun p => ((fun x => p.1 (π x)),p.2)).Perm (R_bfn s j)
lemma q37 {n:Nat} (f:BFn n) (rp shTT salt:Nat)
   (path:Ls (Ls (Nat × Nat × Nat × Nat))) (hpath:∀ g ∈ path,vh f g)
   (NN FL HT:Nat->Nat) (R_bfn:Nat->Nat->Ls (BFn n × Nat)) (Rtt:Nat->Nat->Ls (Nat × Nat))
   (hRtt:∀ s j,Rtt s j=Z21 n (R_bfn s j)):
   w2 f (Z16 n rp shTT) NN R_bfn (Z45 shTT salt path Rtt NN FL HT):=by
 have hloop:∀ p:Ls (Ls (Nat × Nat × Nat × Nat)),(∀ g ∈ p,vh f g)->∀ s (zs_b:Ls (BFn n × Nat)),
     vm salt Rtt NN FL HT s p (Z21 n zs_b)=true ->
     ∃ j < NN s,∃ π:(Fi n->Bl)->(Fi n->Bl),Function.Bijective π/\(∀ x,f (π x)=f x) /\
       (zs_b.map fun q => ((fun x => q.1 (π x)),q.2)).Perm (R_bfn s j):=by
   intro p;induction p with
   | nil =>
     intro _ s zs_b h
     simp only [vm,v5,bAT,bNT,zh] at h
     obtain ⟨hne,hpeq⟩:=h;rw [hRtt] at hpeq
     exact ⟨_,j8 NN FL HT s _ hne,id,Function.bijective_id,fun _ => rfl,
       by simpa using (zv zs_b (R_bfn s _)).1 (y5 _ _ hpeq)⟩
   | cons g rest ih =>
     intro hp s zs_b h;simp only [vm,v5] at h
     split at h
     . rename_i h0;simp only [bAT,bNT,zh] at h0
       obtain ⟨hne,hpeq⟩:=h0;rw [hRtt] at hpeq
       exact ⟨_,j8 NN FL HT s _ hne,id,Function.bijective_id,fun _ => rfl,
         by simpa using (zv zs_b (R_bfn s _)).1 (y5 _ _ hpeq)⟩
     . obtain ⟨π1,hb1,hf1,hmg⟩:=yk (hp g (by simp)) zs_b;rw [hmg] at h
       obtain ⟨j,hj,π2,hb2,hf2,hperm⟩:=ih (fun g' hm => hp g' (List.mem_cons_of_mem g hm)) s _ h
       exact ⟨j,hj,π1 ∘ π2,hb1.comp hb2,fun x => by simp [hf1,hf2],by simpa [lMMp,fCD] using hperm⟩
 intro s zs_b h;unfold Z45 at h;rw [kg] at h;exact hloop path hpath s zs_b h
lemma q55 {n:Nat} (f:BFn n) (rp shTT salt:Nat)
   (gens:Ls (Ls (Nat × Nat × Nat × Nat))) (hgens:∀ g ∈ gens,vh f g)
   (aut:Nat->Ls (Nat × Nat × Nat × Nat)) (haut:∀ k,vh f (aut k))
   (NN FL HT PT:Nat->Nat) (R_bfn:Nat->Nat->Ls (BFn n × Nat)) (Rtt:Nat->Nat->Ls (Nat × Nat))
   (hRtt:∀ s j,Rtt s j=Z21 n (R_bfn s j)):
   w2 f (Z16 n rp shTT) NN R_bfn (Z41 shTT salt gens aut Rtt NN FL HT PT):=by
 intro s zs_b h;unfold Z41 at h;simp only [v5,kg] at h
 split at h;· cases h
 . rename_i hne_b
   have hne:=y3 (Bool.eq_false_iff.2 hne_b)
   set j:=q85 NN FL HT s (q75 salt (q186 gens (Z21 n zs_b)))
   have hj:j < NN s:=j8 NN FL HT s _ hne
   set aidx:=Nat.shiftRight (q192 (PT s) j) 23
   obtain ⟨π1,hb1,hf1,hori⟩:=q152 gens hgens zs_b
   obtain ⟨π2,hb2,hf2,hmg⟩:=yk (haut aidx) (R_bfn s j)
   rw [hRtt,hmg] at h
   have hperm_b:=(zv _ _).1 (hori.symm.trans (y5 _ _ h))
   obtain ⟨π2_inv,hleft,hright⟩:=Function.bijective_iff_has_inverse.1 hb2
   have hinv_bij:Function.Bijective π2_inv:=Function.bijective_iff_has_inverse.2 ⟨π2,hright,hleft⟩
   have hinv_fix:∀ x,f (π2_inv x)=f x:=fun x => by have:=hf2 (π2_inv x);rw [hright x] at this;exact this.symm
   refine ⟨j,hj,π1 ∘ π2_inv,hb1.comp hinv_bij,fun x => by simp [hf1,hinv_fix],?_⟩
   have hmap_inv:=hperm_b.map (fun p:BFn n × Nat => ((fun x => p.1 (π2_inv x)),p.2))
   have hrhs:(((R_bfn s j).map fun p => ((fun x => p.1 (π2 x)),p.2)).map fun p => ((fun x => p.1 (π2_inv x)),p.2))=R_bfn s j:=by
     rw [lMMp]
     have hfg:((fun p:BFn n × Nat => ((fun x => p.1 (π2_inv x)),p.2)) ∘ fun p:BFn n × Nat => ((fun x => p.1 (π2 x)),p.2))=id:=by
       funext ⟨g,tg⟩;simp only [fCD,id];congr 1;funext x;exact congrArg g (hright x)
     rw [hfg,List.map_id]
   rw [hrhs] at hmap_inv
   simpa [lMMp,fCD] using hmap_inv
lemma Z162 (P:Nat->Bl) (len start:Nat) (h:span P len start=true):
   ∀ i,start<=i->i < start+len->P i=true:=by
 induction len generalizing start with
 | zero => intro i h1 h2;omega
 | succ m ih =>
   simp only [span,bAT] at h;intro i h1 h2
   by_cases heq:i=start
   . subst heq;exact h.1
   . exact ih (start+1) h.2 i (by omega) (by omega)
lemma q179 {n:Nat} {f:BFn n} {rp:Nat} {c:Cfg} (hc:CfgOk n f rp c)
   (cap:Nat) (hcap:cap<=11) (NN:Nat->Nat)
   (R_bfn:Nat->Nat->Ls (BFn n × Nat)) (R:Nat->Nat->Ls (Nat × Nat))
   (hR:∀ s j,R s j=eW rp c (R_bfn s j))
   (hTags:∀ s j,Z3 (R_bfn s j))
   (findFn:Nat->Ls (Nat × Nat)->Bl)
   (hFind:w2 f (aR n rp c) NN R_bfn findFn)
   (hBar:∀ s ≤ cap,∀ i < NN s,bar c findFn R s i=true):
   ∀ s ≤ cap,∀ i < NN s,
     ¬ TR f s (R_bfn s i):=by
 intro s;induction s with
 | zero =>
   intro _ i hi htr;have hb:=hBar 0 (nZL cap) i hi;obtain ⟨tg,heq⟩:=htr.inv_zero
   simp only [bar,hR,heq,encWs,lMC,List.map_nil,hc.goalv_eq,q0] at hb;cases hb
 | succ s ih =>
   intro hs i hi htr
   have hih:=ih (by omega)
   have hb:=hBar (s+1) hs i hi
   simp only [bar,v8] at hb
   have hscan_false:Z110 c s (R (s+1) i)
       (fun zs => !(findFn s zs)&&(Nat.beq s 0||Z33 c (Nat.sub s 1) zs))=false:=by simpa using hb
   have hscan_true:Z110 c s (eW rp c (R_bfn (s+1) i))
       (fun zs => !(findFn s zs)&&(Nat.beq s 0||Z33 c (Nat.sub s 1) zs))=true:=by
     apply q17 hc (by omega:s<=10) (hTags (s+1) i) htr
     intro zs_b hzt htr_z
     have hnf:findFn s (eW rp c zs_b)=false:=by
       cases hf:findFn s (eW rp c zs_b)
       . rfl
       . exfalso;obtain ⟨j,hj,π,hbij,hfix,hperm⟩:=hFind s zs_b hf
         exact hih j hj (Z19.perm hperm (wp π hbij hfix htr_z))
     simp only [hnf,bNF,bTA]
     cases s with
     | zero => rfl
     | succ s' =>
       simp only [q2 (Nat.succ_ne_zero s'),Bool.false_or]
       exact wj hc (by omega:s'<=10) hzt htr_z
   rw [hR,hscan_true] at hscan_false;cases hscan_false
def Z30 (n:Nat) (f:BFn n):Ls (Ls (Nat × Nat × Nat × Nat))->Ls (Ls (Nat × Nat))->Bl
 | [],[] => true
 | sw::sws,ps::pss =>
   kq n ps&&(q163 n ps==sw)&&(ym sw (encTT n f)==encTT n f)&&Z30 n f sws pss
 | _,_ => false
lemma ye (n:Nat) (f:BFn n) (gsw:Ls (Ls (Nat × Nat × Nat × Nat)))
   (gsp:Ls (Ls (Nat × Nat))) (h:Z30 n f gsw gsp=true):
   ∀ sw ∈ gsw,vh f sw:=by
 induction gsw generalizing gsp with
 | nil => intro _ hm;cases hm
 | cons sw sws ih =>
   cases gsp with
   | nil => simp [Z30] at h
   | cons ps pss =>
     simp only [Z30,bAT,beq_iff_eq] at h
     obtain ⟨⟨⟨hv,hmk⟩,hfix⟩,hrest⟩:=h
     intro g hg;rcases List.mem_cons.1 hg with rfl | hg2
     . rw [← hmk] at hfix ⊢;exact kw f ps hv hfix
     . exact ih pss hrest g hg2
def Z123 (n:Nat) (f:BFn n) (aut:Nat->Ls (Nat × Nat × Nat × Nat)) (autp:Ls (Ls (Nat × Nat))):Bl:=
 (List.range autp.length).all fun i =>
   let ps:=autp.getD i []
   kq n ps&&(q163 n ps==aut i)&&(ym (aut i) (encTT n f)==encTT n f)
lemma q58 (n:Nat) (f:BFn n) (aut:Nat->Ls (Nat × Nat × Nat × Nat))
   (autp:Ls (Ls (Nat × Nat))) (h:Z123 n f aut autp=true) (hdef:∀ i ≥ autp.length,aut i=[]):
   ∀ i,vh f (aut i):=by
 intro i;by_cases hi:i < autp.length
 . have h1:=List.all_eq_true.1 h i (List.mem_range.2 hi)
   simp only [bAT,beq_iff_eq] at h1
   obtain ⟨⟨hv,hmk⟩,hfix⟩:=h1;rw [← hmk] at hfix ⊢;exact kw f (autp.getD i []) hv hfix
 . rw [hdef i (by omega)];exact q138 f
def w8 (n:Nat) (f:BFn n):Bl:=
 let t:=encTT n f;!(Nat.beq t 0)&&!(Nat.beq t (2 ^ (2 ^ n) - 1))
lemma ju (n:Nat) (f:BFn n) (h:w8 n f=true):
   ∃ y y':Fi n->Bl,f y≠f y':=by
 unfold w8 at h;simp only [bAT,bNT,zh] at h
 obtain ⟨hne0,hne1⟩:=h
 have hex1:∃ r < 2 ^ n,f (q1 n r)=true:=by
   by_contra hall;push Not at hall;apply hne0;apply nEQ;intro r
   rw [vr,nZT];split;exact Bool.eq_false_iff.2 (hall r ‹_›);rfl
 have hex0:∃ r < 2 ^ n,f (q1 n r)=false:=by
   by_contra hall;push Not at hall;apply hne1;apply nEQ;intro r
   rw [vr,nTB];split
   . rename_i hr;have:f (q1 n r)=true:=by cases hf:f (q1 n r);exact absurd hf (hall r hr);rfl
     simp [hr,this]
   . rename_i hr;simp [hr]
 obtain ⟨r1,_,h1⟩:=hex1;obtain ⟨r0,_,h0⟩:=hex0
 exact ⟨q1 n r1,q1 n r0,by rw [h1,h0];decide⟩
def q77 (n:Nat) (f:BFn n):Bl:=
 (List.finRange n).all fun v =>
   (List.range (2 ^ n)).any fun r => let x:=q1 n r;f (Function.update x v (!x v))!=f x
lemma q44 (n:Nat) (f:BFn n) (h:q77 n f=true):
   ∀ v:Fi n,∃ x:Fi n->Bl,f (Function.update x v (!x v))≠f x:=by
 intro v;have h1:=List.all_eq_true.1 h v (List.mem_finRange v)
 obtain ⟨r,_,hr⟩:=List.any_eq_true.1 h1;exact ⟨q1 n r,bne_iff_ne.1 hr⟩
def q147 (c:Cfg) (findFn:Nat->Ls (Nat × Nat)->Bl) (xs:Ls (Nat × Nat)) (s0:Nat):Bl:=
 findFn s0 xs||!(Nat.beq s0 0||Z33 c (Nat.sub s0 1) xs)
def Z85 (n cap:Nat) (f:BFn n) (rp:Nat) (c:Cfg) (initTags:Fi n->Nat)
   (xs xstt:Ls (Nat × Nat)) (findFn:Nat->Ls (Nat × Nat)->Bl):Bl:=
 let rows:=aR n rp c
 let xs_b:=List.ofFn fun i:Fi n => ((fun x:Fi n->Bl => x i),initTags i)
 Nat.ble cap 11&&w3 n f rp c&&w8 n f&&q77 n f &&
 ((List.finRange n).all fun i => Nat.ble (initTags i) 3) &&
 (xs==encWs rows xs_b)&&(xstt==Z21 n xs_b) &&
 ((List.range (cap+1)).all fun s0 => Nat.blt (Nat.add s0 1) n||q147 c findFn xs s0)
lemma Z131 {n cap:Nat} (f:BFn n) (rp:Nat) (c:Cfg) (initTags:Fi n->Nat)
   (xs xstt:Ls (Nat × Nat)) (NN PT:Nat->Nat) (findFn:Nat->Ls (Nat × Nat)->Bl)
   (hBase:Z85 n cap f rp c initTags xs xstt findFn=true)
   (hFind:w2 f (aR n rp c) NN
     (RgenB cap (List.ofFn fun i:Fi n => ((fun x:Fi n->Bl => x i),initTags i)) PT) findFn)
   (hBar:∀ s ≤ cap,∀ i < NN s,bar c findFn (Rgen c.all1v cap xs PT) s i=true)
   (htag:∀ v:Fi n,initTags v=0 \/
     (initTags v=1/\(∃ x y,f (Function.update x v false)≠f (Function.update y v false)) /\
       ∀ s',HCsz n (fun x => f (Function.update x v false)) s'->cap - 1<=s') \/
     (initTags v=3/\(∃ x y,f (Function.update x v false)≠f (Function.update y v false)) /\
       ∀ s',HCsz n (fun x => f (Function.update x v false)) s'->cap - 2<=s')):
   ∀ t:Nat,HCsz n f t->cap+1<=t:=by
 unfold Z85 at hBase
 simp only [bAT,Nat.ble_eq,beq_iff_eq] at hBase
 rcases hBase with ⟨⟨⟨⟨⟨⟨⟨hcap,hcfg_b⟩,hnc_b⟩,hdep_b⟩,htags_b⟩,hxs⟩,hxstt⟩,hroots⟩
 have hc:=jn n f rp c hcfg_b
 have hnc:=ju n f hnc_b
 have hdep:=q44 n f hdep_b
 set xs_b:Ls (BFn n × Nat):=List.ofFn fun i:Fi n => ((fun x:Fi n->Bl => x i),initTags i)
 have hTags_xs:Z3 xs_b:=fun p hp => by
   rw [List.mem_ofFn] at hp;obtain ⟨i,rfl⟩:=hp
   exact Eq.mp Nat.ble_eq (List.all_eq_true.1 htags_b i (List.mem_finRange i))
 have hlen_rows:=zl n rp c.shTT
 have hR:∀ s j,Rgen c.all1v cap xs PT s j=eW rp c (RgenB cap xs_b PT s j):=fun s j => by
   rw [hxs,hc.all1v_eq,← hlen_rows,q102]
 have hNoRun:=q179 hc cap hcap NN (RgenB cap xs_b PT) (Rgen c.all1v cap xs PT) hR
   (fun s j => q59 cap hTags_xs PT s j) findFn hFind hBar
 intro t hcirc;by_contra hlt;have hle:t<=cap:=by omega
 obtain ⟨s0,hs0,htr⟩:=q88 f cap initTags hnc hdep htag t hle hcirc
 have hroot:=List.all_eq_true.1 hroots s0 (List.mem_range.2 (by omega))
 simp only [bOT] at hroot
 rcases hroot with hlen_small | hchk
 . have hlt_n:s0+1 < n:=by simpa [Nat.blt_eq,v8] using hlen_small
   have htr_len:n<=s0+1:=by simpa using htr.len_le
   omega
 . unfold q147 at hchk;simp only [bOT] at hchk
   rcases hchk with hfound | hkill
   . rw [hxs] at hfound;obtain ⟨j,hj,π,hbij,hfix,hperm⟩:=hFind s0 xs_b hfound
     exact hNoRun s0 hs0 j hj (Z19.perm hperm (wp π hbij hfix htr))
   . simp only [bNT,Bool.or_eq_false_iff,zh] at hkill
     obtain ⟨hs0_nz,hinl_f⟩:=hkill
     cases s0 with
     | zero => exact hs0_nz rfl
     | succ s' =>
       rw [hxs] at hinl_f;have hinl_t:=wj hc (by omega:s'<=10) hTags_xs htr
       change Z33 c s' (eW rp c xs_b)=false at hinl_f
       rw [hinl_t] at hinl_f;cases hinl_f
lemma Z65 {n all1tt cap:Nat} (hall:all1tt=2 ^ 2 ^ n - 1)
   (xs_b:Ls (BFn n × Nat)) (xstt:Ls (Nat × Nat)) (hxs:xstt=Z21 n xs_b)
   (PT:Nat->Nat) (s j:Nat):
   Rgen all1tt cap xstt PT s j=Z21 n (RgenB cap xs_b PT s j):=by
 rw [hall,hxs];exact q150 cap xs_b PT s j
lemma Z34 {P:Nat->Nat->Bl} {cap:Nat} {NN:Nat->Nat}
   (h:(List.range (cap+1)).all (fun s => span (P s) (NN s) 0)=true):
   ∀ s ≤ cap,∀ i < NN s,P s i=true:=fun s hs i hi =>
 Z162 (P s) (NN s) 0 (List.all_eq_true.1 h s (List.mem_range.2 (by omega))) i (nZL _) (by omega)
lemma Z71 {n:Nat} (f g:BFn n) (h:Nat.beq (encTT n f) (encTT n g)=true):f=g:=
 yc (Eq.mp Nat.beq_eq h)
lemma Z109 {n cap all1tt:Nat} (f:BFn n) (rp salt:Nat) (c:Cfg) (initTags:Fi n->Nat)
   (xs xstt:Ls (Nat × Nat)) (gsw path:Ls (Ls (Nat × Nat × Nat × Nat))) (gsp:Ls (Ls (Nat × Nat)))
   (NN FL HT PT:Nat->Nat)
   (hall:all1tt=2 ^ 2 ^ n - 1)
   (hxstt:xstt=Z21 n (List.ofFn fun i:Fi n => ((fun x:Fi n->Bl => x i),initTags i)))
   (hgen:Z30 n f gsw gsp=true)
   (hsub:path.all (fun g => gsw.contains g)=true)
   (hBase:Z85 n cap f rp c initTags xs xstt
     (Z45 c.shTT salt path (Rgen all1tt cap xstt PT) NN FL HT)=true)
   (hBar:∀ s ≤ cap,∀ i < NN s,bar c (Z45 c.shTT salt path (Rgen all1tt cap xstt PT) NN FL HT) (Rgen c.all1v cap xs PT) s i=true)
   (htag:∀ v:Fi n,initTags v=0 \/
     (initTags v=1/\(∃ x y,f (Function.update x v false)≠f (Function.update y v false)) /\
       ∀ s',HCsz n (fun x => f (Function.update x v false)) s'->cap - 1<=s') \/
     (initTags v=3/\(∃ x y,f (Function.update x v false)≠f (Function.update y v false)) /\
       ∀ s',HCsz n (fun x => f (Function.update x v false)) s'->cap - 2<=s')):
   ∀ t:Nat,HCsz n f t->cap+1<=t:=by
 have hg:=ye n f gsw gsp hgen
 have hp:∀ g ∈ path,vh f g:=fun g hgp =>
   hg g (List.contains_iff_mem.1 (List.all_eq_true.1 hsub g hgp))
 exact Z131 f rp c initTags xs xstt NN PT _ hBase
   (q37 f rp c.shTT salt path hp NN FL HT _ _ (Z65 hall _ xstt hxstt PT)) hBar htag
lemma Z62 {n cap all1tt:Nat} (f:BFn n) (rp salt:Nat) (c:Cfg) (initTags:Fi n->Nat)
   (xs xstt:Ls (Nat × Nat)) (gsw:Ls (Ls (Nat × Nat × Nat × Nat))) (gsp:Ls (Ls (Nat × Nat)))
   (aut:Nat->Ls (Nat × Nat × Nat × Nat)) (autp:Ls (Ls (Nat × Nat)))
   (NN FL HT PT:Nat->Nat)
   (hall:all1tt=2 ^ 2 ^ n - 1)
   (hxstt:xstt=Z21 n (List.ofFn fun i:Fi n => ((fun x:Fi n->Bl => x i),initTags i)))
   (hgen:Z30 n f gsw gsp=true)
   (haut:Z123 n f aut autp=true)
   (hdef:∀ i ≥ autp.length,aut i=[])
   (hBase:Z85 n cap f rp c initTags xs xstt
     (Z41 c.shTT salt gsw aut (Rgen all1tt cap xstt PT) NN FL HT PT)=true)
   (hBar:∀ s ≤ cap,∀ i < NN s,bar c (Z41 c.shTT salt gsw aut (Rgen all1tt cap xstt PT) NN FL HT PT) (Rgen c.all1v cap xs PT) s i=true)
   (htag:∀ v:Fi n,initTags v=0 \/
     (initTags v=1/\(∃ x y,f (Function.update x v false)≠f (Function.update y v false)) /\
       ∀ s',HCsz n (fun x => f (Function.update x v false)) s'->cap - 1<=s') \/
     (initTags v=3/\(∃ x y,f (Function.update x v false)≠f (Function.update y v false)) /\
       ∀ s',HCsz n (fun x => f (Function.update x v false)) s'->cap - 2<=s')):
   ∀ t:Nat,HCsz n f t->cap+1<=t:=
 Z131 f rp c initTags xs xstt NN PT _ hBase
   (q55 f rp c.shTT salt gsw (ye n f gsw gsp hgen)
     aut (q58 n f aut autp haut hdef) NN FL HT PT _ _ (Z65 hall _ xstt hxstt PT)) hBar htag
structure Z40 where
 k:Nat
 E:Ls (Fi k × Fi k)
 lb:Nat
def Z36 (bs:Ls Z40):Prop:=
 ∀ b ∈ bs,∀ s:Nat,HCsz b.k (gfn [] b.E) s->b.lb<=s
def q61 {n:Nat}:Ls (Fi n)->Bl
 | [] => true
 | a::t => !t.contains a&&q61 t
lemma q83 {n:Nat} (l:Ls (Fi n)) (h:q61 l=true):l.Nodup:=by
 induction l with
 | nil => exact List.nodup_nil
 | cons a t ih =>
   simp only [q61,bAT,bNT] at h
   exact List.nodup_cons.2 ⟨by simpa [List.contains_eq_mem] using h.1,ih h.2⟩
inductive GTree (n:Nat) where
 | emp
 | base (idx:Nat) (π:Ls Nat)
 | f0 (p:Fi n) (t:GTree n)
 | f1 (p:Fi n) (t:GTree n)
 | b2 (p:Fi n) (t0 t1:GTree n)
def Z17 (bs:Ls Z40) (n:Nat)
   (A:Ls (Fi (n+1))) (E:Ls (Fi (n+1) × Fi (n+1))) (req:Nat):GTree (n+1)->Bl
 | GTree.emp => E.isEmpty&&q61 A&&Nat.ble req (A.length - 1)
 | GTree.base idx π =>
   match bs[idx]? with
   | none => false
   | some b =>
     if h: 0 < b.k then
       A.isEmpty&&Nat.ble req b.lb &&
       Z129 E b.E (fun i => ⟨π.getD i.1 0 % b.k,Nat.mod_lt _ h⟩)
     else false
 | GTree.f0 p t =>
   let A':=fix0A A p;let E':=fix0E E p
   Z83 A E p&&(!A'.isEmpty||!E'.isEmpty)&&Z17 bs n A' E' (req - 1) t
 | GTree.f1 p t =>
   let A':=fix1A A E p;let E':=fix1E A E p
   Z83 A E p&&!A.contains p&&E.all (fun e => e.1!=e.2) &&
     (!A'.isEmpty||!E'.isEmpty)&&Z17 bs n A' E' (req - 1) t
 | GTree.b2 p t0 t1 =>
   let A0:=fix0A A p;let E0:=fix0E E p
   let A1:=fix1A A E p;let E1:=fix1E A E p
   Z83 A E p&&!A.contains p&&E.all (fun e => e.1!=e.2) &&
     (!A0.isEmpty||!E0.isEmpty)&&(!A1.isEmpty||!E1.isEmpty) &&
     Z17 bs n A0 E0 (req - 2) t0&&Z17 bs n A1 E1 (req - 2) t1
lemma Z51 (bs:Ls Z40) (hbs:Z36 bs) {n:Nat}
   (t:GTree (n+1)) (A:Ls (Fi (n+1))) (E:Ls (Fi (n+1) × Fi (n+1))) (req:Nat)
   (h:Z17 bs n A E req t=true):
   ∀ s:Nat,HCsz (n+1) (gfn A E) s->req<=s:=by
 induction t generalizing A E req with
 | emp =>
   simp only [Z17,bAT,List.isEmpty_iff] at h
   rcases h with ⟨⟨rfl,hnd⟩,hle⟩
   intro s hs;have h1:=q176 A (q83 A hnd) s hs
   have h2:req<=A.length - 1:=Eq.mp Nat.ble_eq hle;omega
 | base idx π =>
   unfold Z17 at h
   cases hb:bs[idx]? with
   | none => rw [hb] at h;cases h
   | some b =>
     rw [hb] at h;dsimp only at h
     split at h
     . rename_i hk
       simp only [bAT,List.isEmpty_iff] at h
       rcases h with ⟨⟨rfl,hle⟩,hiso⟩
       have hbmem:b ∈ bs:=List.mem_of_getElem? hb
       intro s hs
       have h1:=q191 E b.E (fun i => ⟨π.getD i.1 0 % b.k,Nat.mod_lt _ hk⟩) hiso (hbs b hbmem) s hs
       have h2:req<=b.lb:=Eq.mp Nat.ble_eq hle;omega
     . cases h
 | f0 p t ih =>
   simp only [Z17,bAT] at h
   rcases h with ⟨⟨hdep,hnc⟩,hsub⟩
   intro s hs;have h1:=q190 A E p (fix0A A p) (fix0E E p) (req - 1) hdep rfl rfl hnc (ih _ _ _ hsub) s hs;omega
 | f1 p t ih =>
   simp only [Z17,bAT] at h
   rcases h with ⟨⟨⟨⟨hdep,hpA⟩,hloop⟩,hnc⟩,hsub⟩
   intro s hs;have h1:=q189 A E p (fix1A A E p) (fix1E A E p) (req - 1) hdep hpA hloop rfl rfl hnc (ih _ _ _ hsub) s hs;omega
 | b2 p t0 t1 ih0 ih1 =>
   simp only [Z17,bAT] at h
   rcases h with ⟨⟨⟨⟨⟨⟨hdep,hpA⟩,hloop⟩,hnc0⟩,hnc1⟩,hsub0⟩,hsub1⟩
   intro s hs
   have h1:=q155 A E p (fix0A A p) (fix0E E p) (fix1A A E p) (fix1E A E p) (req - 2)
     hdep hpA hloop rfl rfl rfl rfl hnc0 hnc1 (ih0 _ _ _ hsub0) (ih1 _ _ _ hsub1) s hs;omega
def Z171 (bs:Ls Z40) (n cap:Nat) (E:Ls (Fi (n+1) × Fi (n+1)))
   (initTags:Fi (n+1)->Nat) (trees:Ls (GTree (n+1))):Bl:=
 (List.finRange (n+1)).all fun v =>
   let tg:=initTags v
   let E0:=fix0E E v
   let tr:=trees.getD v.1 GTree.emp
   Nat.beq tg 0 ||
   (Nat.beq tg 1&&!E0.isEmpty&&Z17 bs n [] E0 (cap - 1) tr) ||
   (Nat.beq tg 3&&!E0.isEmpty&&Z17 bs n [] E0 (cap - 2) tr)
lemma Z66 (bs:Ls Z40) (hbs:Z36 bs) {n cap:Nat}
   (f:BFn (n+1)) (E:Ls (Fi (n+1) × Fi (n+1))) (initTags:Fi (n+1)->Nat)
   (trees:Ls (GTree (n+1)))
   (hf:Nat.beq (encTT (n+1) f) (encTT (n+1) (gfn [] E))=true)
   (h:Z171 bs n cap E initTags trees=true):
   ∀ v:Fi (n+1),initTags v=0 \/
     (initTags v=1/\(∃ x y,f (Function.update x v false)≠f (Function.update y v false)) /\
       ∀ s',HCsz (n+1) (fun x => f (Function.update x v false)) s'->cap - 1<=s') \/
     (initTags v=3/\(∃ x y,f (Function.update x v false)≠f (Function.update y v false)) /\
       ∀ s',HCsz (n+1) (fun x => f (Function.update x v false)) s'->cap - 2<=s'):=by
 have hfeq:f=gfn [] E:=Z71 _ _ hf
 intro v
 have hv:=List.all_eq_true.1 h v (List.mem_finRange v)
 simp only [bOT,bAT] at hv
 rcases hv with (h0 | ⟨⟨h1,hnc⟩,htr⟩) | ⟨⟨h3,hnc⟩,htr⟩
 . exact Or.inl (Eq.mp Nat.beq_eq h0)
 . refine Or.inr (Or.inl ⟨Eq.mp Nat.beq_eq h1,?_,?_⟩)
   . have hres:(fun x => f (Function.update x v false))=gfn [] (fix0E E v):=by
       rw [hfeq];exact zo [] E v
     obtain ⟨x,y,hxy⟩:=q99 [] (fix0E E v) (by simp [hnc])
     exact ⟨x,y,by simpa [congrFun hres] using hxy⟩
   . intro s' hs'
     have hres:(fun x => f (Function.update x v false))=gfn [] (fix0E E v):=by
       rw [hfeq];exact zo [] E v
     rw [hres] at hs';exact Z51 bs hbs _ [] (fix0E E v) (cap - 1) htr s' hs'
 . refine Or.inr (Or.inr ⟨Eq.mp Nat.beq_eq h3,?_,?_⟩)
   . have hres:(fun x => f (Function.update x v false))=gfn [] (fix0E E v):=by
       rw [hfeq];exact zo [] E v
     obtain ⟨x,y,hxy⟩:=q99 [] (fix0E E v) (by simp [hnc])
     exact ⟨x,y,by simpa [congrFun hres] using hxy⟩
   . intro s' hs'
     have hres:(fun x => f (Function.update x v false))=gfn [] (fix0E E v):=by
       rw [hfeq];exact zo [] E v
     rw [hres] at hs';exact Z51 bs hbs _ [] (fix0E E v) (cap - 2) htr s' hs'
lemma Z44 (b:Z40) (bs:Ls Z40)
   (hb:∀ s:Nat,HCsz b.k (gfn [] b.E) s->b.lb<=s)
   (hbs:Z36 bs):Z36 (b::bs):=fun x hx => by
 rcases List.mem_cons.1 hx with rfl | hx2;exact hb;exact hbs x hx2
lemma Z105 {k lb:Nat} (f:BFn k) (E:Ls (Fi k × Fi k))
   (hf:Nat.beq (encTT k f) (encTT k (gfn [] E))=true)
   (h:∀ s:Nat,HCsz k f s->lb<=s):
   ∀ s:Nat,HCsz k (gfn [] E) s->lb<=s:=by
 rw [← Z71 _ _ hf];exact h
def a1t3:=0xff
def a1t5:=0xffffffff
def a1t6:=0xffffffffffffffff
def a1t7:=0xffffffffffffffffffffffffffffffff
def tv0:=0xaaaaaaaaaaaaaaaa
def tv1:=0xcccccccccccccccc
def tv2:=0xf0f0f0f0f0f0f0f0
def tv3:=0xff00ff00ff00ff00
def tv4:=0xffff0000ffff0000
def tv5:=0xffffffff00000000
def tv6:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def tv7:=0xcccccccccccccccccccccccccccccccc
def tv8:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def tv9:=0xff00ff00ff00ff00ff00ff00ff00ff00
def tv10:=0xffff0000ffff0000ffff0000ffff0000
def tv11:=0xffffffff00000000ffffffff00000000
def tv12:=0xffffffffffffffff0000000000000000
def sw0:Nat×Nat×Nat×Nat:=(2,0x30,0xc,0xc3)
def sw1:Nat×Nat×Nat×Nat:=(1,0x44,0x22,0x99)
def sw2:Nat×Nat×Nat×Nat:=(4,0xf000f00,0xf000f0,0xf00ff00f)
def sw3:Nat×Nat×Nat×Nat:=(14,0x33330000,0xcccc,0xcccc3333)
def sw4:Nat×Nat×Nat×Nat:=(12,0xf0f0000,0xf0f0,0xf0f00f0f)
def sw6:Nat×Nat×Nat×Nat:=(8,0xff0000,0xff00,0xff0000ff)
def sw7:Nat×Nat×Nat×Nat:=(2,0x30303030,0xc0c0c0c,0xc3c3c3c3)
def sw8:Nat×Nat×Nat×Nat:=(6,0x33003300,0xcc00cc,0xcc33cc33)
def sw9:Nat×Nat×Nat×Nat:=(16,0xffff00000000,0xffff0000,0xffff00000000ffff)
def sw10:Nat×Nat×Nat×Nat:=(2,0x3030303030303030,0xc0c0c0c0c0c0c0c,0xc3c3c3c3c3c3c3c3)
def sw13:Nat×Nat×Nat×Nat:=(28,0xf0f0f0f00000000,0xf0f0f0f0,0xf0f0f0f00f0f0f0f)
def sw14:Nat×Nat×Nat×Nat:=(7,0x5500550055005500,0xaa00aa00aa00aa,0xaa55aa55aa55aa55)
def sw16:Nat×Nat×Nat×Nat:=(14,0x3333000033330000,0xcccc0000cccc,0xcccc3333cccc3333)
def sw17:Nat×Nat×Nat×Nat:=(12,0xf0f00000f0f0000,0xf0f00000f0f0,0xf0f00f0ff0f00f0f)
def sw21:Nat×Nat×Nat×Nat:=(30,0x3333333300000000,0xcccccccc,0xcccccccc33333333)
def sw23:Nat×Nat×Nat×Nat:=(32,0xffffffff0000000000000000,0xffffffff00000000,0xffffffff0000000000000000ffffffff)
def sw24:Nat×Nat×Nat×Nat:=(8,0xff000000ff000000ff000000ff0000,0xff000000ff000000ff000000ff00,0xff0000ffff0000ffff0000ffff0000ff)
def sw26:Nat×Nat×Nat×Nat:=(16,0xffff000000000000ffff00000000,0xffff000000000000ffff0000,0xffff00000000ffffffff00000000ffff)
def sw28:Nat×Nat×Nat×Nat:=(1,0x44444444444444444444444444444444,0x22222222222222222222222222222222,0x99999999999999999999999999999999)
def sw29:Nat×Nat×Nat×Nat:=(56,0xff00ff00ff00ff0000000000000000,0xff00ff00ff00ff00,0xff00ff00ff00ff0000ff00ff00ff00ff)
def sw32:Nat×Nat×Nat×Nat:=(48,0xffff0000ffff0000000000000000,0xffff0000ffff0000,0xffff0000ffff00000000ffff0000ffff)
def sw39:Nat×Nat×Nat×Nat:=(24,0xff00ff0000000000ff00ff00000000,0xff00ff0000000000ff00ff00,0xff00ff0000ff00ffff00ff0000ff00ff)
def mk0:=0x9e3779b97f4a7c15f39cc0605cedc835
def mk1:=0x3fffffffff
def mk2:=0x1ff
def mk3:=0x3f
def mk4:=0x1
def mk5:=0x1d
def mk6:=0x20
def mk7:=0x2
def mk9:=0x3ffffffffffff
def mk14:=0x1715609f7c746c6dc20fc1e1d0a4e909
def mk15:=0xfffffffffffffffffffffffffffffffffffffffffffff
def mk16:=0xfffffffff
def mk17:=0x41041041
def mk18:=0x75d75d75d
def mk19:=0x820820820
def mk20:=0x41
def mk21:=0x82
def mk22:=0x75d
def mk23:=0x820
def mk25:=0xffffffffffffffffff
def mk31:=0x3fffffffffffffffffff
def mk33:=0x3fffffffffffffffffffffffff
def mk36:=0x1041
def mk37:=0x2082
def mk38:=0x1d75d
def mk39:=0x20820
def mk40:=0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def mk41:=0x41041041041041041
def mk42:=0x75d75d75d75d75d75d
def mk43:=0x820820820820820820
def mk79:=0x82082082
def mk87:=0x1041041041041041041
def mk88:=0x1d75d75d75d75d75d75d
def mk89:=0x20820820820820820820
def mk93:=0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def mk94:=0x3ffffffffffffffffffffffffffffffffffffff
def E0:Ls (Fi 3×Fi 3):=[(0,1),(0,2),(1,2)]
abbrev f0:=gfn [] E0
def r0:=0x101081828304042060a0c1850c18286061418404041010804202
def x0:=[(0x2a934f2e54,0),(0x332596daa1,0),(0x3c0e39f50a,0)]
def xt0:=[(0xaa,0),(0xcc,0),(0xf0,0)]
def c0:Cfg:=⟨9,18,24,30,mk1,0x3a071ffe00,mk2,mk3,mk4,mk5,mk6,mk4,mk7,mk5,mk6⟩
def N0:Nat->Nat
 | 3=>1
 | _=>0
def L0:Nat->Nat
 | 3=>0
 | _=>0
def H0:Nat->Nat
 | 3=>0x790df1
 | _=>0
def P0:Nat->Nat
 | 3=>0x0
 | _=>0
def g0_0:=[sw0]
def g0_1:=[sw1]
def gs0:=[g0_0,g0_1]
def pa0:=[g0_0,g0_1,g0_0,g0_1,g0_0]
lemma b0_ok:(List.range 4).all (fun s=>span ((bar c0 (Z45 c0.shTT mk0 pa0 (Rgen a1t3 3 xt0 P0) N0 L0 H0) (Rgen c0.all1v 3 x0 P0)) s) (N0 s) 0)=true:=by decide +kernel
lemma lb0:∀ t,HCsz 3 f0 t->4<=t:=Z109 f0 r0 mk0 c0 (fun _=>0) x0 xt0 gs0 pa0 [[(1,2)],[(0,1)]] N0 L0 H0 P0 rfl (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (Z34 b0_ok) (fun _=>Or.inl rfl)
def E2:Ls (Fi 5×Fi 5):=[(0,1),(0,2),(0,3),(0,4),(1,2),(3,4)]
abbrev f2:=gfn [] E2
def r2:=0x8041060614808024449818045060614201244430520200911260202021418624045180644501246088930188890a0cc06222428330188890a0cc0622242833018e1a3044e1a3024b0e0c14b0e0c0ca9322345890a0ca142850a142448912244860c183060c142850a14280811828401284880124281012830201284880c1420202
def x2:=[(0xaaaaaaaa4ce4d538e4d33cf3cf04447fc000003111100,0),(0xcccccccc38038a013aa8451451513bd240fc0fc44e049,0),(0xf0f0f0f0940963025000492492623fa4bf03f00880e92,0),(0xff00ff00013a004c0325924924bbd1070003ffce0441c,0),(0xffff000002500c94094ea28a28bfa2383ffc0000e88e0,0)]
def xt2:=[(0xaaaaaaaa,0),(0xcccccccc,0),(0xf0f0f0f0,0),(0xff00ff00,0),(0xffff0000,0)]
def c2:Cfg:=⟨50,100,136,148,mk15,0xffeaeae81c71c71c71c7ffffffffffffc000000000000,mk9,mk16,mk17,mk18,mk19,mk20,mk21,mk22,mk23⟩
def N2:Nat->Nat
 | 5=>3
 | 6=>10
 | 7=>1
 | _=>0
def L2:Nat->Nat
 | 5=>2
 | 6=>4
 | 7=>0
 | _=>0
def H2:Nat->Nat
 | 5=>0xbb49cd5b9db55b9db4
 | 6=>0xfb774bef6629cd7f96cb72d6ad30b16e3b0069d9355b9db43cfc9803e857
 | 7=>0x5b9db4
 | _=>0
def P2:Nat->Nat
 | 5=>0x43900000c3500000000
 | 6=>0x48008000040000000100000024008000030000002800000034000000000000003800000044
 | 7=>0x0
 | _=>0
def gs2:=[[sw6],[sw7],[sw4,sw8]]
def au2:Nat->Ls (Nat×Nat×Nat×Nat)
 | 0=>[]
 | 1=>[sw2,sw3]
 | _=>[]
def ap2:Ls (Ls (Nat×Nat)):=[[],[(2,3),(1,4)]]
lemma b2_ok:(List.range 8).all (fun s=>span ((bar c2 (Z41 c2.shTT mk14 gs2 au2 (Rgen a1t5 7 xt2 P2) N2 L2 H2 P2) (Rgen c2.all1v 7 x2 P2)) s) (N2 s) 0)=true:=by decide +kernel
lemma lb2:∀ t,HCsz 5 f2 t->8<=t:=Z62 f2 r2 mk14 c2 (fun _=>0) x2 xt2 gs2 [[(3,4)],[(1,2)],[(2,4),(1,3)]] au2 ap2 N2 L2 H2 P2 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun i hi=>by rcases Nat.exists_eq_add_of_le (show 2<=i from hi) with ⟨k,rfl⟩;rw [nAC];rfl) (by decide +kernel) (Z34 b2_ok) (fun _=>Or.inl rfl)
def bsT1: Ls Z40:= [⟨3,E0,4⟩]
lemma hT1: Z36 bsT1:= Z44 _ _ lb0 (fun _ h => by cases h)
def E7:Ls (Fi 6×Fi 6):=[(0,1),(0,2),(0,3),(1,2),(3,4),(3,5),(4,5)]
def f7:BFn 6:=fun x => (x 0&&x 1)||(x 0&&x 2)||(x 0&&x 3)||(x 1&&x 2)||(x 3&&x 4)||(x 3&&x 5)||(x 4&&x 5)
def r7:=0x10108182830808085061890a44c951a2208a060a0d201441818514046060a0c60114181852228918062490128182832421130506100820c0c280808085061908a44a01892804906061501010a0c3060a0c0612141b050603090a0d828301848506c14180c2428360a0c0612141b050603090a0d828301848506c14180c2428368c98b058a943464c581c346162a52a0e1a32604a64a58a8e0c153232c4c706069519526345890a0d22448912244889122448912242850a142850942850a142850912244891224448912244891183060c183060a142850a1428a12224060a1091121403050848890a02848890028909222281014884a1118100a4445090c1420202
def x7:=[(0x2aaaaaaaaaaaaaaa933808d34d38d30003a34c00e1c3870e1c38720408aa54ffc000fe0007f000081022a95200,0),(0x3333333333333333254ff54e94e6a5a004da380122448912244894489115bfaa407f0003f8001fd122445600a9,3),(0x3c3c3c3c3c3c3c3c0e9403a53a500e000940940142850a142850a891221feb54bf8001fc000fe022448800ad52,3),(0x3fc03fc03fc03fc000013000a285404d301500e68d1a3468d1a340e1ffe1020700000000000fffc3870004081c,0),(0x3fffc0003fffc00000025a00000b2894e000a13a142850a142850f1fc3c60c18000001fffff0003c000f183060,3),(0x3fffffffc00000000000e0280000003a502c025c183060c183060ffe3c1830603ffffe000000000078f060c180,3)]
def xt7:=[(tv0,0),(tv1,3),(tv2,3),(tv3,0),(tv4,3),(tv5,3)]
def c7:Cfg:=⟨102,204,276,294,mk40,0x3ffffffa3ffa3aba071c71c71c71c71c71c71c7fffffffffffffffffffffffffc0000000000000000000000000,mk33,mk25,mk41,mk42,mk43,mk36,mk37,mk38,mk39⟩
def N7:Nat->Nat
 | 5=>2
 | 6=>8
 | 7=>29
 | 8=>10
 | 9=>1
 | _=>0
def L7:Nat->Nat
 | 5=>1
 | 6=>3
 | 7=>5
 | 8=>4
 | 9=>0
 | _=>0
def H7:Nat->Nat
 | 5=>0xdb6fbcb59fba
 | 6=>0xff4208b8920aa522bf75dad66127d83e4ab5329e30073865
 | 7=>0xf6a0f1cdee20cc92b8cb3eaabe18aeb8920aabab409e48b08bb10987d58b7fd1897e822678ec1b73bbc36127d854ce3551601750a3d94acccc477f9a42f4983e088739321e2aff512322a72181e91a87070e618f0260cc
 | 8=>0xf6a0f1be18ae9f3eed73bbc36127d842f49840121b2181e91a870713d354
 | 9=>0x6127d8
 | _=>0
def P7:Nat->Nat
 | 5=>0x1c3d01000839
 | 6=>0x1801c4a01000c3900002c3d0080542d000000000000043d0080489900805441
 | 7=>0x145c00800c7a000000720080105601001403010008390000107200801042000010520180104a00801876008018a20100083b008014540000000000801c720000243e000008010200184a01001001000014240180103d0000003e0000083a010024a20000144000801401010010620080189a
 | 8=>0x5c01000003008000020080005400000000000000240000003c000000400080000100000034
 | 9=>0x0
 | _=>0
def tg7:Fi 6->Nat | 0=>0 | 1=>3 | 2=>3 | 3=>0 | 4=>3 | 5=>3
def gs7:=[[sw9],[sw10],[sw13,sw16,sw14]]
def au7:Nat->Ls (Nat×Nat×Nat×Nat)
 | 0=>[]
 | 1=>[sw13,sw16,sw14]
 | 2=>[sw17,sw21,sw14]
 | 3=>[sw10]
 | 4=>[sw9]
 | _=>[]
def ap7:Ls (Ls (Nat×Nat)):=[[],[(2,5),(1,4),(0,3)],[(2,4),(1,5),(0,3)],[(1,2)],[(4,5)]]
lemma b7_ok:(List.range 10).all (fun s=>span ((bar c7 (Z41 c7.shTT mk0 gs7 au7 (Rgen a1t6 9 xt7 P7) N7 L7 H7 P7) (Rgen c7.all1v 9 x7 P7)) s) (N7 s) 0)=true:=by decide +kernel
lemma lb7:∀ t,HCsz 6 f7 t->10<=t:=Z62 f7 r7 mk0 c7 tg7 x7 xt7 gs7 [[(4,5)],[(1,2)],[(2,5),(1,4),(0,3)]] au7 ap7 N7 L7 H7 P7 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun i hi=>by rcases Nat.exists_eq_add_of_le (show 5<=i from hi) with ⟨k,rfl⟩;rw [nAC];rfl) (by decide +kernel) (Z34 b7_ok) (Z66 bsT1 hT1 f7 E7 tg7 [.emp,.b2 2 (.f0 0 (.base 0 [0,0,0,0,1,2])) (.f0 0 (.base 0 [0,0,0,0,1,2])),.b2 1 (.f0 0 (.base 0 [0,0,0,0,1,2])) (.f0 0 (.base 0 [0,0,0,0,1,2])),.emp,.b2 5 (.f0 3 (.base 0 [0,1,2])) (.f0 3 (.base 0 [0,1,2])),.b2 4 (.f0 3 (.base 0 [0,1,2])) (.f0 3 (.base 0 [0,1,2]))] (by decide +kernel) (by decide))
def bsT2: Ls Z40:= [⟨6,E7,10⟩,⟨5,E2,8⟩]
lemma hT2: Z36 bsT2:= Z44 _ _ (Z105 f7 E7 (by decide +kernel) lb7) (Z44 _ _ lb2 (fun _ h => by cases h))
def E17:Ls (Fi 7×Fi 7):=[(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(1,6),(3,4),(5,6)]
def f17:BFn 7:=fun x => (x 0&&x 1)||(x 0&&x 2)||(x 0&&x 3)||(x 0&&x 4)||(x 1&&x 2)||(x 1&&x 5)||(x 1&&x 6)||(x 3&&x 4)||(x 5&&x 6)
def r17:=0x4012060889608543852c420114385850808085061a020050916060a10b152e0a012444305420a0e006892024214186240451812464025181142500a4608489801506049182090e007088080244498880a08506194216060889808014245806011424305c0621220c444850780c4244188890a0f018848831112141e031091062224283c0621220c444850780c4244188890a0f018848831112141e031091062224283e9c3668c987052950ba70d9a3261c0c9522b9628bc70c4e1a3046e5892f1c293868c098a94b0e0c16b529d2a34384d992e54991a22c38303ab466c98ad58ad5294a9322345890a0ea54a952a54a952a4c993264c993264c83060c183060c182d1a3468d1a3468d162c58b162c58b162142850a142850a124489122448912242850a142850a1429a3058a12214048502a9426488906012140a64882b14211828401a9420b46084a1220060a12428101a942648890603460b14244280a0c0806a50992223460b1424284880c1420202
def x17:=[(0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa934d3380395a8e4c0013a8e3930150783c1e0f0783c1e0f0401024491c41021ffffc0000ff80001ff0000010040912471040840000,0),(0x333333333333333333333333333333330000e4ce00a4d3a134c04c04c038a389c4e271389c4e27101c07010043bffff001240000000000000ffffc0701c04010e000000049,0),(0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c00025940023025000000000940023090482412090482412a82a092248fea54ead64bffff007fffe0000002a0a82489200a953ab592,1),(0x3fc03fc03fc03fc03fc03fc03fc03fc02538e0004c00003a8a0e01302502c422110884422110884308c2dbbff10c1843187001ff00003fe00007fcc230b6e000430610c61c,3),(0x3fffc0003fffc0003fffc0003fffc0000e94000096c00094002502500e000442211088442211088c1304fff6e230608c6383fe00007fc0000ff80304c1000db88c182318e0,3),(0x3fffffffc00000003fffffffc000000000fc0013fc096800e9683000384c0904824120904824120fe3ff1c0704007f007c000000007ffffff00003f8000701c1001fc01f00,3),(0x3fffffffffffffffc00000000000000000000025000300025380940a00940a05028140a05028140ffff8e038083f800f8003ffffff80000000000000fe380e020fe003e000,3)]
def xt17:=[(tv6,0),(tv7,0),(tv8,1),(tv9,3),(tv10,3),(tv11,3),(tv12,3)]
def c17:Cfg:=⟨154,308,386,422,mk93,0x3ffffffffffbbbbb3ffbbbbb3ffababa071c71c71c71c71c71c71c71c71c7ffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000000,mk94,mk31,mk87,mk88,mk89,mk17,mk79,mk18,mk19⟩
def N17:Nat->Nat
 | 6=>1
 | 7=>22
 | 8=>150
 | 9=>118
 | 10=>10
 | 11=>1
 | _=>0
def L17:Nat->Nat
 | 6=>0
 | 7=>5
 | 8=>8
 | 9=>7
 | 10=>4
 | 11=>0
 | _=>0
def H17:Nat->Nat
 | 6=>0xfe6ca4
 | 7=>0xf34f09ede643e13e8fdf7df8c6c8f4b90e4aa7c723a3af8a95cbd78ede908d6e9a78d09c4c000449c339460eb043fea32825b0212d581b1b5c1192700e70ff009426
 | 8=>0xff1cdffe5ad8fdda50f8f832f76961f6db80efdc38ed8c62ed1f81e9adc8e5ed05e4bc5ee485b3de75c9dd8aa1dd3b9cd3fa0ad217d8d06dabd01d73ceee53cde00ecd16a4cb3bb7cad2a5ca8e1cc94d9fc62ca7c5eb99c468b2c425e5c21e8dbfb62bbdc0bbb90e4aaeec42ae0d81a73515a66d49a60e0aa5db2da464a1a1a59da13d3ca0d225a0618f9d8cab9ad392960f4f960a2995dc63951bd695044f94bfc393333091c53e8f7ea78e2c048d6e9a88728e863af9856c498101928062ef8033177f62c97f4aa07ed93d7ea8117bf56a7b40c977d0d376e33574f56771bbe4710f1b70d5346ec5b56d50d16b76f0671fe066f3c1645cf4644a2f635bdc6117626005445d6aa45cbc285c337d5acc585990815822c557820156368355b25a5426405338374fe19f4c31494965c1477739460eb0419255418c553e712b3d86033d29ba3c88d83a99223a806b3a2c403941183840ba383829367f633678f735a826343deb3417eb339d5c31c4983177a82f14662eac422e62642bf052259aca24042822f0a42155df1de9dc1d804219dc481941d6189e4d16ec9215110c11927010a41d10810c0cc5150bc6090bb2060834e804d059044ecd019bdb01569c00cd0f
 | 9=>0xf47c21f30b62f0d9d1ef9260ed8c62eb30b0eaa960e8ff1fe8c1e8e6d02ed89e43d68772d23d62d217d8d074fdd05282cfe8e8cde954cde00eca8e1cc6e577c648dfc62ca7c3fb16c2e8e4c21e8dc09ce2c083a6bf9f22b9f0abb90e4ab69706b42f5dac7d2baafdaaaa1283a6de49a26195a1f7fb9d2137962caf960a2991c53e9128ea9113698fe1798f7ea78e56598c90e98af8798a765b894e3888728e85088f8105457ed93d7dceb77cf6c278ed5c76ad4e730588728c7b71bbe470a19b7038016dcf0a69a7b4686e05648140644a2f637534607df660145c5fe91054268a4cb3774aa4604872cf45149b43eab6428aa03e712b3e608b3d86033d29ba3840ba367f633678f7339d5c32d8f032b48a32199c31c4983087852c2c282c0ccc281c76259aca1de9dc1d80421d45db19a192197e9e18e46614abf213e0441354a111927010a41d1082100e5fa30d4d85068f3004d0590330fc02467001569c00cd0f
 | 10=>0xc62ca7c3fb16c09ce2960a29644a2f54268a3e712b1de9dc1d8042119270
 | 11=>0x119270
 | _=>0
def P17:Nat->Nat
 | 6=>0x801826
 | 7=>0x2808871020080cd010234250001c43d00804041010190510101bc2d0080a04900006c5100008c3e0081744100816c3a01016c260080bc420081742d0080bc3101006c71010170590300d061000000000100244900817c59
 | 8=>0x807cc901015c2401015c0101807c01018080320000049a0080dc010100900100819c6103018c7202815c840300743e0080002d03015c5c020088a30000dc73000084320000ac0100001801000070990300742e0100904a0101487900014875008168560081782e0180dc9b010028070081909a0380007a0081983d0080903e0080a0510301346a010130510000dc510300fc610000543d010078d200813801008104ca0080e43d008114a50101b89d00807ccb0001003d0101c03d00807c5101007029000028280281046a0301749d02807c730080887b00811c5a0001303b0080907a008010a200811c410000909a00807c2b0100380b0080849a0080e8560100f82d0000dc530101c43e010048d2010110cd0301049d0000345103018c7a0200cc3e0000182800016c3e0000203d00015c2800005c3d0080d03d0100a0710081889a0280f4a2020104a200802801010128cd010150070081b43900000c3d008104560300048a00005057008000ca00006056010070a5010104010001902e0300f47a0300fc9d0001ac5100013c3d0300742d0200785a00811c2d00818836010108750000283c010130530081782a00807c5300019c3d00009c3d0000184401012c5b0081789a0300244a00804c3e01804c820300248c0001389a01000401030090820000483e00018c3e0100c8290000505203009429010080cd0001300100018c3d0001b03d00014859008028740000288c0300dc2b0001702e018080010180789a0281d429000000000300907501011c2f0000dc710101b451010190320300f8d200804cd20101b4990000008a0000ac520080aca2
 | 9=>0x200040202802484008020ac0080202c01000c010100245c0080209c0080205c0080203600000cc4000010380080143c008020640000100100000c7c008020a4008020bc0000205201000c4a0080202e00800874008008f401000007008000020000185c00800c3e0000006c00801c010080084000801404010018510000043c0080146c0000140300000c3c0000180200802032008018a4000018bc00000c7203000c77000000280000183b0080147c00001c400080142400800c7a00000cfc00800c40008014740080083c0080205a00000c9a00000c8c0000105c010004d2000018520080203000001037008008ca008020fc0080144400001c3e008020a20080148c008008c40200040101800802008008d40080000100000cb4008010a4000010bc000004400000002400000ca40100243800802038000018940000105400801c020000003c00802409010018530080202a0080209a0080083e0180088203000c8201000c020200240b00000c9c0000043e00001c9a0000088c00801c56000004fc00001801008000740000008c008014280000200601800801010014070000100200802094008014c40000000003000c7500001cfc0180140b0000183900802034008008d2000010940000185400001052008010a2
 | 10=>0x1000007008000020000006c0000002800800001000000240000003c008000740000008c00000000
 | 11=>0x0
 | _=>0
def tg17:Fi 7->Nat | 0=>0 | 1=>0 | 2=>1 | 3=>3 | 4=>3 | 5=>3 | 6=>3
def gs17:=[[sw23],[sw24],[sw32,sw39,sw28]]
def au17:Nat->Ls (Nat×Nat×Nat×Nat)
 | 0=>[]
 | 1=>[sw32,sw39,sw28]
 | 2=>[sw26,sw29,sw28]
 | 3=>[sw23]
 | 4=>[sw23,sw24]
 | 5=>[sw23,sw26,sw29,sw28]
 | 6=>[sw24]
 | 7=>[sw23,sw32,sw39,sw28]
 | _=>[]
def ap17:Ls (Ls (Nat×Nat)):=[[],[(4,6),(3,5),(0,1)],[(4,5),(3,6),(0,1)],[(5,6)],[(5,6),(3,4)],[(5,6),(4,5),(3,6),(0,1)],[(3,4)],[(5,6),(4,6),(3,5),(0,1)]]
lemma Z206:(List.range 12).all (fun s=>span ((bar c17 (Z41 c17.shTT mk0 gs17 au17 (Rgen a1t7 11 xt17 P17) N17 L17 H17 P17) (Rgen c17.all1v 11 x17 P17)) s) (N17 s) 0)=true:=by decide +kernel
lemma lb17:∀ t,HCsz 7 f17 t->12<=t:=Z62 f17 r17 mk0 c17 tg17 x17 xt17 gs17 [[(5,6)],[(3,4)],[(4,6),(3,5),(0,1)]] au17 ap17 N17 L17 H17 P17 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun i hi=>by rcases Nat.exists_eq_add_of_le (show 8<=i from hi) with ⟨k,rfl⟩;rw [nAC];rfl) (by decide +kernel) (Z34 Z206) (Z66 bsT2 hT2 f17 E17 tg17 [.emp,.emp,.base 0 [0,3,0,1,2,4,5],.f0 4 (.base 1 [1,0,2,0,0,3,4]),.f0 3 (.base 1 [1,0,2,0,0,3,4]),.f0 6 (.base 1 [0,1,2,3,4]),.f0 5 (.base 1 [0,1,2,3,4])] (by decide +kernel) (by decide))

end Base
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_136646.Maj.Helpers
open PEqualNP.Outside.L_meta_136646.Maj.Helpers.Readers

def base (x: Fi 10 → Bl): Bl:=
  (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) ||
  (x 1 && x 2) || (x 1 && x 5) || (x 1 && x 6) || (x 3 && x 4) || (x 5 && x 6) || (x 1 && x 7)
def Z102 (x: Fi 10 → Bl): Bl:= base x || (x 7 && (x 8 || x 9)) || (x 8 && x 9)
def Z76: Finset (Fi 10):= {8,9}
lemma Z143 (x: Fi 10 → Bl): base (Z103 Z76 x) = base x:= by
  simp [base,Z103,Z76]
lemma Z48 (x: Fi 10 → Bl) (b: Bl): base (Function.update x 8 b) = base x:= by
  simp [base,Function.update_apply]
lemma Z49 (x: Fi 10 → Bl) (b: Bl): base (Function.update x 9 b) = base x:= by
  simp [base,Function.update_apply]
lemma Z145: Z56 Z102 Z76:= by
  classical
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro y hy b
    simp [Z76] at hy
    rcases hy with rfl | rfl <;> cases b
    all_goals refine ⟨fun _ => false,fun i => decide (i = 0 ∨ i = 1),?_⟩
    all_goals simp [Z102,base,Function.update_apply]
  · intro y hy z hz hne
    simp [Z76] at hy hz
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
    · exact (hne rfl).elim
    · rintro ⟨a,b,h⟩
      have h0:= h (fun _ => false)
      have h1:= h (fun i => decide (i = 7))
      cases a <;> cases b <;> simp [Z102,base,set2,Function.update_apply] at h0 h1
    · rintro ⟨a,b,h⟩
      have h0:= h (fun _ => false)
      have h1:= h (fun i => decide (i = 7))
      cases a <;> cases b <;> simp [Z102,base,set2,Function.update_apply] at h0 h1
    · exact (hne rfl).elim
  · intro y hy x hx
    have hg: base x = false:= by
      have hz: base (Z103 Z76 x) = false:= by simpa [Z102,Z103,Z76] using hx
      exact (Z143 x).symm.trans hz
    simp [Z76] at hy
    rcases hy with rfl | rfl
    · let x':= Function.update (Function.update x 8 false) 9 (!x 7)
      refine ⟨x',?_,?_,?_,?_⟩
      · intro i hi
        simp [Z76] at hi
        simp [x',Function.update_of_ne hi.1,Function.update_of_ne hi.2]
      · simp [x']
      · simp [Z102,Z48,Z49,x',hg]
      · cases h5: x 7 <;> simp [Z102,Z48,Z49,x',hg,h5]
    · let x':= Function.update (Function.update x 9 false) 8 (!x 7)
      refine ⟨x',?_,?_,?_,?_⟩
      · intro i hi
        simp [Z76] at hi
        simp [x',Function.update_of_ne hi.1,Function.update_of_ne hi.2]
      · simp [x']
      · simp [Z102,Z48,Z49,x',hg]
      · cases h5: x 7 <;> simp [Z102,Z48,Z49,x',hg,h5]
  · intro x hx
    have hg: base x = true:= by
      have hz: base (Z103 Z76 x) = true:= by simpa [Z102,Z103,Z76] using hx
      exact (Z143 x).symm.trans hz
    simp [Z102,hg]
  · decide
end Maj.EdgeFn

open PEqualNP.MetaComplexity

def Z60 (x: Fi 9 → Bl): Bl:=
  Base.f17 (fun i: Fi 7 => x (Fin.castAdd 2 i)) || (x 7 && (x 1 || x 8))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem Z161 (y: Fi 10) (hy: y = 8 ∨ y = 9) (s: ℕ)
    (h: HCsz 10 (fun x => Maj.EdgeFn.Z102 (Function.update x y false)) s): 15 ≤ s:= by
  let π: Fi 10 → Fi 9:= if y = 8 then ![0,1,2,3,4,5,6,7,0,8] else ![0,1,2,3,4,5,6,7,8,0]
  have hh:= Base.yn π _ s h
  have he: (fun x: Fi 9 → Bl => Maj.EdgeFn.Z102 (Function.update (x ∘ π) y false)) = Z60:= by
    rcases hy with rfl | rfl <;> funext x <;> revert x <;> decide +kernel
  rw [he] at hh
  have hd: ∃ x: Fi 9 → Bl,Z60 (Function.update x 8 (Bool.not (x 8))) ≠ Z60 x:=
    ⟨fun i => decide (i = 7),by decide +kernel⟩
  have hn (b: Bl): ∃ x x': Fi 9 → Bl,
      Z60 (Function.update x 8 b) ≠ Z60 (Function.update x' 8 b):= by
    cases b <;> exact ⟨fun _ => false,fun i => decide (i = 0 ∨ i = 1),by decide +kernel⟩
  obtain ⟨b,s1,hs1,hh1⟩:= Base.q141 8 Z60 8 s hd hn hh
  let f1:= fun x: Fi 9 → Bl => Z60 (Function.update x 8 b)
  have hd1: ∃ x: Fi 9 → Bl,f1 (Function.update x 7 (Bool.not (x 7))) ≠ f1 x:= by
    cases b <;> exact ⟨fun i => decide (i = 1),by decide +kernel⟩
  have hn1: ∃ x x': Fi 9 → Bl,
      f1 (Function.update x 7 false) ≠ f1 (Function.update x' 7 false):= by
    cases b <;> exact ⟨fun _ => false,fun i => decide (i = 0 ∨ i = 1),by decide +kernel⟩
  obtain ⟨s2,hs2,hh2⟩:= Base.q70 8 f1 7 false s1 hd1 hn1 hh1
  let ρ: Fi 9 → Fi 7:= ![0,1,2,3,4,5,6,0,0]
  have hh3:= Base.yn ρ _ s2 hh2
  have he': (fun x: Fi 7 → Bl => f1 (Function.update (x ∘ ρ) 7 false)) = Base.f17:= by
    cases b <;> funext x <;> revert x <;> decide +kernel
  rw [he'] at hh3
  have hl:= Base.lb17 s2 hh3
  omega

def Z78 (z: Fi 10) (x: Fi 10 → Bl): Bl:=
  Base.f17 (fun i: Fi 7 => x (Fin.castAdd 3 i)) || x 7 || x z

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem Z92 (z: Fi 10) (hz: z = 8 ∨ z = 9) (s: ℕ)
    (h: HCsz 10 (Z78 z) s): 14 ≤ s:= by
  have hd1: ∃ x: Fi 10 → Bl,Z78 z (Function.update x 7 (Bool.not (x 7))) ≠ Z78 z x:= by
    rcases hz with rfl | rfl <;> exact ⟨fun _ => false,by decide +kernel⟩
  have hn1: ∃ x x': Fi 10 → Bl,
      Z78 z (Function.update x 7 false) ≠ Z78 z (Function.update x' 7 false):= by
    rcases hz with rfl | rfl
    · exact ⟨fun _ => false,fun i => decide (i = 8),by decide +kernel⟩
    · exact ⟨fun _ => false,fun i => decide (i = 9),by decide +kernel⟩
  obtain ⟨s1,hs1,hc1⟩:= Base.q70 9 (Z78 z) 7 false s hd1 hn1 h
  let f1: (Fi 10 → Bl) → Bl:= fun x => Z78 z (Function.update x 7 false)
  have hd2: ∃ x: Fi 10 → Bl,f1 (Function.update x z (Bool.not (x z))) ≠ f1 x:= by
    rcases hz with rfl | rfl <;> exact ⟨fun _ => false,by decide +kernel⟩
  have hn2: ∃ x x': Fi 10 → Bl,
      f1 (Function.update x z false) ≠ f1 (Function.update x' z false):= by
    rcases hz with rfl | rfl <;>
      exact ⟨fun _ => false,fun i => decide (i = 0 ∨ i = 1),by decide +kernel⟩
  obtain ⟨s2,hs2,hc2⟩:= Base.q70 9 f1 z false s1 hd2 hn2 hc1
  let π: Fi 10 → Fi 7:= ![0,1,2,3,4,5,6,0,0,0]
  have hh:= Base.yn π (fun x => f1 (Function.update x z false)) s2 hc2
  have he: (fun x: Fi 7 → Bl => f1 (Function.update (x ∘ π) z false)) = Base.f17:= by
    rcases hz with rfl | rfl <;> funext x <;> revert x <;> decide +kernel
  rw [he] at hh
  have hl:= Base.lb17 s2 hh
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem Z178 (y: Fi 10) (hy: y = 8 ∨ y = 9) (s: ℕ)
    (h: HCsz 10 (fun x => Maj.EdgeFn.Z102 (Function.update x y true)) s): 14 ≤ s:= by
  rcases hy with rfl | rfl
  · have he: (fun x: Fi 10 → Bl => Maj.EdgeFn.Z102 (Function.update x 8 true)) = Z78 9:= by
      funext x;revert x;decide +kernel
    rw [he] at h
    exact Z92 9 (Or.inr rfl) s h
  · have he: (fun x: Fi 10 → Bl => Maj.EdgeFn.Z102 (Function.update x 9 true)) = Z78 8:= by
      funext x;revert x;decide +kernel
    rw [he] at h
    exact Z92 8 (Or.inl rfl) s h

def Z204 (x: Fi 10 → Bl): Bl:=
  (x 0 && x 1) || (x 0 && x 7) || (x 1 && x 7) || (x 2 && x 3) || (x 2 && x 8) || (x 3 && x 8) || (x 4 && x 5) || (x 4 && x 9) || (x 5 && x 9) || (x 6 && x 8) || (x 6 && x 9) || (x 7 && x 9) || (x 8 && x 9)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem lowerBound (t: ℕ) (h: HCsz 10 Z204 t): 18 ≤ t:= by
  let π: Fi 10 → Fi 10:= ![8,9,3,4,5,6,2,7,0,1]
  have hh:= Base.yn π _ t h
  have he: (fun x: Fi 10 → Bl => Z204 (x ∘ π)) = Maj.EdgeFn.Z102:= by
    funext x;revert x;decide +kernel
  rw [he] at hh
  obtain ⟨y,hy,hc⟩:= Maj.Z139 9 Maj.EdgeFn.Z102 Maj.EdgeFn.Z76 t
    Maj.EdgeFn.Z145 (by decide) hh
  have hy': y = 8 ∨ y = 9:= by simpa [Maj.EdgeFn.Z76] using hy
  rcases hc with ⟨s,hs,hf⟩ | ⟨s,hs,ht⟩
  · have hl:= Z161 y hy' s hf
    omega
  · have hl:= Z178 y hy' s ht
    omega

end PEqualNP.Outside.L_meta_136646

theorem PEqualNP.Outside.L_meta_136646 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 10 (fun x : Fin 10 → Bool => (x 0 && x 1) || (x 0 && x 7) || (x 1 && x 7) || (x 2 && x 3) || (x 2 && x 8) || (x 3 && x 8) || (x 4 && x 5) || (x 4 && x 9) || (x 5 && x 9) || (x 6 && x 8) || (x 6 && x 9) || (x 7 && x 9) || (x 8 && x 9)) t → 18 ≤ t :=
  PEqualNP.Outside.L_meta_136646.lowerBound
