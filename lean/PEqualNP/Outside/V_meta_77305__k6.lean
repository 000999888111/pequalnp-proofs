import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2


namespace PEqualNP.Outside.V_meta_77305__k6_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def gateOut (d : Nat) (conj : Bool) (a b : Nat) : Nat :=
  if conj then (a &&& b) &&& d else (a ||| b) &&& d

def inverter (d a : Nat) : Nat := d ^^^ (d &&& a)

def Valid (d a : Nat) : Prop := a &&& d = a

def Nonconstant (d a : Nat) : Prop := a ≠ 0 ∧ a ≠ d

def optional (s : Finset Nat) (keep : Bool) (a : Nat) : Finset Nat :=
  if keep then insert a s else s

inductive Run (d out : Nat) : Nat → Finset Nat → Prop
  | done : Run d out 0 {out}
  | unary {s : Nat} {tail : Finset Nat} (a : Nat) (keep : Bool)
      (notTail : a ∉ tail) (fresh : inverter d a ∉ insert a tail)
      (useful : Nonconstant d (inverter d a))
      (child : Run d out s (insert (inverter d a) (optional tail keep a))) :
      Run d out (s+1) (insert a tail)
  | binary {s : Nat} {tail : Finset Nat} (a b : Nat) (conj ka kb : Bool)
      (distinct : a ≠ b) (aNew : a ∉ tail) (bNew : b ∉ tail)
      (fresh : gateOut d conj a b ∉ insert a (insert b tail))
      (useful : Nonconstant d (gateOut d conj a b))
      (child : Run d out s (insert (gateOut d conj a b) (optional (optional tail kb b) ka a))) :
      Run d out (s+1) (insert a (insert b tail))

inductive Read (d : Nat) (bank : List Nat) : Nat → Prop
  | zero : Read d bank 0
  | full : Read d bank d
  | mem {a : Nat} : a ∈ bank → Read d bank a

theorem Read.old {d v : Nat} {bank : List Nat} (r : Read d bank v)
    (nc : Nonconstant d v) : v ∈ bank := by
  cases r with
  | zero => exact (nc.1 rfl).elim
  | full => exact (nc.2 rfl).elim
  | mem h => exact h

theorem Read.valid {d v : Nat} {bank : List Nat} (r : Read d bank v)
    (all : ∀ x ∈ bank, Valid d x) : Valid d v := by
  cases r with
  | zero => simp [Valid]
  | full => simp [Valid]
  | mem hv => exact all _ hv

theorem gate_valid (d a b : Nat) (conj : Bool) : Valid d (gateOut d conj a b) := by
  cases conj <;> simp [Valid, gateOut, Nat.and_assoc, Nat.and_self]

theorem not_valid (d a : Nat) : Valid d (inverter d a) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Valid, inverter, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> cases a.testBit i <;> decide

theorem inverter_const {d a : Nat} (nc : Nonconstant d (inverter d a)) : Nonconstant d a := by
  constructor
  · intro e
    apply nc.2
    simp [e, inverter]
  · intro e
    apply nc.1
    simp [e, inverter]

private theorem or_full (d a : Nat) : (d ||| a) &&& d = d := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem gate_simplify {d a b : Nat} (cmp : Bool) (ha : Valid d a) (hb : Valid d b) :
    Nonconstant d (gateOut d cmp a b) →
    a = 0 ∨ a = d ∨ b = 0 ∨ b = d ∨ a = b →
    gateOut d cmp a b = a ∨ gateOut d cmp a b = b := by
  unfold Valid at ha hb
  intro nc h
  rcases h with h | h | h | h | h
  · subst a
    cases cmp
    · exact Or.inr (by simpa [gateOut] using hb)
    · exact (nc.1 (by simp [gateOut])).elim
  · subst a
    cases cmp
    · exact (nc.2 (by simp [gateOut, or_full])).elim
    · exact Or.inr (by rw [gateOut, if_pos rfl, Nat.and_comm d b, hb, hb])
  · subst b
    cases cmp
    · exact Or.inl (by simpa [gateOut] using ha)
    · exact (nc.1 (by simp [gateOut])).elim
  · subst b
    cases cmp
    · exact (nc.2 (by simp [gateOut, Nat.or_comm a d, or_full])).elim
    · exact Or.inl (by simpa [gateOut] using ha)
  · subst b
    cases cmp <;> exact Or.inl (by simpa [gateOut] using ha)

inductive Step (d : Nat) (old : List Nat) : Nat → Prop
  | existing {a : Nat} : Read d old a → Step d old a
  | unary {a : Nat} : Read d old a → Step d old (inverter d a)
  | binary {a b : Nat} (conj : Bool) : Read d old a → Read d old b → Step d old (gateOut d conj a b)

theorem Step.valid {d z : Nat} {bank : List Nat} (h : Step d bank z)
    (all : ∀ x ∈ bank, Valid d x) : Valid d z := by
  cases h with
  | existing a => exact a.valid all
  | unary a => exact not_valid _ _
  | binary conj a b => exact gate_valid _ _ _ _

private theorem rebuild {S : Finset Nat} {a z : Nat} (hz : z ∈ S) (ha : a ≠ z) :
    optional ((S.erase z).erase a) (decide (a ∈ S)) a = S.erase z := by
  ext x
  by_cases i : a ∈ S
  · by_cases e : x = a
    · subst x
      simp [optional, i, ha]
    · simp [optional, i, e]
  · have no : a ∉ S.erase z := fun hm => i (Finset.mem_of_mem_erase hm)
    simp [optional, i, Finset.erase_eq_of_notMem no]

theorem pull {d target z s : Nat} {bank : List Nat} {S : Finset Nat}
    (all : ∀ a ∈ bank, Valid d a)
    (h : Step d bank z)
    (contains : ∀ x ∈ S, x ∈ z :: bank)
    (nz : ∀ x ∈ S, Nonconstant d x)
    (run : Run d target s S) :
    ∃ q R, q ≤ s+1 ∧ (∀ x ∈ R, x ∈ bank) ∧
      (∀ x ∈ R, Nonconstant d x) ∧ Run d target q R := by
  by_cases old : z ∈ bank
  · exact ⟨s, S, by omega, fun x hx => by
      rcases List.mem_cons.mp (contains x hx) with rfl | hm
      · exact old
      · exact hm, nz, run⟩
  by_cases active : z ∈ S
  · have useful := nz z active
    have prev (w : Nat) (hw : w ∈ S.erase z) : w ∈ bank := by
      rcases List.mem_cons.mp (contains w (Finset.mem_of_mem_erase hw)) with eq | hm
      · exact ((Finset.mem_erase.mp hw).1 eq).elim
      · exact hm
    cases h with
    | existing r => exact (old (r.old useful)).elim
    | unary r =>
      rename_i a
      have nna := inverter_const useful
      have ma := r.old nna
      have az : a ≠ inverter d a := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp ma)
      let R := (S.erase (inverter d a)).erase a
      refine ⟨s+1, insert a R, le_rfl, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hi
        · exact ma
        · exact prev x (Finset.mem_of_mem_erase hi)
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hi
        · exact nna
        · exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
      · refine Run.unary a (decide (a ∈ S)) (by simp [R]) (by simp [R, Ne.symm az]) useful ?_
        rw [show optional R (decide (a ∈ S)) a = S.erase (inverter d a) from rebuild active az,
          Finset.insert_erase active]
        exact run
    | binary cmp ra rb =>
      rename_i a b
      have va := ra.valid all
      have vb := rb.valid all
      have clean : ¬ (a = 0 ∨ a = d ∨ b = 0 ∨ b = d ∨ a = b) := by
        intro hs
        rcases gate_simplify cmp va vb useful hs with eq | eq
        · have na : Nonconstant d a := eq ▸ useful
          exact old (eq.symm ▸ ra.old na)
        · have nb : Nonconstant d b := eq ▸ useful
          exact old (eq.symm ▸ rb.old nb)
      push Not at clean
      have ma := ra.old ⟨clean.1, clean.2.1⟩
      have mb := rb.old ⟨clean.2.2.1, clean.2.2.2.1⟩
      let r := gateOut d cmp a b
      have an : a ≠ r := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp ma)
      have bn : b ≠ r := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp mb)
      let R := ((S.erase r).erase a).erase b
      refine ⟨s+1, insert a (insert b R), le_rfl, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact ma
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact mb
        exact prev _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact ⟨clean.1, clean.2.1⟩
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact ⟨clean.2.2.1, clean.2.2.2.1⟩
        exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)))
      · refine Run.binary a b cmp (decide (a ∈ S)) (decide (b ∈ S))
          clean.2.2.2.2 (by simp [R]) (by simp [R]) (by simp [R, r, Ne.symm an, Ne.symm bn]) useful ?_
        change Run d target s (insert r (optional (optional R (decide (b ∈ S)) b) (decide (a ∈ S)) a))
        have restoreB : optional R (decide (b ∈ S)) b = (S.erase r).erase a := by
          by_cases hb : b ∈ S
          · have hb' : b ∈ (S.erase r).erase a :=
              Finset.mem_erase.mpr ⟨Ne.symm clean.2.2.2.2, Finset.mem_erase.mpr ⟨bn, hb⟩⟩
            rw [optional, if_pos (by simpa only [decide_eq_true_eq] using hb)]
            exact Finset.insert_erase hb'
          · have absent : b ∉ (S.erase r).erase a := fun hm => hb (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
            simp [optional, hb, R, Finset.erase_eq_of_notMem absent]
        rw [restoreB, rebuild active an, Finset.insert_erase active]
        exact run
  · refine ⟨s, S, by omega, fun x hx => ?_, nz, run⟩
    rcases List.mem_cons.mp (contains x hx) with eq | h
    · exact (active (eq ▸ hx)).elim
    · exact h

end PEqualNP.Outside.V_meta_77305__k6_aux

namespace PEqualNP.Outside.V_meta_77305__k6_aux

theorem Run.card_le {d out s : Nat} {ws : Finset Nat} (h : Run d out s ws) :
    ws.card ≤ s + 1 := by
  induction h with
  | done => simp
  | unary a keep new fresh _ child ih =>
    have nt : inverter d a ∉ _ := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep <;> simp [optional, Finset.card_insert_of_notMem, new, nt, na] at ih ⊢ <;> omega
  | binary a b conj ka kb ab an bn fresh _ child ih =>
    have nt : gateOut d conj a b ∉ _ := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d conj a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d conj a b ≠ b := fun e => fresh (by rw [e]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    cases ka <;> cases kb <;>
      simp [optional, Finset.card_insert_of_notMem, an, bn, ab, nt, ha, hb] at ih ⊢ <;> omega

theorem Run.agree {d out s : Nat} {ws : Finset Nat} (run : Run d out s ws)
    (p n : Nat) (pd : d.testBit p = d.testBit n)
    (agree : ∀ w ∈ ws, w.testBit p = w.testBit n) :
    out.testBit p = out.testBit n := by
  induction run with
  | done => exact agree _ (Finset.mem_singleton_self _)
  | unary a keep an fresh good child ih =>
    apply ih
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have h := agree a (Finset.mem_insert_self _ _)
      simp only [inverter, Nat.testBit_xor, Nat.testBit_and, pd, h]
    · apply agree
      cases keep
      · exact Finset.mem_insert_of_mem hz
      · exact hz
  | binary a b conj ka kb ab an bn fresh good child ih =>
    apply ih
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have ha := agree a (Finset.mem_insert_self _ _)
      have hb := agree b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases conj <;> simp [gateOut, Nat.testBit_and, Nat.testBit_or, pd, ha, hb]
    · apply agree
      cases ka <;> cases kb <;> simp only [optional, Bool.false_eq_true, ite_false, ite_true] at hz
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
      · exact Finset.mem_insert_of_mem hz
      · rcases Finset.mem_insert.mp hz with rfl | ht
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)
      · exact hz

inductive GateHistory (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | raw : GateHistory d roots 0 roots
  | step {p : Nat} {bank : List Nat} {z : Nat} :
      GateHistory d roots p bank → Step d bank z → GateHistory d roots (p + 1) (z :: bank)

theorem GateHistory.valid {d p : Nat} {roots bank : List Nat} (h : GateHistory d roots p bank)
    (raw : ∀ z ∈ roots, Valid d z) : ∀ x ∈ bank, Valid d x := by
  induction h with
  | raw => exact raw
  | step _ new ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | inBank
    · exact new.valid ih
    · exact ih _ inBank

theorem GateHistory.reduce {d p s target : Nat} {roots bank : List Nat} {S : Finset Nat}
    (h : GateHistory d roots p bank) (raw : ∀ z ∈ roots, Valid d z)
    (active : ∀ x ∈ S, x ∈ bank) (nontrivial : ∀ x ∈ S, Nonconstant d x)
    (run : Run d target s S) :
    ∃ q R, q ≤ p + s ∧ (∀ x ∈ R, x ∈ roots) ∧ Run d target q R := by
  induction h generalizing s S with
  | raw => exact ⟨s, S, by simp, active, run⟩
  | step prev new ih =>
    obtain ⟨q, R, cost, support, nt, short⟩ :=
      pull (prev.valid raw) new active nontrivial run
    obtain ⟨r, T, smaller, atRoot, final⟩ := ih support nt short
    exact ⟨r, T, by omega, atRoot, final⟩

end PEqualNP.Outside.V_meta_77305__k6_aux

namespace PEqualNP.Outside.V_meta_77305__k6_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def maskGate (d : Nat) (w : List Nat) (g : Gate) : Nat :=
  match g.op, g.inputs with
  | .and, [] => d
  | .or, [] => 0
  | .not, l => inverter d (w.getD (l.headD w.length) 0)
  | .and, [i] => w.getD i 0
  | .or, [i] => w.getD i 0
  | .and, i :: j :: _ => gateOut d true (w.getD i 0) (w.getD j 0)
  | .or, i :: j :: _ => gateOut d false (w.getD i 0) (w.getD j 0)
  | _, _ => 0

private theorem read_masked (d : Nat) {w bank : List Nat}
    (inBank : ∀ x ∈ w, x ∈ bank) (i : Nat) : Read d bank (w.getD i 0) := by
  by_cases hi : i < w.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact .mem (inBank _ (List.getElem_mem _))
  · rw [List.getD_eq_default _ _ (by omega)]
    exact .zero

theorem maskGate_step (d : Nat) {w bank : List Nat} (inBank : ∀ x ∈ w, x ∈ bank) (g : Gate) :
    Step d bank (maskGate d w g) := by
  cases op : g.op
  all_goals try exact .existing .zero
  case and =>
    rcases h : g.inputs with _ | ⟨i, _ | ⟨j, js⟩⟩
    · simpa [maskGate, op, h] using (Step.existing Read.full : Step d bank d)
    · simpa [maskGate, op, h] using Step.existing (read_masked d inBank i)
    · simpa [maskGate, op, h] using Step.binary true (read_masked d inBank i) (read_masked d inBank j)
  case or =>
    rcases h : g.inputs with _ | ⟨i, _ | ⟨j, js⟩⟩
    · simpa [maskGate, op, h] using (Step.existing Read.zero : Step d bank 0)
    · simpa [maskGate, op, h] using Step.existing (read_masked d inBank i)
    · simpa [maskGate, op, h] using Step.binary false (read_masked d inBank i) (read_masked d inBank j)
  case not =>
    simpa [maskGate, op] using Step.unary (read_masked d inBank (g.inputs.headD w.length))
  all_goals simpa [maskGate, op] using (Step.existing Read.zero : Step d bank 0)

def maskWires (d : Nat) (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [maskGate d l g]) w

theorem maskWires_process (d : Nat) (raw : List Nat) (gs : List Gate) :
    ∀ {p : Nat} {w bank : List Nat}, GateHistory d raw p bank → (∀ x ∈ w, x ∈ bank) →
    ∃ finished, GateHistory d raw (p + gs.length) finished ∧ (∀ x ∈ maskWires d gs w, x ∈ finished) := by
  induction gs with
  | nil => intro p w bank prev supply; exact ⟨bank, by simpa using prev, supply⟩
  | cons g gs ih =>
    intro p w bank prev supply
    let out := maskGate d w g
    have step : GateHistory d raw (p+1) (out :: bank) := .step prev (maskGate_step d supply g)
    have kept : ∀ x ∈ w ++ [out], x ∈ out :: bank := by
      intro x hx
      rcases List.mem_append.mp hx with hm | h
      · exact List.mem_cons_of_mem _ (supply _ hm)
      · simpa only [List.mem_singleton.mp h] using List.mem_cons_self
    obtain ⟨fin, ready, values⟩ := ih step kept
    refine ⟨fin, ?_, values⟩
    rw [show p + (g :: gs).length = p + 1 + gs.length from by simp; omega]
    exact ready

private theorem readBits (w : Option Nat) (k : Nat) :
    (w.getD 0).testBit k = (w.map (·.testBit k)).getD false := by
  cases w <;> simp

theorem maskGate_bit (d : Nat) (g : Gate) (w : List Nat) (i : Nat) (hi : d.testBit i = true)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (len : g.inputs.length ≤ 2) :
    (maskGate d w g).testBit i =
      g.op.eval (g.inputs.map fun j => (w.map (·.testBit i)).getD j false) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with op | op | op
  · rcases h : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · simp [maskGate, op, h, GateOp.eval, hi]
    · simp [maskGate, op, h, GateOp.eval, readBits]
    · simp [maskGate, gateOut, op, h, GateOp.eval, Nat.testBit_and, hi, readBits]
    · simp [h] at len
  · rcases h : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · simp [maskGate, op, h, GateOp.eval]
    · simp [maskGate, op, h, GateOp.eval, readBits]
    · simp [maskGate, gateOut, op, h, GateOp.eval, Nat.testBit_and, Nat.testBit_or, hi, readBits]
    · simp [h] at len
  · cases h : g.inputs with
    | nil => simp [maskGate, op, h, GateOp.eval, inverter, List.getD_eq_default, hi]
    | cons a rest => simp [maskGate, op, h, GateOp.eval, inverter, Nat.testBit_xor, Nat.testBit_and, hi, readBits]

theorem maskWires_bits (d : Nat) (gs : List Gate) (w : List Nat) (i : Nat) (hi : d.testBit i = true)
    (fan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (maskWires d gs w).map (·.testBit i) = (⟨gs, 0⟩ : Circuit).wires (w.map (·.testBit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have good := fan g List.mem_cons_self
    change (maskWires d gs (w ++ [maskGate d w g])).map (·.testBit i) =
      (⟨gs, 0⟩ : Circuit).wires _
    rw [ih _ (fun t ht => fan t (List.mem_cons_of_mem _ ht))]
    simp [maskGate_bit _ _ _ _ hi good.1 good.2]

end PEqualNP.Outside.V_meta_77305__k6_aux

namespace PEqualNP.Outside.V_meta_77305__k6_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem circuit_run
    {C : Circuit} (fan : FanInTwo C)
    {d out k : Nat} {raw : List Nat} {sample : Fin k → List Bool}
    (domain : ∀ i, d.testBit i = true ↔ i < k)
    (rawValid : ∀ v ∈ raw, Valid d v)
    (rawBits : ∀ i, raw.map (·.testBit i.val) = sample i)
    (target : ∀ i, C.eval (sample i) = out.testBit i.val)
    (masked : Valid d out) (nontrivial : Nonconstant d out) :
    ∃ p S, p ≤ C.size ∧ (∀ x ∈ S, x ∈ raw) ∧ Run d out p S := by
  obtain ⟨bank, arrived, supplies⟩ := maskWires_process d raw C.gates GateHistory.raw (fun _ h => h)
  let root := (maskWires d C.gates raw).getD C.output 0
  have target_eq : root = out := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < k
    · have step := maskWires_bits d C.gates raw i ((domain i).mpr hi) fan
      have output := congrArg (fun ws : List Bool => ws.getD C.output false) step
      rw [rawBits ⟨i, hi⟩] at output
      have bits : ((maskWires d C.gates raw).map (·.testBit i)).getD C.output false = root.testBit i := by
        simp [root, readBits]
      rw [bits] at output
      exact output.trans (target ⟨i, hi⟩)
    · have off : d.testBit i = false := by
        cases e : d.testBit i
        · rfl
        · exact (hi ((domain i).mp e)).elim
      have root_masked : Valid d root := by
        by_cases rvalid : C.output < (maskWires d C.gates raw).length
        · apply arrived.valid rawValid
          apply supplies
          dsimp [root]
          rw [List.getD_eq_getElem _ _ rvalid]
          exact List.getElem_mem _
        · have zero : root = 0 := List.getD_eq_default _ _ (by omega)
          simp [Valid, zero]
      have both (a : Nat) (m : Valid d a) : a.testBit i = false := by
        have h := congrArg (fun a => a.testBit i) m
        simpa [Nat.testBit_and, off] using h.symm
      exact (both _ root_masked).trans (both _ masked).symm
  have root_member : root ∈ bank := by
    by_cases rvalid : C.output < (maskWires d C.gates raw).length
    · apply supplies
      dsimp [root]
      rw [List.getD_eq_getElem _ _ rvalid]
      exact List.getElem_mem _
    · have zero : root = 0 := List.getD_eq_default _ _ (by omega)
      exact (nontrivial.1 (target_eq.symm.trans zero)).elim
  have active : ∀ x ∈ ({out} : Finset Nat), x ∈ bank := by
    intro x hx
    rw [Finset.mem_singleton.mp hx, ← target_eq]
    exact root_member
  have nc : ∀ x ∈ ({out} : Finset Nat), Nonconstant d x := by
    intro x hx
    exact (Finset.mem_singleton.mp hx).symm ▸ nontrivial
  obtain ⟨p, S, cost, atRoot, run⟩ := arrived.reduce rawValid active nc Run.done
  exact ⟨p, S, by simpa [Circuit.size] using cost, atRoot, run⟩

end PEqualNP.Outside.V_meta_77305__k6_aux

namespace PEqualNP.Outside.V_meta_77305__k6_aux

private def delete (xs : List Nat) (a : Nat) : List Nat :=
  xs.filter (· != a)

private def retain (xs : List Nat) (keep : Bool) (a : Nat) : List Nat :=
  if keep then a :: xs else xs

private theorem delete_set (xs : List Nat) (a : Nat) :
    (delete xs a).toFinset = xs.toFinset.erase a := by
  ext x
  simp [delete, Finset.mem_erase, and_comm]

private theorem retain_set (xs : List Nat) (keep : Bool) (a : Nat) :
    (retain xs keep a).toFinset = optional xs.toFinset keep a := by
  cases keep <;> simp [retain, optional]

def covers (pairs : List (Nat × Nat)) (xs : List Nat) : Bool :=
  pairs.all fun (a,b) => xs.any fun w => w.testBit a != w.testBit b

theorem covers_of_run {d out s : Nat} {xs : List Nat}
    (pairs : List (Nat × Nat))
    (valid : ∀ p ∈ pairs, d.testBit p.1 = d.testBit p.2 ∧ out.testBit p.1 ≠ out.testBit p.2)
    (h : Run d out s xs.toFinset) :
    covers pairs xs = true := by
  refine List.all_eq_true.mpr fun p hp => ?_
  rcases valid p hp with ⟨domain, different⟩
  apply List.any_eq_true.mpr
  by_contra! no
  apply different
  refine h.agree p.1 p.2 domain fun x hx => ?_
  have off := no x (List.mem_toFinset.mp hx)
  simpa using off

private def put (d : Nat) (xs : List Nat) (w : Nat) (test : Bool) : Bool :=
  (w != 0) && (w != d) && !(xs.contains w) && test

private def allow1 (test : List Nat → Bool) (z a : Nat) (rest : List Nat) : Bool :=
  test (z :: rest) || test (z :: a :: rest)

private def allow2 (test : List Nat → Bool) (z a b : Nat) (rest : List Nat) : Bool :=
  test (z :: rest) || test (z :: a :: rest) || test (z :: b :: rest) || test (z :: a :: b :: rest)

def expand (d : Nat) (xs : List Nat) (test : List Nat → Bool) : Bool :=
  xs.any fun a =>
    let rest := delete xs a
    let z := inverter d a
    put d xs z (allow1 test z a rest) ||
      rest.any fun b =>
        let r := delete rest b
        let c := gateOut d true a b
        let q := gateOut d false a b
        put d xs c (allow2 test c a b r) || put d xs q (allow2 test q a b r)

private theorem allow1_complete (test : List Nat → Bool) (z a : Nat) (rest : List Nat) (ka : Bool)
    (wins : test (z :: retain rest ka a) = true) : allow1 test z a rest = true := by
  cases ka <;> simp_all [allow1, retain]

private theorem allow2_complete (test : List Nat → Bool) (z a b : Nat) (rest : List Nat) (ka kb : Bool)
    (wins : test (z :: retain (retain rest kb b) ka a) = true) :
    allow2 test z a b rest = true := by
  cases ka <;> cases kb <;> simp_all [allow1, allow2, retain, Bool.or_assoc]

theorem next_of_run {d out s : Nat} {S : Finset Nat} (h : Run d out (s+1) S)
    (xs : List Nat) (repr : xs.toFinset = S) (test : List Nat → Bool)
    (admits : ∀ ys : List Nat, Run d out s ys.toFinset → test ys = true) :
    expand d xs test = true := by
  cases h with
  | unary a keep aoutside fresh useful child =>
    rename_i tail
    have ma : a ∈ xs := List.mem_toFinset.mp (repr ▸ Finset.mem_insert_self _ _)
    have z : inverter d a ∉ xs := fun e => fresh (repr ▸ List.mem_toFinset.mpr e)
    have rest : (delete xs a).toFinset = tail := by
      rw [delete_set, repr, Finset.erase_insert aoutside]
    have covered : Run d out s (inverter d a :: retain (delete xs a) keep a).toFinset := by
      simpa only [List.toFinset_cons, retain_set, rest] using child
    apply List.any_eq_true.mpr
    refine ⟨a, ma, ?_⟩
    have wins := allow1_complete test (inverter d a) a (delete xs a) keep (admits _ covered)
    simp [put, z, useful.1, useful.2, wins]
  | binary a b conj ka kb neq an bn fresh useful child =>
    rename_i tail
    have ma : a ∈ xs := List.mem_toFinset.mp (repr ▸ Finset.mem_insert_self _ _)
    have mb : b ∈ delete xs a := by
      have hb : b ∈ xs := List.mem_toFinset.mp (repr ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      simp [delete, hb, Ne.symm neq]
    have rset : (delete (delete xs a) b).toFinset = tail := by
      rw [delete_set, delete_set, repr, Finset.erase_insert (by simp [an, neq]), Finset.erase_insert bn]
    have covered : Run d out s (gateOut d conj a b ::
        retain (retain (delete (delete xs a) b) kb b) ka a).toFinset := by
      simpa only [List.toFinset_cons, retain_set, rset] using child
    have wins := allow2_complete test (gateOut d conj a b) a b (delete (delete xs a) b) ka kb
      (admits _ covered)
    have z : gateOut d conj a b ∉ xs := fun e => fresh (repr ▸ List.mem_toFinset.mpr e)
    apply List.any_eq_true.mpr
    refine ⟨a, ma, ?_⟩
    rw [Bool.or_eq_true]
    right
    apply List.any_eq_true.mpr
    refine ⟨b, mb, ?_⟩
    have notZero := useful.1
    have notFull := useful.2
    cases conj <;> simp_all [put]

theorem done_set {d out : Nat} {S : Finset Nat} (h : Run d out 0 S) : S = {out} := by
  cases h
  rfl

end PEqualNP.Outside.V_meta_77305__k6_aux

namespace PEqualNP.Outside.V_meta_77305__k6_aux

private def orderInsert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: orderInsert x ys

def ordered : List Nat → List Nat
  | [] => []
  | x :: xs => orderInsert x (ordered xs)

private theorem orderInsert_set (a : Nat) (xs : List Nat) :
    (orderInsert a xs).toFinset = insert a xs.toFinset := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold orderInsert
    split
    · exact List.toFinset_cons
    · simpa only [List.toFinset_cons, ih] using Finset.insert_comm x a xs.toFinset

theorem ordered_set (xs : List Nat) : (ordered xs).toFinset = xs.toFinset := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [ordered, orderInsert_set, List.toFinset_cons, ih]

def key (ws : List Nat) : Nat :=
  ws.foldl (fun h w => ((h * 11400714819323198485) ^^^ w) &&& 18446744073709551615) 1

private def binarySearch (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      if read mid < h then binarySearch read h fuel (mid + 1) hi
      else binarySearch read h fuel lo mid
    else lo

structure Table where
  count : Nat → Nat
  read : Nat → Nat → List Nat
  readKey : Nat → Nat → Nat

def Table.locate (T : Table) (s : Nat) (xs : List Nat) : Nat :=
  binarySearch (T.readKey s) (key (ordered xs)) 16 0 (T.count s)

def Table.tracked (T : Table) (s : Nat) (xs : List Nat) : Bool :=
  let i := T.locate s xs
  decide (i < T.count s) && (T.read s i == ordered xs)

theorem Table.tracked_set (T : Table) (s : Nat) (xs : List Nat)
    (found : T.tracked s xs = true) :
    ∃ i < T.count s, (T.read s i).toFinset = xs.toFinset := by
  simp only [Table.tracked, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at found
  exact ⟨T.locate s xs, found.1, by rw [found.2, ordered_set]⟩

def Table.blocks (T : Table) (d out : Nat) (pairs : List (Nat × Nat)) : Nat → List Nat → Bool
  | 0, xs => !(xs.contains out)
  | s+1, xs => !(expand d xs fun ys =>
      decide (ys.toFinset.card ≤ s + 1) && covers pairs ys && !(T.tracked s ys))

theorem Table.no_run (T : Table) (d out : Nat) (pairs : List (Nat × Nat))
    (valid : ∀ p ∈ pairs, d.testBit p.1 = d.testBit p.2 ∧ out.testBit p.1 ≠ out.testBit p.2)
    (closed : ∀ s i, i < T.count s → T.blocks d out pairs s (T.read s i) = true) :
    ∀ s i, i < T.count s → Run d out s (T.read s i).toFinset → False := by
  intro s
  induction s with
  | zero =>
    intro i hi run
    have yes : out ∈ T.read 0 i := List.mem_toFinset.mp (by rw [done_set run]; simp)
    have certified := closed 0 i hi
    simpa [Table.blocks, yes] using certified
  | succ s ih =>
    intro i hi run
    have certified := closed (s+1) i hi
    have advance := next_of_run run (T.read (s+1) i) rfl
      (fun ys => decide (ys.toFinset.card ≤ s + 1) && covers pairs ys && !(T.tracked s ys))
      fun ys h => by
        have cov := covers_of_run pairs valid h
        have fit := h.card_le
        have missing : T.tracked s ys = false := by
          cases e : T.tracked s ys
          · rfl
          · obtain ⟨j, hj, eq⟩ := T.tracked_set s ys e
            exact (ih j hj (eq.symm ▸ h)).elim
        simp [fit, cov, missing]
    simp only [Table.blocks, advance, Bool.not_true, Bool.false_eq_true] at certified

private theorem equivalent_seed {roots : List Nat} {S : Finset Nat}
    (sub : ∀ x ∈ S, x ∈ roots) :
    ∃ xs ∈ roots.sublists, xs.toFinset = S := by
  classical
  let xs := roots.filter fun x => decide (x ∈ S)
  refine ⟨xs, List.mem_sublists.mpr List.filter_sublist, ?_⟩
  ext i
  simp only [xs, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨sub _ h, h⟩⟩

def Table.checkSeeds (T : Table) (cap : Nat) (pairs : List (Nat × Nat)) (roots : List Nat) : Bool :=
  (List.range (cap + 1)).all fun s =>
    roots.sublists.all fun xs =>
      !(decide (xs.toFinset.card ≤ s+1) && covers pairs xs) || T.tracked s xs

theorem Table.reject (T : Table) (d out cap : Nat) (pairs : List (Nat × Nat))
    (valid : ∀ p ∈ pairs, d.testBit p.1 = d.testBit p.2 ∧ out.testBit p.1 ≠ out.testBit p.2)
    (closed : ∀ s i, i < T.count s → T.blocks d out pairs s (T.read s i) = true)
    (roots : List Nat) (seeded : T.checkSeeds cap pairs roots = true) :
    ∀ s ≤ cap, ∀ S : Finset Nat, (∀ x ∈ S, x ∈ roots) → Run d out s S → False := by
  intro s small S inRoots run
  obtain ⟨xs, sub, eq⟩ := equivalent_seed inRoots
  have hs : s ∈ List.range (cap+1) := List.mem_range.mpr (by omega)
  have c := List.all_eq_true.mp (List.all_eq_true.mp seeded s hs) xs sub
  have refined : Run d out s xs.toFinset := eq.symm ▸ run
  have enough := refined.card_le
  have cov := covers_of_run pairs valid refined
  have tracked : T.tracked s xs = true := by simpa [enough, cov] using c
  obtain ⟨i, hi, eg⟩ := T.tracked_set s xs tracked
  exact T.no_run d out pairs valid closed s i hi (eg.symm ▸ refined)

end PEqualNP.Outside.V_meta_77305__k6_aux
namespace PEqualNP.Outside.V_meta_77305__k6_aux.Cert

private def rawBlock : Nat → Nat → List (List Nat)
  | 4, 0 => [[12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446744073709486080]]
  | 5, 0 => [[12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]]
  | _, _ => []

private def keyBlock : Nat → Nat → List Nat
  | 4, 0 => [14270336109649339307]
  | 5, 0 => [12038864411530346759]
  | _, _ => []

end PEqualNP.Outside.V_meta_77305__k6_aux.Cert

namespace PEqualNP.Outside.V_meta_77305__k6_aux.Cert

open PEqualNP.Outside.V_meta_77305__k6_aux

def domain : Nat := 18446744073709551615
def target : Nat := 17213020425657819296
def raw : List Nat := [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]
def seeds : List Nat := [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]
def cap : Nat := 5

private def pairs : List (Nat × Nat) := [(0, 5), (0, 7), (0, 13), (0, 15), (0, 21), (0, 22), (0, 23), (0, 25), (0, 26), (0, 27), (0, 29), (0, 30), (0, 31), (0, 37), (0, 38), (0, 39), (0, 41), (0, 42), (0, 43), (0, 45), (0, 46), (0, 47), (0, 53), (0, 54), (0, 55), (0, 57), (0, 58), (0, 59), (0, 61), (0, 62), (0, 63), (1, 5), (1, 7), (1, 13), (1, 15), (1, 21), (1, 22), (1, 23), (1, 25), (1, 26), (1, 27), (1, 29), (1, 30), (1, 31), (1, 37), (1, 38), (1, 39), (1, 41), (1, 42), (1, 43), (1, 45), (1, 46), (1, 47), (1, 53), (1, 54), (1, 55), (1, 57), (1, 58), (1, 59), (1, 61), (1, 62), (1, 63), (2, 5), (2, 7), (2, 13), (2, 15), (2, 21), (2, 22), (2, 23), (2, 25), (2, 26), (2, 27), (2, 29), (2, 30), (2, 31), (2, 37), (2, 38), (2, 39), (2, 41), (2, 42), (2, 43), (2, 45), (2, 46), (2, 47), (2, 53), (2, 54), (2, 55), (2, 57), (2, 58), (2, 59), (2, 61), (2, 62), (2, 63), (3, 5), (3, 7), (3, 13), (3, 15), (3, 21), (3, 22), (3, 23), (3, 25), (3, 26), (3, 27), (3, 29), (3, 30), (3, 31), (3, 37), (3, 38), (3, 39), (3, 41), (3, 42), (3, 43), (3, 45), (3, 46), (3, 47), (3, 53), (3, 54), (3, 55), (3, 57), (3, 58), (3, 59), (3, 61), (3, 62), (3, 63), (4, 5), (4, 7), (4, 13), (4, 15), (4, 21), (4, 22), (4, 23), (4, 25), (4, 26), (4, 27), (4, 29), (4, 30), (4, 31), (4, 37), (4, 38), (4, 39), (4, 41), (4, 42), (4, 43), (4, 45), (4, 46), (4, 47), (4, 53), (4, 54), (4, 55), (4, 57), (4, 58), (4, 59), (4, 61), (4, 62), (4, 63), (6, 5), (6, 7), (6, 13), (6, 15), (6, 21), (6, 22), (6, 23), (6, 25), (6, 26), (6, 27), (6, 29), (6, 30), (6, 31), (6, 37), (6, 38), (6, 39), (6, 41), (6, 42), (6, 43), (6, 45), (6, 46), (6, 47), (6, 53), (6, 54), (6, 55), (6, 57), (6, 58), (6, 59), (6, 61), (6, 62), (6, 63), (8, 5), (8, 7), (8, 13), (8, 15), (8, 21), (8, 22), (8, 23), (8, 25), (8, 26), (8, 27), (8, 29), (8, 30), (8, 31), (8, 37), (8, 38), (8, 39), (8, 41), (8, 42), (8, 43), (8, 45), (8, 46), (8, 47), (8, 53), (8, 54), (8, 55), (8, 57), (8, 58), (8, 59), (8, 61), (8, 62), (8, 63), (9, 5), (9, 7), (9, 13), (9, 15), (9, 21), (9, 22), (9, 23), (9, 25), (9, 26), (9, 27), (9, 29), (9, 30), (9, 31), (9, 37), (9, 38), (9, 39), (9, 41), (9, 42), (9, 43), (9, 45), (9, 46), (9, 47), (9, 53), (9, 54), (9, 55), (9, 57), (9, 58), (9, 59), (9, 61), (9, 62), (9, 63), (10, 5), (10, 7), (10, 13), (10, 15), (10, 21), (10, 22), (10, 23), (10, 25), (10, 26), (10, 27), (10, 29), (10, 30), (10, 31), (10, 37), (10, 38), (10, 39), (10, 41), (10, 42), (10, 43), (10, 45), (10, 46), (10, 47), (10, 53), (10, 54), (10, 55), (10, 57), (10, 58), (10, 59), (10, 61), (10, 62), (10, 63), (11, 5), (11, 7), (11, 13), (11, 15), (11, 21), (11, 22), (11, 23), (11, 25), (11, 26), (11, 27), (11, 29), (11, 30), (11, 31), (11, 37), (11, 38), (11, 39), (11, 41), (11, 42), (11, 43), (11, 45), (11, 46), (11, 47), (11, 53), (11, 54), (11, 55), (11, 57), (11, 58), (11, 59), (11, 61), (11, 62), (11, 63), (12, 5), (12, 7), (12, 13), (12, 15), (12, 21), (12, 22), (12, 23), (12, 25), (12, 26), (12, 27), (12, 29), (12, 30), (12, 31), (12, 37), (12, 38), (12, 39), (12, 41), (12, 42), (12, 43), (12, 45), (12, 46), (12, 47), (12, 53), (12, 54), (12, 55), (12, 57), (12, 58), (12, 59), (12, 61), (12, 62), (12, 63), (14, 5), (14, 7), (14, 13), (14, 15), (14, 21), (14, 22), (14, 23), (14, 25), (14, 26), (14, 27), (14, 29), (14, 30), (14, 31), (14, 37), (14, 38), (14, 39), (14, 41), (14, 42), (14, 43), (14, 45), (14, 46), (14, 47), (14, 53), (14, 54), (14, 55), (14, 57), (14, 58), (14, 59), (14, 61), (14, 62), (14, 63), (16, 5), (16, 7), (16, 13), (16, 15), (16, 21), (16, 22), (16, 23), (16, 25), (16, 26), (16, 27), (16, 29), (16, 30), (16, 31), (16, 37), (16, 38), (16, 39), (16, 41), (16, 42), (16, 43), (16, 45), (16, 46), (16, 47), (16, 53), (16, 54), (16, 55), (16, 57), (16, 58), (16, 59), (16, 61), (16, 62), (16, 63), (17, 5), (17, 7), (17, 13), (17, 15), (17, 21), (17, 22), (17, 23), (17, 25), (17, 26), (17, 27), (17, 29), (17, 30), (17, 31), (17, 37), (17, 38), (17, 39), (17, 41), (17, 42), (17, 43), (17, 45), (17, 46), (17, 47), (17, 53), (17, 54), (17, 55), (17, 57), (17, 58), (17, 59), (17, 61), (17, 62), (17, 63), (18, 5), (18, 7), (18, 13), (18, 15), (18, 21), (18, 22), (18, 23), (18, 25), (18, 26), (18, 27), (18, 29), (18, 30), (18, 31), (18, 37), (18, 38), (18, 39), (18, 41), (18, 42), (18, 43), (18, 45), (18, 46), (18, 47), (18, 53), (18, 54), (18, 55), (18, 57), (18, 58), (18, 59), (18, 61), (18, 62), (18, 63), (19, 5), (19, 7), (19, 13), (19, 15), (19, 21), (19, 22), (19, 23), (19, 25), (19, 26), (19, 27), (19, 29), (19, 30), (19, 31), (19, 37), (19, 38), (19, 39), (19, 41), (19, 42), (19, 43), (19, 45), (19, 46), (19, 47), (19, 53), (19, 54), (19, 55), (19, 57), (19, 58), (19, 59), (19, 61), (19, 62), (19, 63), (20, 5), (20, 7), (20, 13), (20, 15), (20, 21), (20, 22), (20, 23), (20, 25), (20, 26), (20, 27), (20, 29), (20, 30), (20, 31), (20, 37), (20, 38), (20, 39), (20, 41), (20, 42), (20, 43), (20, 45), (20, 46), (20, 47), (20, 53), (20, 54), (20, 55), (20, 57), (20, 58), (20, 59), (20, 61), (20, 62), (20, 63), (24, 5), (24, 7), (24, 13), (24, 15), (24, 21), (24, 22), (24, 23), (24, 25), (24, 26), (24, 27), (24, 29), (24, 30), (24, 31), (24, 37), (24, 38), (24, 39), (24, 41), (24, 42), (24, 43), (24, 45), (24, 46), (24, 47), (24, 53), (24, 54), (24, 55), (24, 57), (24, 58), (24, 59), (24, 61), (24, 62), (24, 63), (28, 5), (28, 7), (28, 13), (28, 15), (28, 21), (28, 22), (28, 23), (28, 25), (28, 26), (28, 27), (28, 29), (28, 30), (28, 31), (28, 37), (28, 38), (28, 39), (28, 41), (28, 42), (28, 43), (28, 45), (28, 46), (28, 47), (28, 53), (28, 54), (28, 55), (28, 57), (28, 58), (28, 59), (28, 61), (28, 62), (28, 63), (32, 5), (32, 7), (32, 13), (32, 15), (32, 21), (32, 22), (32, 23), (32, 25), (32, 26), (32, 27), (32, 29), (32, 30), (32, 31), (32, 37), (32, 38), (32, 39), (32, 41), (32, 42), (32, 43), (32, 45), (32, 46), (32, 47), (32, 53), (32, 54), (32, 55), (32, 57), (32, 58), (32, 59), (32, 61), (32, 62), (32, 63), (33, 5), (33, 7), (33, 13), (33, 15), (33, 21), (33, 22), (33, 23), (33, 25), (33, 26), (33, 27), (33, 29), (33, 30), (33, 31), (33, 37), (33, 38), (33, 39), (33, 41), (33, 42), (33, 43), (33, 45), (33, 46), (33, 47), (33, 53), (33, 54), (33, 55), (33, 57), (33, 58), (33, 59), (33, 61), (33, 62), (33, 63), (34, 5), (34, 7), (34, 13), (34, 15), (34, 21), (34, 22), (34, 23), (34, 25), (34, 26), (34, 27), (34, 29), (34, 30), (34, 31), (34, 37), (34, 38), (34, 39), (34, 41), (34, 42), (34, 43), (34, 45), (34, 46), (34, 47), (34, 53), (34, 54), (34, 55), (34, 57), (34, 58), (34, 59), (34, 61), (34, 62), (34, 63), (35, 5), (35, 7), (35, 13), (35, 15), (35, 21), (35, 22), (35, 23), (35, 25), (35, 26), (35, 27), (35, 29), (35, 30), (35, 31), (35, 37), (35, 38), (35, 39), (35, 41), (35, 42), (35, 43), (35, 45), (35, 46), (35, 47), (35, 53), (35, 54), (35, 55), (35, 57), (35, 58), (35, 59), (35, 61), (35, 62), (35, 63), (36, 5), (36, 7), (36, 13), (36, 15), (36, 21), (36, 22), (36, 23), (36, 25), (36, 26), (36, 27), (36, 29), (36, 30), (36, 31), (36, 37), (36, 38), (36, 39), (36, 41), (36, 42), (36, 43), (36, 45), (36, 46), (36, 47), (36, 53), (36, 54), (36, 55), (36, 57), (36, 58), (36, 59), (36, 61), (36, 62), (36, 63), (40, 5), (40, 7), (40, 13), (40, 15), (40, 21), (40, 22), (40, 23), (40, 25), (40, 26), (40, 27), (40, 29), (40, 30), (40, 31), (40, 37), (40, 38), (40, 39), (40, 41), (40, 42), (40, 43), (40, 45), (40, 46), (40, 47), (40, 53), (40, 54), (40, 55), (40, 57), (40, 58), (40, 59), (40, 61), (40, 62), (40, 63), (44, 5), (44, 7), (44, 13), (44, 15), (44, 21), (44, 22), (44, 23), (44, 25), (44, 26), (44, 27), (44, 29), (44, 30), (44, 31), (44, 37), (44, 38), (44, 39), (44, 41), (44, 42), (44, 43), (44, 45), (44, 46), (44, 47), (44, 53), (44, 54), (44, 55), (44, 57), (44, 58), (44, 59), (44, 61), (44, 62), (44, 63), (48, 5), (48, 7), (48, 13), (48, 15), (48, 21), (48, 22), (48, 23), (48, 25), (48, 26), (48, 27), (48, 29), (48, 30), (48, 31), (48, 37), (48, 38), (48, 39), (48, 41), (48, 42), (48, 43), (48, 45), (48, 46), (48, 47), (48, 53), (48, 54), (48, 55), (48, 57), (48, 58), (48, 59), (48, 61), (48, 62), (48, 63), (49, 5), (49, 7), (49, 13), (49, 15), (49, 21), (49, 22), (49, 23), (49, 25), (49, 26), (49, 27), (49, 29), (49, 30), (49, 31), (49, 37), (49, 38), (49, 39), (49, 41), (49, 42), (49, 43), (49, 45), (49, 46), (49, 47), (49, 53), (49, 54), (49, 55), (49, 57), (49, 58), (49, 59), (49, 61), (49, 62), (49, 63), (50, 5), (50, 7), (50, 13), (50, 15), (50, 21), (50, 22), (50, 23), (50, 25), (50, 26), (50, 27), (50, 29), (50, 30), (50, 31), (50, 37), (50, 38), (50, 39), (50, 41), (50, 42), (50, 43), (50, 45), (50, 46), (50, 47), (50, 53), (50, 54), (50, 55), (50, 57), (50, 58), (50, 59), (50, 61), (50, 62), (50, 63), (51, 5), (51, 7), (51, 13), (51, 15), (51, 21), (51, 22), (51, 23), (51, 25), (51, 26), (51, 27), (51, 29), (51, 30), (51, 31), (51, 37), (51, 38), (51, 39), (51, 41), (51, 42), (51, 43), (51, 45), (51, 46), (51, 47), (51, 53), (51, 54), (51, 55), (51, 57), (51, 58), (51, 59), (51, 61), (51, 62), (51, 63), (52, 5), (52, 7), (52, 13), (52, 15), (52, 21), (52, 22), (52, 23), (52, 25), (52, 26), (52, 27), (52, 29), (52, 30), (52, 31), (52, 37), (52, 38), (52, 39), (52, 41), (52, 42), (52, 43), (52, 45), (52, 46), (52, 47), (52, 53), (52, 54), (52, 55), (52, 57), (52, 58), (52, 59), (52, 61), (52, 62), (52, 63), (56, 5), (56, 7), (56, 13), (56, 15), (56, 21), (56, 22), (56, 23), (56, 25), (56, 26), (56, 27), (56, 29), (56, 30), (56, 31), (56, 37), (56, 38), (56, 39), (56, 41), (56, 42), (56, 43), (56, 45), (56, 46), (56, 47), (56, 53), (56, 54), (56, 55), (56, 57), (56, 58), (56, 59), (56, 61), (56, 62), (56, 63), (60, 5), (60, 7), (60, 13), (60, 15), (60, 21), (60, 22), (60, 23), (60, 25), (60, 26), (60, 27), (60, 29), (60, 30), (60, 31), (60, 37), (60, 38), (60, 39), (60, 41), (60, 42), (60, 43), (60, 45), (60, 46), (60, 47), (60, 53), (60, 54), (60, 55), (60, 57), (60, 58), (60, 59), (60, 61), (60, 62), (60, 63)]

private def count : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0

private def readState (s i : Nat) : List Nat := (rawBlock s (i / 16)).getD (i % 16) []
private def readKey (s i : Nat) : Nat := (keyBlock s (i / 16)).getD (i % 16) 0

private def table : PEqualNP.Outside.V_meta_77305__k6_aux.Table := ⟨count, readState, readKey⟩

private def blocks : Nat → List Nat → Bool := table.blocks domain target pairs

private def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n+1,o => f o && span f n (o+1)

private theorem span_ok {f n o} (h : span f n o = true) :
    ∀ i, o ≤ i → i < o+n → f i = true := by
  induction n generalizing o with
  | zero => intro i lo hi; omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h
    intro i lo hi
    by_cases eq : i = o
    · simpa [eq] using h.1
    · exact ih h.2 i (by omega) (by omega)

private theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (A : ∀ i, lo ≤ i → i < mid → P i) (B : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := by
  intro i hlo hhi
  by_cases h : i < mid
  · exact A i hlo h
  · exact B i (by omega) hhi

end PEqualNP.Outside.V_meta_77305__k6_aux.Cert

namespace PEqualNP.Outside.V_meta_77305__k6_aux.Cert

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_4_0 :
    ∀ k, 0 ≤ k → k < 1 → blocks 4 (readState 4 k) = true :=
  span_ok (show span (fun k => blocks 4 (readState 4 k)) 1 0 = true from by decide +kernel)

private theorem all_4 :
    ∀ k, 0 ≤ k → k < 1 → blocks 4 (readState 4 k) = true :=
  span_4_0

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem span_5_0 :
    ∀ k, 0 ≤ k → k < 1 → blocks 5 (readState 5 k) = true :=
  span_ok (show span (fun k => blocks 5 (readState 5 k)) 1 0 = true from by decide +kernel)

private theorem all_5 :
    ∀ k, 0 ≤ k → k < 1 → blocks 5 (readState 5 k) = true :=
  span_5_0

private theorem allStates : ∀ d i, i < count d → blocks d (readState d i) = true := by
  intro d i hi
  have bound : d < 6 := by
    by_contra! large
    have zero : count d = 0 := by
      have sum : d = (d - 6) + 6 := by omega
      rw [sum]
      rfl
    omega
  interval_cases d
  · simp [count] at hi
  · simp [count] at hi
  · simp [count] at hi
  · simp [count] at hi
  · exact all_4 i (Nat.zero_le i) hi
  · exact all_5 i (Nat.zero_le i) hi

end PEqualNP.Outside.V_meta_77305__k6_aux.Cert

namespace PEqualNP.Outside.V_meta_77305__k6_aux.Cert

open PEqualNP.Outside.V_meta_77305__k6_aux

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem pairs_valid : ∀ p ∈ pairs, domain.testBit p.1 = domain.testBit p.2 ∧
    target.testBit p.1 ≠ target.testBit p.2 := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem good_seeds : table.checkSeeds cap pairs seeds = true := by decide +kernel

theorem rejects :
    ∀ s ≤ cap, ∀ S : Finset Nat, (∀ x ∈ S, x ∈ seeds) → Run domain target s S → False :=
  table.reject domain target cap pairs pairs_valid allStates seeds good_seeds

end PEqualNP.Outside.V_meta_77305__k6_aux.Cert

namespace PEqualNP.Outside.V_meta_77305__k6_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def f (x : Fin 6 → Bool) : Bool := (17213020425657819296 : Nat).testBit (tableIndex x)

private def point (r : Fin 64) (i : Fin 6) : Bool := r.val.testBit i.val

private theorem rawGood : ∀ x ∈ Cert.raw, Valid Cert.domain x := by
  unfold Valid
  decide +kernel

private theorem seeded : ∀ x ∈ Cert.raw, x ∈ Cert.seeds := by decide +kernel

private theorem sampleRows : ∀ r : Fin 64, Cert.raw.map (·.testBit r.val) = List.ofFn (point r) :=
  by decide +kernel

private theorem sampleValues : ∀ r : Fin 64, f (point r) = Cert.target.testBit r.val :=
  by decide +kernel

private theorem domain_eq (i : Nat) : Cert.domain.testBit i = true ↔ i < 64 := by
  change (2 ^ 64 - 1 : Nat).testBit i = true ↔ _
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

private def witness : Circuit :=
  ⟨[⟨.or, [5,4]⟩, ⟨.and, [6,3]⟩, ⟨.or, [7,2]⟩, ⟨.and, [6,1]⟩,
    ⟨.or, [9,0]⟩, ⟨.and, [8,10]⟩], 11⟩

theorem upper : HasCircuitSize 6 f 6 :=
  ⟨witness, by simp [witness, FanInTwo], by decide, by decide +kernel⟩

theorem lower : ∀ bound : Nat, HasCircuitSize 6 f bound → 6 ≤ bound := by
  intro bound has
  obtain ⟨C, fan, count, computes⟩ := has
  have output (r : Fin 64) : C.eval (List.ofFn (point r)) = Cert.target.testBit r.val :=
    (computes (point r)).trans (sampleValues r)
  have good : Valid Cert.domain Cert.target := rfl
  have nontrivial : Nonconstant Cert.domain Cert.target := by unfold Nonconstant; decide
  obtain ⟨cost, S, boundCost, input, run⟩ :=
    circuit_run fan domain_eq rawGood sampleRows output good nontrivial
  by_contra! no
  refine Cert.rejects cost (by unfold Cert.cap; omega) S ?_ run
  intro x h
  exact seeded _ (input _ h)

end PEqualNP.Outside.V_meta_77305__k6_aux


theorem PEqualNP.Outside.V_meta_77305__k6 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17213020425657819296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17213020425657819296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 6 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_77305__k6_aux.upper, PEqualNP.Outside.V_meta_77305__k6_aux.lower⟩
