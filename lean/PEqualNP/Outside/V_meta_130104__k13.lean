import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_130104__k13_aux

def readPacked : List Nat → Nat
  | [] => 0
  | w :: ws => w + (readPacked ws <<< 60)

namespace Step130104Sens

namespace CircuitNormalization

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

end CircuitNormalization

namespace CircuitNormalization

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

end CircuitNormalization

namespace CircuitNormalization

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

end CircuitNormalization

namespace CircuitNormalization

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

end CircuitNormalization
namespace Petersen1887.LiveSensitivity
open CircuitNormalization
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def Sense (d out : Nat) (src : Finset Nat) (wire row : Nat) : Prop :=
  d.testBit row = true ∧ ∃ q, d.testBit q = true ∧ out.testBit row ≠ out.testBit q ∧
    ∀ t ∈ src, t ≠ wire → t.testBit row = t.testBit q
def Clash (d out : Nat) (src : Finset Nat) (i j : Nat) : Prop :=
  i ≠ j ∧ ∃ x y, Sense d out src i x ∧ Sense d out src j x ∧
    Sense d out src i y ∧ Sense d out src j y ∧
    (i.testBit x ≠ i.testBit y ∨ j.testBit x ≠ j.testBit y)
def Palette (rel : Nat → Nat → Prop) (src : Finset Nat) (k : Nat) : Prop :=
  ∃ c : Nat → Nat, (∀ t ∈ src, c t < k) ∧ ∀ i ∈ src, ∀ j ∈ src, rel i j → c i ≠ c j
private theorem addColor {R : Nat → Nat → Prop} (ir : ∀ i, ¬R i i)
    {S k} (h : Palette R S k) (a : Nat) : Palette R (insert a S) (k+1) := by
  obtain ⟨c,lt,diff⟩ := h
  refine ⟨fun i => if i = a then k else c i, ?_, ?_⟩
  · intro t ht
    by_cases e : t = a
    · simp [e]
    · have mem := (Finset.mem_insert.mp ht).resolve_left e
      simpa [e] using Nat.lt_succ_of_lt (lt t mem)
  · intro i hi j hj hrel
    by_cases x : i = a <;> by_cases y : j = a
    · subst i; subst j; exact (ir a hrel).elim
    · have mem := (Finset.mem_insert.mp hj).resolve_left y
      simpa [x,y] using Nat.ne_of_gt (lt j mem)
    · have mem := (Finset.mem_insert.mp hi).resolve_left x
      simpa [x,y] using Nat.ne_of_lt (lt i mem)
    · simpa [x,y] using diff i ((Finset.mem_insert.mp hi).resolve_left x)
        j ((Finset.mem_insert.mp hj).resolve_left y) hrel
private theorem pullPalette {R Q : Nat → Nat → Prop} {A B : Finset Nat} {k : Nat}
    (mu : Nat → Nat) (mapMem : ∀ i ∈ A, mu i ∈ B)
    (mapEdge : ∀ i ∈ A, ∀ j ∈ A, R i j → Q (mu i) (mu j))
    (h : Palette Q B k) : Palette R A k := by
  obtain ⟨c,lt,diff⟩ := h
  exact ⟨fun i => c (mu i), fun i hi => lt _ (mapMem i hi),
    fun i hi j hj edge => diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge)⟩
private theorem vary {d out s S t r q} (run : Run d out s S)
    (dr : d.testBit r = true) (dq : d.testBit q = true) (sep : out.testBit r ≠ out.testBit q)
    (others : ∀ z ∈ S, z ≠ t → z.testBit r = z.testBit q) : t.testBit r ≠ t.testBit q := by
  intro equ
  apply sep
  apply run.agree r q (dr.trans dq.symm)
  intro z hz
  by_cases e : z = t
  · simpa [e] using equ
  · exact others z hz e
private def bop (c a b : Bool) := if c then a && b else a || b
private theorem binary_bit {d a b row} (c) (dr : d.testBit row = true) :
    (gateOut d c a b).testBit row = bop c (a.testBit row) (b.testBit row) := by
  cases c <;> simp [gateOut,bop,dr,Nat.testBit_and,Nat.testBit_or]
private theorem inverter_bit {d a row} (dr : d.testBit row = true) :
    (inverter d a).testBit row = !(a.testBit row) := by
  simp [inverter,dr,Nat.testBit_and,Nat.testBit_xor]
private theorem changeLeft (c x y b : Bool) (h : bop c x b ≠ bop c y b) :
    b = c ∧ bop c x b = x := by
  cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
private theorem changeRight (c a x y : Bool) (h : bop c a x ≠ bop c a y) :
    a = c ∧ bop c a x = x := by
  cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
private theorem opt_mem {tail : Finset Nat} {keep : Bool} {a z : Nat} :
    z ∈ optional tail keep a ↔ z ∈ tail ∨ (keep = true ∧ z = a) := by
  cases keep <;> simp [CircuitNormalization.optional, or_comm]
private def Uold (a : Nat) (tail : Finset Nat) := insert a tail
private def Ukid (d a : Nat) (keep : Bool) (tail : Finset Nat) :=
  insert (inverter d a) (optional tail keep a)
private def Bold (a b : Nat) (tail : Finset Nat) := insert a (insert b tail)
private def Bkid (d a b : Nat) (c ka kb : Bool) (tail : Finset Nat) :=
  insert (gateOut d c a b) (optional (optional tail kb b) ka a)
private theorem binary_members {d a b c ka kb tail v} :
    v ∈ Bkid d a b c ka kb tail ↔
    v = gateOut d c a b ∨ v ∈ tail ∨ (kb = true ∧ v = b) ∨ (ka = true ∧ v = a) := by
  simp only [Bkid,Finset.mem_insert,opt_mem,or_assoc]
private theorem unary_members {d a keep tail v} :
    v ∈ Ukid d a keep tail ↔ v = inverter d a ∨ v ∈ tail ∨ (keep = true ∧ v = a) := by
  simp only [Ukid,Finset.mem_insert,opt_mem]
private theorem mapClash {d out : Nat} {S T K : Finset Nat} (mu : Nat → Nat)
    (inj : ∀ i ∈ K, ∀ j ∈ K, Clash d out S i j → mu i ≠ mu j)
    (forward : ∀ i ∈ K, ∀ p, Sense d out S i p → Sense d out T (mu i) p)
    (bits : ∀ i ∈ K, ∀ p q, Sense d out S i p → Sense d out S i q →
      i.testBit p ≠ i.testBit q → (mu i).testBit p ≠ (mu i).testBit q)
    {i j} (hi : i ∈ K) (hj : j ∈ K) (edge : Clash d out S i j) :
    Clash d out T (mu i) (mu j) := by
  have ne := inj i hi j hj edge
  obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩ := edge
  exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
    diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
private def umap (d a i : Nat) := if i = a then inverter d a else i
private theorem unarySense {d out a row i tail keep} (an : a ∉ tail)
    (gone : i = a → keep = false) (h : Sense d out (Uold a tail) i row) :
    Sense d out (Ukid d a keep tail) (umap d a i) row := by
  obtain ⟨dr,q,dq,sep,same⟩ := h
  refine ⟨dr,q,dq,sep,?_⟩
  intro z hz ne
  rcases unary_members.mp hz with gz | tz | ⟨kept,az⟩
  · subst z
    by_cases hit : i = a
    · exact (ne (by simp [umap,hit])).elim
    · have base := same a (by simp [Uold]) (Ne.symm hit)
      simp [inverter_bit dr,inverter_bit dq,base]
  · apply same z (Finset.mem_insert_of_mem tz)
    intro e
    subst z
    by_cases hit : i = a
    · exact an (hit ▸ tz)
    · exact ne (by simp [umap,hit])
  · subst z
    apply same a (Finset.mem_insert_self _ _)
    intro h
    have v := gone h.symm
    simp [kept] at v
private theorem unaryCore {d out a tail keep k} (an : a ∉ tail)
    (fresh : inverter d a ∉ Uold a tail)
    (pal : Palette (Clash d out (Ukid d a keep tail)) (Ukid d a keep tail) k) :
    Palette (Clash d out (Uold a tail)) (optional tail (!keep) a) k := by
  let K := optional tail (!keep) a
  have gone (i : Nat) (hi : i ∈ K) : i = a → keep = false := by
    intro eq
    subst i
    rcases opt_mem.mp hi with inT | ⟨dropped,_⟩
    · exact (an inT).elim
    · simpa using dropped
  have old (i : Nat) (hi : i ∈ K) : i ∈ Uold a tail := by
    rcases opt_mem.mp hi with it | ⟨_,it⟩
    · exact Finset.mem_insert_of_mem it
    · exact Finset.mem_insert.mpr (Or.inl it)
  apply pullPalette (umap d a) _ _ pal
  · intro i hi
    by_cases hit : i = a
    · simp [umap,hit,Ukid]
    · have it : i ∈ tail := (opt_mem.mp hi).resolve_right (fun h => hit h.2)
      exact unary_members.mpr (by simp [umap,hit,it])
  · intro i hi j hj edge
    apply mapClash (K:=K) (umap d a) _ _ _ hi hj edge
    · intro u hu v hv ev
      have ne := ev.1
      by_cases ua : u = a <;> by_cases va : v = a
      · exact (ne (ua.trans va.symm)).elim
      · simp [umap,ua,va]
        exact fun eq => fresh (eq ▸ old v hv)
      · simp [umap,ua,va]
        exact fun eq => fresh (eq.symm ▸ old u hu)
      · simpa [umap,ua,va] using ne
    · intro u hu p sp
      exact unarySense an (gone u hu) sp
    · intro u _ p q sp sq diff
      by_cases hit : u = a
      · subst u
        simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
      · simpa [umap,hit] using diff
private def bmap (d a b : Nat) (c : Bool) (i : Nat) :=
  if i = a ∨ i = b then gateOut d c a b else i
private def core (a b : Nat) (ka kb : Bool) (tail : Finset Nat) :=
  optional (optional tail (!kb) b) (!ka) a
private theorem core_mem {a b ka kb tail i} :
    i ∈ core a b ka kb tail ↔ i ∈ tail ∨ (kb = false ∧ i = b) ∨ (ka = false ∧ i = a) := by
  cases ka <;> cases kb <;> simp [core,opt_mem,or_assoc]
private theorem binaryLift {d out a b row i tail c ka kb s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (goneA : i = a → ka = false) (goneB : i = b → kb = false)
    (child : Run d out s (Bkid d a b c ka kb tail)) (h : Sense d out (Bold a b tail) i row) :
    Sense d out (Bkid d a b c ka kb tail) (bmap d a b c i) row ∧
      (bmap d a b c i).testBit row = i.testBit row ∧
      (i = a → b.testBit row = c) ∧ (i = b → a.testBit row = c) := by
  obtain ⟨dr,q,dq,different,same⟩ := h
  have others : ∀ z ∈ Bkid d a b c ka kb tail, z ≠ bmap d a b c i →
      z.testBit row = z.testBit q := by
    intro z hz ne
    rcases binary_members.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
    · subst z
      by_cases inside : i = a ∨ i = b
      · exact (ne (by simp [bmap,inside])).elim
      · have ai : a ≠ i := fun e => inside (Or.inl e.symm)
        have bi : b ≠ i := fun e => inside (Or.inr e.symm)
        have ea := same a (by simp [Bold]) ai
        have eb := same b (by simp [Bold]) bi
        simp [binary_bit c dr,binary_bit c dq,ea,eb]
    · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
      intro eq
      subst z
      by_cases inside : i = a ∨ i = b
      · rcases inside with rfl | rfl
        · exact an zt
        · exact bn zt
      · exact ne (by simp [bmap,inside])
    · subst z
      apply same b (by simp [Bold])
      intro bi
      have drop := goneB bi.symm
      simp [keep] at drop
    · subst z
      apply same a (by simp [Bold])
      intro ai
      have drop := goneA ai.symm
      simp [keep] at drop
  refine ⟨⟨dr,q,dq,different,others⟩,?_⟩
  have change := vary child dr dq different others
  by_cases ia : i = a
  · subst i
    have eb := same b (by simp [Bold]) ab.symm
    have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit q) (b.testBit row) := by
      simpa [bmap,binary_bit c dr,binary_bit c dq,←eb] using change
    have fact := changeLeft c _ _ _ g
    exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun _ => fact.1, fun h => (ab h).elim⟩
  · by_cases ib : i = b
    · subst i
      have ea := same a (by simp [Bold]) ab
      have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit row) (b.testBit q) := by
        simpa [bmap,binary_bit c dr,binary_bit c dq,←ea] using change
      have fact := changeRight c _ _ _ g
      exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun h => (ia h).elim, fun _ => fact.1⟩
    · exact ⟨by simp [bmap,ia,ib], fun h => (ia h).elim, fun h => (ib h).elim⟩
private theorem binaryCore {d out a b c ka kb tail k s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (fresh : gateOut d c a b ∉ Bold a b tail)
    (child : Run d out s (Bkid d a b c ka kb tail))
    (pal : Palette (Clash d out (Bkid d a b c ka kb tail)) (Bkid d a b c ka kb tail) k) :
    Palette (Clash d out (Bold a b tail)) (core a b ka kb tail) k := by
  let K := core a b ka kb tail
  have before (i : Nat) (hi : i ∈ K) : i ∈ Bold a b tail := by
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
    · simp [Bold,eb]
    · simp [Bold,ea]
  have dropA (i : Nat) (hi : i ∈ K) : i = a → ka = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
    · exact (an ti).elim
    · exact (ab eb).elim
    · exact dropped
  have dropB (i : Nat) (hi : i ∈ K) : i = b → kb = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
    · exact (bn ti).elim
    · exact dropped
    · exact (ab ea.symm).elim
  have other (v w : Nat) (hv : v ∈ K) (ne : v ≠ w) (vi : v = a ∨ v = b)
      (wi : w = a ∨ w = b) {r} (sv : Sense d out (Bold a b tail) v r) : w.testBit r = c := by
    have tr := binaryLift ab an bn (dropA v hv) (dropB v hv) child sv
    rcases vi with va | vb <;> rcases wi with wa | wb
    · exact (ne (va.trans wa.symm)).elim
    · exact wb ▸ tr.2.2.1 va
    · exact wa ▸ tr.2.2.2 vb
    · exact (ne (vb.trans wb.symm)).elim
  apply pullPalette (bmap d a b c) _ _ pal
  · intro i hi
    by_cases inside : i = a ∨ i = b
    · simp [bmap,inside,Bkid]
    · have ti : i ∈ tail := by
        rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
        · exact ti
        · exact (inside (Or.inr eb)).elim
        · exact (inside (Or.inl ea)).elim
      exact binary_members.mpr (by simp [bmap,inside,ti])
  · intro i hi j hj edge
    apply mapClash (K:=K) (bmap d a b c) _ _ _ hi hj edge
    · intro v hv w hw oldEdge
      by_cases vi : v = a ∨ v = b <;> by_cases wi : w = a ∨ w = b
      · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩ := oldEdge
        have sv := (other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm
        have sw := (other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
        exact (contr.elim (fun h => h sv) (fun h => h sw)).elim
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq ▸ before w hw)
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq.symm ▸ before v hv)
      · simpa [bmap,vi,wi] using oldEdge.1
    · intro v hv p sp
      exact (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).1
    · intro v hv p q sp sq neq
      have ep := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).2.1
      have eq := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sq).2.1
      simpa [ep,eq] using neq
inductive BinRun (d out : Nat) : Nat → Finset Nat → Prop
  | done : BinRun d out 0 {out}
  | unary {b tail} (a : Nat) (keep : Bool) (an : a ∉ tail)
      (fresh : inverter d a ∉ insert a tail) (useful : Nonconstant d (inverter d a))
      (child : BinRun d out b (insert (inverter d a) (optional tail keep a))) :
      BinRun d out b (insert a tail)
  | binary {n tail} (a b : Nat) (c ka kb : Bool) (ab : a ≠ b) (an : a ∉ tail) (bn : b ∉ tail)
      (fresh : gateOut d c a b ∉ insert a (insert b tail)) (useful : Nonconstant d (gateOut d c a b))
      (child : BinRun d out n (insert (gateOut d c a b) (optional (optional tail kb b) ka a))) :
      BinRun d out (n+1) (insert a (insert b tail))
theorem BinRun.oldRun {d out n S} (h : BinRun d out n S) : ∃ s, Run d out s S := by
  induction h with
  | done => exact ⟨0,.done⟩
  | unary a keep an fresh u _ ih =>
    obtain ⟨s,run⟩ := ih
    exact ⟨s+1,.unary a keep an fresh u run⟩
  | binary a b c ka kb ab an bn fresh u _ ih =>
    obtain ⟨s,run⟩ := ih
    exact ⟨s+1,.binary a b c ka kb ab an bn fresh u run⟩
theorem binRun_of_run {d out s S} (h : Run d out s S) : ∃ b ≤ s, BinRun d out b S := by
  induction h with
  | done => exact ⟨0,le_rfl,.done⟩
  | unary a keep an fresh u _ ih =>
    obtain ⟨b,le,run⟩ := ih
    exact ⟨b,by omega,.unary a keep an fresh u run⟩
  | binary a b c ka kb ab an bn fresh u _ ih =>
    obtain ⟨m,le,run⟩ := ih
    exact ⟨m+1,by omega,.binary a b c ka kb ab an bn fresh u run⟩
private theorem noLoop (d out : Nat) (S : Finset Nat) : ∀ i, ¬Clash d out S i i :=
  fun _ h => h.1 rfl
theorem BinRun.color {d out b S} (h : BinRun d out b S) :
    ∃ k, Palette (Clash d out S) S k ∧ k + S.card ≤ b + 2 := by
  induction h with
  | done =>
    refine ⟨1,⟨fun _ => 0,by simp,?_⟩,by simp⟩
    intro i hi j hj e
    have eq := (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm
    exact (e.1 eq).elim
  | @unary b tail a keep an fresh _ _ ih =>
    obtain ⟨k,pal,lb⟩ := ih
    have hcore := unaryCore (d:=d) (a:=a) (keep:=keep) an fresh pal
    have nt : inverter d a ∉ tail := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep
    · refine ⟨k,?_,?_⟩
      · simpa [Uold,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Uold,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
        omega
  | @binary n tail a b c ka kb ab an bn fresh _ child ih =>
    obtain ⟨k,pal,lb⟩ := ih
    obtain ⟨s,run⟩ := child.oldRun
    have hcore := binaryCore (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
    have nt : gateOut d c a b ∉ tail := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d c a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d c a b ≠ b := fun e => fresh (by rw [e]; simp)
    cases ka <;> cases kb
    · refine ⟨k,?_,?_⟩
      · simpa [Bold,core,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore b
        simpa [Bold,core,CircuitNormalization.optional,Finset.insert_comm] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
        omega
    · refine ⟨k+2,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) (addColor (noLoop _ _ _) hcore b) a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
        omega
theorem circuit_palette {C : Circuit} (fan : FanInTwo C)
    {d out k : Nat} {raw : List Nat} {sample : Fin k → List Bool}
    (domain : ∀ i, d.testBit i = true ↔ i < k) (rawValid : ∀ v ∈ raw, Valid d v)
    (rawBits : ∀ i, raw.map (·.testBit i.val) = sample i)
    (target : ∀ i, C.eval (sample i) = out.testBit i.val)
    (masked : Valid d out) (nontrivial : Nonconstant d out) :
    ∃ S : Finset Nat, (∀ x ∈ S, x ∈ raw) ∧ ∃ m,
      Palette (Clash d out S) S m ∧ m + S.card ≤ C.size + 2 := by
  obtain ⟨s,S,sc,sub,run⟩ := circuit_run fan domain rawValid rawBits target masked nontrivial
  obtain ⟨b,bs,count⟩ := binRun_of_run run
  obtain ⟨m,pal,le⟩ := count.color
  exact ⟨S,sub,m,pal,by omega⟩
end Petersen1887.LiveSensitivity
namespace SixInputPrefix
open CircuitNormalization
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Petersen1887.LiveSensitivity
inductive TwoRun (d out : Nat) : Nat → Nat → Finset Nat → Prop
  | done : TwoRun d out 0 0 {out}
  | unary {s u : Nat} {tail : Finset Nat} (a : Nat) (keep : Bool)
      (notTail : a ∉ tail) (fresh : inverter d a ∉ insert a tail)
      (useful : Nonconstant d (inverter d a))
      (child : TwoRun d out s u (insert (inverter d a) (optional tail keep a))) :
      TwoRun d out s (u+1) (insert a tail)
  | binary {s u : Nat} {tail : Finset Nat} (a b : Nat) (conj ka kb : Bool)
      (distinct : a ≠ b) (aNew : a ∉ tail) (bNew : b ∉ tail)
      (fresh : gateOut d conj a b ∉ insert a (insert b tail))
      (useful : Nonconstant d (gateOut d conj a b))
      (child : TwoRun d out s u (insert (gateOut d conj a b) (optional (optional tail kb b) ka a))) :
      TwoRun d out (s+1) u (insert a (insert b tail))
theorem TwoRun.binRun {d out b u : Nat} {S : Finset Nat} (r : TwoRun d out b u S) :
    BinRun d out b S := by
  induction r with
  | done => exact .done
  | unary a k na fresh useful _ ih => exact .unary a k na fresh useful ih
  | binary a b op ka kb ne na nb fresh useful _ ih =>
    exact .binary a b op ka kb ne na nb fresh useful ih
theorem countRun {d out s : Nat} {S : Finset Nat} (r : Run d out s S) :
    ∃ b u, b + u = s ∧ TwoRun d out b u S := by
  induction r with
  | done => exact ⟨0,0,rfl,.done⟩
  | unary a k na fresh useful _ ih =>
    obtain ⟨b,u,count,run⟩ := ih
    exact ⟨b,u+1,by omega,.unary a k na fresh useful run⟩
  | binary a b op ka kb ne na nb fresh useful _ ih =>
    obtain ⟨bb,u,count,run⟩ := ih
    exact ⟨bb+1,u,by omega,.binary a b op ka kb ne na nb fresh useful run⟩
theorem root_live {d out s : Nat} {raw : List Nat} {S : Finset Nat}
    (r : Run d out s S) (sub : ∀ w ∈ S, w ∈ raw)
    (essential : ∀ x ∈ raw, ∃ i j, d.testBit i = d.testBit j ∧ out.testBit i ≠ out.testBit j ∧
      ∀ w ∈ raw, w ≠ x → w.testBit i = w.testBit j) : S = raw.toFinset := by
  ext x
  simp only [List.mem_toFinset]
  refine ⟨sub x, fun xraw => ?_⟩
  by_contra missing
  obtain ⟨i,j,dom,diff,other⟩ := essential x xraw
  exact diff (r.agree i j dom (fun w hw => other w (sub w hw) (fun eq => missing (eq ▸ hw))))
def full : Nat := 18446744073709551615
def target : Nat := 17362502824783389438
def roots : List Nat := [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]
def sample (r : Fin 64) : List Bool := List.ofFn (fun i : Fin 6 => r.val.testBit i.val)
private theorem dom : ∀ i, full.testBit i = true ↔ i < 64 := by
  intro i
  have mask : full = 2^64 - 1 := by decide
  rw [mask,Nat.testBit_two_pow_sub_one]
  simp
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem initial {C : Circuit} (fan : FanInTwo C)
    (rep : ∀ i : Fin 64, C.eval (sample i) = target.testBit i.val) :
    ∃ b u, b+u ≤ C.size ∧ TwoRun full target b u roots.toFinset := by
  have rawValid : ∀ x ∈ roots, Valid full x := by unfold Valid; decide
  have rawBits : ∀ i : Fin 64, roots.map (·.testBit i.val) = sample i := by decide
  obtain ⟨p,S,le,sub,run⟩ := circuit_run fan dom rawValid rawBits rep (by unfold Valid; decide) (by unfold Nonconstant; decide)
  have ess : ∀ x ∈ roots, ∃ i j : Fin 64, target.testBit i.val ≠ target.testBit j.val ∧
      ∀ w ∈ roots, w ≠ x → w.testBit i.val = w.testBit j.val := by decide
  have equal : S = roots.toFinset := root_live run sub (fun x hx => by
    obtain ⟨i,j,ne,other⟩ := ess x hx
    exact ⟨i.val,j.val,((dom i.val).2 i.isLt).trans ((dom j.val).2 j.isLt).symm,ne,other⟩)
  obtain ⟨b,u,c,r⟩ := countRun run
  exact ⟨b,u,by omega,equal ▸ r⟩
end SixInputPrefix
namespace SixInputPrefix
open CircuitNormalization
def insertWord (w : Nat) : List Nat → List Nat
  | [] => [w]
  | h :: t => if w ≤ h then w :: h :: t else h :: insertWord w t
private theorem memInsertWord {w x : Nat} (l : List Nat) :
    x ∈ insertWord w l ↔ x = w ∨ x ∈ l := by
  induction l with
  | nil => simp [insertWord]
  | cons h t ih =>
    by_cases le : w ≤ h
    · simp [insertWord, le]
    · simp [insertWord, le, ih, or_comm, or_left_comm]
def child (l : List Nat) (w a b : Nat) (ka kb : Bool) : List Nat :=
  insertWord w (l.filter (fun v => ((v != a) || ka) && ((v != b) || kb)))
theorem memChild {l w a b ka kb x} :
    x ∈ child l w a b ka kb ↔
      x = w ∨ (x ∈ l ∧ (x ≠ a ∨ ka = true) ∧ (x ≠ b ∨ kb = true)) := by
  simp [child,memInsertWord,Bool.and_eq_true, Bool.or_eq_true,and_assoc]
private theorem unarySet {S : Finset Nat} {l : List Nat} {a w : Nat} {keep : Bool}
    (eq : l.toFinset = insert a S) (missing : a ∉ S) :
    (child l w a a keep keep).toFinset = insert w (CircuitNormalization.optional S keep a) := by
  ext x
  rw [List.mem_toFinset, memChild, ← List.mem_toFinset, eq]
  cases keep <;> by_cases same : x=a <;> simp_all [CircuitNormalization.optional]
private theorem binarySet {S : Finset Nat} {l : List Nat} {a b w : Nat} {ka kb : Bool}
    (eq : l.toFinset = insert a (insert b S)) (ne : a ≠ b) (na : a ∉ S) (nb : b ∉ S) :
    (child l w a b ka kb).toFinset =
      insert w (CircuitNormalization.optional
        (CircuitNormalization.optional S kb b) ka a) := by
  ext x
  rw [List.mem_toFinset, memChild, ← List.mem_toFinset, eq]
  cases ka <;> cases kb <;> by_cases sa : x=a <;> by_cases sb : x=b <;>
    simp_all [CircuitNormalization.optional,or_comm,or_left_comm]
private theorem childSwap (l : List Nat) (w a b : Nat) (ka kb : Bool) :
    child l w b a kb ka = child l w a b ka kb := by
  simp only [child,Bool.and_comm]
private theorem gateSwap (d a b : Nat) (op : Bool) : gateOut d op b a = gateOut d op a b := by
  cases op <;> simp [gateOut, Nat.and_comm, Nat.or_comm]
def allowed (d : Nat) (l : List Nat) (z : Nat) := z != 0 && z != d && !l.contains z
private theorem accepted {d z} {l : List Nat} (nc : Nonconstant d z) (new : z ∉ l.toFinset) :
    allowed d l z = true := by
  have h : z ∉ l := by simpa using new
  simp [allowed,h,nc.1,nc.2]
def keepFlags := [false,true]
private theorem keepMem (b : Bool) : b ∈ keepFlags := by cases b <;> decide
def unaryChildren (d : Nat) (l : List Nat) : List (List Nat) :=
  l.flatMap fun a =>
    let z := inverter d a
    if allowed d l z then keepFlags.map (fun k => child l z a a k k) else []
def binaryChildren (d : Nat) (l : List Nat) : List (List Nat) :=
  l.flatMap fun a => l.flatMap fun b =>
    if b < a then keepFlags.flatMap (fun op =>
      let z := gateOut d op a b
      if allowed d l z then keepFlags.flatMap (fun ka => keepFlags.map (fun kb => child l z a b ka kb))
      else []) else []
private theorem uChild {d l a} (ha : a ∈ l) (k : Bool) (pass : allowed d l (inverter d a) = true) :
    child l (inverter d a) a a k k ∈ unaryChildren d l := by
  apply List.mem_flatMap.mpr
  refine ⟨a,ha,?_⟩
  simp only [pass,if_true]
  exact List.mem_map.mpr ⟨k,keepMem k,rfl⟩
private theorem bChildLt {d l a b} (ha : a ∈ l) (hb : b ∈ l) (lt : b<a) (op ka kb : Bool)
    (pass : allowed d l (gateOut d op a b) = true) :
    child l (gateOut d op a b) a b ka kb ∈ binaryChildren d l := by
  apply List.mem_flatMap.mpr
  refine ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩
  simp only [lt,if_true]
  apply List.mem_flatMap.mpr
  refine ⟨op,keepMem op,?_⟩
  simp only [pass,if_true]
  exact List.mem_flatMap.mpr ⟨ka,keepMem ka,List.mem_map.mpr ⟨kb,keepMem kb,rfl⟩⟩
private theorem bChild {d l a b} (ha : a ∈ l) (hb : b ∈ l) (ne : a ≠ b) (op ka kb : Bool)
    (pass : allowed d l (gateOut d op a b) = true) :
    child l (gateOut d op a b) a b ka kb ∈ binaryChildren d l := by
  rcases Nat.lt_or_gt_of_ne ne with lt|lt
  · have h := bChildLt (d := d) hb ha lt op kb ka (by simpa only [gateSwap d a b] using pass)
    rwa [gateSwap d a b, childSwap] at h
  · exact bChildLt ha hb lt op ka kb pass
theorem nextCase {d out b u : Nat} {S : Finset Nat} {l : List Nat}
    (r : TwoRun d out b u S) (repr : l.toFinset = S) :
    (b=0 ∧ u=0 ∧ l.toFinset={out}) ∨
    (∃ u', u=u'+1 ∧ ∃ t ∈ unaryChildren d l, TwoRun d out b u' t.toFinset) ∨
    (∃ b', b=b'+1 ∧ ∃ t ∈ binaryChildren d l, TwoRun d out b' u t.toFinset) := by
  cases r with
  | done => exact Or.inl ⟨rfl,rfl,repr⟩
  | unary a k na fresh nc run =>
    have ha : a ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have pass := accepted nc (repr ▸ fresh)
    exact Or.inr (Or.inl ⟨_,rfl,_,uChild ha k pass,(unarySet repr na).symm ▸ run⟩)
  | binary a b op ka kb ne na nb fresh nc run =>
    have ha : a ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have hb : b ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have pass := accepted nc (repr ▸ fresh)
    exact Or.inr (Or.inr ⟨_,rfl,_,bChild ha hb ne op ka kb pass,(binarySet repr ne na nb).symm ▸ run⟩)
end SixInputPrefix
namespace SixInputPrefix
structure State where
  words : List Nat
  bin : Nat
  inv : Nat
deriving BEq, DecidableEq
def Possible (d out : Nat) (s : State) : Prop :=
  ∃ b u, b ≤ s.bin ∧ u ≤ s.inv ∧ TwoRun d out b u s.words.toFinset
def doneAt (out : Nat) (s : State) : Bool :=
  s.words.contains out && s.words.all (· == out)
def children (d : Nat) (s : State) : List State :=
  (if s.inv = 0 then [] else (unaryChildren d s.words).map fun t => ⟨t,s.bin,s.inv-1⟩) ++
  (if s.bin = 0 then [] else (binaryChildren d s.words).map fun t => ⟨t,s.bin-1,s.inv⟩)
theorem completeStep {d out : Nat} {s : State} (fits : Possible d out s) :
    doneAt out s = true ∨ ∃ t ∈ children d s, Possible d out t := by
  obtain ⟨b,u,bfit,ufit,run⟩ := fits
  rcases nextCase run rfl with term|⟨u',eq,t,mem,kid⟩|⟨b',eq,t,mem,kid⟩
  · left
    have has : out ∈ s.words := by rw [← List.mem_toFinset,term.2.2]; simp
    have all (x : Nat) (hx : x ∈ s.words) : (x == out) = true := by
      rw [← List.mem_toFinset,term.2.2] at hx
      exact beq_iff_eq.mpr (Finset.mem_singleton.mp hx)
    exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr has,List.all_eq_true.mpr all⟩
  · right
    have nz : s.inv ≠ 0 := by omega
    let z : State := ⟨t,s.bin,s.inv-1⟩
    refine ⟨z,List.mem_append_left _ ?_,b,u',bfit,?_,kid⟩
    · simp only [nz,ite_false]
      exact List.mem_map.mpr ⟨t,mem,rfl⟩
    · change u' ≤ s.inv-1
      omega
  · right
    have nz : s.bin ≠ 0 := by omega
    let z : State := ⟨t,s.bin-1,s.inv⟩
    refine ⟨z,List.mem_append_right _ ?_,b',u,?_,ufit,kid⟩
    · simp only [nz,ite_false]
      exact List.mem_map.mpr ⟨t,mem,rfl⟩
    · change b' ≤ s.bin-1
      omega
def covered (d out : Nat) (prune next : State → Bool) (s : State) : Bool :=
  prune s || (!doneAt out s && (children d s).all (fun t => prune t || next t))
theorem coveredSound {d out : Nat} {prune next : State → Bool}
    (cut : ∀ s, prune s = true → ¬ Possible d out s)
    (after : ∀ s, next s = true → ¬ Possible d out s)
    {s : State} (gate : covered d out prune next s = true) : ¬ Possible d out s := by
  rcases Bool.or_eq_true_iff.mp gate with first|rest
  · exact cut _ first
  obtain ⟨notDone,all⟩ := Bool.and_eq_true_iff.mp rest
  intro yes
  rcases completeStep yes with terminal|⟨t,mem,poss⟩
  · simp [terminal] at notDone
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all t mem) with failed|listed
  · exact cut t failed poss
  · exact after t listed poss
theorem layerSound {d out : Nat} {prune next : State → Bool}
    (cut : ∀ s, prune s = true → ¬ Possible d out s)
    (after : ∀ s, next s = true → ¬ Possible d out s)
    {bank : List State} (checks : bank.all (covered d out prune next) = true) :
    ∀ s ∈ bank, ¬ Possible d out s := by
  intro s hs
  exact coveredSound cut after (List.all_eq_true.mp checks s hs)
end SixInputPrefix
namespace MorningSuffix
open CircuitNormalization
def RowLe (s : Finset Nat) (r q : Nat) : Prop :=
  ∀ w ∈ s, w.testBit r = true → w.testBit q = true
def Ranked (d out : Nat) (s : Finset Nat) (nots : Nat) : Prop :=
  ∃ h : Nat → Nat, (∀ r, h r < 2 ^ nots) ∧
    ∀ r q, d.testBit r = true → d.testBit q = true → RowLe s r q →
      h r ≤ h q ∧ (h r = h q → out.testBit r = true → out.testBit q = true)
theorem rank_done (d out : Nat) : Ranked d out {out} 0 := by
  refine ⟨fun _ => 0, by simp, ?_⟩
  intro r q dr dq sub
  exact ⟨le_rfl,fun _ => sub out (Finset.mem_singleton_self _)⟩
private theorem memOpt {s : Finset Nat} {b : Bool} {a w : Nat} :
    w ∈ optional s b a ↔ w ∈ s ∨ (b = true ∧ w = a) := by
  cases b <;> simp [CircuitNormalization.optional,or_comm]
theorem rank_binary {d out a b k : Nat} {ss : Finset Nat} {op ka kb : Bool}
    (prev : Ranked d out (insert (gateOut d op a b) (optional (optional ss kb b) ka a)) k) :
    Ranked d out (insert a (insert b ss)) k := by
  obtain ⟨h,rng,prior⟩ := prev
  refine ⟨h,rng,?_⟩
  intro r q dr dq sub
  apply prior r q dr dq
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | mem
  · have A := sub a (Finset.mem_insert_self _ _)
    have B := sub b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    cases op <;> simp [gateOut,Nat.testBit_and,Nat.testBit_or,dr,dq] <;> tauto
  · rcases memOpt.mp mem with mem | ⟨_,rfl⟩
    · rcases memOpt.mp mem with base | ⟨_,rfl⟩
      · exact sub w (by simp [base])
      · exact sub _ (by simp)
    · exact sub _ (by simp)
theorem rank_unary {d out a k : Nat} {ss : Finset Nat} {keep : Bool}
    (prev : Ranked d out (insert (inverter d a) (optional ss keep a)) k) :
    Ranked d out (insert a ss) (k+1) := by
  obtain ⟨h,rng,prior⟩ := prev
  let f (r : Nat) := (if a.testBit r then 2^k else 0) + h r
  refine ⟨f,?_,?_⟩
  · intro r
    have hr := rng r
    simp only [f,pow_succ]; split <;> omega
  · intro r q dr dq sub
    have mono := sub a (Finset.mem_insert_self _ _)
    by_cases same : a.testBit r = a.testBit q
    · have child : RowLe (insert (inverter d a) (optional ss keep a)) r q := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | mem
        · simp [inverter,Nat.testBit_xor,Nat.testBit_and,dr,dq,same]
        · rcases memOpt.mp mem with h | ⟨_,rfl⟩
          · exact sub w (by simp [h])
          · exact mono
      obtain ⟨le,stable⟩ := prior r q dr dq child
      simp only [f,same]
      exact ⟨by omega,fun eq => stable (by omega)⟩
    · have ar : a.testBit r = false := by cases e : a.testBit r <;> simp_all
      have aq : a.testBit q = true := by cases e : a.testBit q <;> simp_all
      have hr := rng r
      simp only [f,ar,aq,Bool.false_eq_true,if_false,if_true,zero_add]
      exact ⟨by omega,fun eq => False.elim (by omega)⟩
def successiveDrops (out r : Nat) : List Nat → Nat
  | [] => 0
  | q :: rest => (if out.testBit r && !out.testBit q then 1 else 0) + successiveDrops out q rest
def orderedChain (d : Nat) (s : Finset Nat) (r : Nat) : List Nat → Prop
  | [] => d.testBit r = true
  | q :: rest => d.testBit r = true ∧ RowLe s r q ∧ orderedChain d s q rest
theorem orderedChain_head {d r : Nat} {s : Finset Nat} {xs : List Nat} (hc : orderedChain d s r xs) :
    d.testBit r = true := by cases xs <;> simp_all [orderedChain]
theorem inversion_bound {d out k r : Nat} {s : Finset Nat} {xs : List Nat} (rank : Ranked d out s k)
    (chain : orderedChain d s r xs) : successiveDrops out r xs < 2^k := by
  obtain ⟨h,rng,stable⟩ := rank
  suffices h r + successiveDrops out r xs < 2^k by omega
  induction xs generalizing r with
  | nil => simpa [successiveDrops] using rng r
  | cons q rest ih =>
    obtain ⟨dr,sub,tail⟩ := chain
    have sum := ih tail
    obtain ⟨le,eq⟩ := stable r q dr (orderedChain_head tail) sub
    by_cases drop : out.testBit r = true ∧ out.testBit q = false
    · have ne : h r ≠ h q := by intro e; have := eq e drop.1; simp_all
      simp only [successiveDrops,drop.1,drop.2,Bool.not_false,Bool.and_self,if_true]
      omega
    · have zero : (out.testBit r && !out.testBit q) = false := by cases a : out.testBit r <;> cases b : out.testBit q <;> simp_all
      simp only [successiveDrops,zero,Bool.false_eq_true,if_false,zero_add]
      omega
end MorningSuffix
namespace MorningSuffix
def rowLeB (ws : List Nat) (r q : Nat) : Bool :=
  ws.all (fun w => !w.testBit r || w.testBit q)
def chainB (d : Nat) (ws : List Nat) (r : Nat) : List Nat → Bool
  | [] => d.testBit r
  | q :: xs => d.testBit r && rowLeB ws r q && chainB d ws q xs
theorem rowLeB_sound {ws : List Nat} {r q : Nat} (ok : rowLeB ws r q = true) :
    RowLe ws.toFinset r q := by
  intro w hw hr
  have val := List.all_eq_true.mp ok w (List.mem_toFinset.mp hw)
  simpa [hr] using val
theorem chainB_sound {d : Nat} {ws : List Nat} {r : Nat} {xs : List Nat} (ok : chainB d ws r xs = true) :
    orderedChain d ws.toFinset r xs := by
  induction xs generalizing r with
  | nil => exact ok
  | cons q xs ih =>
    simp only [chainB,Bool.and_eq_true_iff] at ok
    exact ⟨ok.1.1,rowLeB_sound ok.1.2,ih ok.2⟩
end MorningSuffix
namespace MorningSuffix
open SixInputPrefix
theorem ranked_of_run {d out b u : Nat} {s : Finset Nat} (run : TwoRun d out b u s) :
    Ranked d out s u := by
  induction run with
  | done => exact rank_done _ _
  | unary _ _ _ _ _ _ ih => exact rank_unary ih
  | binary _ _ _ _ _ _ _ _ _ _ _ ih => exact rank_binary ih
theorem checked_chain_bound {d out b u r : Nat} {ws xs : List Nat}
    (run : TwoRun d out b u ws.toFinset) (h : chainB d ws r xs = true) :
    successiveDrops out r xs < 2^u :=
  inversion_bound (ranked_of_run run) (chainB_sound h)
end MorningSuffix
namespace MorningSuffix
def varies (scope w : Nat) : Bool :=
  let yes := scope &&& w
  yes != 0 && yes != scope
private theorem bit_if_ne_zero {w : Nat} (nz : w ≠ 0) : ∃ r, w.testBit r = true := by
  by_contra! no
  apply nz
  exact Nat.eq_of_testBit_eq (fun i => by simpa using no i)
theorem varies_pair {scope w : Nat} (ok : varies scope w = true) :
    ∃ r q, scope.testBit r = true ∧ scope.testBit q = true ∧ w.testBit r ≠ w.testBit q := by
  obtain ⟨yes,ne⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨r,hr⟩ := bit_if_ne_zero (bne_iff_ne.mp yes)
  rw [Nat.testBit_and,Bool.and_eq_true_iff] at hr
  have neg : ∃ q, scope.testBit q = true ∧ w.testBit q = false := by
    by_contra! no
    apply (bne_iff_ne.mp ne)
    apply Nat.eq_of_testBit_eq
    intro i
    cases e : scope.testBit i <;> simp_all [Nat.testBit_and]
  obtain ⟨q,hq,hv⟩ := neg
  exact ⟨r,q,hr.1,hq,by simp [hr.2,hv]⟩
def sensorEdge (a b : Nat × Nat) : Bool :=
  let shared := a.2 &&& b.2
  varies shared a.1 || varies shared b.1
end MorningSuffix
namespace MorningSuffix
def failureMask (mono : Bool) (pos neg : Nat) := if mono then pos ^^^ (pos &&& neg) else pos ^^^ neg
end MorningSuffix
namespace MorningSuffix.Matrix
open SixInputPrefix
def tile (s : Nat) (f : Nat→Nat) : Nat→Nat
  | 0 => 0
  | n+1 => 2^s * tile s (fun x => f (x+1)) n + f 0
theorem tileBit (s : Nat) (f : Nat→Nat) (bounded : ∀ k, f k < 2^s) (n a p : Nat) (hp : p<s) :
    (tile s f n).testBit (s*a+p) = (decide (a<n) && (f a).testBit p) := by
  induction n generalizing f a with
  | zero => simp [tile]
  | succ n ih =>
    rw [tile,Nat.testBit_two_pow_mul_add _ (bounded 0)]
    cases a with
    | zero => simp [hp]
    | succ a =>
      have eq : s*(a+1)+p = s+(s*a+p) := by simp [Nat.mul_add,Nat.add_comm,Nat.add_left_comm]
      have ge : ¬ s+(s*a+p)<s := by omega
      simp only [eq,ge,ite_false,Nat.add_sub_cancel_left]
      simpa using ih (fun x=>f (x+1)) (fun k=>bounded _) a
theorem tileMul (s : Nat) (f : Nat→Nat) (n w : Nat) :
    tile s f n * w = tile s (fun x => f x * w) n := by
  induction n generalizing f with
  | zero => simp [tile]
  | succ n ih =>
    simp only [tile,Nat.add_mul,Nat.mul_assoc]
    rw [ih]
def grid (s : Nat) := tile s (fun _ => 1) 64
def clip (w : Nat) := w &&& full
def rows (w : Nat) := grid 128 * clip w
def diagonal (w : Nat) := (grid 127 * clip w) &&& grid 128
def cols (w : Nat) := diagonal w * full
private theorem clipBound (w : Nat) : clip w < 2^64 := Nat.and_lt_two_pow w (by decide)
private theorem clipBit (w r : Nat) (hr : r<64) : (clip w).testBit r = w.testBit r := by
  have f : full.testBit r = true := by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
  simp [clip,Nat.testBit_and,f]
theorem diagonal_eq (w : Nat) : diagonal w = tile 128 (fun q=> if (clip w).testBit q then 1 else 0) 64 := by
  apply Nat.eq_of_testBit_eq
  intro j
  let q:=j/128
  let p:=j % 128
  have hp : p<128 := Nat.mod_lt _ (by decide)
  have pos : 128*q+p=j := by dsimp [q,p];omega
  simp only [diagonal,grid,tileMul,Nat.one_mul,Nat.testBit_and]
  rw [←pos,tileBit 128 (fun _=>1) (by intro; decide) 64 q p hp,
    tileBit 128 (fun t => if (clip w).testBit t then 1 else 0) (by intro t;split <;> decide) 64 q p hp]
  by_cases hq : q<64
  · by_cases z : p=0
    · rw [z]
      have align : 128*q+0 = 127*q+q := by omega
      rw [align,tileBit 127 (fun _=>clip w) (by intro; exact lt_trans (clipBound w) (by decide)) 64 q q (by omega)]
      cases h : (clip w).testBit q <;> simp [hq,h]
    · have one : (1 : Nat).testBit p = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
      cases h : (clip w).testBit q <;> simp [hq,h,one]
  · simp [hq]
theorem rows_eq (w : Nat) : rows w = tile 128 (fun _=>clip w) 64 := by simp [rows,grid,tileMul]
theorem cols_eq (w : Nat) : cols w = tile 128 (fun q=> if (clip w).testBit q then full else 0) 64 := by
  rw [cols,diagonal_eq,tileMul]
  congr 1
  funext q
  split <;> simp
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix
def sparseTarget := rows target &&& cols (full ^^^ target)
def bad (mono : Bool) : List Nat → Nat
  | [] => 0
  | w::ws => failureMask mono (rows w) (cols w) ||| bad mono ws
def cuts (mono : Bool) (ws : List Nat) : Bool := (sparseTarget &&& bad mono ws) != sparseTarget
private theorem rbit (w q p : Nat) (hq : q<64) (hp : p<128) :
    (rows w).testBit (128*q+p) = (clip w).testBit p := by
  rw [rows_eq,tileBit 128 (fun _=>clip w) (by intro;exact lt_trans (clipBound _) (by decide)) 64 q p hp]
  simp [hq]
private theorem cbit (w q p : Nat) (hq : q<64) (hp : p<64) :
    (cols w).testBit (128*q+p) = w.testBit q := by
  rw [cols_eq,tileBit 128 (fun t=>if (clip w).testBit t then full else 0) (by intro;split <;> decide) 64 q p (by omega),clipBit _ _ hq]
  have f : full.testBit p = true := by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hp]
  cases h : w.testBit q <;> simp [hq,h,f]
theorem witness {mono : Bool} {ws : List Nat} (ok : cuts mono ws = true) :
    ∃ p q, full.testBit p = true ∧ full.testBit q = true ∧ target.testBit p = true ∧ target.testBit q = false ∧
      ∀ w∈ws, (if mono then w.testBit p && !(w.testBit q) else xor (w.testBit p) (w.testBit q)) = false := by
  have ne := bne_iff_ne.mp ok
  obtain ⟨j,hj⟩ : ∃ j, (sparseTarget &&& bad mono ws).testBit j ≠ sparseTarget.testBit j := by
    by_contra! no
    exact ne (Nat.eq_of_testBit_eq no)
  rw [Nat.testBit_and] at hj
  have h : sparseTarget.testBit j=true ∧ (bad mono ws).testBit j=false := by
    cases h1 : sparseTarget.testBit j <;> cases h2 : (bad mono ws).testBit j <;> simp_all
  let q:=j/128
  let p:=j % 128
  have hp0 : p<128 := Nat.mod_lt _ (by decide)
  have eq : 128*q+p=j := by dsimp [q,p];omega
  have hit := h.1
  rw [←eq,sparseTarget,Nat.testBit_and,Bool.and_eq_true_iff] at hit
  have raw := hit.1
  rw [rows_eq,tileBit 128 _ (by intro; exact lt_trans (clipBound _) (by decide)) 64 q p hp0,Bool.and_eq_true_iff,decide_eq_true_eq] at raw
  have hq := raw.1
  have hp : p<64 := by
    by_contra! ge
    have no := Nat.testBit_lt_two_pow (x:=clip target) (i:=p) (lt_of_lt_of_le (clipBound target) (Nat.pow_le_pow_right (by decide) ge))
    exact Bool.noConfusion (no.symm.trans raw.2)
  have dom (r : Nat) (hr : r<64) : full.testBit r=true := by
    rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
  have neg := hit.2
  rw [cbit _ _ _ hq hp,Nat.testBit_xor,dom _ hq] at neg
  refine ⟨p,q,dom _ hp,dom _ hq,by simpa [clipBit _ _ hp] using raw.2,by simpa using neg,?_⟩
  intro w hw
  have clear {vs : List Nat} (h : (bad mono vs).testBit j=false) (inc : w∈vs) :
      (failureMask mono (rows w) (cols w)).testBit j = false := by
    induction vs with
    | nil => simp at inc
    | cons x xs ih =>
      simp only [bad,Nat.testBit_or,Bool.or_eq_false_iff] at h
      rcases List.mem_cons.mp inc with same|rest
      · exact same ▸ h.1
      · exact ih h.2 rest
  have result := clear h.2 hw
  rw [←eq] at result
  cases mono <;> simp only [failureMask,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_and,Nat.testBit_xor,rbit _ _ _ hq hp0,cbit _ _ _ hq hp,clipBit _ _ hp] at result ⊢ <;>
    cases a : w.testBit p <;> cases b : w.testBit q <;> simp_all
theorem cutsSound {s : State} (ok : cuts (s.inv==0) s.words = true) : ¬ Possible full target s := by
  obtain ⟨p,q,dp,dq,op,oq,agree⟩ := witness ok
  rintro ⟨b,u,_,fit,run⟩
  by_cases h : s.inv=0
  · have eu : u=0 := by omega
    subst u
    obtain ⟨rank,bound,stable⟩ := ranked_of_run run
    have le : RowLe s.words.toFinset p q := by
      intro w hw wp
      have f := agree w (List.mem_toFinset.mp hw)
      simpa [h,wp] using f
    have eq : rank p = rank q := by have bp := bound p; have bq := bound q; simp at bp bq; omega
    have cq := (stable p q dp dq le).2 eq op
    simp_all
  · obtain ⟨_,path⟩ := run.binRun.oldRun
    have eo := path.agree p q (dp.trans dq.symm) (by
      intro w hw
      have f := agree w (List.mem_toFinset.mp hw)
      cases a : w.testBit p <;> cases b : w.testBit q <;> simp_all)
    simp_all
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
def collapse (stride : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1,x =>
    let a := collapse stride n x
    a ||| (a >>> (stride*2^n))
theorem collapse_witness {stride n x j : Nat} (hit : (collapse stride n x).testBit j = true) :
    ∃ q < 2^n, x.testBit (stride*q+j)=true := by
  induction n generalizing j with
  | zero => exact ⟨0,by decide,by simpa [collapse] using hit⟩
  | succ n ih =>
    simp only [collapse,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at hit
    rcases hit with h|h
    · obtain ⟨q,hq,yes⟩ := ih h
      exact ⟨q,by rw [Nat.pow_succ];omega,yes⟩
    · obtain ⟨q,hq,yes⟩ := ih h
      refine ⟨q+2^n,by rw [Nat.pow_succ];omega,?_⟩
      simpa [Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using yes
def pairTargets := rows full &&& (rows target ^^^ cols target)
def difTable (ws : List Nat) := ws.map (fun w => (w,rows w ^^^ cols w))
def except (i : Nat) (ds : List (Nat × Nat)) : Nat :=
  ds.foldr (fun p acc => if p.1 = i then acc else p.2 ||| acc) 0
def sensitive (ds : List (Nat × Nat)) (i : Nat) :=
  collapse 128 6 (pairTargets ^^^ (pairTargets &&& except i ds)) &&& full
private theorem inExcept {w i p val : Nat} {ds : List (Nat × Nat)} (mem : (w,val) ∈ ds)
    (ne : w ≠ i) (h : val.testBit p=true) : (except i ds).testBit p=true := by
  induction ds with
  | nil => simp at mem
  | cons cur tail ih =>
    rcases List.mem_cons.mp mem with eq|later
    · subst cur; simp [except,ne,Nat.testBit_or,h]
    · by_cases same : cur.1=i
      · simpa [except,same] using ih later
      · simp only [except,List.foldr_cons,same,ite_false,Nat.testBit_or,Bool.or_eq_true]; exact Or.inr (ih later)
theorem sens_sound {w r : Nat} {ws : List Nat}
    (hit : (sensitive (difTable ws) w).testBit r=true) : Sense full target ws.toFinset w r := by
  simp only [sensitive,Nat.testBit_and,Bool.and_eq_true_iff] at hit
  obtain ⟨q,hq,yes⟩ := collapse_witness hit.1
  have dom (i : Nat) : full.testBit i = true ↔ i<64 := by
    rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one]
    simp
  have hr := (dom r).mp hit.2
  change q<64 at hq
  have atBit (v : Nat) : (rows v).testBit (128*q+r)=v.testBit r ∧ (cols v).testBit (128*q+r)=v.testBit q := by
    have bound (n : Nat) : clip n < 2^64 := Nat.and_lt_two_pow _ (by decide)
    constructor
    · rw [rows_eq,tileBit 128 _ (by intro;exact lt_trans (bound _) (by decide)) 64 q r (by omega)]
      simp [hq,clip,Nat.testBit_and,hit.2]
    · rw [cols_eq,tileBit 128 _ (by intro;split <;> decide) 64 q r (by omega)]
      cases e : v.testBit q <;> simp [hq,clip,Nat.testBit_and,e,(dom q).mpr hq,hit.2]
  have good : pairTargets.testBit (128*q+r) = true ∧ (except w (difTable ws)).testBit (128*q+r) = false := by
    rw [Nat.testBit_xor,Nat.testBit_and] at yes
    cases a : pairTargets.testBit (128*q+r) <;> cases b : (except w (difTable ws)).testBit (128*q+r) <;> simp_all
  have yesPair := good.1
  simp only [pairTargets,Nat.testBit_and,Nat.testBit_xor,(atBit full).1,(atBit target).1,(atBit target).2,hit.2,Bool.true_and] at yesPair
  refine ⟨hit.2,q,(dom q).mpr hq,?_,?_⟩
  · intro eq; simp [eq] at yesPair
  · intro v hv ne
    have inside : (v,rows v ^^^ cols v)∈difTable ws :=
      List.mem_map.mpr ⟨v,List.mem_toFinset.mp hv,rfl⟩
    by_contra diff
    have d : (rows v ^^^ cols v).testBit (128*q+r) = true := by
      rw [Nat.testBit_xor,(atBit v).1,(atBit v).2]
      cases a : v.testBit r <;> cases b : v.testBit q <;> simp_all
    have falseBit := inExcept inside ne d
    rw [good.2] at falseBit
    contradiction
theorem matrixEdge_sound {i j : Nat} {ws : List Nat} (ne : i ≠ j)
    (pass : sensorEdge (i,sensitive (difTable ws) i) (j,sensitive (difTable ws) j) = true) :
    Clash full target ws.toFinset i j := by
  let shared := sensitive (difTable ws) i &&& sensitive (difTable ws) j
  have both (r : Nat) (h : shared.testBit r = true) : Sense full target ws.toFinset i r ∧ Sense full target ws.toFinset j r := by
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp (by simpa only [shared,Nat.testBit_and] using h)
    exact ⟨sens_sound x,sens_sound y⟩
  change varies shared i || varies shared j = true at pass
  rcases Bool.or_eq_true_iff.mp pass with l | h
  · obtain ⟨r,q,hr,hq,diff⟩ := varies_pair l
    exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inl diff⟩
  · obtain ⟨r,q,hr,hq,diff⟩ := varies_pair h
    exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inr diff⟩
def matrixClique (ws vs : List Nat) (budget : Nat) : Bool :=
  decide (ws.Nodup ∧ vs.Nodup ∧ budget+2 < ws.length+vs.length) &&
    vs.all (fun i => ws.contains i) &&
    (let diffs := difTable ws
     let sensors := vs.map (fun w => (w,sensitive diffs w))
     sensors.all (fun a => sensors.all (fun b => decide (b.1 ≤ a.1) || sensorEdge a b)))
theorem matrixClique_sound {s : State} {vs : List Nat}
    (pass : matrixClique s.words vs s.bin = true) : ¬Possible full target s := by
  simp only [matrixClique,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem,
    Bool.or_eq_true] at pass
  obtain ⟨⟨⟨nd,nv,high⟩,included⟩,covered⟩ := pass
  rintro ⟨b,u,hb,hu,run⟩
  obtain ⟨m,⟨c,small,proper⟩,fit⟩ := run.binRun.color
  have distinct {i j : Nat} (hi : i ∈ vs) (hj : j ∈ vs) (lt : i < j) : c i ≠ c j := by
    have get (k : Nat) (hk : k ∈ vs) :
        (k,sensitive (difTable s.words) k) ∈ vs.map (fun w => (w,sensitive (difTable s.words) w)) :=
      List.mem_map.mpr ⟨k,hk,rfl⟩
    have clause := covered _ (get i hi) _ (get j hj)
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (clause.resolve_left (Nat.not_le.mpr lt))
    exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
  let color (i : vs.toFinset) : Fin m := ⟨c i.val,small i.val (List.mem_toFinset.mpr (included _ (List.mem_toFinset.mp i.property)))⟩
  have injection : Function.Injective color := by
    intro i j equal
    apply Subtype.ext
    have eq := congrArg Fin.val equal
    change c i.val = c j.val at eq
    rcases lt_trichotomy i.val j.val with lt|e|gt
    · exact False.elim (distinct (List.mem_toFinset.mp i.property) (List.mem_toFinset.mp j.property) lt eq)
    · exact e
    · exact False.elim (distinct (List.mem_toFinset.mp j.property) (List.mem_toFinset.mp i.property) gt eq.symm)
  have count := Fintype.card_le_of_injective _ injection
  simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at count
  rw [List.toFinset_card_of_nodup nd] at fit
  omega
end MorningSuffix.Matrix
namespace MorningSuffix
open SixInputPrefix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def rootState (b u : Nat) : State := ⟨roots,b,u⟩
end MorningSuffix
namespace Petersen1887.LiveSensitivity
def Binate (d out : Nat) (S : Finset Nat) (w : Nat) : Prop :=
  ∃ r q, Sense d out S w r ∧ Sense d out S w q ∧ out.testBit r = out.testBit q ∧ w.testBit r ≠ w.testBit q
namespace MarkedProof
open CircuitNormalization
def MColor (R : Nat → Nat → Prop) (P : Nat → Prop) (S : Finset Nat) (k : Nat) :=
  ∃ c : Nat → Nat, (∀ t∈S, c t<k) ∧ (∀ i∈S, ∀ j∈S, R i j → c i≠c j) ∧ (∀ i∈S, P i → 0<c i) ∧ 0<k
private theorem addColor {R : Nat → Nat → Prop} (ir : ∀ i, ¬R i i)
    {P S k} (h : MColor R P S k) (a : Nat) : MColor R P (insert a S) (k+1) := by
  obtain ⟨c,lt,diff,positive,nonzero⟩ := h
  refine ⟨fun i => if i = a then k else c i, ?_, ?_, ?_, by omega⟩
  · intro t ht
    by_cases e : t = a
    · simp [e]
    · have mem := (Finset.mem_insert.mp ht).resolve_left e
      simpa [e] using Nat.lt_succ_of_lt (lt t mem)
  · intro i hi j hj hrel
    by_cases x : i = a <;> by_cases y : j = a
    · subst i; subst j; exact (ir a hrel).elim
    · have mem := (Finset.mem_insert.mp hj).resolve_left y
      simpa [x,y] using Nat.ne_of_gt (lt j mem)
    · have mem := (Finset.mem_insert.mp hi).resolve_left x
      simpa [x,y] using Nat.ne_of_lt (lt i mem)
    · simpa [x,y] using diff i ((Finset.mem_insert.mp hi).resolve_left x)
        j ((Finset.mem_insert.mp hj).resolve_left y) hrel
  · intro i hi mark
    by_cases eq : i=a
    · simpa [eq] using nonzero
    · simpa [eq] using positive _ ((Finset.mem_insert.mp hi).resolve_left eq) mark
private theorem pullPalette {R Q : Nat → Nat → Prop} {P V : Nat → Prop} {A B : Finset Nat} {k : Nat}
    (mu : Nat → Nat) (mapMem : ∀ i ∈ A, mu i ∈ B)
    (mapEdge : ∀ i ∈ A, ∀ j ∈ A, R i j → Q (mu i) (mu j))
    (forward : ∀ i∈A, P i → V (mu i)) (h : MColor Q V B k) : MColor R P A k := by
  obtain ⟨c,lt,diff,positive,nonzero⟩ := h
  exact ⟨fun i => c (mu i), fun i hi => lt _ (mapMem i hi),
    fun i hi j hj edge => diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge),
    fun i hi hp => positive _ (mapMem i hi) (forward i hi hp),nonzero⟩
private theorem vary {d out s S t r q} (run : Run d out s S)
    (dr : d.testBit r = true) (dq : d.testBit q = true) (sep : out.testBit r ≠ out.testBit q)
    (others : ∀ z ∈ S, z ≠ t → z.testBit r = z.testBit q) : t.testBit r ≠ t.testBit q := by
  intro equ
  apply sep
  apply run.agree r q (dr.trans dq.symm)
  intro z hz
  by_cases e : z = t
  · simpa [e] using equ
  · exact others z hz e
private def bop (c a b : Bool) := if c then a && b else a || b
private theorem binary_bit {d a b row} (c) (dr : d.testBit row = true) :
    (gateOut d c a b).testBit row = bop c (a.testBit row) (b.testBit row) := by
  cases c <;> simp [gateOut,bop,dr,Nat.testBit_and,Nat.testBit_or]
private theorem inverter_bit {d a row} (dr : d.testBit row = true) :
    (inverter d a).testBit row = !(a.testBit row) := by
  simp [inverter,dr,Nat.testBit_and,Nat.testBit_xor]
private theorem changeLeft (c x y b : Bool) (h : bop c x b ≠ bop c y b) :
    b = c ∧ bop c x b = x := by
  cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
private theorem changeRight (c a x y : Bool) (h : bop c a x ≠ bop c a y) :
    a = c ∧ bop c a x = x := by
  cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
private theorem opt_mem {tail : Finset Nat} {keep : Bool} {a z : Nat} :
    z ∈ optional tail keep a ↔ z ∈ tail ∨ (keep = true ∧ z = a) := by
  cases keep <;> simp [CircuitNormalization.optional, or_comm]
private def Uold (a : Nat) (tail : Finset Nat) := insert a tail
private def Ukid (d a : Nat) (keep : Bool) (tail : Finset Nat) :=
  insert (inverter d a) (optional tail keep a)
private def Bold (a b : Nat) (tail : Finset Nat) := insert a (insert b tail)
private def Bkid (d a b : Nat) (c ka kb : Bool) (tail : Finset Nat) :=
  insert (gateOut d c a b) (optional (optional tail kb b) ka a)
private theorem binary_members {d a b c ka kb tail v} :
    v ∈ Bkid d a b c ka kb tail ↔
    v = gateOut d c a b ∨ v ∈ tail ∨ (kb = true ∧ v = b) ∨ (ka = true ∧ v = a) := by
  simp only [Bkid,Finset.mem_insert,opt_mem,or_assoc]
private theorem unary_members {d a keep tail v} :
    v ∈ Ukid d a keep tail ↔ v = inverter d a ∨ v ∈ tail ∨ (keep = true ∧ v = a) := by
  simp only [Ukid,Finset.mem_insert,opt_mem]
private theorem mapClash {d out : Nat} {S T K : Finset Nat} (mu : Nat → Nat)
    (inj : ∀ i ∈ K, ∀ j ∈ K, Clash d out S i j → mu i ≠ mu j)
    (forward : ∀ i ∈ K, ∀ p, Sense d out S i p → Sense d out T (mu i) p)
    (bits : ∀ i ∈ K, ∀ p q, Sense d out S i p → Sense d out S i q →
      i.testBit p ≠ i.testBit q → (mu i).testBit p ≠ (mu i).testBit q)
    {i j} (hi : i ∈ K) (hj : j ∈ K) (edge : Clash d out S i j) :
    Clash d out T (mu i) (mu j) := by
  have ne := inj i hi j hj edge
  obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩ := edge
  exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
    diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
private def umap (d a i : Nat) := if i = a then inverter d a else i
private theorem unarySense {d out a row i tail keep} (an : a ∉ tail)
    (gone : i = a → keep = false) (h : Sense d out (Uold a tail) i row) :
    Sense d out (Ukid d a keep tail) (umap d a i) row := by
  obtain ⟨dr,q,dq,sep,same⟩ := h
  refine ⟨dr,q,dq,sep,?_⟩
  intro z hz ne
  rcases unary_members.mp hz with gz | tz | ⟨kept,az⟩
  · subst z
    by_cases hit : i = a
    · exact (ne (by simp [umap,hit])).elim
    · have base := same a (by simp [Uold]) (Ne.symm hit)
      simp [inverter_bit dr,inverter_bit dq,base]
  · apply same z (Finset.mem_insert_of_mem tz)
    intro e
    subst z
    by_cases hit : i = a
    · exact an (hit ▸ tz)
    · exact ne (by simp [umap,hit])
  · subst z
    apply same a (Finset.mem_insert_self _ _)
    intro h
    have v := gone h.symm
    simp [kept] at v
private theorem unaryCore {d out a tail keep k} (an : a ∉ tail)
    (fresh : inverter d a ∉ Uold a tail)
    (pal : MColor (Clash d out (Ukid d a keep tail)) (Binate d out (Ukid d a keep tail)) (Ukid d a keep tail) k) :
    MColor (Clash d out (Uold a tail)) (Binate d out (Uold a tail)) (optional tail (!keep) a) k := by
  let K := optional tail (!keep) a
  have gone (i : Nat) (hi : i ∈ K) : i = a → keep = false := by
    intro eq
    subst i
    rcases opt_mem.mp hi with inT | ⟨dropped,_⟩
    · exact (an inT).elim
    · simpa using dropped
  have old (i : Nat) (hi : i ∈ K) : i ∈ Uold a tail := by
    rcases opt_mem.mp hi with it | ⟨_,it⟩
    · exact Finset.mem_insert_of_mem it
    · exact Finset.mem_insert.mpr (Or.inl it)
  apply pullPalette (umap d a) _ _ _ pal
  · intro i hi
    by_cases hit : i = a
    · simp [umap,hit,Ukid]
    · have it : i ∈ tail := (opt_mem.mp hi).resolve_right (fun h => hit h.2)
      exact unary_members.mpr (by simp [umap,hit,it])
  · intro i hi j hj edge
    apply mapClash (K:=K) (umap d a) _ _ _ hi hj edge
    · intro u hu v hv ev
      have ne := ev.1
      by_cases ua : u = a <;> by_cases va : v = a
      · exact (ne (ua.trans va.symm)).elim
      · simp [umap,ua,va]
        exact fun eq => fresh (eq ▸ old v hv)
      · simp [umap,ua,va]
        exact fun eq => fresh (eq.symm ▸ old u hu)
      · simpa [umap,ua,va] using ne
    · intro u hu p sp
      exact unarySense an (gone u hu) sp
    · intro u _ p q sp sq diff
      by_cases hit : u = a
      · subst u
        simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
      · simpa [umap,hit] using diff
  · intro i hi mark
    obtain ⟨r,q,sp,sq,yo,diff⟩ := mark
    refine ⟨r,q,unarySense an (gone i hi) sp,unarySense an (gone i hi) sq,yo,?_⟩
    by_cases hit : i=a
    · subst i
      simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
    · simpa [umap,hit] using diff
private def bmap (d a b : Nat) (c : Bool) (i : Nat) :=
  if i = a ∨ i = b then gateOut d c a b else i
private def core (a b : Nat) (ka kb : Bool) (tail : Finset Nat) :=
  optional (optional tail (!kb) b) (!ka) a
private theorem core_mem {a b ka kb tail i} :
    i ∈ core a b ka kb tail ↔ i ∈ tail ∨ (kb = false ∧ i = b) ∨ (ka = false ∧ i = a) := by
  cases ka <;> cases kb <;> simp [core,opt_mem,or_assoc]
private theorem binaryLift {d out a b row i tail c ka kb s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (goneA : i = a → ka = false) (goneB : i = b → kb = false)
    (child : Run d out s (Bkid d a b c ka kb tail)) (h : Sense d out (Bold a b tail) i row) :
    Sense d out (Bkid d a b c ka kb tail) (bmap d a b c i) row ∧
      (bmap d a b c i).testBit row = i.testBit row ∧
      (i = a → b.testBit row = c) ∧ (i = b → a.testBit row = c) := by
  obtain ⟨dr,q,dq,different,same⟩ := h
  have others : ∀ z ∈ Bkid d a b c ka kb tail, z ≠ bmap d a b c i →
      z.testBit row = z.testBit q := by
    intro z hz ne
    rcases binary_members.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
    · subst z
      by_cases inside : i = a ∨ i = b
      · exact (ne (by simp [bmap,inside])).elim
      · have ai : a ≠ i := fun e => inside (Or.inl e.symm)
        have bi : b ≠ i := fun e => inside (Or.inr e.symm)
        have ea := same a (by simp [Bold]) ai
        have eb := same b (by simp [Bold]) bi
        simp [binary_bit c dr,binary_bit c dq,ea,eb]
    · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
      intro eq
      subst z
      by_cases inside : i = a ∨ i = b
      · rcases inside with rfl | rfl
        · exact an zt
        · exact bn zt
      · exact ne (by simp [bmap,inside])
    · subst z
      apply same b (by simp [Bold])
      intro bi
      have drop := goneB bi.symm
      simp [keep] at drop
    · subst z
      apply same a (by simp [Bold])
      intro ai
      have drop := goneA ai.symm
      simp [keep] at drop
  refine ⟨⟨dr,q,dq,different,others⟩,?_⟩
  have change := vary child dr dq different others
  by_cases ia : i = a
  · subst i
    have eb := same b (by simp [Bold]) ab.symm
    have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit q) (b.testBit row) := by
      simpa [bmap,binary_bit c dr,binary_bit c dq,←eb] using change
    have fact := changeLeft c _ _ _ g
    exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun _ => fact.1, fun h => (ab h).elim⟩
  · by_cases ib : i = b
    · subst i
      have ea := same a (by simp [Bold]) ab
      have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit row) (b.testBit q) := by
        simpa [bmap,binary_bit c dr,binary_bit c dq,←ea] using change
      have fact := changeRight c _ _ _ g
      exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun h => (ia h).elim, fun _ => fact.1⟩
    · exact ⟨by simp [bmap,ia,ib], fun h => (ia h).elim, fun h => (ib h).elim⟩
private theorem binaryCore {d out a b c ka kb tail k s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (fresh : gateOut d c a b ∉ Bold a b tail)
    (child : Run d out s (Bkid d a b c ka kb tail))
    (pal : MColor (Clash d out (Bkid d a b c ka kb tail)) (Binate d out (Bkid d a b c ka kb tail)) (Bkid d a b c ka kb tail) k) :
    MColor (Clash d out (Bold a b tail)) (Binate d out (Bold a b tail)) (core a b ka kb tail) k := by
  let K := core a b ka kb tail
  have before (i : Nat) (hi : i ∈ K) : i ∈ Bold a b tail := by
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
    · simp [Bold,eb]
    · simp [Bold,ea]
  have dropA (i : Nat) (hi : i ∈ K) : i = a → ka = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
    · exact (an ti).elim
    · exact (ab eb).elim
    · exact dropped
  have dropB (i : Nat) (hi : i ∈ K) : i = b → kb = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
    · exact (bn ti).elim
    · exact dropped
    · exact (ab ea.symm).elim
  have other (v w : Nat) (hv : v ∈ K) (ne : v ≠ w) (vi : v = a ∨ v = b)
      (wi : w = a ∨ w = b) {r} (sv : Sense d out (Bold a b tail) v r) : w.testBit r = c := by
    have tr := binaryLift ab an bn (dropA v hv) (dropB v hv) child sv
    rcases vi with va | vb <;> rcases wi with wa | wb
    · exact (ne (va.trans wa.symm)).elim
    · exact wb ▸ tr.2.2.1 va
    · exact wa ▸ tr.2.2.2 vb
    · exact (ne (vb.trans wb.symm)).elim
  apply pullPalette (bmap d a b c) _ _ _ pal
  · intro i hi
    by_cases inside : i = a ∨ i = b
    · simp [bmap,inside,Bkid]
    · have ti : i ∈ tail := by
        rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
        · exact ti
        · exact (inside (Or.inr eb)).elim
        · exact (inside (Or.inl ea)).elim
      exact binary_members.mpr (by simp [bmap,inside,ti])
  · intro i hi j hj edge
    apply mapClash (K:=K) (bmap d a b c) _ _ _ hi hj edge
    · intro v hv w hw oldEdge
      by_cases vi : v = a ∨ v = b <;> by_cases wi : w = a ∨ w = b
      · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩ := oldEdge
        have sv := (other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm
        have sw := (other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
        exact (contr.elim (fun h => h sv) (fun h => h sw)).elim
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq ▸ before w hw)
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq.symm ▸ before v hv)
      · simpa [bmap,vi,wi] using oldEdge.1
    · intro v hv p sp
      exact (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).1
    · intro v hv p q sp sq neq
      have ep := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).2.1
      have eq := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sq).2.1
      simpa [ep,eq] using neq
  · intro i hi mark
    obtain ⟨r,q,sp,sq,yo,diff⟩ := mark
    have vp := binaryLift ab an bn (dropA i hi) (dropB i hi) child sp
    have vq := binaryLift ab an bn (dropA i hi) (dropB i hi) child sq
    exact ⟨r,q,vp.1,vq.1,yo,by simpa [vp.2.1,vq.2.1] using diff⟩
private theorem noLoop (d out : Nat) (S : Finset Nat) : ∀ i, ¬Clash d out S i i :=
  fun _ h => h.1 rfl
theorem result {d out b S} (h : BinRun d out b S) :
    ∃ k, MColor (Clash d out S) (Binate d out S) S k ∧ k + S.card ≤ b + 2 := by
  induction h with
  | done =>
    refine ⟨1,⟨fun _=>0,by simp,?_,?_,by decide⟩,by simp⟩
    · intro i hi j hj e
      have eq := (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm
      exact (e.1 eq).elim
    · intro i hi mark
      have eq := Finset.mem_singleton.mp hi
      obtain ⟨r,q,_,_,same,different⟩ := mark
      exact False.elim (different (eq ▸ same))
  | @unary b tail a keep an fresh _ _ ih =>
    obtain ⟨k,pal,lb⟩ := ih
    have hcore := unaryCore (d:=d) (a:=a) (keep:=keep) an fresh pal
    have nt : inverter d a ∉ tail := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep
    · refine ⟨k,?_,?_⟩
      · simpa [Uold,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Uold,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
        omega
  | @binary n tail a b c ka kb ab an bn fresh _ child ih =>
    obtain ⟨k,pal,lb⟩ := ih
    obtain ⟨s,run⟩ := child.oldRun
    have hcore := binaryCore (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
    have nt : gateOut d c a b ∉ tail := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d c a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d c a b ≠ b := fun e => fresh (by rw [e]; simp)
    cases ka <;> cases kb
    · refine ⟨k,?_,?_⟩
      · simpa [Bold,core,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore b
        simpa [Bold,core,CircuitNormalization.optional,Finset.insert_comm] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
        omega
    · refine ⟨k+2,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) (addColor (noLoop _ _ _) hcore b) a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
        omega
end MarkedProof
theorem BinRun.markedColor {d out b S} (run : BinRun d out b S) :
    ∃ (m : Nat) (c : Nat → Nat), (∀ t∈S,c t<m) ∧
      (∀ i∈S,∀ j∈S,Clash d out S i j → c i≠c j) ∧
      (∀ i∈S, Binate d out S i → 0<c i) ∧ m+S.card≤b+2 := by
  obtain ⟨m,⟨c,fit,apart,pos,_⟩,cost⟩ := MarkedProof.result run
  exact ⟨m,c,fit,apart,pos,cost⟩
end Petersen1887.LiveSensitivity
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
def polarityPart (m : Nat) (pos : Bool) :=
  if pos then m &&& target else m ^^^ (m &&& target)
private theorem polarityBit {m i : Nat} {pos : Bool} (high : (polarityPart m pos).testBit i=true) :
    m.testBit i=true ∧ target.testBit i=pos := by
  cases pos <;> cases a : m.testBit i <;> cases b : target.testBit i <;>
    simp_all [polarityPart,Nat.testBit_and,Nat.testBit_xor]
def bothSigns (w m : Nat) :=
  varies (polarityPart m true) w || varies (polarityPart m false) w
theorem bothSigns_sound {ws : List Nat} {w : Nat}
    (hit : bothSigns w (sensitive (difTable ws) w)=true) :
    ∃ r q, Sense full target ws.toFinset w r ∧ Sense full target ws.toFinset w q ∧
      target.testBit r=target.testBit q ∧ w.testBit r ≠ w.testBit q := by
  have take (p : Bool) (pass : varies (polarityPart (sensitive (difTable ws) w) p) w = true) :
      ∃ r q, Sense full target ws.toFinset w r ∧ Sense full target ws.toFinset w q ∧
        target.testBit r=target.testBit q ∧ w.testBit r ≠ w.testBit q := by
    obtain ⟨r,q,hr,hq,diff⟩ := varies_pair pass
    have a:=polarityBit hr
    have b:=polarityBit hq
    exact ⟨r,q,sens_sound a.1,sens_sound b.1,a.2.trans b.2.symm,diff⟩
  exact (Bool.or_eq_true_iff.mp hit).elim (take true) (take false)
def binateClique (ws vs : List Nat) (budget : Nat) : Bool :=
  decide (vs ≠ [] ∧ ws.Nodup ∧ vs.Nodup ∧ budget+1 < ws.length+vs.length) &&
    vs.all (fun i => ws.contains i) &&
    (let ds := difTable ws
     let sensors := vs.map (fun w => (w,sensitive ds w))
     sensors.all (fun a => bothSigns a.1 a.2 &&
       sensors.all (fun b => decide (b.1 ≤ a.1) || sensorEdge a b)))
theorem binateClique_false {s : State} {vs : List Nat} {b m : Nat} {c : Nat → Nat}
    (bfit : b≤s.bin)
    (small : ∀ i∈s.words.toFinset, c i < m)
    (proper : ∀ i∈s.words.toFinset, ∀ j∈s.words.toFinset, Clash full target s.words.toFinset i j → c i ≠ c j)
    (marked : ∀ i∈s.words.toFinset, (∃ r q, Sense full target s.words.toFinset i r ∧
       Sense full target s.words.toFinset i q ∧ target.testBit r=target.testBit q ∧ i.testBit r ≠ i.testBit q) → 0<c i)
    (fit : m+s.words.toFinset.card≤b+2) (pass : binateClique s.words vs s.bin=true) : False := by
  simp only [binateClique,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem,
    Bool.or_eq_true] at pass
  obtain ⟨⟨⟨notEmpty,nd,nv,high⟩,included⟩,covered⟩ := pass
  have get (k : Nat) (hk : k∈vs) :
      (k,sensitive (difTable s.words) k) ∈ vs.map (fun w => (w,sensitive (difTable s.words) w)) :=
    List.mem_map.mpr ⟨k,hk,rfl⟩
  have used (i : Nat) (hi : i∈vs) : 0<c i :=
    marked _ (List.mem_toFinset.mpr (included _ hi)) (bothSigns_sound (covered _ (get _ hi)).1)
  have distinct {i j : Nat} (hi : i∈vs) (hj : j∈vs) (lt : i<j) : c i ≠ c j := by
    have clause := (covered _ (get i hi)).2 _ (get j hj)
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (clause.resolve_left (Nat.not_le.mpr lt))
    exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
  let color (v : vs.toFinset) : Fin (m-1) := ⟨c v.val - 1,by
    have h:=List.mem_toFinset.mp v.property
    have p:=used _ h
    have q:=small _ (List.mem_toFinset.mpr (included _ h))
    omega⟩
  have injection : Function.Injective color := by
    intro v w equal
    apply Subtype.ext
    have eq := congrArg Fin.val equal
    change c v.val - 1 = c w.val - 1 at eq
    have hv := List.mem_toFinset.mp v.property
    have hw := List.mem_toFinset.mp w.property
    have pv:=used _ hv
    have pw:=used _ hw
    rcases lt_trichotomy v.val w.val with l|e|r
    · exact False.elim (distinct hv hw l (by omega))
    · exact e
    · exact False.elim (distinct hw hv r (by omega))
  have count := Fintype.card_le_of_injective _ injection
  simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at count
  rw [List.toFinset_card_of_nodup nd] at fit
  obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil vs notEmpty
  have positive := small w (List.mem_toFinset.mpr (included _ hw))
  omega
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
theorem binateClique_sound {s : State} {vs : List Nat} (pass : binateClique s.words vs s.bin=true) : ¬Possible full target s := by
  rintro ⟨b,u,fit,_,run⟩
  obtain ⟨m,c,small,apart,pos,total⟩ := run.binRun.markedColor
  exact binateClique_false fit small apart pos total pass
end MorningSuffix.Matrix
namespace MorningSuffix.Fused
open SixInputPrefix
open CircuitNormalization
def mask (mode : Bool) (w : Nat) := failureMask mode (Matrix.rows w) (Matrix.cols w)
def bank (mode : Bool) (ws : List Nat) := ws.map (fun w => (w,mask mode w))
def rest (ds : List (Nat × Nat)) (a b : Nat) := ds.filter (fun p => p.1 != a && p.1 != b)
def combine (ds : List (Nat × Nat)) := ds.foldr (fun p r => p.2 ||| r) 0
def reserve (pred : Bool) (x : Nat) := if pred then x else 0
def count (n : Nat) (a b : Nat) (ka kb : Bool) := n+1+(ka && (a != b || kb)).toNat+(kb && a != b).toNat
theorem possibleCard {s : State} (pos : Possible full target s) : s.words.toFinset.card ≤ s.bin+1 := by
  obtain ⟨b,u,fit,_,run⟩ := pos
  obtain ⟨m,⟨c,bounds,_⟩,total⟩ := run.binRun.color
  by_cases em : s.words.toFinset = ∅
  · simp [em]
  · obtain ⟨w,hw⟩ := Finset.nonempty_iff_ne_empty.mpr em
    have h := bounds w hw
    omega
theorem restWords (mode : Bool) (ws : List Nat) (a b : Nat) :
    (rest (bank mode ws) a b).map Prod.fst = ws.filter (fun w => w != a && w != b) := by
  induction ws with
  | nil => simp [rest,bank]
  | cons w ws ih =>
    by_cases hit : w != a && w != b
    · simpa [bank,rest,hit] using congrArg (List.cons w) ih
    · simpa [bank,rest,hit] using ih
theorem childSize {ws : List Nat} {z a b : Nat} (nd : ws.Nodup)
    (ha : a∈ws) (hb : b∈ws) (fresh : z∉ws) (ka kb : Bool) (mode : Bool) :
    (child ws z a b ka kb).toFinset.card =
      count (rest (bank mode ws) a b).length a b ka kb := by
  let tail := ws.filter (fun v => v != a && v != b)
  let S := tail.toFinset
  have lengthEq : (rest (bank mode ws) a b).length = tail.length := by
    simpa [tail] using congrArg List.length (restWords mode ws a b)
  rw [lengthEq]
  have seteq : (child ws z a b ka kb).toFinset =
      insert z (CircuitNormalization.optional (CircuitNormalization.optional S (kb && a != b) b) (ka && (a != b || kb)) a) := by
    ext i
    by_cases ea : i=a <;> by_cases eb : i=b <;> cases ka <;> cases kb <;>
      by_cases eq : a=b <;> simp_all [List.mem_toFinset,memChild,CircuitNormalization.optional,S,tail]
  rw [seteq]
  have na : a∉S := by simp [S,tail]
  have nb : b∉S := by simp [S,tail]
  have nz : z∉S := by simp [S,tail,fresh]
  have nza : z≠a := by rintro rfl;exact fresh ha
  have nzb : z≠b := by rintro rfl;exact fresh hb
  have card : S.card = tail.length := List.toFinset_card_of_nodup (nd.filter _)
  by_cases eq : a=b
  · subst b
    cases ka <;> cases kb <;> simp_all [CircuitNormalization.optional,count,Finset.card_insert_of_notMem]
  · have neB : (a != b) = true := bne_iff_ne.mpr eq
    simp only [count,neB]
    cases ka <;> cases kb <;> simp_all [CircuitNormalization.optional,Finset.card_insert_of_notMem] <;> omega
private theorem inCombine {x : Nat × Nat} {ds : List (Nat × Nat)} {j : Nat} (mem : x∈ds)
    (high : x.2.testBit j = true) : (combine ds).testBit j = true := by
  induction ds with
  | nil => simp at mem
  | cons q ds ih =>
    rcases List.mem_cons.mp mem with same|tail
    · subst q; simp [combine,Nat.testBit_or,high]
    · simp only [combine,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
      exact Or.inr (ih tail)
def flagsMask (base zmask amask bmask : Nat) (ka kb : Bool) :=
  base ||| zmask ||| reserve ka amask ||| reserve kb bmask
private theorem ifCovered {ws : List Nat} {z a b j : Nat} {ka kb mode : Bool}
    {v : Nat} (mem : v∈child ws z a b ka kb) (high : (mask mode v).testBit j=true) :
    (flagsMask (combine (rest (bank mode ws) a b)) (mask mode z) (mask mode a) (mask mode b) ka kb).testBit j=true := by
  simp only [flagsMask,Nat.testBit_or,Bool.or_eq_true]
  rcases (memChild.mp mem) with hz | ⟨hw,sa,sb⟩
  · exact Or.inl (Or.inl (Or.inr (hz ▸ high)))
  · by_cases ea : v=a
    · have k := sa.resolve_left (not_not.mpr ea)
      exact Or.inl (Or.inr (by simpa [reserve,k,←ea] using high))
    by_cases eb : v=b
    · have k := sb.resolve_left (not_not.mpr eb)
      exact Or.inr (by simpa [reserve,k,←eb] using high)
    have hm : (v,mask mode v) ∈ rest (bank mode ws) a b := by
      apply List.mem_filter.mpr
      exact ⟨List.mem_map.mpr ⟨v,hw,rfl⟩,by simp [ea,eb]⟩
    exact Or.inl (Or.inl (Or.inl (inCombine hm high)))
private theorem maskCut {ws : List Nat} {z a b maskAll : Nat} {ka kb mode : Bool}
    (cover : ∀ (v j : Nat), v∈child ws z a b ka kb → (mask mode v).testBit j=true → maskAll.testBit j=true)
    (cut : (Matrix.sparseTarget &&& maskAll)  !=  Matrix.sparseTarget) :
    Matrix.cuts mode (child ws z a b ka kb)=true := by
  apply bne_iff_ne.mpr
  intro bad
  apply bne_iff_ne.mp cut
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  by_cases yes : Matrix.sparseTarget.testBit j=true
  · have eq := congrArg (fun n:Nat=>n.testBit j) bad
    simp only [Nat.testBit_and,yes,Bool.true_and] at eq
    have locate {xs : List Nat} (ok : (Matrix.bad mode xs).testBit j=true) :
        ∃ v∈xs,(mask mode v).testBit j=true := by
      induction xs with
      | nil => simp [Matrix.bad] at ok
      | cons v vs ih =>
        rw [Matrix.bad,Nat.testBit_or,Bool.or_eq_true] at ok
        rcases ok with first|t
        · exact ⟨v,by simp,first⟩
        · obtain ⟨u,hu,ok⟩ := ih t;exact ⟨u,List.mem_cons_of_mem _ hu,ok⟩
    obtain ⟨v,hv,on⟩ := locate eq
    simp [yes,cover v j hv on]
  · cases bx : Matrix.sparseTarget.testBit j <;> simp_all
def bothFlags : List (Bool × Bool) := keepFlags.flatMap (fun a => keepFlags.map (fun b => (a,b)))
def oneFlags : List (Bool × Bool) := keepFlags.map (fun k => (k,k))
def flags (ws : List Nat) (bin inv : Nat) (ds : List (Nat × Nat)) (a b : Nat × Nat) (z : Nat)
    (pairs : List (Bool × Bool)) : List State :=
  let tail := rest ds a.1 b.1
  let base := combine tail
  let zm := mask (inv==0) z
  let nd := decide ws.Nodup
  pairs.filterMap fun k =>
    if nd && decide (bin+1<count tail.length a.1 b.1 k.1 k.2) then none
    else if (Matrix.sparseTarget &&& flagsMask base zm a.2 b.2 k.1 k.2) != Matrix.sparseTarget then none
    else some ⟨child ws z a.1 b.1 k.1 k.2,bin,inv⟩
private theorem emit {ws : List Nat} {bin inv a b z : Nat} {ka kb : Bool} {ps : List (Bool × Bool)}
    (mem : (ka,kb)∈ps) (ha : a∈ws) (hb : b∈ws) (fresh : z∉ws)
    (pos : Possible full target ⟨child ws z a b ka kb,bin,inv⟩) :
    (⟨child ws z a b ka kb,bin,inv⟩ : State) ∈ flags ws bin inv (bank (inv==0) ws)
      (a,mask (inv==0) a) (b,mask (inv==0) b) z ps := by
  apply List.mem_filterMap.mpr
  refine ⟨(ka,kb),mem,?_⟩
  simp only [flags]
  split
  next denied =>
    obtain ⟨nd,large⟩ := Bool.and_eq_true_iff.mp denied
    have card := possibleCard pos
    change (child ws z a b ka kb).toFinset.card ≤ bin+1 at card
    rw [childSize (of_decide_eq_true nd) ha hb fresh ka kb (inv==0)] at card
    have greater := of_decide_eq_true large
    omega
  next good =>
    split
    next cut =>
      apply False.elim
      exact Matrix.cutsSound (s:=⟨child ws z a b ka kb,bin,inv⟩) (maskCut (fun _ _ m h => ifCovered m h) cut) pos
    next => rfl
def children (s : State) : List State :=
  (if s.inv=0 then [] else
    let u:=s.inv-1
    let ds:=bank (u==0) s.words
    ds.flatMap fun a =>
      let z:=inverter full a.1
      if allowed full s.words z then flags s.words s.bin u ds a a z oneFlags else []) ++
  (if s.bin=0 then [] else
    let ds:=bank (s.inv==0) s.words
    ds.flatMap fun a => ds.flatMap fun b =>
      if b.1<a.1 then keepFlags.flatMap (fun op =>
        let z:=gateOut full op a.1 b.1
        if allowed full s.words z then flags s.words (s.bin-1) s.inv ds a b z bothFlags else []) else [])
private theorem fresh_allowed {ws : List Nat} {z : Nat} (h : allowed full ws z=true) : z∉ws := by
  have := (Bool.and_eq_true_iff.mp h).2
  simpa [List.contains_iff_mem] using this
private theorem bank_mem {ws : List Nat} (mode : Bool) {a : Nat} (ha : a∈ws) : (a,mask mode a)∈bank mode ws :=
  List.mem_map.mpr ⟨a,ha,rfl⟩
theorem retain {s t : State} (member : t∈SixInputPrefix.children full s) (pos : Possible full target t) :
    t∈children s := by
  rcases List.mem_append.mp member with un|bi
  · apply List.mem_append_left
    by_cases zero : s.inv=0
    · simpa [zero] using un
    simp only [zero,ite_false] at un ⊢
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp un
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hl
    apply List.mem_flatMap.mpr
    refine ⟨(a,mask ((s.inv-1)==0) a),bank_mem _ ha,?_⟩
    by_cases al : allowed full s.words (inverter full a)=true
    · simp only [al,ite_true] at h ⊢
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
      exact emit (List.mem_map.mpr ⟨k,hk,rfl⟩) ha ha (fresh_allowed al) pos
    · simp [al] at h
  · apply List.mem_append_right
    by_cases zero : s.bin=0
    · simpa [zero] using bi
    simp only [zero,ite_false] at bi ⊢
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp bi
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hl
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp h
    apply List.mem_flatMap.mpr
    refine ⟨(a,mask (s.inv==0) a),bank_mem _ ha,List.mem_flatMap.mpr ⟨(b,mask (s.inv==0) b),bank_mem _ hb,?_⟩⟩
    by_cases ord : b<a
    · simp only [ord,ite_true] at h ⊢
      obtain ⟨op,hop,h⟩ := List.mem_flatMap.mp h
      apply List.mem_flatMap.mpr
      refine ⟨op,hop,?_⟩
      by_cases al : allowed full s.words (gateOut full op a b)=true
      · simp only [al,ite_true] at h ⊢
        obtain ⟨ka,hka,h⟩ := List.mem_flatMap.mp h
        obtain ⟨kb,hkb,rfl⟩ := List.mem_map.mp h
        exact emit (List.mem_flatMap.mpr ⟨ka,hka,List.mem_map.mpr ⟨kb,hkb,rfl⟩⟩) ha hb (fresh_allowed al) pos
      · simp [al] at h
    · simp [ord] at h
theorem complete {s : State} (pos : Possible full target s) :
    doneAt target s=true ∨ ∃ t∈children s, Possible full target t := by
  rcases completeStep pos with done|⟨t,h,p⟩
  · exact Or.inl done
  · exact Or.inr ⟨t,retain h p,p⟩
end MorningSuffix.Fused
namespace SixInputCompact
open SixInputPrefix MorningSuffix Petersen1887.LiveSensitivity
def wordsFor (words : List Nat) (mask : Nat) : List Nat :=
  words.zipIdx.filterMap fun p => if mask.testBit p.2 then some p.1 else none
structure Codebook where
  lengths : List Nat
  symbols : Array Nat
def extractRows : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => v % 64 :: extractRows k (v/64)
def packedHint (s : State) (code : Nat) : Bool :=
  if code % 4 == 1 then
    Matrix.matrixClique s.words (wordsFor s.words (code/4)) s.bin
  else if code % 4 == 3 then
    Matrix.binateClique s.words (wordsFor s.words (code/4)) s.bin
  else
    let rs := extractRows (2*(2^s.inv)) (code/4)
    chainB full s.words (rs.headD 0) rs.tail && decide (2^s.inv ≤ successiveDrops target (rs.headD 0) rs.tail)
theorem packedHint_sound {s : State} {code : Nat} (pass : packedHint s code = true) : ¬Possible full target s := by
  unfold packedHint at pass
  split at pass
  · exact Matrix.matrixClique_sound pass
  · split at pass
    · exact Matrix.binateClique_sound pass
    · rintro ⟨b,u,_,ufit,run⟩
      obtain ⟨chain,high⟩ := Bool.and_eq_true_iff.mp pass
      have lo := of_decide_eq_true high
      have hi := checked_chain_bound run chain
      have le : 2^u ≤ 2^s.inv := Nat.pow_le_pow_right (by decide) ufit
      omega
def edges (book : Codebook) (next : Nat → Option State) (width : Nat) : List State → Nat → Bool
  | [], _ => true
  | t :: ts, s =>
    let code := s % 1024
    let tail := s >>> 10
    if code < 768 then
      decide (next code = some t) && edges book next width ts tail
    else packedHint t (book.symbols[code-768]?.getD 0) && edges book next width ts tail
theorem edges_sound {book next width ts s} (later : ∀ i t, next i = some t → ¬Possible full target t)
    (ok : edges book next width ts s = true) : ∀ t ∈ ts, ¬Possible full target t := by
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih =>
    simp only [edges] at ok
    split at ok
    · obtain ⟨found,rest⟩ := Bool.and_eq_true_iff.mp ok
      intro z hz
      rcases List.mem_cons.mp hz with rfl|tail
      · exact later _ _ (of_decide_eq_true found)
      · exact ih rest _ tail
    · obtain ⟨cut,rest⟩ := Bool.and_eq_true_iff.mp ok
      intro z hz
      rcases List.mem_cons.mp hz with rfl|tail
      · exact packedHint_sound cut
      · exact ih rest _ tail
def rowOK (book : Codebook) (next : Nat → Option State) (width : Nat) (s : State) (data : Nat) :=
  !doneAt target s && edges book next width (Fused.children s) data
theorem rowOK_sound {book next width s data} (past : ∀ i t, next i = some t → ¬Possible full target t) (ok : rowOK book next width s data = true) : ¬Possible full target s := by
  obtain ⟨fresh,steps⟩ := Bool.and_eq_true_iff.mp ok
  intro run
  rcases Fused.complete run with terminal | ⟨t,mem,r⟩
  · simp [terminal] at fresh
  · exact edges_sound past steps t mem r
end SixInputCompact
namespace SixInputCompact
open SixInputPrefix
def extras (dictionary : Array Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => if v == 0 then [] else dictionary[v % 256-1]?.getD 0 :: extras dictionary k (v/256)
def decodeState (dict : Array Nat) (total code : Nat) : State :=
  let u := code % 4
  let xs := wordsFor roots ((code/4) % 64) ++ extras dict 5 (code/256)
  ⟨xs.foldr insertWord [],total-u,u⟩
def SafeN (bank : Nat → Option State) (first len : Nat) :=
  ∀ i, first ≤ i → i < first+len → ∀ t, bank i = some t → ¬Possible full target t
theorem appendSafe {bank start a b} (x : SafeN bank start a) (y : SafeN bank (start+a) b) : SafeN bank start (a+b) := by
  intro i lo hi
  by_cases cut : i < start+a
  · exact x i lo cut
  · exact y i (by omega) (by omega)
theorem noNext (i : Nat) (t : State) (h : (none : Option State) = some t) : ¬Possible full target t := by contradiction
end SixInputCompact
namespace SixInputCompact
open SixInputPrefix
def fieldsAt (pages : Array Nat) (width i : Nat) :=
  let word := pages[i / 16]?.getD 0
  (word >>> (width * (i % 16))) % (2^width)
def pageBank (dict : Array Nat) (total n width : Nat) (pages : Array Nat) (i : Nat) : Option State :=
  if i < n then some (decodeState dict total (fieldsAt pages width i)) else none
def chunk (book : Codebook) (bank next : Nat → Option State) (width : Nat) : Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | start, len+1, code =>
    match bank start with
    | none => false
    | some s =>
      let n := code % 2048
      let bits := code / 2048
      rowOK book next width s (bits % (2^n)) && chunk book bank next width (start+1) len (bits >>> n)
theorem chunkSafe {book bank next width len start code}
    (later : ∀ i t, next i = some t → ¬Possible full target t)
    (pass : chunk book bank next width start len code = true) : SafeN bank start len := by
  induction len generalizing start code with
  | zero => intro i lo hi; omega
  | succ n ih =>
    cases e : bank start with
    | none => simp [chunk,e] at pass
    | some t =>
       obtain ⟨ok,tail⟩ := Bool.and_eq_true_iff.mp (by simpa only [chunk,e] using pass)
       intro i lo hi z get
       by_cases eq : i=start
       · subst i
         rw [e] at get
         exact Option.some.inj get ▸ rowOK_sound later ok
       · exact ih tail _ (by omega) (by omega) _ get
theorem pageAfter {dict total n width pages} (safe : SafeN (pageBank dict total n width pages) 0 n) :
    ∀ i t, pageBank dict total n width pages i = some t → ¬Possible full target t := by
  intro i t get
  by_cases h : i<n
  · exact safe i (by omega) (by omega) _ get
  · simp [pageBank,h] at get
end SixInputCompact
namespace MorningSuffix
open SixInputPrefix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
private theorem rootCert : Matrix.matrixClique roots [12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320] 8 = true := by decide +kernel
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 9 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.matrixClique (rootState 8 u).words [12297829382473034410, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320] (rootState 8 u).bin = true := rootCert
    exact Matrix.matrixClique_sound cert ⟨b,u,by change b ≤ 8; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 4) (xs := [12, 13, 15]) run (by decide)
    have drops : successiveDrops target 4 [12, 13, 15] = 2 := by decide
    rw [drops] at bound
    by_contra! small
    have power : (2 : Nat)^u ≤ 2^(1 : Nat) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

theorem exactLower
    (case0 : ¬Possible full target (rootState 9 3))
    (case1 : ¬Possible full target (rootState 10 2))
    (s : Nat) (ok : HasCircuitSize 6 (fun x : Fin 6 → Bool => (17362502824783389438 : Nat).testBit (tableIndex x)) s) : 13 ≤ s := by
  obtain ⟨C,fan,size,eval⟩ := ok
  have eq : ∀ r : Fin 64, (17362502824783389438 : Nat).testBit (tableIndex (fun i : Fin 6 => r.val.testBit i.val)) = target.testBit r.val := by decide
  have rep (i : Fin 64) : C.eval (sample i) = target.testBit i.val := (eval _).trans (eq i)
  obtain ⟨b,u,total,run⟩ := initial fan rep
  obtain ⟨binMin,notMin⟩ := rootLimits run
  by_contra! low
  have fit : (b ≤ 9 ∧ u ≤ 3) ∨ (b ≤ 10 ∧ u ≤ 2) := by omega
  rcases fit with fit | fit
  · exact case0 ⟨b,u,fit.1,fit.2,run⟩
  · exact case1 ⟨b,u,fit.1,fit.2,run⟩
end MorningSuffix
end Step130104Sens
namespace Step130104Sens.B9
open Step130104Sens Step130104Sens.SixInputPrefix Step130104Sens.SixInputCompact Step130104Sens.MorningSuffix
def book0 : Codebook := ⟨[], #[0x75,0x8f,0xf1,0x10f,0x11b,0x187,0x18b,0x1e1,0x1e9]⟩
def words0 : Array Nat := #[]
def page0 := pageBank words0 12 1 8 #[0xff]
def book1 : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x17,0x1b,0x1f,0x23,0x27,0x2b,0x33,0x37,0x47,0x4b,0x61,0x69,0x6d,0x75,0x83,0x87,0x8b,0x8f,0x97,0x9b,0xc7,0xcb,0xe1,0xe5,0xf1,0x103,0x107,0x10b,0x10f,0x113,0x117,0x11b,0x123,0x12b,0x133,0x165,0x171,0x183,0x187,0x18b,0x193,0x1c1,0x1c5,0x1c9,0x1d1,0x1d5,0x1e1,0x1e9,0x20b,0x213,0x223,0x233,0x2c1,0x2d1,0x303,0x313,0x3c1,0x824b0c,0xa08004,0xa08010,0xb0e388,0xc10008,0xc114d0,0xf34c10,0x1410004,0x1410008,0x1a49044,0x1cf2c90,0x1e59410,0x1f75cf0,0x2092514,0x2104008,0x2104010,0x2104018,0x230cb24,0x25d7144,0x27df3c8,0x2df7964,0x3145048]⟩
def words1 : Array Nat := #[0xffffffff,0xffff0000ffff,0xff00ff00ff00ff,0xf0f0f0f0f0f0f0f,0x3333333333333333,0x5555555555555555,0xaaaaaaaa00000000,0xf0f00000f0f00000,0xf0f0f0f000000000,0xffaaffaaffaaffaa,0xffff000000000000]
def page1 := pageBank words1 11 16 12 #[(readPacked [0x3fe2be2fe1fe17e,0x6fe5f64ee4fe3de,0xaff9ff8bf7ff6fa,0xbff])]
def book2 : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x17,0x1b,0x1f,0x23,0x27,0x2b,0x2f,0x33,0x37,0x43,0x45,0x47,0x4b,0x53,0x55,0x57,0x59,0x61,0x63,0x67,0x69,0x71,0x83,0x87,0x8b,0x8f,0x93,0x97,0x9b,0xa7,0xab,0xb1,0xb3,0xc1,0xc3,0xc5,0xc7,0xc9,0xcb,0xcd,0xd1,0xe1,0xf1,0x103,0x107,0x10b,0x10f,0x113,0x117,0x11b,0x123,0x12b,0x133,0x143,0x153,0x161,0x181,0x183,0x185,0x187,0x189,0x18b,0x191,0x193,0x1a1,0x1c1,0x1c5,0x203,0x207,0x20b,0x213,0x223,0x243,0x2c1,0x303,0x381,0x403,0x824b0c,0xa08004,0xa08010,0xa08014,0xb0e388,0xc10008,0xc11048,0xc114d0,0xf34c10,0x1410004,0x1410008,0x1410824,0x1411048,0x1865b4c,0x1a49010,0x1a49044,0x1b4f3c8,0x1cf2c90,0x1e59410,0x1e59414,0x1e59490,0x1e594d0,0x1f75cf0,0x2092514,0x2104008,0x2104010,0x2104018,0x230cb24,0x234db64,0x238a090,0x2592088,0x25d7144,0x27df348,0x27df3c8,0x2c92088,0x2df7964,0x2ef9e58,0x3092514,0x30d1410,0x30d1418,0x3145010,0x3145018,0x3145048,0x31d6514,0x334db64]⟩
def words2 : Array Nat := #[0xaaaaaaaa,0xf0f0f0f0,0xffff0000,0xffffffff,0xf0f00000f0f0,0xffff0000ffff,0xffffffffffff,0x55005500550055,0xaa00aa00aa00aa,0xff00ff00ff00ff,0xf0f0f0f0f0f0f0f,0xf0f0f0fffffffff,0xf0fffff0f0fffff,0x3333333333333333,0x5555555555555555,0x55555555ffffffff,0xaaaaaaaa00000000,0xf0f00000f0f00000,0xf0f0f0f000000000,0xff55ff55ff55ff55,0xffaaffaa00000000,0xffaaffaaff00ff00,0xffaaffaaffaaffaa,0xffff000000000000,0xffff0f0fffff0f0f,0xffffffff0000ffff,0xffffffff0f0f0f0f,0xffffffff55555555]
def page2 := pageBank words2 10 71 21 #[(readPacked [0x009f8003fc4017e,0x07fc4037e0017f1,0x47e5026ea813f40,0x3f4812fa4087d10,0xfae09fd7047e982,0x2df6011]),(readPacked [0x41afa20dfcf06fd,0x0d7d706be9835f4,0x8fe003ff681afb0,0x7e8027f9413bc00,0x7a215bd10afe785,0x9856f482a]),(readPacked [0x02b7ae15bc00afd,0x175d10bee885ff6,0xbeeb85f74c2fba4,0x7f642ebb617dd80,0xda21dec00dbe006,0x9877b483a]),(readPacked [0x43feb01ded70ef6,0x1ffd30ffe907df4,0xffa987fd483eeb0,0xfd603feae1ff540,0xfe4237e010fee07,0xc08bfcc45]),(readPacked [0x06bf802bfe014fe,0x337c01cfe00dff0,0x5b7c0])]
def book3 : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x17,0x1b,0x23,0x27,0x29,0x2b,0x33,0x39,0x43,0x45,0x47,0x4b,0x51,0x53,0x57,0x61,0x63,0x69,0x71,0x83,0x85,0x87,0x89,0x8b,0x93,0x9b,0xa1,0xa5,0xc1,0xc3,0xc5,0xc9,0xd1,0xd3,0xe1,0x103,0x107,0x10b,0x113,0x123,0x181,0x183,0x203,0x824b0c,0x865b4c,0xa08004,0xa08010,0xa08014,0xa08044,0xa8a090,0xb0e348,0xb0e388,0xc10008,0xc11048,0xc11458,0xc114d0,0xc12088,0xc92088,0xf34c10,0xf34c90,0xf36c90,0xf36cf0,0x1410004,0x1410008,0x1410824,0x1411048,0x1411864,0x1412088,0x1492088,0x1865b4c,0x1a49010,0x1a49014,0x1a49044,0x1b4e388,0x1b4f3c8,0x1cd6590,0x1cf2c90,0x1e59410,0x1e59414,0x1e59454,0x1e59490,0x1f5f3c8,0x1f74c10,0x1f75cd4,0x1f75cf0,0x1f75cf4,0x208a30c,0x2092514,0x2092554,0x2106010,0x2106018,0x2106088,0x2106090,0x2106098,0x230cb24,0x234db64,0x238a090,0x2592088,0x25930c8,0x25d7144,0x25d7154,0x27df348,0x27df3c8,0x2824b0c,0x2a8a004,0x2a8a010,0x2a8a014,0x2a8a090,0x2a8a104,0x2c91048,0x2c914d0,0x2c92088,0x2c92514,0x2c930c8,0x2d34e18,0x2df7964,0x2df7974,0x2ef9a48,0x2ef9e58,0x2efbac8,0x3092514,0x30d1410,0x30d1414,0x30d1418,0x3145010,0x3145018,0x3145048,0x31470c8,0x3155410,0x3155418,0x3155458,0x334db64,0x335df74,0x33cb0d0,0x3acb044,0x3acb144]⟩
def words3 : Array Nat := #[0xaaaaaaaa,0xf0f0f0f0,0xffff0000,0xffffffff,0xf0f00000f0f0,0xffff0000ffff,0xffffffffffff,0x55005500550055,0x55005500ff00ff,0x550055ffffffff,0xff00ff00ff00ff,0xf0f0f0f0f0f0f0f,0xf0f0f0fffffffff,0xf0fffff0f0fffff,0x3333333333333333,0x5555555555555555,0x55555555ffffffff,0xaaaaaaaa00000000,0xf0f00000f0f00000,0xf0f0f0f000000000,0xf0f0f0f00000f0f0,0xff55ff55ff55ff55,0xffaaffaa00000000,0xffaaffaaff00ff00,0xffaaffaaffaaffaa,0xffff000000000000,0xffff000055550000,0xffff0f0fffff0f0f,0xffffffff0000ffff,0xffffffff0f0f0f0f,0xffffffff55555555]
def page3 := pageBank words3 9 80 29 #[(readPacked [0x800602fc002017e,0xdc8200bd4c1004f,0xf801603ba00b01f,0x7e00a00bf004c06,0x9f803203f401a01,0x4fd00901bf00480,0x1176616093a0080,0xc85826ed02c]),(readPacked [0xa624087da0b045d,0xe00c022f005c11f,0xf40280b5c01205b,0x3ea09031f68401a,0xabba240c7da1206,0x6fd00b835f00541,0x1df80300d3c01f0,0x47e8048]),(readPacked [0x400015fc00009de,0xe00885ee80442ff,0xf682416bd3120b9,0xfdd0905af00482f,0xf7802c17ba01f0b,0xc6e9890657005c2,0x31bb42418dd4120,0xe0906577848]),(readPacked [0x8030199c0170cee,0x6009075f004835f,0xda8241eed3120fb,0xd600b87fb68483d,0x1ea62421740180f,0x0fdd09083d50484,0x41ebe26217401d1,0xb887d7c50]),(readPacked [0x80362175f1a107a,0xe00988df0060436,0xf803422fc014117,0xbe00f093f007449,0x1f803e277c01c12,0x5ee00e0a57007c5,0x6ef803e34fc0001,0xf8cfd0000])]
def book4 : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x17,0x1b,0x23,0x33,0x43,0x45,0x4b,0x61,0x83,0x93,0xc1,0xc3,0x103,0x181,0xc130c8,0xf34c10,0xf36c90,0xf36cf0,0x230cb24,0x2a8a004,0x2a8a090,0x2c92088,0x2efbac8,0x3157010,0x3157018,0x335df74,0x38f2c90,0x3acb010,0x3acb014,0x3acb054,0x3acb0d0]⟩
def words4 : Array Nat := #[0xaaaaaaaa,0xffffffff,0xf0f00000f0f0,0xffff0000ffff,0x55005500550055,0x55005500ff00ff,0x550055ffffffff,0xff00ff00ff00ff,0x5555555555555555,0x55555555ffffffff,0xaaaaaaaa00000000,0xf0f00000f0f00000,0xf0f0f0f000000000,0xf0f0f0f00000f0f0,0xffaaffaa00000000,0xffaaffaaffaaffaa,0xffff000000000000,0xffff0f0fffff0f0f,0xffffffff0000ffff,0xffffffff55555555]
def page4 := pageBank words4 8 18 29 #[(readPacked [0x5810033a00501f9,0x988400aeb420057,0xb9e1004bb00801d,0x3d7058217342c0c,0xf740000dbb41104,0x85d605044e80201,0x27b621410bad0a0,0x90685970038]),0x2826fa00e0b6e]
def book5 : Codebook := ⟨[], #[0x7,0xb,0x13]⟩
def words5 : Array Nat := #[0xf0f0f0f00000f0f0,0xffffffff55555555]
def page5 := pageBank words5 7 1 18 #[0x2016d]
end Step130104Sens.B9
namespace Step130104Sens.B9
open Step130104Sens Step130104Sens.SixInputPrefix Step130104Sens.SixInputCompact Step130104Sens.MorningSuffix
namespace Layer5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book5 page5 (fun _ => none) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 1 0x60380e03816038003c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (chunkSafe noNext c0)
end Layer5
end Step130104Sens.B9
namespace Step130104Sens.B9
open Step130104Sens Step130104Sens.SixInputPrefix Step130104Sens.SixInputCompact Step130104Sens.MorningSuffix
namespace Layer4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book4 page4 page5 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x8360786607818aa,0x81e078660381e03,0x81e0781e0780e01,0x03c2306c0f031cd,0x05c0f03c0706c17,0x06c1b08c0f01c1b,0x06c1b06c0303c03,0x19806078060c25b,0x0d8361180e0d82e,0x184160d8360d836,0x1706c0303c0306c,0x1b06c1b08c0706c,0x1e198660781896c,0x0e0181e0781e0d8,0x620981e0781e038,0x6c4303c1b06c1b0,0x4c0303c0303c030,0xcc0304c2303c030,0x0c1b06c0300c030,0xc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x90e0189e0d8f8c8,0x8ee019160189601,0x8060d8060180601,0x06c505060180601,0x11c6b08c8708c6b,0x0ec1b08c5708c8b,0x0780e0625b06c1b,0x078060381e0380e,0x0781e0d81e07816,0x3f0cc3306c18a56,0x1b03c1b03c330cc,0x1b03c1b03c1b03c,0x0f03c3703c1b03c,0x1b08c1b03c2b06c,0x1904c0f03c0f03c,0x360d80e0d8361b8,0x0e1981e01826038,0x36038360780e078,0x360181e01806078,0x6c1b0dc0c8260d8,0x3c0705c0706c1b0,0x7c0708c0f03c230,0x6c0f06c1b03c230,0x306c1b03c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x886038360d830b4,0x8461981e0381e03,0x8360d8360d84603,0x01c1b06c185060d,0x06c0f01c0f01c27,0x06c1b06c2301c23,0x018061780e16413,0x0380e038060180e,0x078060180e01806,0x2f80e0780e06006,0x1b1f19181e07836,0x1b1ec431cc1b20c,0x3303c1b13c1b1bc,0x0f01c0f06c0700c,0xce0d8be0d8a0a0c,0xd60d8b60d8c61d8,0x560781e1781e0d8,0x100301c0701c005,0x1c0703c0701c070,0xc0700c0b01c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (chunkSafe Layer5.safe c0) (appendSafe (chunkSafe Layer5.safe c6) (chunkSafe Layer5.safe c12)))
end Layer4
end Step130104Sens.B9
namespace Step130104Sens.B9
open Step130104Sens Step130104Sens.SixInputPrefix Step130104Sens.SixInputCompact Step130104Sens.MorningSuffix
namespace Layer3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book3 page3 page4 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0xa860da8e0da80fa,0xac619b7e5d9be19,0x81e0d816199de19,0x836078060180603,0x37c1b502098360d,0x6fc7b37c3350c1b,0x02c337bc3358c33,0x06c1b00c0703c1b,0x5ec1b00c0303c1b,0x19a860da8e0da81,0x19a86199de2fb36,0x038060180e19ac6,0x078360380e0d82e,0x0d836038060d816,0xf58360780e01836,0xbb65c0f3ec0f4f1,0x1b57c1b59c1b64c,0x1b03c0f00c1b6ac,0x0f03c0727c1b01c,0x2e078360a84b03c,0x360d9360d81e0d8,0x360b93e4f81e4f8,0x360b8360781e038,0x300981e19856038,0x360d93e4f866078,0x360781e038360b8,0x1e078060d8360d8,0x360d8360d8060d8,0xcc2b0cc292760d8,0xcc9f2dc3324c330,0xdc9f27c9f27c9f1,0x6c330ac1b05c8f1,0xdc3306c3306c330,0x6c330ac1b05c8f1,0x6c3306c3306c330,0x6c1b1cc1f060070,0x7c3323c1b07c330,0x3c1b0600b06c331,0xc180]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x9ce0da8e07a8972,0x00e0da560dbd619,0x816038360da860c,0x81e0580e0380607,0x80e0181e0780e01,0x81e0180e0181e03,0x51c0f5124581e07,0x6dc1b50cbb37c1b,0x00c1b4ec1802c1b,0x00c0f02c3300c07,0x03c0f03c0703c0f,0xa981ea843b03c0f,0x07836df8866f836,0x078366d8366f830,0x0581e0180e0180e,0x0781e0781e0181e,0xf727d0f01d44876,0xa7030030301303d,0x0f01c5f03cdf03d,0x0300c0701c5f01c,0xf0e6c0701c0701c,0xfe19b6619a860d9,0xde19b1619b7e5da,0x3e0d80601806199,0x01e18360d836019,0x3c336cc3340c1b4,0xbc3362c336fcb37,0x0c1b00c0300c337,0xc1b00c1b06c1b2]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x81e0b8360d9f226,0x80e0d830018360d,0x93e0780e4f81e03,0x96e0781e0383607,0x80e1981e0d83619,0x8360780e0d81e4f,0x8360183e038360b,0x806018660780609,0x8060d8060f83601,0x0ac1b0a4c583601,0x03c3001c332bc1b,0x03c1b11c0f05c33,0x0ac0f05c1b17c1b,0x03c1b06c1b03c1b,0x03c1b0ac0f05c0f,0x0ac1b03c2b06c53,0x06c1f03c1303c0f,0x03c3b0cd6306c1f,0x03c2b03c2b03c13,0x0c93b03c2b03c13,0x1981e1801619836,0x0d9760d81e0d81e,0x0f81e0981e0b826,0x258360f8360f836,0x0b81e0981e39826,0x0d8a6078362981e,0x0781e1583607856,0x0d81e0d81e0d81e,0x07856078260781e,0x190960785607856,0x1804c1b06c1b2ac,0x9f27c0f06c1b06c,0x0f06cab06c0f27c,0x0f06c3306c1b0ac,0x1b06c0f03c0f03c,0x0303c0319c0f03c,0x0300c3303c0304c,0x1703c0304c1b00c,0x3230c1b00c1b060,0x6607860078660d8,0x363583607836078,0x360783607836078,0x260782e0981e078,0x3e0d83e0d83e078,0x2607826078260d8,0xa60782e07856078,0x1e158362981e0d8,0x560781e078560d8,0xcd4306cf8be6078,0xccef17dd70cd330,0x0c030cd630cd430,0x0c0306c0b06c030,0x2c1b00c0f06c330,0x4c1b06c0300c1b0,0x306c0300c1b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x9ee0d98e079f19a,0x9fe0c02e0d9ae5d,0x80e0781e0d9de0d,0x80e018360381e4f,0x806058360380605,0x80609806018062f,0x8060181e0780607,0x73c1f31c9b3e385,0x3bc1f58c1f50ca3,0x01c0f06c9b00c1f,0x00c1b00c0300c67,0x00c1b00c0300c03,0x00c0300c0300c03,0x00c0300c0300c1b,0x7c52b00c0300c13,0x73806998067d836,0x778070f8067d806,0x018060580e0380e,0x018ce0180601806,0x0d8060183601806,0x4f05d44dc601800,0x2304e2704ceb68d,0x0701c0705d5704e,0x0f01c1700c0301c,0x0700c0302c0300c,0x0300c0300c0301c,0x1b00c0f01c0b00c,0x4b00c0300c03000,0x0e098360782e068,0x06079060781e0d8,0x0e0381e03836039,0x360381e0781e078,0x060981e01946078,0x065181e01946078,0x060d80601806038,0x1e0c0461981e018,0x060d8669981e0d8,0x0e2b00cfb06cf8a,0x0db700cef00e0f0,0x2c1b00c0300e1f0,0x6c0300c0300c030,0x0c0300c0300c300,0x300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0xa6619a060da0136,0xb1e19b7e59b8e19,0x8360783619b9619,0x836078364183607,0x806038063381e0d,0x79c1b401cd83607,0x7acb379c334cc33,0x01c337bc3341c33,0x07c0706c1b20c1b,0xa782e7c70b06c18,0xf1856659270db46,0x0381e03856ab856,0x0782e0381e4181e,0x0780e0380e0780e,0x0380e0380e0781e,0x0c03e0781e0b80e,0x0380e0380e0380e,0xe700d3303cf8c36,0xfb00ddf00ccb00c,0x0700c0301cef00c,0x0b00c0300c3b03c,0x6700c0300c0300c,0x0300c0f00c0300c,0x19f4c0300c0300c,0x0e0780e0780e078,0x06078060780e078,0x18238060781e018,0x1e0781e0781e038,0x0e0381607818118,0x3e078360781e0b8,0x0e0780e0b80e039,0x0e0b80603816038,0x8d332acf8e16078,0x8ddf28ccb28ce72,0x1c0f01c1b23cef2,0x6c6700c0300c670,0x6c0f00c0300c030,0x0c0300c0300c030,0x0c0300c3b06c0f0,0xc0300c0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0xb6619a060da012c,0xac619b7e59b9e19,0x8060380619b9619,0x8660d836418360d,0x8360d836018360d,0x28c1b04c112760d,0x27c9f2dc9f1bc9f,0x06c0f06c1703c0b,0x03c0f29cab06c0f,0x27cb727c1b04caf,0x06c1703c0b03c0f,0x2ac0f06c0f06c0f,0x2ac0f02c0f03c0f,0x06c5f06c0f1bc1b,0x03c0f03c7303c0f,0x57a26559f1c2c0f,0x57bbe57bee5ba1e,0x2f8be0d83647ac6,0x07836078be2f90e,0x078360783607836,0x078e60783607836,0x198360787e0d81e,0x0d81e0781e07836,0x9f38c1b31c0f3e3,0x1b3ec180ac1b32c,0x0303c0f00c1b3fc,0x0700c5f01c0302c,0x0f01c0301c1b01c,0x0f00c0700c0f01c,0x1e0a7d303c0f00c,0x360d8360d9560d8,0x2e0393e4f8360d8,0x0e0d81e4f81e038,0x661581e0d956078,0x364f93e19836078,0x360780e0d81e0d8,0x3607836078360d8,0x360d8360d81e038,0x2cac09c330a4d98,0xcc8f23c330cc332,0x2c9706c1727c9f0,0x6c9f27c8b27c732,0x6c330ac1b05c330,0x5c3306c3306c330,0x6c3306c330ac1b0,0xcc1b0602f06c330,0x6c7309c332bc470,0x603306c3317c330,0xc180dc1b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0xa361805e0d9f168,0xc0619c3e2fa2e19,0x8360382619ac619,0x8660780e0d82e0d,0x80e0d82e1981e07,0x8360780e0d83607,0x0c03306cf89b60d,0x0cd632ed1f0cd8b,0x06c1b0ce1f0cd77,0x03c0701c1b05c9f,0x06c1b01c1b0cc5f,0x03821ccc1b06c1b,0x0d8360d83655836,0x0780e0d82e4f93e,0x5581e038360793e,0x0d81e1985607836,0x078360d93e4f866,0x0d8360d81e03836,0x0d8360780e0d81e,0x3706d009160d836,0x8318d230cd8b0c0,0x1b0cd8f0cd630cd,0x0701c1b05c3706c,0x1b01c1b0cc1b03c,0x1e2d81a12c1b06c,0x160780e2f8be078,0x1e2f8be0d80e07b,0x1e0781e0780e078,0x1e0781e0781e038,0x2e0380e0581e078,0x0e2f81e0d81e078,0x0e0b81e0382e038,0x2e0381e0382e078,0x6c130449d81e038,0x7c9f2dc9f27c1b0,0x6c0f06c0f06c0f2,0x6c470ac1b2acaf0,0x7cab1bc7703c170,0x6c0f03c1703c172,0xac0f06c0f06c0f0,0x3c0f05c0f05c0f2,0x6c5f06c0f1bc1b0,0x3c7f03c1703c0f0,0x303c0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0xa1e0da26079f17c,0xbbe0c0560dbee4f,0x80e038be0c02e0d,0x84e0d80e0784e0d,0x81e0380e0386603,0x80e078360380e03,0x06cf8be60781e19,0x17e070cd2f0cd2b,0x0cd430ce030cd2b,0x03c1b03c1b01c13,0x06c3303c0706c17,0x06c7303c0f03c0f,0x06c0f01c1b03c0f,0xdd866db8367c553,0xbb866a1976bd866,0x0d81e0d866db866,0x0b81e0d93e0d81e,0x078660780e03836,0x45836078301f836,0x336ec336fc1b402,0x336fc3360c6361c,0x1b06c3706c336fc,0x1b03c0701c1b05c,0x4b06c1b06c0706c,0x66fd8667d8367c3,0x667d866fb93eff8,0x362f83603866df8,0x6cf8a060d80e0d8,0x7dff0cd4b0ccfb0,0xcd430ccfb0cdf72,0x3c0706c1703c070,0x1c0f03c1b1cc5f0,0x6c0f01c1b06c0f0,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0xbfe0d99e079f186,0x9960d9960dbee4f,0x81e038be0d9ae0d,0x80e138360381e13,0x80e0781e3980e19,0x80e0781e0380e07,0x3e38581e0781e19,0x7dcb776caf33cab,0x06c8f50caf32caf,0x17c5f21c1b03c1b,0x17c5f06c0f06c0f,0x03c1b03c1b03c73,0x0fc1b03c0f03c1b,0x03c0f06c3306c0f,0xa18367c50303c0f,0xa197679866d9866,0x0186677866b1866,0x4f836018360180e,0x0d836018360d866,0xf98360d8360d836,0x034cc033ec1b3e2,0x0787c074ac0339c,0x0302c0701c073bc,0x0b00c3300c0300c,0x6700c0300c0300c,0x0306c0300c0300c,0xce199f168c0300c,0x0e039ce01a4e019,0x1603bae03a2e03c,0x06018360381e038,0x060180601816038,0x060180601806338,0xecf89b601806018,0x1cf300daf00cf32,0x1e0f01d1f01d7b0,0x0c0302c3327c0f0,0x0c0300c0700c030,0xc0300c0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0xb5e01b9e41a0122,0xb9e03a4603b0e01,0x8062781e03b8e03,0x806018060180605,0x806018060180603,0x7fc032fc9f3e30d,0x39c0738c0743c07,0x01c1f17c073dc07,0x00c0300c1f01c33,0x00c0300c6700c03,0x00c0301c0300c03,0x7c70b00c0300c03,0x8794eed9465f96e,0x2f936e794e7394e,0x01806038062f90e,0x01806018062f8be,0x338060180603806,0x1d80e1980601806,0x018060180601806,0x3306cf8be601806,0x2f06d330cd2706d,0x0706d3306d1b06d,0x0300c0f02c1b01c,0x0303c0b06c0301c,0x0301c0f1bc0f00c,0x2b03c0f03c0703c,0x76d7836d98367c5,0x36c5836dd836d99,0x1e4f80e03837158,0x660181e0581e038,0x1e0781e0181e0d8,0x6d009b60781e078,0x6dbb20daf06db30,0x6d3306db306d8b0,0x1c0f03c4f01c070,0x6c0f00c0f02c0f0,0xc0f03c0f00c0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 6 (readPacked [0x8060189e03899ea,0x80e0380e0180603,0x81e018060380601,0xb660381e0381823,0x81e0581e0781e0d,0x81e0581e0d95601,0x8360781e0d96e01,0x81e0781e0607607,0x49c0f512bd81e07,0x87c0f7cc0f4cc1b,0x00c0f51c0f4cc0f,0x01c0701c0301c0f,0x02c0300c0f01c07,0x01c0302c0301c03,0xb581ea241300c03,0xc581ee981ee193e,0x0381ea381f1781e,0x0380e0180e07836,0xf980e038060380e,0x0f33c9f2fc0f3e2,0x0f4cc0f31c0f44c,0x0700c0717c0f31c,0x0300c030cc0307c,0x0301c0301c071bc,0x0701c3303c0300c,0xd607aa0f0c0701c,0x8607b1607ade11a,0x0607aa607a6607b,0x0e0380e0780e038,0xdd58d7603806038,0x5d8f05d7329cc32,0x1c5f05cd305cd30,0x1c0700c0301c030,0x1c0700c0300c030,0x0c0302c0300c030,0x0c0300c0f01c030,0xc0300c0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c66 : R 66 6 (readPacked [0x99e5b97e559f1c2,0x98e55a6655a2655,0x81e038be2f90e4d,0x8be2f81e0381e03,0x81e0381e0380e03,0x85e0380e038de03,0x80e0381e1981e03,0x3e32180e0380e03,0x3ec3339c1b4cc1b,0x50c180bc1b4ac1b,0x00c0b00c0f03c1b,0x05c0301c0706c07,0x05c0703c0f01c1b,0x00c0f01c0f01c1b,0x0d9f140c0f03c07,0x0da865d9e60db66,0x0d9f60c0660db6e,0x038064f8060781e,0x078360186603806,0x0781e0781e0d81e,0xcf06db306d00966,0x030603706dbf20d,0x0303c0f06d0306d,0x0700c0700c1b13c,0x0f03c0f06c0303c,0x36d9836803eb03c,0x36c5836df906e78,0x9e0783681836f38,0x182180607806078,0x6cf87360781e078,0x6cfb27d7f06db30,0x6d4306cfb06d8b0,0x0c0f03c0317c0f0,0xc0f03c0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 6 (readPacked [0xc160da660d9f15e,0x9f60dc3e0d9f64f,0x806078160da860d,0x81e3780e018be03,0x81e0780e0180e03,0x81e078181f80e01,0x7ac1b39c0f4c2e5,0x50c0f87c0f4ac0f,0x01c0700c0f51c0f,0x01c0701c0701c03,0x02c0300c0f01c0f,0x01c0302c0301c03,0x7981ee046300c03,0xc581edb81ea193e,0x0381e6f81ecf81e,0x0380e0180e03836,0x038060381e0380e,0x6f85d475237180e,0x173ec1784c1751c,0x0701c0717c1751c,0x0301c0700c0304c,0x0301c0300c0300c,0x0300c0302c0300c,0x0300c030303f01c,0x89c2c0302c0300c,0x160b9962b9c01d9,0x9e0b9be0bb460bb,0x0e0180603806038,0x060180601806038,0x060580601806038,0x060608603806018,0x060180601806018,0x3c0f70209806058,0x4c0f62c0f6fc237,0x0c0f37c0c08c0f5,0x1c0701c0701c070,0xc0700c0701c0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c78 : R 78 2 (readPacked [0x996539c65b9a1ae,0xa6e0bab60bb1e0b,0x80603806038be0b,0x806018060380e01,0x806018060380e01,0x81e038060180605,0x806018060180601,0x7dc5f2f21d80601,0x67c0742c0762c07,0x0cc073ec074fc07,0x0cc0300c0300c03,0x00c0300c0300c03,0x3]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c0) (appendSafe (chunkSafe Layer4.safe c6) (chunkSafe Layer4.safe c12))) (appendSafe (appendSafe (chunkSafe Layer4.safe c18) (chunkSafe Layer4.safe c24)) (appendSafe (chunkSafe Layer4.safe c30) (chunkSafe Layer4.safe c36)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c42) (appendSafe (chunkSafe Layer4.safe c48) (chunkSafe Layer4.safe c54))) (appendSafe (appendSafe (chunkSafe Layer4.safe c60) (chunkSafe Layer4.safe c66)) (appendSafe (chunkSafe Layer4.safe c72) (chunkSafe Layer4.safe c78)))))
end Layer3
end Step130104Sens.B9
namespace Step130104Sens.B9
open Step130104Sens Step130104Sens.SixInputPrefix Step130104Sens.SixInputCompact Step130104Sens.MorningSuffix
namespace Layer2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book2 page2 page3 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0xb168bb1e8bb12b2,0xb3ec5b169fb7e9f,0x86e1184ecdac6cf,0xa3e0fa3e0ba3e61,0x83e05a2e0da3e8f,0x83e1a0060f86e0b,0x82e0f8161b83e1b,0x86e0e01e1b83e1b,0xa2e0d83e0fa3e8f,0x00e0f86e0b83e05,0x83e1b83e1b83e1a,0x635b583e0f83805,0x53d1756d1763cb7,0x62d677101005d8f,0x2fcbf1ccbf3dd17,0x05c0f02cb71dcbf,0x02c1f03c1f03c1f,0x07c0c09c1f05c0f,0x2dc7703c0f2fcbf,0x07c0f07c1703c0b,0x03c0c06c0f07c0f,0x03c1303c7304c0f,0x07c0f07c6b07cb7,0x0302303c0f03c0c,0xa585eb385eaa9db,0xcf8b6dda5eabb16,0x0b86e118b6c38b6,0x078161a0061b83e,0x0fa3e0f81e0f82e,0x0783e0781e0582e,0x0783e0b81e0581e,0x0781e0783e0f83e,0x0783e1781e0581e,0x0781e0783e0783e,0x654f60781e0785e,0x6733da763d4b05d,0x570bdc30bdb30bd,0x0b03c1707ccf0bd,0x0703cbf03c1701c,0x1701c0b01c0703c,0x0701c0703c0f03c,0x0703c1701c0b01c,0x0705c0701c0703c,0x0f01c0b02c0701c,0x0702c0701c1c0ac,0x0701c0701c0705c,0x9617ace17aaa8ac,0x3e2db7689aaec5a,0x2e1b8462db962db,0x1e058680386e0f8,0x3e7983e0783e0b8,0x3e1781e0585e0d8,0x1e0783e0783e078,0x3e0783e0b81e058,0x1e0781e0783e0f8,0x1e0f81e078160b8,0x1e0781e1781e078,0x6d8f52c17595658,0x9c2f6cc2f53cb35,0x5c1f33c2f55c2f5,0x5c0f05c0702c0f0,0x5c0702c171dc0f2,0x2c0701c0f01c0f0,0x1c0f03c0f05c070,0x1c0f01c0701c070,0x1c0701c1701c070,0x702f03c0702c0b0,0x1c0701c0701c070,0x301c1701c0b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x9ae0f85e17a0c42,0x0261ba5e0f85e17,0x82e1ba2e0784e1a,0x99e0798e0f99e07,0x85e0782e0fa3e0f,0x81e0f85e0782e0f,0x82e179ae0781e0f,0x07e0f85e2da1e07,0x99e0799e0f8b60e,0x82e0785e0785e07,0x85e0782e0f85e07,0x81e0781e0f81e0f,0x81e1781e1781e17,0x8461981e0b8263b,0x86ecf83e1183e17,0x81e0981e0981e61,0x81e178261981e17,0x81e0981e1782669,0x38c5b434c581e17,0x11d0805d0346c5b,0x33cdb43c2f2bd0b,0x6cc2f35cdb40cdb,0x0bc5b0bc5b0bc5b,0x0bc5b6cc2f35c47,0x0bc470bc5b0bc5b,0x16c5f0bc7f0b037,0x1ecaf40d9f29caf,0x0b03b0bc3311cd3,0xb2b6b0b0430bc33,0xe7a7ea5a7ec5a2e,0xb1b3ecfb16c5a7e,0x1b8461b84611b36,0x8b8368f83e1ba2e,0x8fa2e1b8268f816,0x0f8161a0560fa3e,0x1b83e1b83e1b826,0x0f8268a09e1b83e,0x8fa3e1b83e1b826,0x058681783e0f83e,0x0f86e0f86e0983e,0x0f83e0e08e0f86e,0x8762d8359d64d76,0x9f0cd8b0cd6313d,0x3f05c3c02c230cd,0x0b04c130bc1704c,0x1302c1b0bc0b02c,0x1305c0b02c0b06c,0x1b02c0b02c0b04c,0xbec7b02c6c0b02c,0x6e17afe17ace23a,0x160e0360f99e160,0x160786e0784e038,0x0e0781e0782e038,0x2e0782e03816038,0x160380e0b81e038,0x0e0781e0782e038,0x0e0382e0380e038,0x0e118382381e098,0x0e0b80e0b80e058,0x0e0580e0b80e058,0x2c17595b580e058,0x3c2f55d2b55d8f5,0x7c2f61c2c0ec2f5,0x3d1f03c070701f0,0x4c0f04c0702c0b0,0x2c0710c0b0ac0f0,0x5c0f0bc0702c070,0x1c0701c1703c070,0x2c0701c0f03c0f0,0x1c0705c0702c070,0x1c0703c0703c070,0x1c1701c1701c0b0,0x301c0701c170]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0xaae11b16b3aca94,0xb3e11b3e11b1691,0x8380780611ac611,0x806018066180e01,0x80601806018060f,0x806018261180e63,0x806098060180661,0x806058060583e17,0x83e018060580605,0x826018060180601,0x816018160180601,0x47d6f07d8d3b601,0x070330703f07d4f,0x03c0c09c0f07dcb,0x01c0f01cbf2fc07,0x2fc0f07c0f07cf7,0x03c0f05c0703cc7,0x03c0701c0701c07,0x01c0302c0701c0f,0x04c0f00c0300c1f,0x01c0302c0303c03,0xbcc0f00c0f0304b,0x59aaecba960baca,0x17aae1608617b76,0x038381183e17aae,0x0381e0381e4b81e,0x0781e0380e0381e,0x0580e0380e0381e,0x078260782603816,0x038160381603816,0x03816038160382e,0x0382e0785e03816,0x0b80e0380e0b81e,0x64cd60380e0b80e,0x6734def70d8335d,0xc772d8734df734d,0x0b04cc305cc731c,0xc305c1702c0b30c,0x1702c0b02c0b04c,0x0b02c0814c6f0bc,0xac38c0b02c0815c,0x5e179ae1ba5e179,0xae1ba5e139a61ba,0x5e0fa6e1ba5e179,0x6ea1a56a1a6e1ba,0x5e0fa56a1a4ea1a,0x2e1b85e0f82e1ba,0x561b83e1b84e0f8,0x5e0fa561ba5e0fa,0x861b84e0fa561b8,0x2e919ae0f83ea1a,0xae1b85e999c60f8,0x4e919be0f82e979,0x461ba460fa5e1b8,0x460fa5e0fa5e0fa,0xe61ba5e0e1e60fa,0x960f99e1ba5e0e0,0x3e0f83e1ba3e1ba,0x660e0b60f9b60f8,0xcd5b0dd4b0dd653,0xdd9b0ddb30dd4f3,0x7c0f05c1f01c130,0x7c1707c0f07c1f0,0x1c1f03c9703c070,0x3c1f33c1f03c0f0,0x0cc301c1f05c0f0,0x0c0307c0307c0f0,0x3c1c46c0307c1f0,0x8c1f07c0f01c1f0,0x307c1c1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0xb067daceb3acab2,0xba6b3a9e7dabe7d,0x98e1b84e81ac6e1,0x8ee0383e0386e03,0x93e01826018164f,0x8161a0a60180601,0x806018060198601,0x9864e0ee0383e01,0x806018060182601,0x86e0e0ce0180601,0x80601806018de05,0x59579806018002f,0x59c137bdc360c17,0x61c137dc1353c13,0x00c0701c0701c17,0x30c0f0bc0705c03,0x02c0b1dc0330c03,0x0b05700c0302c03,0x02c0300c0b03c0b,0x00c0301c0700c03,0x00c0b00c0b00c03,0x00c0f01c0300c0b,0x02c0b00c030005f,0x95aca94c0300c03,0x91a9e91bde91b86,0xe5ac691b8691ba6,0x019860381e0383e,0x018060f98601806,0x379860381e01806,0x018060198601806,0x019860f85e0782e,0x019860181601816,0x01806018de0f81e,0x018063780601806,0x655e6000de018de,0x4f2cd5c16d8305d,0x570bd670bdb70bd,0x0702c0f01c130bd,0x0f05c0703c9703c,0x0702c0701c0f01c,0x0701c0703c0f03c,0x0f30c0702c1701c,0x0702c0702c0f30c,0x0730c0705c0702c,0x0f0bc0702c0702c,0x0701c070706303c,0x2eb2a2b01c0701c,0x5ea7966f7b86c18,0x5eb385ee585ee98,0x1e4b81e0381e038,0x0e0780e0782e038,0x0e0781e0780e038,0x1e0b82e0380e038,0x0e0380e0e0ce078,0x860382e0380e038,0x16038160382e0f9,0x2e0382e0a0d6038,0x5d656d603816038,0xbd4f2cd5b63d4b0,0xbd570bd670bdb30,0x1c0b07cf701c130,0x1c0b03c9703c730,0x1c0703c0703c170,0x3c0f03c1701c0b0,0x5c2f01c0701c070,0x1c1703c0705c0f0,0x1c1701c1701c070,0xec0f03c1705c070,0x1c0701c0701c1c1,0xc0701c1702c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0xade97ad695acada,0xb8697b6697bbe9d,0x83e0982019b3e97,0x97e7b97e3997e61,0x81e0f82e078165f,0x81e6399e0f81e0f,0x9ee5f83e099b607,0x82e078160781e5f,0x81e0f81e0f81e0f,0x81e0581e0781e67,0x8d60f81e3983e67,0x81e078f60781e0f,0x59d2c2952981e07,0x77d3b5bd335cd2f,0x08d0b67d3374d33,0x2fcc736c830dc27,0x2fcf72fcbf0dc2f,0x07c370bc1f05cbf,0x05c3707c3707c37,0x07c3707c370bc1f,0x07cdb07c3707c37,0x0dc1f0dcdb07c17,0x07c371ac3707c7b,0x95acabcc1f07c1f,0x97a9e9dab697b1e,0x8bb1697ace97b66,0x0f82e5f986678ee,0x0b81e0597e5f9ee,0x6783e0783e0783e,0x0f8260799e0798e,0x078160781e5f97e,0x0f81e0f81e0f82e,0x0581e0781e6781e,0x0f81e3983e6781e,0x0781e0781e0f8d6,0x2f0bcd62160781e,0xd30dd2f4b07f0dd,0x2f4bd8f0dd2f09c,0x3b47d3b47d3b0dd,0xc747d3b47ccf47d,0x170dd2f07d2b47c,0x2707c170dc2f07c,0x2b4b0a70dc1f0dc,0xb30dc2f4cce307d,0x274ccdf07d2b4bd,0x2f47d3b47d3b0dc,0x2f07d2b07d2f07d,0x170dc2f07c170dd,0x1f0dc1f0dc2707c,0x1f4bc1f4bc1f4bc,0x1c28c374bc1f3dc,0x375ac1f33c374bc,0x1f36c1f07c372fc,0x1244c1f07c1f4ec,0xbe8fade1bad61a1,0x261bb3e1bb861bb,0x3e0f83e6783e038,0x0e0f82e5f97e0f8,0x1e0383e0797e078,0x1e1b85e0783e678,0x3e0f97e5f86e0f8,0x3e0f81e0383e078,0x3e0780e0f81e0f8,0x6d655960f83e0f8,0xed6f3ed733e08c2,0x0d9f6cdd36cddf3,0xdcdb0dcb309ca34,0x7c832fcbf0dc370,0xfc9f0dc2f2fc732,0xbc1f05c3707cbf2,0x7c3707c3707c370,0x7c370bc1f05c370,0x709307c3707c370,0xac1f1ec270dc1f0,0x7c1f0709707c371,0xc1c2]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0xaeefbbee6bac9ae,0xb3e71bce71bee75,0x9ce238866d8481b,0x82e1799e1782e23,0x82e4185e4982e13,0x85e0b84e0b90617,0x82e0b84e121263d,0x6cc175956582e0b,0x6ac2f6cccf5bdb3,0x01c2c0ec2f7dc2f,0x05c0f2fc0f01c1f,0x0bc0f33c0f0bc07,0x09c0710c7322c0f,0x01c1703c2f01c07,0x03c0701c0705c0f,0x01c1701c0703c07,0x01c1701c1701c17,0x01c1c25c0f03c07,0x01c0701c1705c07,0x7fa5eb384e6898b,0x6599e9d99e8398e,0x0b85e0b85e6b82e,0x8385e71a56d984e,0x6b82e6b98e8398e,0x0b85e6b82e6582e,0x0b9ae0b84e0b85e,0x0b9460b9ae0b9ae,0x138e04d99e179ae,0x0ba0e0b9060b82e,0xb34ad655e60b82e,0xb34bddf4ed6f4bd,0x440fd9f4bdd34bd,0xbf3dcbf07ccf07c,0x0f07c0f2fcbf3dc,0x1f33cdb07c0f07c,0x0f05cbf1ccbf31c,0x1f03c1f03c0f05c,0x1703ccf03c1f03c,0x1f03c9b03c1703c,0x0f07c6b07c0f1cc,0x0f030ab03c1703c,0x66d982eb2a5303c,0x5ed985ed5896b7b,0x3e038582185edb8,0x1e0381e1d81e038,0x0e0b80e0381e038,0x1e1781e6781e178,0x0e0b80e1380e218,0x2e0785e0380e0b8,0x0e0380e0b81e038,0x3e0781e0380e0b8,0x2e0380e0380e0e1,0x2c375952980e0b8,0x9c376cd1f69c375,0x7c0704c3762c375,0x3c1f07c1f03c170,0xfc0f01c1f05c1f0,0x3c370bc0707c172,0x7c0f0dc1f0dc1f0,0x7c1f03c0f07ccf0,0x3c0707c0f071230,0x711f07c1c2bc1f0,0xcc1f03c0707c0f0,0xc1f07c1c2]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0xaa67da9eb3acab2,0xa9eefbbe7dbc67d,0x85e1b84e81b16a7,0x9061b83e1b86e1b,0x93e1b85e5f8e64f,0x9386386e0f97e5f,0x86e0f86e1783e67,0x82e1b8385f97e5f,0x83e1b83e1b85e0f,0x86e0e1760f83e1b,0x83e1b8d60f8f613,0x593998385b83e0f,0x5fceb7ad7f76cd7,0x1fd7f62ce379ce3,0x39c2f05c870bc27,0x0bccf05c7720c47,0x33c2f05c7709c17,0x05c1705c4309c2f,0x05c27090af1ec2f,0x0bacae4c1705c17,0x17a9e67b5ea7aa6,0x17a9e17a9e17b56,0x0780e0581e03826,0x6780e0582e0797e,0x138e64181e1781e,0x0780e0580e1380e,0x0382e0380e0781e,0x038160a25e0382e,0x0b80e0381e0381e,0x0580e0380e0b80e,0x0e1660781e1780e,0x0380e0380e0380e,0xe34bddf4ad654a6,0x4f4bddf4bddf4ed,0x0f07c1f53d8b4bd,0x1f03cbf2fcf707c,0xbf3dcbf07c4736c,0xbf31c1f0bc0f05c,0x0f07c0f33cbf1cc,0x1703c0f07c0f07c,0x7307c0f03c1703c,0x0f1ec1f1ac1f03c,0x0f030c303c1703c,0x9ed182eb2a5303c,0x5ea785ed5896d7a,0x1e0385edd85ea78,0x1e0381e1d81e038,0x0e0b80e0381e078,0x1e1781e6781e178,0x0e0b80e1380e218,0x2e0780e0b80e0b8,0x2e0380e0b81e038,0x6e0781e0380e038,0x2e0380e0380e0e1,0x4c17594ed80e0b8,0x9c2f6ac7b6bd8f6,0x1c2f59c2f59c2f5,0x1c0f1ac0f01c0f0,0x5c0701c0f03c0f0,0x1c0703c0703c070,0x3c0f05c1701c070,0x1c0701c07070bb0,0x7cf701c1701c070,0x1c1701c2701c170,0x1c1701c1701c170,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0xbc6c7be66bac99a,0xb1671ace71bbe87,0x9ee1782e1784eb3,0x8e61799e1782e3d,0x82e3982e6782e39,0x17e3d85e4182e0b,0x82e0b82e0b84e20,0x56d8f52c17595f1,0x59c2f6cc2f53ccf,0x3dc0704c2f55c2f,0x1cc132ac0702c1f,0x03c170bc0f2fc0f,0x01c0705c0f01c17,0x03c0f03c1701c0b,0x02c0701c1701c07,0x01c0f01c0f05c07,0x01c0705c0705c07,0x32c0f03c1705c07,0x01c1702c0701c1c,0xccc0701c0701c07,0x69abeebb066bac9,0xb3ac66bbee6bafe,0x099860b82e6384e,0x618163b85e3b926,0x6182e0b816058ee,0x058163b81605826,0x05810678de1782e,0x655960581605816,0xe345d4745d5b45d,0xcf56d5f5bd6f69d,0x172fcb71cca345d,0x0700cbf2dcbf01c,0x0300c0304c0302c,0x0330cb438cbf2fc,0x0300c0300c0304c,0x0304c0302c0700c,0x03000d300c0300c,0x031bc0b01c6b00c,0x0300c03000d700c,0xf66fac9aec0036c,0xee6bbd66babeafa,0x166d84eafb0e6ba,0x2e49816099860b8,0x861782e098163b8,0x16058ee05816099,0x16041a63782e0b8,0x956581605816058,0xbc1756d5b51cc75,0x5c177bc175bc176,0x8c7328cbf01c175,0x4c0330c0705c070,0x0c0b01c1700c030,0x2c0300c0f01c030,0x0c0302c0302c030,0x0c0b00c0301c030,0x0c0b00c0b00c0b0,0x5c0301c0700c030,0x0c0300c0b02c003,0x300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0xbc691a8e9daca94,0xbde93ade93ade93,0x97e7b97eb7aae93,0x97e7b8060180e01,0x806018061f9865f,0x8060597e6797e39,0x8060180e0180605,0x816018060198601,0x8de038d60181601,0x806378060180601,0x806001be0181601,0x56d4718d654a601,0x05d5b05d6f05daf,0x15c0705d5705d5f,0x03c0700c0301c03,0x01c4300c0300c03,0x00c1300cc301c17,0x00c0b00c0b00c0b,0x02c0705c0300c0b,0x02c0302c0300c03,0x36c0301c0700c03,0x02c0300c0300c00,0xa5a2eb2b6b00c0b,0xb9a96a9a2ea3a2e,0x33a2ea5a96c1ad6,0x3b97e5f96e078ce,0x0783e0997e3796e,0x0783e0981e0583e,0x639688583e0783e,0x0797e5f83e0981e,0x0981e0583e0781e,0x061ce0783e0783e,0x0f85e078ce0781e,0x078187581e0f8d6,0x5d726061de0781e,0xf74bd7f4bdd74cd,0x270dcdb63d8b4bd,0xc70dc230dcdb0dc,0x1303cc707c1703c,0x8303c0b07c0f07c,0x0b33c7707c1736c,0x1f03ccf07c1303c,0x0f31c1f05c0f31c,0x0f03c3707c1f04c,0xcf0312703c0f33c,0x1f070e703c7307c,0x0f03c0f03c0f07c,0x3ec7a3eaca5303c,0x3ee183ed983ea78,0x065f80e5f83ec78,0x0e0f82e0381e7b8,0x060f8260381e638,0x2e0183e1b97e6d8,0x060181e0580e0f8,0x1e0180e0380e078,0x060180e0181e078,0x189581e0781e078,0x1e0e1d60381e038,0x3c97564ed81e078,0x6c1f63c1f6cc1f5,0x5c0715c1f65c1c1,0x1c0300c0700c031,0x1c0f39c0301c070,0x1c0f31c0707c170,0x3c1f1ac0307c130,0x7c1700c0f03c0f0,0x3c0300c0f02c070,0x3c070313703c0f0,0x3c0f03c1c3bc070,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0xb066faf6c7ac9ae,0xb066bbee6bbb66b,0x8160b98e139b6c1,0x8163b82e4181609,0x816118260b98e09,0x9987b816058ee05,0x816058160582609,0x51d8f5956581605,0x6cc1754c1752cc7,0x2fc1752c1760c17,0x1fc0705c073dc07,0x00c0304c0308c6f,0x01c0300c0b01c17,0x02c0302c0300c07,0x01c0300c0302c03,0x00c0b00c0b00c03,0x00c0300c0b00c0b,0x02c0300c0f010fb,0x00c0300c0300c0b,0xf9a76a3a56b2a53,0xe1a56c7a56b9a56,0x5f97e7b9dea5a56,0x1382e0780e0780e,0x0580e0397e5f81e,0x0597e638de3b80e,0x0381e0380e0580e,0x0380e0398e0381e,0x038a60381603816,0x0380e0381e3581e,0x0380e4780e0580e,0x3b51d2b5957980e,0x2b5ad2b6cd2b77d,0xbf3dd8f62d2b70d,0xc703c0703c072fc,0xbf3dcbf03c4301c,0xc303c4305c0701c,0x0b01c0b2fc6f2fc,0x0703c0703c0701c,0x0702c0701c0731c,0x6b03c044fc0702c,0x0701c7301c0703c,0x0701c043fc0702c,0x4631a8ec7aca94c,0x060ba960bb660bb,0x06038ae0ba960bb,0x060380e01806038,0x2e039ce01806018,0x16018260187e038,0x160181601816018,0x060580e0b806018,0x060580605806018,0x060181e02206018,0x160580601806018,0xdd472dd8d596018,0x2d835adb352da32,0xac6b2dd8f2dd4b5,0x1c5303c0703c071,0x1c0701c6b1ac0f0,0x10f701c0f01c0f0,0xdc0f1cc1701c070,0x1c07010fb01c0f0,0xbc3726c0440c070,0x9c0b2ec0702c6b1,0x2c0702c0702c071,0xc0719c0841c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 6 (readPacked [0xab68ba968bacaf8,0xac84411eb3a9e8b,0x83e5b96e8bb16b3,0x97e3996e5581e05,0x82e078165f97e5b,0x98e0f81e0f81e0f,0x81e0f82e4f95607,0x8160781e5f97e0f,0x81e0f81e0f82e07,0x81e078188781e0f,0x81e398260f99e13,0x8188981e0f8d60f,0xb460622e0781e07,0x0d0d3070e70710c,0x07093070af070cf,0x01c0303c0b07047,0x00c0f02c0701c1f,0x01c0f1cc0f03c07,0x03c0f01c0303c07,0x6b83875838884db,0x4b8385983865a38,0x0597e078382f838,0x0786e038060181e,0x0781e0781e07806,0xef071149160781e,0x9f070b7250db070,0x0f070630707b070,0x0300c0f02c0f15c,0x0f03c0303c0f01c,0xb695a92bcc0f03c,0xce9414e95a9e9da,0xee77b1695b8695a,0x1e0381e0397e5f9,0x7e5f81e2180e638,0x16078860b80e039,0x165f98e378ee038,0x0e0780e03816038,0x0e0380e6380e078,0x0e3780e0580e058,0x0e0380e078d6078,0x0e0391e03816038,0xf0df030fcc36038,0x3087030ab030c32,0x8c6b0304b0306f0,0xdc0308c0f00c070,0x1c071cc0300c030,0x0c0700c0301c030,0xc0701c0701c370]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c66 : R 66 5 (readPacked [0xa9e31ab079a92b2,0xaae0bb860bb660b,0x806038ae0bace0b,0x8060380e0180603,0x806038060180601,0x806018060580601,0x806018060623603,0x816018160180601,0x816079ee0181601,0x266018160182601,0x816018160181604,0x5253d8060581601,0x6cc1759c7369d8f,0x59c1755c1759c17,0x00c0700c071ac17,0x00c0300c0701c03,0x00c0300c0700c03,0x47c0700c0300c0b,0x02c0302c0300c0c,0x02c0300c0300c03,0x04c0302c0f3dc03,0x00c0b00c0b02c03,0x00c0b00c0b00c0b,0xa796ead96ea4b6b,0xc40e6e0146d9b1e,0x038d63596ec796e,0x078089f81e0381e,0x0780e0380e358d6,0x038089380e0780e,0x1b81e3380e3980e,0x0380e022560381e,0x078ce5b8089b80e,0x03816358de1b936,0x03816038ce05976,0x042760381603816,0xef63d80dc6038ce,0xc335df735d6741d,0x0b1ccf759d8b35d,0x6f05cc704c0b05c,0x0b31c0b02c0b1bc,0x0b02c0b1dc771bc,0x2f02c130f1231cc,0x0b02c0b02c0b021,0x98639e871998847,0x68279983b998419,0x0e0780e358d64d9,0x0e358d60780e078,0x0e0780e0780e038,0x0e1f80e0380e398,0x0e0380e0786e078,0x60380e038]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (chunkSafe Layer3.safe c0) (appendSafe (chunkSafe Layer3.safe c6) (chunkSafe Layer3.safe c12))) (appendSafe (chunkSafe Layer3.safe c18) (appendSafe (chunkSafe Layer3.safe c24) (chunkSafe Layer3.safe c30)))) (appendSafe (appendSafe (chunkSafe Layer3.safe c36) (appendSafe (chunkSafe Layer3.safe c42) (chunkSafe Layer3.safe c48))) (appendSafe (chunkSafe Layer3.safe c54) (appendSafe (chunkSafe Layer3.safe c60) (chunkSafe Layer3.safe c66)))))
end Layer2
end Step130104Sens.B9
namespace Step130104Sens.B9
open Step130104Sens Step130104Sens.SixInputPrefix Step130104Sens.SixInputCompact Step130104Sens.MorningSuffix
namespace Layer1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book1 page1 page2 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0xa068f9f687a19ae,0xa1693a4e8fa3e63,0x976479700197681,0x836178300583645,0x906160664783641,0x830098360d83641,0x830138364183617,0x41d233e58d8360d,0x5001807d0f3fcc3,0x1bcb401cb732d0f,0x20c872dc872bc17,0x05c2b05c2803c17,0x0dc2b2bc1720c27,0x20c1705c7f1fc28,0x05c2b05c2805c17,0x05c170502b05c27,0x14c6f2d0231ac6f,0x0502f05c1b09c83,0x05c1b05c8305c1b,0x820867caf30503b,0x819be9d9be7f9ce,0x4f8564784e45a1e,0x419ae718564782e,0x0b8560b8564782e,0x6b8564782e4184e,0x4782e0b9a669856,0x4182e478564d82e,0x4782e4782e4184e,0x478288582e4182e,0x0b84e1e08e43856,0x2b82e2f82e0b82e,0x3f46d0f4335d828,0x3f51d0f3fcc752d,0x8f2fc9b25d4342d,0x832603f20c8b2ec,0x5323c8f20c8326c,0x5b20c8320c83220,0x5720c4012c6f260,0xde88b1b20c5413c,0xbe9f9be999de8a0,0xb03584e44036939,0x0e7590e578fe559,0x560b8564782e419,0x564d9a84384e0b8,0x2e478fe578fe578,0x564782e4182e478,0x1e0b84e0b8560b8,0xc60b91e0b91e0b9,0xa03990e1591e0b8,0x5e0b8be0b82e138,0x0d0cd560b82e0b9,0xed3331d174ed382,0x9c9407d274ed474,0x6c8f2ccbb2ccac1,0x6c8f2bc8f26c8f2,0xec8f2bc8f26c8f2,0x00771bc9b19c8c1,0x8b1707f17caf1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0xa7677a5e919f2e4,0x91687a3e6fa1e6f,0x91e0b9561591e13,0x9360b91e439d615,0x9061395e0b91e15,0x8fe159ae1591e0b,0x22e0b91e0b91e3f,0x82e1591e0b90646,0x12e0b91e1382e15,0x21e0b82e0b91e46,0x8a04790e1591e0a,0x82e0a1360b8be13,0x43d0cd560b82e0b,0x4cd3331d373fd2b,0x26c973fd1f3fcff,0x26c8f2ccbb26caf,0x230ab2bcaf2609f,0x23caf23c9b23c9b,0x100931bc9829c8f,0x9aaa317caf17caf,0xe97a6e839ee67a1,0xe83a0683a968ba2,0xe45906599066595,0x641906441865995,0x05d906459065190,0xe398e6339064190,0xe2b95e2a17e2a16,0xed233fcf3415858,0x2d23470434f06f4,0xaceb32ceb2bceb3,0x0cdb23cd720ceb2,0x0ceb35cdb22cd72,0x2cd439cdb23cd44,0x0cd735ceb3acdb2,0x2cd720cdb23cd72,0x50cf35ceb35cdb2,0x6ccb1a11335cd73,0xaca72d0cb21c733,0x5c873ac8434c873,0x9599e7ba46866ab,0x7d9f68da269d9f6,0x4191e4195e659f6,0x419565591871956,0x419564191e41906,0x641de41906401b6,0x558a86f8ae5588e,0x0cb2d0f159758ae,0x074230932d0b72d,0xc572d020110481c,0xc6b07c171dc4f1a,0xc1f05c0f02c771d,0xc6846c1f03c1f03,0xc1f03c1f05c0f1f,0xc0f02c0f03c771d,0xc1f03c1f03c1f05,0xc1303c0f030f703,0x0fb03c1f12c0f14,0xc0c3fc0f03c0f03]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 4 (readPacked [0x1664a170661b1ae,0x04e460f64612e46,0x8160b8fe1392014,0x8162b82e058ae09,0x816118260b8fe09,0x1ee29816058ae05,0x816058160582608,0x2f0d03756581605,0x1fc1426c142bc7c,0x1dc140bc1413c14,0x16c0705c071fc07,0x02c0304c0308c4f,0x01c0300c0b01c03,0x02c0302c0300c07,0x01c0300c0302c03,0x00c0b00c0b00c03,0x00c0300c0b00c0b,0x02c0300c0c3ec07,0x00c0300c0300c0b,0x4f9d0619a872a53,0x299a8319a8439a8,0x3b8ee52068199a8,0x1b90e0780e0780e,0x0380e3b94e3b81e,0x038163b89e3b8f6,0x0780e0780e03816,0x0580e0380e3f80e,0x0780e2780e0580e,0x038a60380e07896,0x038088380e0580e,0x3c310d43a52980e,0x1417c1422c1428c,0x070ec140ec1415c,0x0701c0300c0700c,0x071fc0300c0300c,0x0304c030cc0705c,0x0302c0302c0302c,0x0b01c0302c0302c,0x0b00c0b00c0300c,0x03030ff01c0300c,0x0b00c0300c0300c,0xc0302c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (chunkSafe Layer2.safe c0) (appendSafe (chunkSafe Layer2.safe c6) (chunkSafe Layer2.safe c12)))
end Layer1
end Step130104Sens.B9
namespace Step130104Sens.B9
open Step130104Sens Step130104Sens.SixInputPrefix Step130104Sens.SixInputCompact Step130104Sens.MorningSuffix
namespace Layer0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book0 page0 page1 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 1 (readPacked [0x03e1004012051a8,0x00004018080280c,0x81e0981e0d83802,0x81e0b82e080760b,0x81e0b81e0981e07,0x05e0581e0781819,0x82e0206e0382e00,0x7e03]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (chunkSafe Layer1.safe c0)
end Layer0
theorem final : ¬Possible full target (MorningSuffix.rootState 9 3) := Layer0.safe 0 _ (by decide +kernel)
end Step130104Sens.B9
namespace Step130104Sens.B10
open Step130104Sens Step130104Sens.SixInputPrefix Step130104Sens.SixInputCompact Step130104Sens.MorningSuffix
def book0 : Codebook := ⟨[], #[0x1e5,0x1e9,0xa08004,0xa08010,0xb0e388,0xc10008,0xf34c10,0x1e59410,0x230cb24,0x25d7144,0x2d34c10]⟩
def words0 : Array Nat := #[]
def page0 := pageBank words0 12 1 8 #[0xfe]
def book1 : Codebook := ⟨[], #[0xf,0x17,0x1b,0x1f,0x27,0x2b,0x2f,0x33,0x35,0x47,0x4f,0x69,0x75,0x87,0x8b,0x8f,0xc3,0xd5,0xdd,0xe1,0xe5,0xe9,0xed,0xf1,0xf5,0x107,0x10b,0x10f,0x113,0x117,0x11b,0x127,0x12b,0x131,0x135,0x147,0x14b,0x161,0x165,0x169,0x183,0x187,0x18b,0x193,0x1c1,0x1c3,0x1c9,0x1e1,0x207,0x20b,0x213,0x21b,0x22b,0x233,0x261,0x269,0x283,0x28b,0x2d1,0x303,0x30b,0x313,0x3c1,0xa08004,0xa08010,0xb0e388,0xc10004,0xc10008,0xc11048,0xf34c10,0x1410004,0x1410008,0x1a49004,0x1a49010,0x1a49044,0x1b4f3c8,0x1cf2c90,0x1e59410,0x1f55410,0x2104008,0x2104010,0x230cb24,0x2592008,0x25d7144,0x271cb24,0x2924a08,0x2a8a104,0x2c92104,0x2d34a08,0x2d34c10,0x30d1410,0x334cb24,0x334db64]⟩
def words1 : Array Nat := #[0xff00ff00ff00ff,0xa0a0a0a0a0a0a0a0,0xaa00aa00aa00aa00,0xaaaa0000aaaa0000,0xaaaaaaaa00000000,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xcccccccc00000000,0xeeeeeeeeeeeeeeee,0xf000f000f000f000,0xf0f00000f0f00000,0xf0f0f0f000000000,0xfafafafafafafafa,0xfcfcfcfcfcfcfcfc,0xff000000ff000000,0xff00ff0000000000,0xffaaffaaffaaffaa,0xffccffccffccffcc,0xfff0fff0fff0fff0,0xffff000000000000,0xffffaaaaffffaaaa,0xffffccccffffcccc,0xfffff0f0fffff0f0,0xffffff00ffffff00,0xffffffffaaaaaaaa,0xffffffffcccccccc,0xfffffffff0f0f0f0,0xffffffffff00ff00,0xffffffffffff0000]
def page1 := pageBank words1 11 30 13 #[(readPacked [0xfe27f0ff85fc1fd,0xc9fe47f1ff8dfc5,0xbfccfe5df2ff95f,0x7ff3bf9]),(readPacked [0xfe9ff4bfa3fd0fe,0xd8febff5bfabfd4,0xbfdcfedff6bfb3f,0x3])]
def book2 : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x17,0x1b,0x23,0x27,0x29,0x2b,0x2f,0x31,0x33,0x35,0x43,0x47,0x4b,0x4f,0x53,0x57,0x5b,0x61,0x63,0x69,0x6d,0x71,0x79,0x83,0x87,0x8b,0x8f,0x93,0x97,0x9b,0xa3,0xa7,0xb1,0xc1,0xc3,0xc7,0xd1,0xe1,0xe5,0xe9,0xf1,0x103,0x107,0x10b,0x10f,0x113,0x117,0x11b,0x123,0x127,0x12b,0x133,0x143,0x147,0x14b,0x153,0x161,0x169,0x183,0x185,0x187,0x18b,0x193,0x1a1,0x1a3,0x1c1,0x1c3,0x1e1,0x203,0x20b,0x213,0x223,0x243,0x261,0x283,0x2c1,0x303,0x403,0xa08004,0xa08010,0xa49010,0xa49044,0xb0ca08,0xb0e388,0xb0e3c8,0xb4f3c8,0xc10004,0xc10008,0xc11044,0xc11048,0xc12088,0xf0e388,0xf1e388,0xf34c10,0xf34c90,0xf36c90,0x1410004,0x1410008,0x1411048,0x1811044,0x1811048,0x1a49004,0x1a49010,0x1a49044,0x1b0e388,0x1b34c10,0x1b4da48,0x1b4e388,0x1b4f3c8,0x1b64c10,0x1b65810,0x1cf2c90,0x1cf3890,0x1e58c10,0x1e59404,0x1e59410,0x1e59414,0x1e59444,0x1e59490,0x1f55410,0x1f75c10,0x2104010,0x230cb24,0x231cf24,0x231cf34,0x234db24,0x234db64,0x2555410,0x2592008,0x2593048,0x25d7144,0x271cb24,0x271cf34,0x271db64,0x27df348,0x2924a08,0x2924b08,0x2924b0c,0x2a8a004,0x2a8a010,0x2a8a090,0x2a8a104,0x2a8a30c,0x2b0cb24,0x2c92088,0x2c93144,0x2d34a08,0x2d34c10,0x2d34e18,0x2d35a48,0x2d36c90,0x2d55410,0x30d1410,0x334cb24,0x334db64,0x3965a48,0x3acb144]⟩
def words2 : Array Nat := #[0xff00ff,0x33333333,0xff000000ff,0x555500005555,0x33003300330033,0x55005500550055,0xaa00aa00aa00aa,0xf000f000f000f0,0xff00ff00ff00ff,0xfff0fff0fff0fff,0x1111111111111111,0xa0a0a0a000000000,0xaa00aa00aa00aa00,0xaaaa000000000000,0xaaaaaaaa00000000,0xaaaaaaaaa0a0a0a0,0xaaaaaaaaaa00aa00,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xeaeaeaeaeaeaeaea,0xeeaaeeaaeeaaeeaa,0xeeeeeeeecccccccc,0xeeeeeeeeeeeeeeee,0xf000f000f000f000,0xf0f0000000000000,0xf0f00000f0f00000,0xf0f0f0f000000000,0xfaaafaaafaaafaaa,0xfafa0000fafa0000,0xfafaaaaafafaaaaa,0xfafafafa00000000,0xfafafafaaaaaaaaa,0xfafafafaf0f0f0f0,0xfafafafafafafafa,0xfcfcfcfccccccccc,0xfcfcfcfcfcfcfcfc,0xff000000ff000000,0xff00ff0000000000,0xffaaaaaaffaaaaaa,0xffaaffaa00000000,0xffaaffaaaaaaaaaa,0xffaaffaaff00ff00,0xffaaffaaffaaffaa,0xffccffccffccffcc,0xffeeffeeffeeffee,0xfff00000fff00000,0xfff0fff000000000,0xfff0fff0fff0fff0,0xffff000000000000,0xffff0000f0f00000,0xffffaaaa00000000,0xffffaaaaaaaaaaaa,0xffffaaaaffff0000,0xffffaaaaffffaaaa,0xffffccccffffcccc,0xfffff0f0fffff0f0,0xffffff0000000000,0xffffff00ffffff00,0xffffffff00ff00ff,0xffffffffa0a0a0a0,0xffffffffaa00aa00,0xffffffffaaaa0000,0xffffffffaaaaaaaa,0xffffffffcccccccc,0xfffffffff0f00000,0xfffffffff0f0f0f0,0xffffffffff00ff00,0xffffffffffff0000]
def page2 := pageBank words2 10 131 23 #[(readPacked [0x0ff40017e8001fd,0xe8005fd0009fa00,0x20ffa001bf55837,0x7f4684ee8008fd1,0x9709fd2613ba3c2,0x13fa6c27f4d04de,0x56]),(readPacked [0x27f5f84feb109fd,0xe800afd8613bb00,0x61bbc0033f8005f,0xff8907ff000efe5,0x1a0ffe301ffc4c3,0x1ffc6c3df8d07df,0x36]),(readPacked [0x3ff9107ff210ffe,0xf260ffe4a1ffc90,0x81ffcac3ff9507f,0xff9887bf300ffe5,0x360ffe6a1ffcc43,0x1ffce03ff9b87ff,0x74]),(readPacked [0x3ffa187ff420ffe,0xd160ff6541fbd10,0x023fc0043f8b87f,0xf79589ef3113fe0,0x0014fe2e27ece84,0x2f7c685ff800aff,0x34]),(readPacked [0x5ff988bff1b17fe,0xf0019fe34337ce8,0x6357c786af8d8d5,0xafa00d7f311abe5,0x411abe80357cfc6,0x355c906ab910d57,0x60]),(readPacked [0x6ff958dff201bfe,0x7241bee4437dcfc,0x437dce06fb980df,0xbf800edf001cfe8,0x001ffe003efc007,0x4ffcfc9bf80107f]),(readPacked [0xa7f80147f2b28fe,0xf312bfe0055fc00,0x05d7c00b7f98967,0x7f9a18ff002ffe0,0x3731be6c637cfcc,0x657d10c6f9d18df]),(readPacked [0xd3f8019ff00337e,0xec03afe0073fc00,0x07bfc00f3f801df,0xb78020ff003efe0,0x231bf68657bc00a,0x2bf500b3da0127b]),0xfcafe8014fd2b17fa]
def book3 : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x17,0x1b,0x23,0x27,0x29,0x2b,0x2d,0x31,0x33,0x39,0x43,0x47,0x4b,0x4f,0x53,0x59,0x61,0x63,0x65,0x71,0x75,0x83,0x87,0x8b,0x8f,0x93,0x97,0x9b,0xa3,0xa7,0xb1,0xc1,0xc3,0xc5,0xc7,0xcb,0xd1,0xe1,0x103,0x107,0x10b,0x113,0x123,0x143,0x161,0x183,0x203,0xa08004,0xa08010,0xa49010,0xa49044,0xa8a004,0xa8a010,0xa8a090,0xb0e388,0xb26988,0xc10004,0xc10008,0xc1000c,0xc11044,0xc11048,0xc12004,0xc12088,0xc130c8,0xc92088,0xf1e798,0xf34c10,0xf34c90,0xf36810,0xf36c90,0x1410004,0x1410008,0x1492004,0x1492088,0x1811044,0x1811048,0x1a49004,0x1a49010,0x1a49044,0x1b0e388,0x1b34c10,0x1b4e388,0x1b4f3c8,0x1b64c10,0x1b65810,0x1c10004,0x1c10008,0x1cf2c90,0x1cf3890,0x1e59410,0x1e59414,0x1e59444,0x1e59490,0x1e59c10,0x1f5d410,0x1f74c10,0x1f75c10,0x1f76c90,0x2106090,0x230cb24,0x231cf24,0x231cf34,0x234db24,0x234db64,0x238aa24,0x2555410,0x25d7144,0x271cf34,0x271db64,0x2812004,0x2812088,0x2924a08,0x2924b08,0x2924b0c,0x2926a88,0x2965a08,0x2965a48,0x2a8a004,0x2a8a010,0x2a8a044,0x2a8a090,0x2a8a104,0x2a8a144,0x2a8a30c,0x2b0cb24,0x2c92004,0x2c92088,0x2c930c8,0x2d34c10,0x2d34c90,0x2d35a48,0x2d36a88,0x2d36c90,0x2d55490,0x2d75c10,0x2e36c90,0x2e59490,0x2e99490,0x30d1410,0x334cb24,0x334db64,0x33cb044,0x38f2c90,0x3965a48,0x3965b4c,0x3ac9a48,0x3acb010,0x3acb044,0x3acb090,0x3acb144]⟩
def words3 : Array Nat := #[0xff00ff,0x33333333,0xff000000ff,0x555500005555,0x11001100110011,0x33003300330033,0x55005500550055,0x55005500ff00ff,0x55555500555555,0xf000f000f000f0,0xff00ff00ff00ff,0x505555505055555,0x555055505550555,0xfff0fff0fff0fff,0x1111111111111111,0x1155115511551155,0x1515151515151515,0xaa00aa00aa00aa00,0xaaaaaaaa00000000,0xaaaaaaaaa0a00000,0xaaaaaaaaaa00aa00,0xaaffaaff00ff00ff,0xcc00cc00cc00cc00,0xccccccffccccccff,0xccccddddccccdddd,0xeaeaeaeaeaeaeaea,0xeeaaeeaa00000000,0xeeaaeeaacc00cc00,0xeeaaeeaaeeaaeeaa,0xeeeeeeeecccccccc,0xeeeeeeeeeeeeeeee,0xf0f0000000000000,0xf0f00000f0f00000,0xf0f0f0f000000000,0xf0f0f0f000f000f0,0xfaaafaaa00000000,0xfafa0000f0f00000,0xfafa0000fafa0000,0xfafaaaaa00000000,0xfafaaaaaf0f00000,0xfafaaaaafafaaaaa,0xfafafafa00000000,0xfafafafaf0f0f0f0,0xfafafafafafafafa,0xfcfcfcfccccccccc,0xfcfcfcfcfcfcfcfc,0xfefefefecccccccc,0xff55ff55ff55ff55,0xffaaaaaa00000000,0xffaaffaa00000000,0xffaaffaaaaaaaaaa,0xffaaffaaff00ff00,0xffaaffaaffaaffaa,0xffccffccffccffcc,0xffeeffeecccccccc,0xfff00000fff00000,0xfff0fff000000000,0xfff0fff0fff0fff0,0xffff000000000000,0xffffaaaa00000000,0xffffaaaaffff0000,0xffffaaaaffffaaaa,0xffffccccffffcccc,0xfffff0f0fffff0f0,0xffffff0000000000,0xffffff00ffffff00,0xffffffff000000ff,0xffffffff00005555,0xffffffff00550055,0xffffffff00ff00ff,0xffffffff11111111,0xffffffffaa00aa00,0xffffffffaaaaaaaa,0xffffffffcccccccc,0xfffffffff0f00000,0xffffffffff00ff00]
def page3 := pageBank words3 9 167 31 #[(readPacked [0x01a80ee801301fd,0x042057a00840bf4,0x17017a804202fd0,0x2607fa00d80bd40,0xf81fe801703dd00,0x407fa00ec0ef400,0x825e801304fd009,0x0dfa000017f401d,0x26]),(readPacked [0x00903ee803b06fd,0x02e0fba004c1ff4,0x1103fe802107bd0,0x760ffa00c81ff40,0x803ee804507fd00,0xe0ff201301f7401,0x847e804907f9003,0x11bad04c2374009,0x26]),(readPacked [0x01a046e800008fd,0x00013fa00002374,0x10855680130afd0,0x2617ba00882bb40,0x985bea1130bbd2e,0x617baec4c2df510,0x85facc130bdd682,0x17ba7c4c2fe4f09,0x2a]),(readPacked [0xf8b85eabb170bdd,0x06417faec7c2ff4,0x2405ee80340bdd0,0x0019fa008432f40,0x9877e80000dfd00,0x21f7a00843ff400,0x87fe80220ffd004,0x1ff201083ff401d,0x6a]),(readPacked [0x00e887c800010fd,0x02c27fa000047f4,0x0b89ef3b17137e0,0x4026fc84804cfa1,0x0899f2221133e00,0x2275cd0844e79d9,0x89d72c2113ae564,0x26bce8844eb9710,0x6844]),(readPacked [0x61109b72b22136e,0x44426dcb8884db9,0x1289df4022136e7,0x5426fc00984ef80,0xc09df3b36137e00,0x6267c00e44df801,0x899f3e3b133e7a7,0x26fd08ec4cf9f9d,0x78]),(readPacked [0x02309fe8041137e,0x23c276cecd04d78,0x8f09bb221e13764,0x2e27e4b4884dd9d,0xe89fd001a13fa3e,0xe2774847c4fe800,0x89bd221f137a423,0x297d087c4fe9d8f,0x42]),(readPacked [0x11d8bcf3b3517de,0x43e2facec7c5fda,0x000cfe800018fd8,0x0039fc00006ff80,0x00fff21201fbe00,0x23f7cec847ef801,0x905f423b1fbe964,0x437c009c84f8014,0x4e]),(readPacked [0x01910df002821be,0x06444fc00d08678,0x0011f6803422de0,0x004efc000093f80,0x0147f000027fe00,0x063fc00eca6f800,0x197f003b327e000,0x87fa0114d7f4000]),(readPacked [0x00022fe800044fd,0x0008ffa01251bf4,0x1a196f0000447d0,0x7669bc0130cb780,0xa0f7b000034de00,0xc434c00d07b5801,0x997b002f2a76945,0x37f4d47c5f4801b,0x3a]),(readPacked [0x0148ffd29211fba,0x66a3ff400c87fe8,0x19997d00341fda7,0x124cbe80])]
def book4 : Codebook := ⟨[], #[0x7,0xb,0xf,0x13,0x15,0x17,0x1b,0x23,0x25,0x2b,0x31,0x35,0x43,0x45,0x4b,0x53,0x55,0x61,0x65,0x83,0x8b,0x93,0xa3,0xc1,0xc3,0x103,0xa08010,0xc10004,0xc10008,0xc1000c,0xc11044,0xc11048,0xc12088,0xc92004,0xf34c10,0xf34c90,0xf36c90,0x1492004,0x1a49010,0x1a49044,0x1b0e388,0x1b4f3c8,0x1c10008,0x1cf2c90,0x1e59c10,0x1f5d490,0x2106090,0x230cb24,0x2388b24,0x238aa24,0x238aa64,0x2555410,0x2924b0c,0x2924b88,0x2926a88,0x2966a88,0x2a8a004,0x2a8a010,0x2a8a090,0x2c92004,0x2c92044,0x2c92088,0x2c93044,0x2d34c10,0x2d36c90,0x2d59c10,0x2d76c90,0x2e36c90,0x2e55490,0x2e5ac90,0x2e76c90,0x2f36c90,0x334db64,0x334ea64,0x33cba64,0x3965b4c,0x3967ac8,0x3acb144]⟩
def words4 : Array Nat := #[0xff00ff,0x33333333,0xff000000ff,0x555500005555,0x33003300330033,0x55005500550055,0x55005500ff00ff,0xf000f000f000f0,0xff00ff00ff00ff,0x505555505055555,0x1111111111111111,0x1155115533ff33ff,0xaaaaaaaa00000000,0xaaffaaff00ff00ff,0xcc00cc00cc00cc00,0xcc44cc44cc44cc44,0xccccccffccccccff,0xccccddddccccdddd,0xeeaaeeaacc00cc00,0xeeaaeeaaeeaaeeaa,0xeeeeeeeecccccccc,0xeeeeeeeeeeeeeeee,0xf0f0000000000000,0xf0f00000f0f00000,0xf0f0f0f000000000,0xf0f0f0f0000000f0,0xf0f0f0f000005050,0xf0f0f0f000500050,0xf0f0f0f000f000f0,0xf0f0f0f010101010,0xf0f5f0f500550055,0xfafaaaaaf0f00000,0xfafaaaaafafaaaaa,0xfcfcfcfcfcfcfcfc,0xffaaffaa00000000,0xffaaffaaff00ff00,0xffaaffaaffaaffaa,0xffff000000000000,0xffffff00ffffff00,0xffffffff000000ff,0xffffffff00005555,0xffffffff00ff00ff,0xffffffff11111111,0xffffffff11551155,0xffffffffaaaaaaaa,0xfffffffff0f00000]
def page4 := pageBank words4 8 89 38 #[(readPacked [0x600a940002301dd,0xf400f0d03dd0088,0x60d03f90098340c,0x3d500983c0e7401,0x098580ef40160f0,0x415f40260d043d0,0x40260f06dd00983,0x1c06ed0000401b5,0xf900583c1b44000,0x60341e740261606]),(readPacked [0x341d740190d075d,0x740000e07dd0098,0x01907dd0000601e,0x7dd00008c1f7400,0x000001f74000260,0x41fd40002a07dd0,0x40241507d500005,0x1607d90000541f5,0x6d00603422b4000,0x3c3425740190d08,0x98]),(readPacked [0x3425e560f0d09d1,0x766160f09d59858,0x41509d500004c27,0xabd00005c2af402,0x0605c2ef4000260,0x02ef4000170bfd0,0x402e180bbd00986,0x180bb9009c982ef,0xf90000842fe4021,0x33f4026250b]),(readPacked [0x4437f67260f0d1e,0xf40001d0ded0000,0x0290d7d0000a035,0xdd298583c35c800,0x05c5834ea7160f0,0x834e8017160d7a6,0x6726160d3a98605,0x160f960000903b7,0xbd00009846f6726,0x984df80002612]),(readPacked [0xac62f40002713de,0xb40002b197d0000,0x0001bed0000006b,0xced0000a46db400,0x0000073b4000251,0x07bb40002d1ded0,0x4000001ffd00000,0x29263d0000ac99f,0xf50000a89374000,0x906056580001611]),(readPacked [0x905558024191556,0xe80002c14f90098,0x01816ba00845c5a,0x67a0000805be802,0x000ac97e4026231,0x1613f20])]
def book5 : Codebook := ⟨[], #[0x7,0xb,0x13,0x23,0x25,0x43,0x61,0x83,0xc1000c,0xf34c10,0x1cf2c90,0x2c92004,0x2c92088,0x2d76c90,0x2e5ac90,0x2e76c90,0x2f36c90]⟩
def words5 : Array Nat := #[0xff000000ff,0x55005500ff00ff,0xff00ff00ff00ff,0x1111111111111111,0x1155115533ff33ff,0xaaaaaaaa00000000,0xcc00cc00cc00cc00,0xccccccffccccccff,0xeeaaeeaacc00cc00,0xeeeeeeeecccccccc,0xeeeeeeeeeeeeeeee,0xf0f0000000000000,0xf0f00000f0f00000,0xf0f0f0f000000000,0xf0f0f0f0000000f0,0xf0f0f0f000005050,0xf0f0f0f000f000f0,0xfafaaaaafafaaaaa,0xffaaffaaff00ff00,0xffff000000000000,0xffffff00ffffff00]
def page5 := pageBank words5 7 25 45 #[(readPacked [0x03a20140706011d,0x2c1804e40160e0c,0x00a058380ca8050,0x059a000000901dd,0x34280a540000022,0x0000705012a8000,0x06a2000140a0255,0x50240d768160e0c,0x000058481e88000,0x0afa000120c04b9,0x005417740000028,0x582f88000]),(readPacked [0x0cda0001408063d,0x004019b4000001e,0xa8a058383090000,0x123c0000b0806f1,0x004c47340002a28,0x0000a0584b90000,0x150b09d2])]
def book6 : Codebook := ⟨[], #[0x2c92088,0x2f76c90]⟩
def words6 : Array Nat := #[0xff000000ff,0xff00ff00ff00ff,0x1155115533ff33ff,0xaaaaaaaa00000000,0xcc00cc00cc00cc00,0xeeaaeeaacc00cc00,0xeeeeeeeeeeeeeeee,0xffff000000000000,0xffffff00ffffff00]
def page6 := pageBank words6 6 9 44 #[(readPacked [0x0111000000301dc,0x0806011d8070504,0x1000070601d1000,0x8031d0080706025,0x008070371000090,0x12000090703d100,0x9080706])]
def book7 : Codebook := ⟨[], #[]⟩
def words7 : Array Nat := #[0xff000000ff,0x1155115533ff33ff,0xeeaaeeaacc00cc00,0xeeeeeeeeeeeeeeee,0xffff000000000000,0xffffff00ffffff00]
def page7 := pageBank words7 5 4 35 #[(readPacked [0x0100e800502011c,0x04234100c044402,0xc0a08])]
def book8 : Codebook := ⟨[], #[]⟩
def words8 : Array Nat := #[0xff000000ff,0x1155115533ff33ff,0xeeeeeeeeeeeeeeee,0xffff000000000000]
def page8 := pageBank words8 4 1 35 #[0x403020110]
end Step130104Sens.B10
namespace Step130104Sens.B10
open Step130104Sens Step130104Sens.SixInputPrefix Step130104Sens.SixInputCompact Step130104Sens.MorningSuffix
namespace Layer8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book8 page8 (fun _ => none) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 1 0x0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page8 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (chunkSafe noNext c0)
end Layer8
end Step130104Sens.B10
namespace Step130104Sens.B10
open Step130104Sens Step130104Sens.SixInputPrefix Step130104Sens.SixInputCompact Step130104Sens.MorningSuffix
namespace Layer7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book7 page7 page8 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 4 0x0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (chunkSafe Layer8.safe c0)
end Layer7
end Step130104Sens.B10
namespace Step130104Sens.B10
open Step130104Sens Step130104Sens.SixInputPrefix Step130104Sens.SixInputCompact Step130104Sens.MorningSuffix
namespace Layer6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book6 page6 page7 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x80c800019002801,0x180003000400]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 3 (readPacked [0x00182ac01019802,0x160380e0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (chunkSafe Layer7.safe c0) (chunkSafe Layer7.safe c6))
end Layer6
end Step130104Sens.B10
namespace Step130104Sens.B10
open Step130104Sens Step130104Sens.SixInputPrefix Step130104Sens.SixInputCompact Step130104Sens.MorningSuffix
namespace Layer5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book5 page5 page6 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x080b80602e0100b,0x1440180005a0078,0x305c0702c14]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x80e058160781846,0x05c07070b581605,0x02c0b02c0b02c0f,0x0581e0580e0811b,0x1fc007001e05816,0x07c0f03c1705c14,0x13]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x0601b806018101e,0xc1429d01c0002f4,0x01f02c1705c1705,0x36040f301015b07,0x18160581e038]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x81e038060d81046,0x0cc370f08181605,0x38381480070fc3f,0xb0e0170cc2c2060,0x0180e0a0a2002c3,0x1310c300608182e,0x8c43100]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 1 (readPacked [0x01e1384e1003840,0x4614]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (chunkSafe Layer6.safe c0) (chunkSafe Layer6.safe c6)) (appendSafe (chunkSafe Layer6.safe c12) (appendSafe (chunkSafe Layer6.safe c18) (chunkSafe Layer6.safe c24))))
end Layer5
end Step130104Sens.B10
namespace Step130104Sens.B10
open Step130104Sens Step130104Sens.SixInputPrefix Step130104Sens.SixInputCompact Step130104Sens.MorningSuffix
namespace Layer4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book4 page4 page5 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x84e0381e1389882,0x80e0781e1980e07,0x00c1f072a980e03,0x03c0b00c0300c0f,0x00c0f01c0300c0b,0x02c0302c0300c03,0x00c0301c0b02c03,0x00c0302c0300c03,0x5b808098001fc03,0x38058382183e0e2,0x1e0e0060f81e0f8,0x90501560f81e038,0x60380078b110071,0x603808078060f80,0x6020060380]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x8ce338ce338c866,0x798038ce1980633,0x0402c0403c03010,0x3e0f83e0f810a0c,0x3e0783e2f83e2f8,0xa60f81e0381e0f8,0x9806080cb07c040,0xf05c14aa6118661,0xf13c4f18c4f13c1,0xf07c0f07c0f07c0,0xf07c0f07c0f07c0,0xf0ec1f03c0f15c0,0xf03c0f07c3307c0,0x303c0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x89e0380601800d2,0x83e0381e0380e01,0x81e038060789e01,0x1826d81e0381e01,0x13c4f13c4f13c63,0x19c6713c4f13c4f,0x16c3313c6713c67,0x13c330bc4f0cc67,0x04c4f13c3313c33,0xa586603866080a3,0x330701b07c1f051,0x570cc1f03c3307c,0x0707c1f07c0f07c,0x3e0e32307c1f03c,0x3e1f8ce338380f8,0x3e1989e0780e078,0x3e0f83e0f83e078,0xdc1c08c1f071698,0x3c0703c1f15c370,0x7c1f03c1f0cc1f0,0xc1f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x8060f83e0380104,0x80e0189e2789e03,0x83e0780e0183e07,0x81e0780e0f8060f,0x07c1ca560f83e0f,0x03c330cc5b0cc33,0x03c1f03c1f03c1f,0x15c1f03c5707c5b,0x03c3b07c0f07c0f,0x03c0f03c1f07c1f,0x2983e07898f0c0f,0x1989e2d83e0381e,0x0781e0781e0f83e,0x2783e0381e0781e,0x0703c4c7360781e,0x4f10c1f01c0f14c,0x0f03c0f03c1f0cc,0x4f01c0f07c0703c,0x3e07840d2c0f03c,0x3e1983e0381e298,0x1e0781e0f81e078,0x1e078460f80e078,0x8c4f13c1f072958,0x7c0f07c0f13c4f1,0x7c0f07c0f07c0f0,0x3c0f15c0f07c0f0,0x7c3307c0f0ec1f0,0x303c0f03c0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0x81e0381e19800dc,0x81e0781e1980e07,0x8180b81e278660f,0x8760781e3181e07,0x00c4f13c0301c00,0x13c1f03c0703c07,0x03c0700c0f03c4f,0x03c0703c0303c0f,0x07818fac0f03c0f,0x0781e0389e2789e,0x0381e0789e2783e,0x0780e0781e0781e,0xbd81e0781e0780e,0x4f12c4f13c1f072,0x0f07c0f07c0f13c,0x0f07c0f07c0f07c,0x1f03c0c06c0f07c,0x0f07c3307c0f0ec,0x030302303c0c07c,0x9e2789e2789e305,0xce2789e2789e278,0x66278ce278ce338,0x661789e198ce2d8,0x9e1989e19876278,0x7c07051f5846278,0x1c1f06c3307c0f0,0x7c0f03c0f0cc0f0,0x3c0f03c1f15c0f0,0x307c0f01c1f1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0x83e3383e0f808aa,0x83e1981e0381e33,0x83e0783e3383e07,0x07c0409c0c0a065,0x1789e2789e2621b,0x198662789e27898,0x809cb4144e33866,0x013866180a349d1,0x02f13c4f1323984,0xc1b07c4f01c4f13,0xc4f01c1b13c4f03,0xc070cc0701c4f01,0xc6703c070cc3301,0xa]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0x89e2789e078190e,0x83e0781e0f81e03,0x81e0380e0389e03,0x80e0780e0380e07,0x001cd81e0780e07,0x01c0703d3700c03,0x03c0707c1b0cc03,0x02c0f03c0703c03,0x002ab07c0700c0f,0x038060384601806,0x0581e0180e0181e,0x0c3260f80e0181e,0x040cc0703c0f01c,0x0e2616b3ec0707c,0x0e0389e0389e278,0x1c070ac042d6778,0xcf301c4f03c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0x1960f80e0180828,0xdcc9701c072ac00,0x3384e03866338c8,0x19806038063380e,0x27806338ce338ce,0x645f6078661e066,0x1f00c0700c0719c,0x6719c0707c6719c,0x2b13c1f16c4f00c,0x0619866018403cc,0x0c4f13c00846438,0x0c4f1303f01c4f0,0x3c4f01c4f01c070,0xec1f01c0313c4f1,0x3719c3303c000]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0xa2e7ba1677a2855,0x980037982a0068b,0x0432218ce078002,0x038062780e0181e,0x038060380e060b6,0x0781e2780e0781e,0x0f14c470310581e,0x0c11c0303c0301c,0x1e0437303c0f03c,0xa6038062380e018,0x1e038060380e078,0x1e0609603806078,0xdd03430ab81e078,0x305f43d0c09d0f3,0x1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0x916458ee7f91055,0x9a1850983195803,0x7a5687a1e879f69,0xf43cef36d0c2860,0xe8611b07d0f31d0,0xe8799687a1e799b,0xd272ec9737d1025,0x3c0f03231300b44,0x7c0f03c0713c4f1,0x0c0300c0303c1f0,0x0c0300c0f03c070,0x3c0303c0f01c070,0xc0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 6 (readPacked [0x96659956839604b,0x18060220a794007,0x180601806018060,0x43c600086018060,0x300c0300c0300c0,0x700c5f00c0300c0,0x0159701b9ee7615,0xe636156a0be81a0,0xc656026458d01d8,0x8060780e003eaa0,0x80e0381e0380e03,0x8060181e0381e01,0x806058060380605,0x60180603]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c66 : R 66 6 (readPacked [0x80e0f89e1f808a0,0x80e0380e0380603,0xaa60380e0180e07,0x00c1701c0701c44,0x00c0300c0701c03,0x00c0300c0700c03,0x11c0700c0300c0b,0x00c0300c0300c0c,0x2257b00c0b00c03,0x018060b80e0380e,0x01806018060380e,0x058060180603806,0x060960380601806,0x018060181601806,0x44a060181601806,0x0300c1701c0701c,0x0300c0300c0701c,0x0b00c0300c0f00c,0x0c12c0700c0300c,0x0b00c0300c0300c,0x0e07806262ab00c,0x06018060180e278,0x060380601806038,0x1c0701c4c9b6038,0x0c0301c0700c030,0x0c0301c0300c030,0x1c0300c0302c030,0x0c0300c0300c0f0,0xc0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 6 (readPacked [0x80e0381e0380078,0x806018060180601,0x01c0701c4ca0601,0x00c0701c0300c17,0x00c0700c0300c03,0x00c0300c0b00c03,0x00c0300c0303c07,0x0032300c0300c03,0x018060180e01806,0x018060180601816,0x018060181601806,0x070cc0700105806,0x0703c0701c0701c,0x0e324b301c0301c,0x0e038060180e018,0x0e0380601806018,0x060181601806018,0x06018060780e018,0xc1e180601806058,0x1c3300c0701c070,0xcc0f01c0701c070,0x1c070105b01c4f0,0xc0701c6301c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c78 : R 78 6 (readPacked [0x89e0181603808a0,0x80e0189e338ce01,0x5f603898298ce01,0x03c8b07c7f03c9c,0x03caf0301b03c9b,0x01c0301c0701c0f,0x33906079c0d2c07,0x0603e079ce0795e,0x0383e0189e07916,0x7d80e0380e0380e,0x0f3ac473dc0f381,0x0f47c0f47c0c08c,0x0701c0701c030ac,0x06198060034b01c,0x060786601806018,0x060180605806018,0x360180605806018,0x8d3733ccc0cccc2,0xca74]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c84 : R 84 5 (readPacked [0x916459163da5850,0x1bcd02860792691,0x07c9322cbf22c8b,0x479864790e6a143,0x030c11983e4791e,0x3300c0300c030cc,0x0300c0300c0300c,0x16278ee26078b9c,0x5e459162605e279,0xc60786619866279,0xbe260]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c0) (appendSafe (chunkSafe Layer5.safe c6) (chunkSafe Layer5.safe c12))) (appendSafe (appendSafe (chunkSafe Layer5.safe c18) (chunkSafe Layer5.safe c24)) (appendSafe (chunkSafe Layer5.safe c30) (chunkSafe Layer5.safe c36)))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer5.safe c42) (chunkSafe Layer5.safe c48)) (appendSafe (chunkSafe Layer5.safe c54) (chunkSafe Layer5.safe c60))) (appendSafe (appendSafe (chunkSafe Layer5.safe c66) (chunkSafe Layer5.safe c72)) (appendSafe (chunkSafe Layer5.safe c78) (chunkSafe Layer5.safe c84)))))
end Layer4
end Step130104Sens.B10
namespace Step130104Sens.B10
open Step130104Sens Step130104Sens.SixInputPrefix Step130104Sens.SixInputCompact Step130104Sens.MorningSuffix
namespace Layer3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book3 page3 page4 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0x8360d8360d98968,0x81e038360b83655,0x8360780e0d81e55,0x8360781e0d96e07,0x8360d81e0383607,0x8360d8360780e07,0x06cb706c48ff60d,0x2acab31c1b2dcab,0x06c0f06c0f06c0f,0x2acab06cb703cb7,0x06c0f06c0f03c0f,0x03c0f2dc0f06c0f,0x03c6f03c931ac0f,0x03c0f03c1b19c1b,0xfec0f03c0c00c13,0x059960180665819,0x6580e0782e0180e,0x0180e0180e0581e,0x01806038160380e,0x0580e0380e0380e,0x0380e0782e0180e,0x0380e0380e0381e,0x03806018060180e,0x3b2d4b180e0380e,0xbb01c0b02c3b2ec,0x0f05c0702c0f0ec,0x0b01c0702c0f32c,0x0f01c2703c1701c,0x0b01c0702c2401c,0x1703c1b03c2701c,0x0709c0701c0701c,0x3b06c0704c0b01c,0x0701c0702c0b01c,0x1990c0701c0701c,0x0e0199601806658,0x0e0380603816018,0x0e0380603816038,0x660180e0580e038,0x0e0381e0380e079,0x06018060180e038,0xaca91360380e038,0x0c0303c0b00c0b2,0x0c0b03c0b00c0b0,0x0c0300c0f01c030,0x0c0302c0302c030,0x200700c0300c0f0,0x0c0302c0300c0b0,0x0c0301c3f02c030,0x2c0b00c0302c030,0xc0300c0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0x81e0395663951fe,0x81e3780e3781e03,0x80e0580e0381e55,0x8160780e6381e37,0x81e0381e0380e03,0x80e0380e0382e03,0x9563380e1f81603,0x8160380e0380e03,0x0435d80e0380e05,0x06c1b03c1706c07,0x01c1b05c1831c1b,0x03c0706c0c04c0f,0x03c0f06cb703c1b,0x06c0f01c0f0000b,0x06c0f060cf06c03,0x06c1803c1b03c07,0x579660780e567d3,0x0395e079965d80e,0x5980e079900d81e,0x0380e0381e0381e,0x0780e0387e0580e,0x0380e0380e1380e,0x059560780e03966,0x0380e0380e03808,0xab3233b8080b80e,0x0f03cab32cc84ec,0xab03c1732c0702c,0xcb32c0701ccb2ac,0x1701ccb3201b32c,0x0701c6700c0732c,0x132ac5332c0332c,0x7043e9f01c0f2a0,0xc07c0f010f703c0,0x703c0703c1701c0,0xf03c0702c1701c0,0x701c070101701c0,0x701c0f03c0702c1,0x702c0701c1701c0,0x803c0f03c0702c0,0x701c0701c0701c1,0x6038060380190c0,0xe0180e0380e0195,0xe0180e018060380,0x60380e0380e0180,0xe0381e0b806038d,0xe5980e0380e6581,0x60380e0b80e0380]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0x8360d8360d8219a,0x836038360b83647,0x81e0781e0d81e47,0x8060781e0d96e0d,0x8060d8065780e07,0x83607830698360d,0x8360c0460d81e03,0x010fb06c13043fd,0x03c1701c8f23c0f,0x01c0b01c0703c0f,0x01c0701c0f03c0f,0x2bc0f01c0b05c07,0x01c1701c0701c1b,0x01c0b0513301c07,0x01c070602303c0f,0x348c301c0701c07,0x5580e57966558d6,0x0782e038165596e,0x579660380e0780e,0x59966039565580e,0x0b80e0580e0380e,0x0380e0381e0381e,0x038160380e03966,0x03926558ce0782e,0x0380e0380e0380e,0x172ac071a31580e,0xab2ac1b2ac1b03c,0xab2ac0f01cab1bc,0xab2ac0f01c1b03c,0xab2ac0f2acab31c,0x0f0ec0f01c1b03c,0xa732c6719c0706c,0x6078060380e0066,0x60380e0180e0380,0xe0381e0b8060381,0xe0380e03886078c,0xe0b8060380e0380,0x60380e0380e0381,0x60380e0204e0380,0xc1f0ecbb2ec44eb,0xcc72acab2ac3b09,0xc1b0ec1b2acab2a,0xc1b0ec1b0ec1b0e,0xc1b0ec1b0ec1b0e,0xc3b06c1b2ec1b0e,0xc3b06c770ec1b1d,0xc1b06c1b06c3b19]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x8360d8360d82172,0x836558365b95655,0x8360d81e0d81e55,0x8760d81e0d96e07,0x83607836079560d,0x8360780e0d81e0d,0x2ac6b1a42d8360d,0x31cab31cab31cc7,0x0dcab31cab2bcab,0x2ccab2acab31cc4,0x2acab2acab2acab,0x2accb32ccb2bcab,0x2fc672accb2accb,0x2ac6724cab19ccb,0x19cab19cab19c5b,0xd8260898ab2acab,0xd9761d84e1d95e0,0x78360b81e598761,0xf81e05836078360,0xd81e5b8360b9763,0x79665b8360796e0,0xf8360d8265d81e0,0x781e5b81e078765,0x78de0d96e078160,0x781e078360d8360,0x0fa60781e3b81e0,0xc4acab01c0300c0,0xf2cc0706c1700c0,0xb0ecab2ec1b01c0,0xf03c0706c1700c1,0x72ac0306c0703c0,0x700c0f03c0f03cb,0xf02c0f03c0f03c0,0xf03c1b01c0f00c0,0x65581e0675b03c0,0x60381e0780e5595,0x60381e059560783,0xe5597e0d80e0796,0xe0796e0781e0d8c,0xe0781e0780e0781,0xe2181e0d8ee0381,0xe07896078ce0381,0xc0300c00eb60781,0xc0703c070003b01,0xc0303c080ac0306,0xc0703cb301c1b05,0xcb703c0f06c6706,0xc1b05c0303c0f03,0xc0b03c0f03c0f01,0xc0f06c0703c0303,0xc0f03]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0x8ce0380607819c2,0x81e0d80e0780e01,0x8360b81e0380633,0x81e3380e078de07,0x81e0581e0781e3b,0x066079563383603,0x81e0781e3b81e06,0x043d581e0798e07,0x2acc72acab06c13,0x03c1b03c1b03cab,0x0bc0f06cb72ec1b,0x03c0f03cab2dcc4,0x03c1b03c1b03c1b,0x06c0f03c0f03cb7,0x03c1b19c1b03c6f,0x03c0f03c0f1dc0f,0x338ce0d826087fb,0x07836078ce33926,0x078360783607836,0x078ee0783607836,0x078860d8ee078ee,0x0781e078361d836,0x078363b81e3b81e,0x3398e0783609976,0xc51060781e0781e,0x772ac0b2ac772ac,0xab2acab2acab2ac,0x372acab31cc72ac,0x0b31cab2acc7310,0xcb32ccb2acab2ac,0xcb2ec672accb2ac,0x932acc719cab32c,0x672ac671bcab19c,0xbb2acab19c932ac,0xe0381e038ce327f,0xe498ce038d63781,0xe0381e0380e038c,0xe0380e038de0381,0xe07876078de038d,0xe0380e038860380,0xe3781e3780e0580,0xe0580e0380e3380,0xc10e160380e038d,0xcab2ac1b06c1b06,0xc0f2ac1b2ac1819,0xcb703c1b06c0f06,0xc1b06c3b2ec0f06,0xc0f06c1b2acab0e,0xc1b06c1b06c0f06,0xc1b06c0f01c1b03,0xc1b06]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0x8360d8360c1d972,0x836558303595655,0x8360d81e0d81e55,0x81e0d836559561d,0x8360d8360d81e0d,0x8360d81e0383607,0x2804b264258360d,0x1bcab2ac3b0ec3b,0x25c3b31cab25c94,0x06cb70ec1b2acab,0x0ec1b0ec1b0ecc7,0x0ecc706cb70ec1b,0x0fc1b0ec1b0ec1b,0x06c7709c3b06c18,0x06c1810c1b0ec67,0x0b83608a5306047,0x639563795635836,0x0d82e0781655956,0x5996e0d81e0d81e,0x638365d81e5b81e,0x5b81e5b95663956,0x078360b81e0581e,0x0796e0783607836,0x078160796e0796e,0x33836078de0d96e,0x5b81e3b81e07836,0x1b2d4ed81e0781e,0xab31cab31c1b2dc,0xb703cb32acab31c,0xb706c0f06c0f06c,0xc72acc706cbb03c,0xb303cb703cb72ac,0x0f06c0f06cb703c,0x0f2dc0f2dc0f06c,0x1b2dc0c4dc0f2dc,0x0f06c6706c0f1bc,0x0f0305703c7703c,0x8e639765c51703c,0x6e5d96e63988399,0x6e5d96e6396e5d9,0x682796e6396e5d9,0xb64b8ee31970319,0x912d8e8298ee638,0x8de5595e0d82608,0x81e059565598e55,0x83607836078360b,0x826078360b81e59,0x8160781e559560d,0x8360981e0d82e07,0x81e0796e0783607,0x8de0d96e0781607,0x81e078363383607,0x181e0781e07]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0x81e0b836038219a,0x82e0d9560d8360d,0x81e039560780e0d,0x81e078365b81e0d,0x80e0d81e0d83655,0x836078360c0ee07,0x8360d8303d81e03,0x10c870cc43212d1,0x0cc171cc4b2fc33,0x1cc7f09c170ccb7,0x10c9f09c332dc17,0x1dc3305c1705c7f,0x05c1705c2709077,0x3581e038d226c17,0x0b936079560780e,0x1381e0781e03816,0x0780e0582e0380e,0x0382e038de0381e,0x0381e038160382e,0x0382e0380e0381e,0x0780e0582e0380e,0x0380e038303d81e,0x071a35380e0380e,0x8f2acab2acab2ac,0x9f03c3b0ccab2a0,0x6f2acab2acab06d,0xab2a08303c072ac,0x670ec1b03c072ac,0x0719c3b06c0f01c,0x425fccb0ec6719c,0xc1b06cb706c0704,0xc1b05c3b0ec1b06,0xc0f06c0f0ec0f01,0xc1706c381dc0f03,0xcb706c1b03c0706,0xc1b03c3b0cc0f06,0xdc306c1b19c3b0e,0xc0706c0f06c1b06,0x6bb06c1b06c1b03,0x996658360d8360c,0x8360b836079960d,0x0f6078ce0780e03,0x8360d80e0d8361c,0x996658760d8760d,0x8360d836df8360d,0x8360d8360d83607,0x60d]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0xb060d8360d8319a,0x8360d8184383693,0x8303fb3e1d8361d,0x80e0d82e0d81e0d,0x81e0d8360d81e03,0x836038360d876cb,0x8360d837218360d,0x06cb706c183b349,0x24cab2ac1b06c1b,0x06c0f2ac1b2ac18,0x0ec1b06c3b06c0f,0x06c0f06c1b2acab,0x03c1b06c1b06c0f,0x06c1b06c0f01c1b,0x0d8360382136c1b,0x3381e038360b836,0x0d8360780e0780e,0x1d8360d81e03836,0x0d9560d8760d836,0x07043498360d836,0x1b06c1b06ca706c,0x0706c0f2acab2ac,0x3b0cc0f0609303c,0x1b2acab0ec1b03c,0x1b03c0706c0f06c,0x0f01c1b03c1b06c,0x5182c1b06c1b06c,0x5655b1655956639,0x565595607956559,0x56559565598e559,0x565595655950419,0x571f8768d8ce559,0xce6581e33956339,0x0ecbb094610e558,0x0ecbb0ecbb0ecbb,0x2ac772ac6f2acab,0x05c3b06cab2acc7,0x06c3b06c3b0cc1b,0x0cc1b05c3b06c3b,0x06c3b06c3b06c3b,0x06c170ec1b06cbb,0x19c3b06c770ec97,0xc1b06c1b06c3b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0x81e0b80603801c2,0x8084581e0181e0d,0x81e0180e1f80e03,0x84e0380e5981e33,0x80e0380e0380e03,0x80e0382e0381e01,0x80e140fe0380e03,0x313e180e0380e03,0x2acc731cab31cab,0x2acc72acb72acc7,0x2acab31cab2acb7,0x2fcab2acab2acab,0x2accb2accb32c67,0x19ccb2fc672accb,0x19c5b2a08319cab,0x2acab19cab19cab,0xe03806bb8a0c88b,0xe558ce0380845b3,0xec99563380e078c,0xc0d1360210f2180,0xc0f01cab2acab03,0xc0f03cab2ac1b03,0xc0f06cb701c0702,0xc0710c1b01c0f10,0xc0f2dc0701c0719,0xc0f01c0f01c1703,0xc0701c0703c0f03,0xc6701c0f03c1b1d,0xc0f03c0f03c4b03,0x98e0d96e0d96a94,0x9565598e5598e55,0x836078365b81e59,0x96e0d96e5d83607,0x8de558de0d97607,0x9660782e0782e55,0x81e0d81e0d96e07,0x81e0b81e5b81e0d,0x8365b8189b81e0b,0x81e0d8ce0d81e37,0x81e07b3e0782e07,0x06c1301c1113607,0x03c0703c6703c07,0x03c0701c0703c07,0x05c0701c0703c07,0x09c0f03c0705c07,0x01c0701c0701c1b,0x1dc0f0cc0705c07,0x1bc0710c1b2ec0f,0x05c0705c0705c07,0xc0705c07]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0x996578360982276,0x95e65997338360b,0x8360995e0781e59,0x9763f81e0583607,0x8360981e5b8360b,0x82e079660d81e5b,0x81e659960d81e0d,0x96e3981e0796e07,0x81e378365b81e05,0x8184b81e0d9560d,0x044ed81e0781e07,0x06c1732caf06c13,0x05c0f02ccb32df7,0x06c0f06c1303c1b,0x06c0f06c1703cb3,0x02caf03c0f32ccb,0x04caf03c1b05c0f,0x03cb703c1b03c1b,0x03c0b2dc7303c0f,0x2ac1b03c6f06cb7,0x03c0f03c0f03c1b,0x0d8260893b0309b,0x5598e558de5595e,0x078360b81e05956,0x079660d81e0d826,0x558360981e0d82e,0x078160781e5598e,0x0d81e0d81e0d82e,0x0581e0781e5b81e,0x0d81e378365b81e,0x0781e0781e0d8ce,0x1b01c10c360781e,0x0f06c1b06c1b2dc,0xab03c0706c172ac,0x1b0ec0f01c1b0ec,0x1b2ac0f03c1b2dc,0x1b03c0706c0f06c,0x1b06c0f01c1b03c,0x1e65996018020ec,0x960b80655816018,0x96559966416e039,0x96039960b806559,0x966599603806659,0x2e0183605996559,0x76658766580e658,0x0e03836659960d8,0x4e5414629956798,0x2ecbb0ec1f074d9,0x02c3b07cb70ec3b,0x0ecc82cccb05c1b,0x2fc7f06c0b0eccb,0x2ec3b06cbb0ec17,0x0ec1706caf0ec1b,0x0ecbb06c3b06cb7,0x41c3b06cbb0eccb,0x0ecff06c3b05c18,0x0609c2ac3b06c77,0xc1b06c1b]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 6 (readPacked [0x81e5595601801d6,0x9560b9565598e01,0x9565598e5595603,0x956039560b80655,0x956559560380655,0x1466580e0195655,0x80e039508583632,0x8ce0d8ce5599683,0x03c5314c0300399,0x2ec0700c0700c03,0x2ac1701c672fcf4,0x0bc672fcab19c07,0x00cab190a319cab,0x29c5314c0723c17,0x81c0701c504b0ac,0xa4cab19c2f14c8f,0x0181e6599601801,0x038066595e03806,0x03806659967b996,0x018ce0599655996,0x659566580e6582e,0x03996339965598e,0x33950579567980e,0xab2acab31cc5116,0xab10cab31cab2ac,0xab2acc731cf72ac,0xab2ac432ac6b2ac,0x672acab2acc71ac,0xcb2dc672accb32c,0x6457ccb32cab32c,0xab19cab19c932ac,0xab3cc672ac6724c,0x8360982280bb2ac,0x956639563795663,0x8360b81e0595609,0x836078360981e05,0x81e598360b81e59,0x81e079565583609,0x81e058360b81e05,0x96e078360783609,0x96e078be0781e07,0x8ce0d9e6078de0d,0x81e0781e0781e0d,0x2ac772acc531607,0x01c0b2ac6b2acc7,0x01c0b03c0703c17,0x03c1701caf01c0b,0x01c0b01cb32acab,0x03c1701c0b01c07,0x01c0b01c0b03c07,0x52c0701c072cc07,0x1bc0f19c0f2cc04,0x01c0701c073cc07,0xc0701c07]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c66 : R 66 6 (readPacked [0x95663836098224e,0x81655826559560b,0x8360981e0d82e07,0x8360b81e5783655,0x81e559560d81e59,0x8160d82e0781607,0x96e078360783607,0x82e078be0781e07,0x836338366781e0d,0x81e0781e0781e07,0x00c1b04c1b06349,0x01c032acab2ac07,0x09c0f060ef06c0f,0x06c3b0ec1b01c3b,0x01c0306c1b2acab,0x01c1b06c1b06c0f,0x06c1b06c1b03c0f,0x05c4703a4888c1b,0x021ff11c403fb37,0xd183f6181e001ae,0x00b46cd33de133c,0xac3000db001035b,0x1c1e0dcbe0da494,0xdcc60da4e0da4f1,0x78806f81e0dc860,0x381e3380e0180e0,0x781e0781e0781e0,0xb492a981e0781e0,0xb49e2382c1b79c1,0xb49c1b67c1b7cc1,0x301c0f090e303c1,0xf03c0f03c3b01c0,0xf03c0f03c0f03c0,0xc0f03c0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 6 (readPacked [0xa1e0dcbe0da312c,0xcb60dade0da361d,0x80e0d81e0dc860d,0x81e038060181e05,0x81e0781e0181e07,0x06def06d24af607,0x06df306d2788e0b,0x39c0f06d2706daf,0x03c0f03c0f01c0c,0x03c0b03c0f03c0f,0x03c0f03c0700c03,0x0da960da3140c0f,0x0da8e0da361da06,0x0627e0dade0c07e,0x3781e0383607836,0x0781e0781e0381e,0x18a060781e03806,0x1b0ed0306d4b06d,0x6f06e4306d4706d,0x1b01c0303c0b06d,0x0f1bc0f03c0701c,0x0f01c0303c0701c,0x36bf836ae4db03c,0x36a3836af876818,0x1e05836b7837218,0x1e0380e0d80e018,0x060780e0381e378,0x6d50b960781e038,0x6d530ee1b06cff0,0x6d6f06e4306d530,0x1c1b01c0303c0b0,0x3c0f00c0f02c070,0x3c0f01c0703c6f0,0xc0f03c0f01c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c78 : R 78 6 (readPacked [0xa7e0da760dac15e,0xac60db860dac61d,0x806078160dae60d,0x81e3780e0383603,0x80e0181e0580e03,0x81e0780e0181e07,0x42c1b79c1b46281,0x10c1b7ac1b5bccb,0x2ac0c50c1b46c18,0x01c0301c0f09cab,0x03c0f03c0703c3b,0x0da3104c0f03c0f,0x0dade65a160dbce,0x0da360db3e0dbd6,0x07876038065581e,0x0781e0781e0781e,0x0b06d7b06d187d6,0xa706deb06d6f32d,0x032ac0f06d1b06d,0x0f03c0f03c3b01c,0x0e0da310ec0f03c,0x360dade65c3e0da,0x1e0da360db460da,0x1e0783603806558,0x1e0781e0781e078,0x2c1b71c1b482098,0x8c1b6fc1b92ccb7,0x0cab03c1b48c1b4,0x3c0f03c0f06c070,0xc0f03c0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c84 : R 84 6 (readPacked [0xa160dbce0da30fa,0xa360db3e0dc9655,0x8063381e0dbd60d,0x81e0781e0783603,0x52c1b4628181e07,0x46c1b51c6740c1b,0x02c1b5bc1b6bc1b,0x01c030ec0700c0f,0x01c0f1bc0f01c07,0x40c0f03c0700c07,0x33a060da860da31,0x0db3e0da360da8e,0x03806078160dade,0x0780e0380e01876,0x038060380e078de,0xe706d18a560781e,0x6f06deb32d0b06d,0x0b06d1b06d9f06d,0x0f00cab01c0303c,0x0f09c0f0ec0700c,0x0f03c0701c0701c,0x3ecdbb699a4864c,0x060780693a4813b,0xad0306cdb06d18a,0x6d1b06e3f06cd72,0x1c0303c0b06d6f0,0x1c0f1bc0700c670,0x1c0303c0701c070,0x303c0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c90 : R 90 6 (readPacked [0xa160d9be0da3118,0xade0db3e0d9c665,0x8065581e0da360d,0x8060181e0580e07,0x7860781e078ce03,0x23e0b06de706d24,0x06d2706d9f06df3,0x00c0f14c0f06d27,0x03c0f03c0f03c07,0x05836a5836c039b,0xc1836d7836f991f,0x078a60783011836,0x0781e0781e03806,0x2306e0706e34786,0x3706dab06e3723e,0x0f14c0f06e2306e,0x0f03c0f03c0700c,0x3699837183eb03c,0x372183719c4e9b8,0xd60783007837198,0x1e0780e00186061,0x6d24a060781e078,0x6df32ae0b06de70,0x6d2706d2706d9f0,0x1c6703c0303c0b0,0x0c0701c0f1bc070,0x3c0f01c0303c0f0,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c96 : R 96 6 (readPacked [0xa260d9be0da390e,0xa3e0db3e0d9ce55,0x81e3381e0da3e0d,0x806078160780603,0x022d181e0780e01,0x01c0319c0700c0f,0x00c0f01c0703137,0x03c6701c0f03c07,0x19c1b03c0f03c0f,0x03c0f030cb03cab,0x2cc0f03ca703c0f,0x47c160dbce0da49,0x0da4e0c08e0dbe6,0x298a60628e0da4e,0x0780e0180e078de,0x0781e0781e0381e,0x0306d4b06d18a06,0x4306d4706d1b0ed,0x0701c1b06d6f06e,0x0f03c0700c0f02c,0x0303c0701c0c4fc,0x368c50303c0f01c,0x36b799685836f38,0x368d836cf836f58,0x0e0180607816558,0x860781e0181e1d8,0x1e0781e0780e062,0x2c1b79c1b492598,0x9c1b67c1b7cc8f8,0x314714c1b49c1b4,0x1c0300c0f02c070,0x3c0f03c0303c0f0,0xc0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c102 : R 102 6 (readPacked [0xa3633bce33a3136,0xb3e65a1633bd633,0x8061d82633a3633,0x8761d8061d87601,0x8760d8761d83655,0x84cab4621581e0d,0x20cab46cab3ecab,0x58cab5bd1b46ca8,0x19c6719c9319c64,0x35cab0e0db06c67,0xe679567b81e8c41,0xe8d81ecf81e6981,0xe3380e0781eb781,0xe038060180e3580,0xc0f4626d80e0380,0xc0f46c0f3ccab3d,0xc0f5bc0f46c0f67,0xc0319c0701c0f02,0xc0301c0301c6b01,0x1d301c0701c0701,0xb3e8da3679bae8c,0x5c871950aba4e8d,0xb3fc3b94c3b4624,0xb90c3b46d1b46c3,0x854c0706c3b5bc3,0xb03c1b1dc1b06c1,0x3060df01c0f06c1]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c108 : R 108 6 (readPacked [0xa0e65bb665a310e,0xb6665a3665ade65,0x956559568da3665,0x956559565595607,0x8b201836321c655,0x8bc8f81c8f76c8f,0x8bc8f8b0876ce2f,0x08c6435c5314c8f,0x39c5314c5038c07,0xe8d9e6eba3082e8,0x86d956b60268dc7,0xc1b462a98c8758c,0xc1b46c3b40c1b52,0xc1b5bc1b90c1b51,0xc0701c0706c0700,0xc0f03c0700c0f02,0xc0703c0303c0701,0x9ef09ae88cc0f03,0x84675c270805709,0x6e617806018761d,0x01d6b01e2b61d64,0x0101701d8701d87,0x00c003cc0f01d4f,0x3000c300c03]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c114 : R 114 6 (readPacked [0x116699ef09bf88c,0x8761d84675a368c,0x32dfc676161a879,0x32cd332cf732e13,0x46d6f3201b32d1b,0x36cab2acab2acab,0x60580e6427244f0,0x60580e019966380,0x601826018160180,0x60195e0195e0399,0x6018063595e0181,0x6018060580e0180,0x657806018260181,0x60018e558060180,0x601806058063580,0x6001ee018060180,0xccb02ccb32cc122,0xc0302c0700ccb1b,0xccb00c1300c0b00,0xc0302c0300caf01,0xc0300c031acaf26,0xc0b00c0302ccb00,0xc032bc0300c1300,0xc0300c8f2ac0300,0xc0300c0302c0322,0x5cb000fb00c0300,0x81e8d9567b81e66,0x81e8d81ecf81e69,0x806038163381eb7,0x8060181e0181607,0x8060180e038de01,0x80e038060380e01,0x2acf72acf0da603,0x2a08f2ae3b2a0bf,0x191632ad6f46dbb,0x02c6719c0702c67,0x19c0300c0319c03,0x00c0719c6f19c67,0x0e10306c0300c67,0x3fcab01c03]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c120 : R 120 6 (readPacked [0xa368c13f27cc8b4,0x81e0781eadc86a3,0x1be0d8060029e01,0x460a373df455600,0x19c673ad1b67cd3,0x38c0319c0300c67,0x8c14ef1bf0aac00,0x0185eaba36d7a8e,0x738ce0180e07806,0x182ae4f990f1800,0x1b00d1b5be4351d,0x5eefae882c0300c,0xe6a603ebbc86ba1,0xf26d80075806001,0x1c0f5ddb740c0f5,0x6c0f90c0c25c0f5,0x1c3b01c0053c0f5,0x1c0301c0301c070,0x1c0303c0301c070,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c126 : R 126 6 (readPacked [0xa4e41c1e3bcb9e0,0xc8693a4e3bcc63b,0x81e038360d8963b,0x84e0780e1381e03,0x84e0780e0f81e03,0x80e1380e0381e07,0x80e0d81e0780e03,0x80e2180e0384e03,0x06d0303d48eb603,0x03d1b03d4703d1b,0x01c0f03d2703e43,0x02c0f00c0707c07,0x02c0301c0301c03,0x01c6f01c0301c03,0x03c0f00c0700c07,0x01c0701c0701c0f,0x09a0607a9172c07,0x07a3607a8e07a37,0x022a607a4e07c86,0x018060780e0380e,0x0380e0180e01816,0x0180e0380e01806,0x0f5235d80e03886,0x0f51c0f46c1b40c,0x0f47c0f46c0f90c,0x070fc0701c0703c,0x0301c0302c0f00c,0x0301c0302c0301c,0x0301c0301c071bc,0x0b01c0701c0703c,0x6e8d9768196ea47,0x36b79682796ea39,0x0e0780e0d8363ba,0x0e3781e038de078,0x0e0d81e0780e078,0x0e1f80e038de038,0x0e0380e0781e078,0x3cdcbe60380e038,0x3ce303d1f32d0b0,0x3d1b03d1b03d9f0,0x9c4b00c070fcab0,0x1c0701c0701c1b1,0x1c0302c6703c030,0x1c0701c0701c030,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c132 : R 132 6 (readPacked [0xa36559ee079997c,0xa36060a6079a607,0x80e358ce07a3607,0x81e0d8ce3b81e01,0x80e0380e0380e03,0x8ce078060380e03,0x1bcc49b60380e03,0x05cc704c6b05c6b,0x05c0b02c0b1ac6b,0x02c0b1ec0b04c0b,0x02c130f0c848c0b,0x7cc0b02c0b02c0b,0x079a6559ee07999,0x07a3607b3e07a36,0x0180e098ce07a3e,0x018060d8060981e,0x038060380e37806,0x038360180e01806,0x0b12de4eb60380e,0x9f49d2712df32fe,0x3b0ec8312dbb12d,0x0704c0f01c0f01c,0x0701c0f06c7703c,0x0701c3b06c0f01c,0x0703c0701c0709c,0x0701c0710c0703c,0xee07999aec0701c,0x3e07a36079a6559,0xce07a4e07a3607b,0x060981e0180e098,0x0e37806018060d8,0x0e0180603806038,0x0e0381e0d81e018,0x32e580e0380e038,0x6c0f34e133dc0f3,0x9c0f46c0f67c0f4,0x0c0303c0455c0f4,0x1c0700c0700c030,0x1c0300c0702c030,0x1c0701c0709c030,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c138 : R 138 6 (readPacked [0xa8edba0607af918,0xaee07b5e0613607,0x8060385e07aae07,0x8060380e0180e01,0xbe6038060780603,0x03cd32acf703ccc,0x03d1b03d1b03d9f,0x00c0707c6703d27,0x00c030ec0307c0f,0x01c0301c071bc03,0x01c3b00c0700c03,0x8981e6e55301c07,0x8f81ecf81e73c2e,0xad81e8f81e8f81e,0x0180e0387607800,0x038160380e03876,0x0380e0380e03806,0xab3dc0f3330d806,0x0f46c0f67c0f34c,0x1f19c0f47c0f46c,0x3b00c1f03c0301c,0x0701c6f00c0300c,0x0301c0300c0700c,0x0b01c0701c070ec,0x06018ce0381e327,0xd60180603806018,0x0e3780e33806038,0x0e0380603816038,0x563381e0180e0f8,0x0e3780e02236039,0x0e0380e8d80e038,0x1c512260380e638,0x1c0700c0301c030,0x1c0300c0300c030,0x0c0302c0300c030,0x0c03030cf01c030,0x2c0300c0b00c030,0x1c0302c0302c030,0x2c0304c031ac0f3,0x2c0302c0843c030,0x2c0302c0302c030,0x300c0b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c144 : R 144 6 (readPacked [0x80603806038a294,0x806018060380e01,0x806018060780601,0x80e378060180605,0x806098064581869,0x806058060580605,0x810998060580605,0x81e5380e0580605,0x806058060980645,0x806058060581089,0x816058060580605,0x01c0301c652c601,0x00c0303c0700c03,0x00c0301c0300c03,0x1bc0300c0302c03,0x00c0300c9303c07,0x00c0300c0b00c0b,0x03ca701c0b00c0b,0x00c0b00c6b00c93,0x00c0b00c0b0211f,0x02d9300c0b00c0b,0x0180f0064300c0b,0x0380e0380e0780e,0x038ce1d80e078de,0x0380e0380e02246,0x018060380e038be,0x0180e0181601806,0x018160380605806,0x0f01c67194d980e,0x6703c0457c0f19c,0x0703c0701c0719c,0x0701c0441c0703c,0x3b24c0f17c071bc,0x0701c0442c0719c,0xa701c0b0112f01c,0x6704c3b24c0f17c,0x0717c0849c0702c,0x0702c0702c0702c,0x814ac0717c0b63c,0x66098160b816599,0x16058165795e0b9,0x1639816578165b8,0x26441a637816058,0x16058160422e058,0xdc0f332bd810998,0x5c0f46c0f34cab3,0x9c0f47c0f46c0c1,0x9c4f03c0301c6b1,0x1c0701c0703c3b1,0x1c0719c0301c070,0x301c070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c150 : R 150 6 (readPacked [0x9a6339ee07998dc,0xa3607cae07a3607,0x80e098760600607,0xaf6018060383601,0x03cd314cf703ccc,0x03d1b03d1b0305b,0x00c071ac2f03d27,0x01c0701c0f0ec0f,0x00c0701c0701c07,0xc2c0701c070bc0f,0x5b9a6639ee5b999,0x53ade5ba365a0be,0x0381e038ce33926,0x038ce3381e0381e,0x0381e0381e0380e,0x0387e0380e038de,0x0380e0381e1d81e,0x0f4a30d80e0380e,0x0c24c0f8ecab4bc,0x0f5bc0f46c0c19c,0x0719c6703c0719c,0x0319c0303c0701c,0x0300c0701c0700c,0x0700c0701c0700c,0x4e7b94e6675b01c,0x368c0d037a36699,0x0e338ce2f94eb7a,0xce0780e0780e078,0x0e0780e0380e338,0x0e038089f80e078,0x0e078760780e1f8,0x8e0380e03808a18,0xcd531dcfcd76022,0x5d5b05e4305d532,0x0c0b01c67050070,0x2c0300c0701c0f0,0x0c0f01c0302c030,0x0c0300c0b00c030,0x2c0300c0303c070,0xc0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c156 : R 156 6 (readPacked [0xa2e21bd65dbc99a,0xa3621b3e59a1621,0x8061d81e0d80621,0x81e018060d81e01,0x806018060180603,0x806058060381e01,0x806018060180601,0x67c6734c67332bd,0x46cab3dc6746c67,0x0ec3b0cc6747c67,0x0ec3b13c0300c3b,0x06c0300c0719c03,0x0ec1b06c3b19c1b,0x8d98e7b98f08643,0x77a368d9881b98e,0x338ce338ce3394e,0x558ce558ce338ce,0x55956558ee1d8ce,0x1d8ce1d8ce1d86e,0x95846338ce1d8ce,0x073cc0746cab3d2,0x0746c0767c0746c,0x0703c0702c075bc,0x0300c6b00c0319c,0x0301c0300c0300c,0x972655300c0300c,0x96a39968d990599,0x36ad99721997339,0x0e019565580607a,0x56558060d8161d8,0x90a780633956559,0xdccb7328181e1d8,0x7ccb7dccb34cc82,0x0d1b3accb6eccb6,0xac0319c0b06c070,0x9cab2ac0303cab2,0xc2f19c1b20c031]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c162 : R 162 5 (readPacked [0xa36559e655ba93d,0xa3655a3655b3e55,0x80e338ce55a3e8d,0x81e338ce498ce33,0x956018761d8762b,0x05dba089ad8761d,0x675a368c076cfa3,0x8ad876018760184,0x3a36639e663ba9b,0x3ade8da36620e66,0x98ce338ce338ce5,0x58ce338ce338ce4,0x58ee1d8ce558ce5,0xf8ce1d86e559565,0x387633876338761,0x32acf4af6178ce3,0xf01d1b01d9f01cd,0x301d1f01d1b01cc,0xb00c0301c3b06c3,0x300c6700c0300c6,0x300c0300c1b00c0,0x6339e8f0c0300c0,0xe03a3603b3e039a,0x60399e03a3603c8,0x60d806018061f83,0x6018060180]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c0) (appendSafe (chunkSafe Layer4.safe c6) (chunkSafe Layer4.safe c12))) (appendSafe (appendSafe (chunkSafe Layer4.safe c18) (chunkSafe Layer4.safe c24)) (appendSafe (chunkSafe Layer4.safe c30) (chunkSafe Layer4.safe c36)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c42) (appendSafe (chunkSafe Layer4.safe c48) (chunkSafe Layer4.safe c54))) (appendSafe (appendSafe (chunkSafe Layer4.safe c60) (chunkSafe Layer4.safe c66)) (appendSafe (chunkSafe Layer4.safe c72) (chunkSafe Layer4.safe c78))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer4.safe c84) (appendSafe (chunkSafe Layer4.safe c90) (chunkSafe Layer4.safe c96))) (appendSafe (appendSafe (chunkSafe Layer4.safe c102) (chunkSafe Layer4.safe c108)) (appendSafe (chunkSafe Layer4.safe c114) (chunkSafe Layer4.safe c120)))) (appendSafe (appendSafe (chunkSafe Layer4.safe c126) (appendSafe (chunkSafe Layer4.safe c132) (chunkSafe Layer4.safe c138))) (appendSafe (appendSafe (chunkSafe Layer4.safe c144) (chunkSafe Layer4.safe c150)) (appendSafe (chunkSafe Layer4.safe c156) (chunkSafe Layer4.safe c162))))))
end Layer3
end Step130104Sens.B10
namespace Step130104Sens.B10
open Step130104Sens Step130104Sens.SixInputPrefix Step130104Sens.SixInputCompact Step130104Sens.MorningSuffix
namespace Layer2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book2 page2 page3 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0xa061999e97bda30,0x98663a861999e5f,0x82e1982e1999e0b,0xa500382e6199e13,0x9860b82e5f97e19,0x82e1982e1999e0b,0x82e0b82e6782e13,0x8e80198e0b93e3d,0x99e6182e0b82e13,0x50d1d2260b82e0b,0x47cbf2acaf50d1f,0x31d072fcc331d43,0x30cbf2f01750cbf,0x06cc750cc741cbf,0x17cc32fcbf2fcbc,0x2fc5f28d3728cf7,0x1ecbc0400803c77,0x30c7745cfb1dc9f,0x2fc772fc772fcaf,0x6784e648eb17c5f,0x1386667a48e9866,0x0b8666782e61a50,0x0b9866784e0b866,0x0ba4811a4e19a56,0x1982e0b9866182e,0x0b82e6782e1382e,0x678291f82e67986,0x0b8481603e63866,0x0a0560b82e0b82e,0x2475d2f32cc9226,0x1730d3f4fc3333d,0x2705c334ac3333c,0x334ac3333c1730c,0xc333c1705d2749c,0x174bccb37c1705c,0x1705c1733c1749c,0x3333c1490ccc94c,0x1705c273c03331c,0xd70503705c1705c,0x0683a566797e808,0x7e6198e85a865fa,0x7e5fa565f98e679,0x7e63a865fa06839,0x865f97e5fa0e839,0x4e95a4e9599e3b9,0x7e93a4e6d8ee5fa,0x7e7d98e678ee4f9,0xee5f8ee5f8ef080,0xa5674be2197e5f8,0xa46a1a46a183695,0xa5607a4e91a46a1,0xb0e0d81e0d81e0d,0x83695a5e07a4e95,0xa860781e91a8691,0xa5607a5691a8691,0x81e0da5607a4e07,0x81e9581e0d81e0d,0x81e9581e9581e07,0x81e5f836958191d,0x98e0781e0d96e0d,0x8182d81e6381e07,0x181e07]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0xa86efa5e6599249,0x986a1a8037a8683,0xa5697a569799e95,0x08e95a56c20cea1,0xa56a009ea1a5e64,0xa569799e9598695,0xa5029a56a1a5697,0xa5ec20c123a5695,0x98ea19f02598839,0x6be63a86620d02b,0x799e1da5e0f9936,0x1a861d86691a4e9,0xba4691a8691a869,0x783695876198360,0xd8760d8760d8769,0xb8369783695a5ef,0x1a46a18760fa666,0xb8369783697a46a,0x783695876198360,0xd8760d8760d8769,0xda5e0da5e0da5e0,0xd9f61da5e0d82e0,0xb8760d98e1da5e0,0x1836698360d8765,0xf404618360d836a,0x333cbf40c3333cb,0x705c3305cc750c3,0xf0cd2b05cc333c2,0x733c1733cbf41cb,0x305c3333c1730c1,0xf3309705c2705c3,0xf05c9f05c1705cc,0x709c7424cc70ccc,0x705c1705c1426c1,0x66d8966d9b208c1,0xe839a663a666b89,0x6199a6a19a68598,0x6638b66f866678b,0x6678b619896638b,0x6198b6198b66f86,0xe2d866199be1989,0xe7f9a62da16181a,0x61986619866638f,0xd870e10f09d01db,0xd170edef0ed174b,0xccf48d8748ddf0e,0x0bb0ec3348cbc2d,0xc3824c1b61d2348,0xc3b06c3b0cc1b05,0xc1b4a0ac34c3b06,0xc1b7ec3b0ccff42,0xd2027d237ec3b3f,0xc1b77c1b7ec1b87,0xc3b0cc1b05c3b61,0x0a306c3b06c3b06,0x18706dfb06e7706,0xc1b31c270ed8706,0x0b3060a706c3b2d,0xc182ac1b06dfb06,0xa0683a865fa0240,0xa16a1a26fdbf65f,0x18e63a165fa0663,0x97e63a0e5f98ea0,0x97e5fa0e5f99e95,0xa5693a563b9ce5f,0x97e9397e83a4e67,0x9f6638ee939d63b,0x8ee5fa0e3b8c04f,0x6197e5f8ee5f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0xa86a1b0e91a83e4,0xa8691a86a1bbe91,0x82e61a4695a5691,0xa46a1a56c3a46a1,0xa4691a46a1a46a1,0xa460ba460ba4691,0xa46a1a46a1a86fd,0xa46a1a8063a46a1,0xa8667a4693a86fd,0xa46a1a46a1a460b,0xa46a3a8ec396e9d,0xa460ba8e0ba46a3,0xa86a3ceea3a665b,0x96e91a865b9f691,0x98e9196e7da405d,0x9f69196e9182e5b,0x94065a4691a865b,0xb10cd74bd8709cc,0xf05cc312d3312cd,0x309c170cd2b0ccc,0xf0cccf3709705cc,0xb09c1733c3305cc,0xb09cdb0ccdf4ae7,0x705ccf05ccf10ce,0x305ccf05ccf33e2,0x428cc70cccf05c8,0x705c1705c1709c2,0xe08fa305cdb05c8,0xe5f80e5d836c380,0xe0582e8181e9181,0xe9581e0b8666780,0xe2197e6d81e1981,0x04d80e0580e1380,0xe0780e0b81e0b86,0xe1981efd80e0382,0xe6780e5f80e5f81,0xe0b82e8380e0b82,0xe0b80e0b82f1180,0xe0381e0b80e0580,0xe0b80e0b80e0381,0xe0b80e0b80e0b80,0xe0b80e0580e0b80,0xe0380e0c14e0781,0xe0b80e0b80e0b82,0xc7f3a6a580e0380,0xd2350c1b4ac1b4a,0xd2748d2350d2350,0xc0f06c0f06d2b03,0xd4306c7f4bcef06,0xd2b03d2b48d4348,0xd2706d2b4bd8703,0xc1703c1748cbf48,0xc0f06d2b03d2703,0xc0f4ac0f06c0f06,0xc0f05c0f4ac0f4a,0xc1b4ac0f3ec0f05,0xc0f06cb706c0f2f,0xc1703d4303cc703,0xf2b03c0f030cf03,0x80eef836c380e08,0x80e058186581ec3,0x80e0381e0381e0b,0x80efd81e1981efd,0x80e0b80e0b80861,0x8666780e0582e73,0x81e1981e9581e0b,0x80e0b80e1380e3b,0x80e0b82e6780e0b,0x80e0580e0b82e83,0x80e0b81e0b866f9,0x82e0380e0382e07,0x82e0382e0bcf603,0x81e0782e0381603,0x80e0380e0383055,0x82e0b80e0b80e0b,0x31d8706cc5d6603,0x2dcfb2dcfb06cc7,0x06cc703cbf2dcb7,0x31dfb06c0f06c0f,0x2dcfb06cd303cbf,0x03cc703cc72dcfb,0x06c0f06cc703cbf,0x31c0f31c0f06c0f,0x31c0c92c0f31c0f,0x06c6f06cc709c1b,0x03dfb03c7f03c0f,0x03c7705c7b03c0f,0x03cc706cc70cccf,0x03c1703c172dcbf,0x05ccf03c7f05c87,0x03c1703c1703cc7,0x3]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0x8e65b9f6038e3c0,0x9f6078ee3fb0e03,0x81e3b80e3981e5b,0x9f60380e3b81e03,0x8ee3bbf6078fe5b,0x8ee038ee038ee03,0x80e07b0e0387e03,0x80e1380e0380e07,0x80e1f80e3b80f3b,0x8ee5f96e3781e3b,0x8ee038860380e03,0x87e3b93e0380e03,0x98e078ee1999e03,0x82e0382e5ba8637,0xa0e038860b90e03,0x82e0382e038ee5f,0x1dcd309ded09603,0x05c3305c7f3ec7f,0x05c3305c2705c33,0x05c8705c2705c33,0x2cc7f0cc8705c87,0x05c1705c1709c40,0x2fc1721c3321cdf,0x21c7741c1721cd0,0x33c1721c1733c17,0x97a3e1399230c17,0x63a8663a0e0ba06,0x0b8660b866679be,0x19a561999e6f84e,0x0b99e6797e8397e,0x0b8666782e6182e,0x0b99e0b84e0b866,0x1999e0b93e0b82e,0x0b82e138e87398e,0x012560b82e0b82e,0x4350d1f47d4340d,0xcf50cc350d0347d,0x8750d4350d4350c,0x43500ff50ccf50d,0xc350d4350d6f50d,0x3750d374fccf4ec,0x403e0e83bd3b50d,0x6b3ed4333ca493d,0xf33ed433ecb345d,0xb0a6cf73cd433e0,0xa9e95adea1a9619,0xabe19b0e19bf619,0x82e038e60b8f619,0x81e0782e5b96e07,0x80e0582e3d80e03,0x80e0381e0781e0b,0x81e0b80e0580e03,0x82e0380e0381e03,0x80e0d81e0380e03,0x80e0380e0380e03,0x4bddf4bddd0e603,0x4b0474bd4f50d5b,0x3ecb745dcf4bdbb,0x03c1b03cb72dcb7,0x03cb72dc1b03c1b,0x03c1b03c1b03c0f,0x03c0f03cc703c1b,0x06c0f1dc1b03c77,0x03c0f03c0f06c6f,0x303c0f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0xadea1a9619b0a6c,0xb0e19bf619a9e95,0x8e60b8f619abe19,0x8160796e0782e03,0x80e0780e0782e03,0x82e038160b8f603,0x80e0380e0781e07,0x80e0381e0782e03,0x81e0380e0382e03,0x80e0380e0380e0d,0x0ed850460380e03,0x48d6f0ee5f0ed4b,0x0ee1b0edfb0ed4f,0x05c0303c0b0edcf,0x06c0f031a301c1b,0x00cb701c0306c13,0x03c1b3ec0f06c07,0x03c0700c1b03c07,0x06c0f03c0306c1b,0xb5a46c28df06c1b,0x39a46b7a472fa46,0xe7b0f0da404fa47,0x0d82e5b968efa46,0x3996e5b818d380e,0x5b968cf80e0196e,0x5b9f60d81e03806,0x5b96e5b96e0396e,0x8b8760d81e03806,0x89a460d8de37800,0xb2e0da960db09fe,0xbf60da9e0c1ce91,0x8160db9e0dc360d,0x81e5f96e0380607,0x8360780e0d82e03,0x81e5f80e018365b,0x8060781e5b80e03,0x80e0181e0781e03,0x6156581e0781e07,0x61e5f5bc1b52c1b,0x61c1b7ec1b53c1b,0x00c0f02c1b63c1b,0x05c07032246ac07,0x06c0f06c0f01c1b,0x03c0f01c0303c0b,0x03c0f01c0703cbf,0x06c1700c0f02c0f,0x03c1b03c1b03c07,0x03c0700c0f03c0f,0x49c0f03c0f0311f,0xd7b0ec2b1b03c0c,0xd5b0ec3cbebbbbe,0x3db0ee61473db0e,0xd78360b8760e31e,0x0d82e064061d870,0x978f60d81e0d81e,0x062660d82e07810,0x944160d8189b836,0x0d81e0d82e07978,0x062760781e1d836,0x0d836078ee0981e,0x06246078188d81e,0x60781e]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c30 : R 30 6 (readPacked [0xaf6efc76c3b0ab2,0xbf6c3c7ec3b9f2f,0x83690326c3b0853,0x810af85691a40d9,0x8360782e0983607,0x81e042860da40cd,0x818a58360628e0d,0x836078360627e0d,0x818a781e07a4691,0x81e0d81e0d81e07,0x818a98188f81e0d,0x6150181e0781891,0x61d235bc1b52c1b,0x61c1b7ec1b53c1b,0x00c0f02c1b61c1b,0x05c0303c0b2dc07,0x06c0703cbf01c1b,0x03c0b06c3b2dca3,0x0321303c0f01c03,0x00c0f03c0f01c07,0x03c0f03c0f03c07,0x03c0f03c1b2dc07,0x0db0a1cc0f03c0f,0x0db0e91ade0da96,0x0db0e0dbf60db0e,0x03806078160db9e,0x07836078360b96e,0x0381e5f83607836,0x9780e0381e0780e,0x07818ab81e07818,0x0781e0628603806,0x850e60781e062be,0x8748d6f06ddb06d,0x8706dfb06d8706d,0x0303c0b06dcf06d,0x0f06c1700cb701c,0x0f2fcb703c0f06c,0x0701c0f03c0701c,0x0c56c0f03c0c4cc,0x0f0314701c0303c,0x8b03c0f0315f03c,0x472d836a5836c29,0x36fd836c3836c3a,0x1e05836e7836c38,0x36038065b80e018,0x367d80607816078,0x0e0797e0d81e078,0x060781e5381e038,0x4e0781e0626e038,0x963780e0181e079,0x1e07a1e0781e062,0x6d4b06d84fa6078,0x6d8706d4f48d6f0,0x6d8f06d8706dfb0,0x0cb701c0303c0b0,0x6c1701c0f2fc070,0x3c1b2dc1b03c070,0x0c0701c0f2fc0f0,0x1c0303c0f03c070,0x303c0f03c0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c36 : R 36 6 (readPacked [0xade0da960db0a26,0xbf60db0e0da9e91,0x8160db160db0e0d,0x80e0196e0380607,0x80e0d82e038191b,0x96e498360381e5f,0x81e5f81e0783637,0x81e0780e0180e03,0x81e0796e0381e07,0x64c1b6142581e07,0x2bc1b9cd2365c1b,0x73c1b61c181dc18,0x2dc0f2dc0c99c1b,0x03c0f06cc703c07,0x03c0f03cb72dc1b,0x01c0f03cb72dc1b,0x03c0f03c0f03c0f,0x03c0f03c0f01c03,0xef836c273303c0f,0xfd83739a46cb836,0xe7836c383025836,0x5b81e5b81e5f836,0x0780e0797e0780e,0x0796e5b96e07836,0x0781e0781e0381e,0x0781e0781e03806,0x2364d236140b81e,0x237ed239cd238bd,0x2373d8786d200fd,0xb72dc0700cb71cd,0x072dcb73ec0700c,0x1700cb71ccb72dc,0x0f03c1b2dc0706c,0x0303c0f06c0700c,0x6303c0f48c6f1bc,0x5bc1b52c1b61489,0x61c1b87c1b61d23,0x02c1b73c1b61c1b,0x01c032dc0700c0f,0x03c0f01c0703cbf,0x01c1b05c0303c0b,0x01c032dc0f06c0f,0x0316703c0f0313b,0x03c0c53c0700c0f,0x9ec0f03c0c5ac0f,0x35ca6f5c76c7b1a,0xc7b1855bf6c7c87,0xdb8364a32ec7b1e,0x0d81e0d81e4b928,0x07836063160d81e,0x3d81e06220b1836,0x218260d81e042fe,0x8f81e0d8ae0d81e,0x07810b781e07818,0x062ee0d818b9836,0x062f60624e07836,0x181e]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c42 : R 42 6 (readPacked [0xade0da960db0a62,0xb0e0dbf60da9e4b,0x8160db1e0db0e0d,0x80e018ae0380607,0x81e0580e038192f,0x81e5f80e0d82e01,0x81e078363783603,0x80e0181e0581e07,0x80e0781e0781e07,0x81e0781e078362b,0x52c1b613e981e07,0x7ec1b53c975bc1b,0x63c1b61c1b61c1b,0x15c0f00c0f02c1b,0x01c0703cbf01c07,0x03c0f06c0f06c17,0x03c0f03c1b03c1b,0x0316f03c0700c0f,0xf4c0f0317f03c0f,0x4bade0db4e0db09,0x0db0e0dbf60da9e,0x078160db9e0c066,0x5f80e038ae07806,0x0d82e0180e0381e,0x5b81e0781e0d81e,0x038060781e0781e,0xbf81e07818b981e,0x6b06d850e607818,0xfb06d4f25e5f06d,0xcf06e5f06d8706d,0x5701c0303c0b06d,0x0701c0f2fc0700c,0x0b03c0f06c0700c,0x0f01c1b05c0303c,0x0303c0f03c0f06c,0x0f03c0c5dc0f01c,0x36c284b03c0f29c,0x36c396eb7836a58,0x36c3836c3836fd8,0x0e0181e05836e78,0x0e0797e03806378,0x160781e03806038,0x1e038360b806078,0x060781e0d81e0d8,0x1e0781e062a6038,0x6d851360781e538,0x6d4f97d6f06d4b0,0x601f06d8706e770,0x1c0303c0b06dcf0,0x1c0f2fc07001bb0,0x3c0f01c0045c070,0x6c1700c0f02c0f0,0x3cb703c1b03c070,0x317b03c0700c0f0,0xc0f0318303c0f0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c48 : R 48 6 (readPacked [0xade0da960db09c2,0xb0e0dbf60db0e5b,0x8160db0e0db9e0d,0x80e018de0380607,0x80e0180e0381e3b,0x81e0781e0380607,0x81e078360783607,0x6138581e0794e07,0x53cb765c1b64c1b,0x73c1b61c182cc1b,0x00c0f02c1800c1b,0x03c7701c031bc07,0x03c0700c0f01c07,0x03c0f03c0f01c03,0x03c0f2dc0f06c0f,0xa5836c26bb03c0f,0xfd836a792eb7836,0xc3836c3836c3836,0x2b80e0181e05836,0x0380e078ee03806,0x0780e0181e03806,0x0d81e0d81e0781e,0x853b60781e0781e,0x4f45d6f45d4b45d,0xcf61d841e07f61d,0xfb2dca72926b45d,0x0f2fcb72dca706c,0x1b03c1b03c1b3ec,0x0f03cb72dc1b03c,0x1b03c1b3ec0f2fc,0x0f0312b03c1b03c,0x1b1bc0f1dc1303c,0x0f03c0f0313f03c,0x968bb0a76c0c62c,0xf6c3a9e8bade8ba,0x4e8bb9ec3b085bb,0x360b81e0596e5b9,0x493583607836078,0x36078360b819339,0x1e0581e0796e5b8,0x3607836078360b8,0xe60781e0631e078,0x26078363781e3b8,0x18cb81e0781e063,0xad178dd17614c58,0x10bb7ed8761d175,0xfcb729d1773d876,0xdcb72dcb72dcb72,0xdcb73eca4a4cb72,0xdcb72dcb467cb72,0x5cb715cb715cb72,0xd1b86a1af1bcb71,0xdc6f1dcb71bc672,0x5cb71bcb46cc6f2,0x3151b71]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c54 : R 54 6 (readPacked [0xade97a9697bbab2,0xc3697bf697a9ea1,0x82e5b9f68bb9e97,0x81e0596e5b9f60d,0x81e0d81e058360b,0x81e0d82e0797e0d,0x8160781e5b96e0d,0x81e0d81e0d82e07,0x81e0781e6381e0d,0x81e3b8365381e05,0x81e1981e0d8de0d,0x7758d81e0781e07,0x53d435bd2f52d2f,0x73d2f86d2c2fd2f,0x3ecb71dcb71cd17,0x06c1703c0b2dcb7,0x3126306c0f06c0f,0x2fcc706c1703cbf,0x03c0f2dcb706c0f,0x06c0f06c1703c0b,0x03c0f31c0f06c0f,0x1dc1b29c0f02c0f,0x03c0f06c6f06c0f,0xb496303c0f03c0f,0xfb80eb780f2fbbe,0x2f80f2f8086180e,0x0780e0580eaf80f,0x0038601800e580e,0x01976038de01806,0x018060180609806,0x018060197601806,0x018060180605806,0x1a22601800e3806,0xd38060180601806,0x435bd4397d43774,0x5f97d4013d4397d,0xb73ecb73ed8773e,0xb72dcb73ecf89ec,0xbb2dcb72dcb72dc,0xb72ecb72dcb73ec,0xb748cb748cb748c,0x2348cbb48cd31bc,0xb71bc672dc6f26d,0xb71bcb71bcb71bc,0x97dd75a489c32dc,0x97d277dd275bd27,0x31d8773d2408d27,0x00c07481cf01d23,0x00c0300c0300c07,0x00c0300c1300c07,0x01c032ec032ec03,0x00cbb00c0300cbb,0x00c0300c0045cb7,0x00c0071c0300c03,0xa1cbea1c9269c03,0xa018ea1ce6a1ade,0x5b9f6c3b9ec3c56,0x5b96e5b96e5b97e,0x5b9f67c4f65b96e,0x5b96e5b9767d96e,0x5ba465ba465b9f6,0xe7a46698de5ba46,0x33968cf8de5ba40,0x5b8de5b8de5b8de,0xe596e5b8de]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c60 : R 60 6 (readPacked [0x216a1ade95bbabc,0xc3695bf695a9e94,0x96e0b96ec3b9e95,0x82e0396e3996e7d,0x816038160796e07,0x96e5b81e0397603,0x80e0380e0580e5d,0x8160780e0780e05,0x80e5f80e0381603,0x8de063460380e03,0x80e03816038ee07,0x7760380e0380e03,0x4a10350d6f4addd,0x4ae1b4adfb4ae73,0x2dc172dcfb61dcf,0x01c0b2dc732dcfb,0x01c0b03c0703c17,0x03c1701cbb01c0b,0x01c0b01cbf2dcb7,0x03c1701c0b01c07,0x01c0b01c0b03c07,0x1cc0701c072fc07,0x1dc0f1bc0c69c07,0x01c0701c0476c07,0xa3c8a87c0701c07,0xa3b0ea21d6a3c5e,0xa3b0ea3bf6a3a9e,0x9050e0380ec3abe,0x918165ba465ba46,0x91a460196e05806,0x91a460180691816,0x91a465ba4601806,0x01a460587691876,0x91a460d8061d816,0x2b80603968d5836,0xa6740acbd65a3ce,0xb0ec3a6077a673f,0xb0ee7a673da66d5,0x876905061d97e5f,0x87605a460587691,0x8760d9a61d83669,0x87605836059a63d,0x876698361d83663,0x87691876058365d,0x870d78361d83669,0x8160d8ee1d8363f,0x8360d830f03de1d,0x48e2f48e452760d,0x48d4f48d87480f3,0x48d5f61d8748dfb,0x2dcfb2dcb701c07,0x02cb72dcfb2dcb7,0x2dc0b2dcb700cb7,0x00c032dcb700c03,0x48c0300cb72dcb7,0x2dd206cc1b1b1e7,0x06c0348c0b01c6f,0x4bc5e4bc8a44c6f,0x65bf6c3a9e4a1ee,0x4babe4bb0e4bb08,0xe451e018060380e,0x379c65b8de01800,0x0580e3797e5b85e,0x5b8d8f38de0196e,0x018062b8162b8ae,0x178ae4a368f83d6,0x5b8de0192e0580e,0x6]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c66 : R 66 6 (readPacked [0x1f6a3c5ea3c8a1c,0xb0ea3ceea3beea2,0x80ec3b9ea204ea3,0xa40e7a460180603,0x80601a460580691,0x96e91a465ba4601,0xa4605a465b9f691,0xa46378065b81601,0x968f980603968dd,0x97d7777dad54637,0x05dab05d8705d87,0x011e305dc305e7b,0x01c1701c3f2fc8f,0x00c1300c3f04c7b,0x00c0302c07011f7,0x00c0302c0700c0b,0x02c7b00c0301c07,0x00c0b00c0b00c0b,0x46c0700c0302c03,0x00c0b02c0300c0c,0xa4b4300c0300c03,0xa782ec3cbeb7bbe,0xaf82ec382efd82e,0x0f97e41808f382e,0x0f8e64180e0b80e,0x038060580609806,0x0180e0380601816,0x05806058163d806,0x018160180605806,0x01816018060580e,0x038060181601816,0x01806018060623e,0x298060181601806,0x1761c275dddf6b5,0x179ec176ac1761c,0x0701c0706c1770c,0x0705c072fc0300c,0x0304c0302c131ec,0x0302c0302c0302c,0x0701c0300c0b01c,0x0302c0300c0300c,0x0700c0302c0302c,0x0302c0300c0c48c,0x0300c0302c0b00c,0x0f2faee95bcabcc,0xf6941b695b5695b,0x4690506c3b8695c,0x7e0780e0782e0ba,0x1e0397e07886039,0x163da460f80e058,0x1e0380e0580e5f8,0x0e5f80e03a46918,0xe6038160397e038,0xee0381e5b81e038,0xf6038160380e023,0x460380e023fe203,0xad874bd9b4addd5,0xa0534ae7b4adab4,0x1c1b06cc761dc34,0x3c072fc0f01c0f0,0x3c7731c0f01cbf0,0xfc0701c1b34c0f0,0x6c1f03cbb01c072,0x2c7b01c0b01cbf0,0x1c7301c0b01cbf0,0x1c0701c0f03c0f0,0x1c0b01c071dc070,0x3012070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c72 : R 72 6 (readPacked [0xb0f2faeeefb5ae4,0xb0e0bc160bb560b,0x456023d60bb7e0b,0x816018060580e02,0x80e018060580e01,0x806018160180603,0x82e0397e0180605,0x8f6018260182603,0x816018160181605,0x806058060580605,0x8060624e0380605,0x806018060581601,0x48d693b60180601,0x01d4f01d8701e13,0x01d5f01d8701dfb,0x2ec072dcb70100b,0x00cbb00c0300c03,0x00c0300c0300c03,0x00c0300c0300c07,0x00c0300c0300c03,0x00c0302d2301c03,0x00c0300c0300c0b,0x00c0b00c0302c03,0x69aee63bba80c03,0x63cf663b5663b0e,0x0d83663bbeefb86,0x3b81e0381e038e6,0x3981e038ee0780e,0x0380e0d81e0780e,0x078ee0980e038ee,0x0380e0380e0781e,0x0d83e038ee0380e,0x038160381603816,0x038160381603816,0x8709e1734d714f6,0xc309e7b09dab61d,0x0706c7f0900f09d,0x1300c032ec072dc,0x0302c109bc0700c,0x0300c0b01c0f00c,0x0f00c0304c0300c,0x0300c0304c1f06c,0x0f1dc0300c0300c,0x0302c0302c1b34c,0x0302c0302c0302c,0xeeefb5a76c0304c,0xf60bb560bb0f2fa,0xde0bb0e0bb0e0bc,0x16018060380e023,0x0e018060580e018,0x160180601806038,0x060181e03806018,0x060580601816058,0x18df80605806018,0x060580609806058,0x060580605806058,0x1cdb5dddf953358,0x3ccf9eccf6accf7,0x2cbf2fc2734dc77,0x9cbf07c0b1ec1f0,0x2c7b02c0b07c130,0x2c13041331dc0b0,0x2c0b02c2b02c0b0,0x30]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c78 : R 78 6 (readPacked [0xb6e6dcceefae1a4,0xb9e67cf667b6e67,0x8165f97e139a6db,0x84e5f98e058f60f,0x8163d8160583e09,0x8213626e3b8163d,0x816058160581609,0x36da377d9cc8605,0x33dcb33e2733dcb,0x05cbf09cd372dd3,0x07c1305cbf04c0b,0x1ec1702c7b02c0b,0x04c104ec7707c0b,0x02c0b02c0b02c0b,0xefa46b781eee873,0xfd81eef81ea781e,0x1381eaf81ec381e,0x078765b9a60381e,0x058065b80e0380e,0x0380e0180603806,0x0380e018060180e,0x0782e018060380e,0x038160380e0380e,0x2365c0f774d9806,0x0f7ec0f53c0f61d,0x0f57c0f61c0c15c,0xc703c0301cbb2dc,0x0f01c0703c1b2dc,0x0701c072fcb701c,0x0700cbb00c0301c,0x0700c0b01c0302c,0x0301c0701c0700c,0x0701c0703c0300c,0xb9ccc070120f00c,0x9e07bbe5bade07b,0xbe07b0e07bf607a,0xfe0780e07bbe07a,0x060380e07836378,0x0e0380e0380e038,0x0e0380e0381e038,0x060180e01816018,0x7de12c601806018,0x5d4f05d872fd6f7,0x5d8305d8705e030,0x7c0f05c0701cb70,0x1c0300c0b00c030,0x2c0300c0300c070,0x0c0301c0700c030,0x2c0302c0302c030,0x314701c0300c030,0x0c0b00c0b00c030,0x300c0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c84 : R 84 6 (readPacked [0xb0e5fcc6efad262,0xb0e0bbfe0bb0e0b,0x80e0396e0bb060b,0x816018260182603,0x8060180e0381e01,0x806058060580601,0x816018060180e01,0x806018160181601,0x8061f818a580e01,0x806018060181601,0x5bddf5a49d80601,0x61c1788c1761cbf,0x2dc175fc1761c17,0x00c0304c0701c07,0x02c0300c0301c07,0x00c0b01c0302c03,0x00c0300c0700c03,0x00c0b00c0300c0b,0x00c0c53c0700c0b,0x00c0302c0300c03,0xb7bbea48eb00c03,0xc382efd82ec38ee,0x3782eaf82ea782e,0x018060980e0380e,0x01806018060380e,0x058060180603806,0x038060580601806,0x018060580601816,0x0180601818a980e,0x018060580601806,0x871dd6f77d49186,0x8305d8705dfb05d,0x0701c6f05d4f05d,0x0701c0300c1301c,0x0700c0300c0300c,0x0300c0300c0300c,0x0300c0300c0f01c,0x0b03c0302c0300c,0x0b00c0302c0300c,0x56eeaf300c0b00c,0x5071a56a7a86cba,0x0eafa570da56fda,0x1e1380e5b96e7db,0x6e3996e5d81e038,0x4e0380e0580e059,0x0e0396e7d96e078,0x1e0380e0580e5f8,0x160397e0381e038,0xe60380e03816038,0x0e0381e3781e038,0x0e038090d80e058,0xdddf6935d80e038,0xeccf86ccf6aceb5,0x2c4338d8758ccf7,0x2c172fc1302c170,0x5cbf02c7b02c130,0x2c0b02c0b0fc1f0,0x2c0b04c1c56c770,0x302c0b02c0b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c90 : R 90 6 (readPacked [0xa9f2fade95bb2ee,0xc3695bf6941be95,0xa469050ec3abe95,0x8160780e0782e03,0x81603816918e603,0x80e91a460780e03,0x80e038160397e03,0x80e0780e0784e0b,0x97e3d80e0580e5f,0x80e3980e0380e05,0x8160380e0796e07,0x80e024461243e03,0x8e3718091580e03,0x73c538fceb5eddf,0x38c5386c537ed87,0x09c1302c4b02c43,0x02c0b04cb89c15f,0x02c0b0fc1f10c27,0x04c0b05c2702c0b,0x02c0b02c0b11c0b,0x5fadeefa9302c0b,0x0bbf60bb0e0ba9e,0x0396e0bb0e0bb0e,0x0397e0180607806,0x0183e398c60794e,0x018160181601826,0x01806018060380e,0x0380e0181601816,0x058060580601806,0x058060180605806,0x0980639818af80e,0x058060580605806,0x058060580605806,0x435bd2b775a1806,0x2b7ed2b77d2b53d,0xb72dddf57d2b86d,0xfb03c0703c2701c,0x0b01c0b2dc732dc,0xb72dc0f01cbb01c,0x0702c072ec0701c,0x0703c0703c0704c,0x0702c0702c072fc,0x0f2fc1301c0701c,0x071dc0701c0f1bc,0x0701c0702c270ac,0xde07bb9a4c0701c,0xf607bbe07a9e5ba,0xbe07abe07c3607b,0x3607806038e607b,0x060380e07876379,0x0e0381e0380e038,0x06018060180e038,0xaddd59601806018,0xadfb4ad4f50d6f4,0x1d5f4ae1b4a08f4,0x1c0f01cb72dcfb6,0xdcb703c4301c0f0,0xdc732dcbb01c072,0x1cbf01c0b01c0b2,0x1c0f10c0701c0b0,0x1c0701cbf01c0f0,0x1c7301c0b01c0b0,0x1c0701c0f1bc0f0,0x1c048bc0702c070,0xc070]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c96 : R 96 6 (readPacked [0xce691b2e07bba26,0x0b607b0e07bf607,0x96e07b1607b0e06,0x806039765b80e07,0x80e078de5b9c607,0x96e0380e0397e03,0x80e0380e0380e5b,0x8760180e0f80e03,0x80e2180e0384e03,0x5bddf5262d80e03,0x610cf7ed8753e5f,0xa2d8762d8761d87,0x03c0703c072dcb4,0x01c072dcb703c07,0x03ca7012972fc8f,0x03c132d2771cc8f,0x2f26301c0b01c0b,0x03c0701c0b01257,0x01c0481c0703c07,0x10c0702c0702c07,0x03c6f26c0f0129b,0x0125b10c0483c07,0xeebe30123301c07,0xfda56a7a86b7a56,0xafa570da56efa56,0x1f96e4d96e7dbbe,0x5d81e0381e2180e,0x0396e5b81e2180e,0x0596e3996e7d80e,0x0580e5f80e0580e,0x0381e2180e0f80e,0x0380e0397e0381e,0x038e60381603816,0x0380e078de0797e,0x1b80e3b80e038ee,0x2b6460580e03809,0x2834d2b9cd4365d,0x8773d2b86d2820d,0x0703c072dcb73ed,0xfb03cc701cbf03c,0xbf01cbf2dcfb2dc,0x7303cc701cbf01c,0x0b01c0b2dc732dc,0x0703c0703c0701c,0x072fc072fc072fc,0x071cc0702c0702c,0x7701c0703c6f03c,0x3701c0b01cbf01c,0x1eee93b01c07012,0x1efd81ea7cbecb8,0x1ec381ec38182f8,0x86038194781eaf8,0x0e5d80601806003,0x0e0381e3781e018,0x0e0580e0380e5f8,0x0e0380603816018,0x060180e0580e038,0x09198060381e018,0x7d910960380e038,0x1dfb01df701e2f7,0x1d8701d87010430,0x0c0300c0701d5f0,0xfc071bc0300c070,0x0c0300c0300c030,0x0c0b00c0302c030,0x2c0300c0300c030,0x0c0058c0300c030,0xc0300c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c102 : R 102 6 (readPacked [0xce693c5ea1c8a62,0xc369207693bf693,0x96e5f96ec3abe93,0x96e5b8060180e01,0x806018065d97601,0x80e018060580605,0x806019760180601,0x8de018160181601,0x80601806019365b,0x806058060580601,0x5dddf5535d80601,0x61ccf9dccf54d07,0x02c773ed8759ccf,0x1cc172fc1302c17,0x02c172fc0b02c73,0x02c0b02c7b02c13,0x02c0b04c3c59c77,0xa4af302c0b02c0b,0xfd82ea797eb7bbe,0xaf82ec382ec382e,0x0180e0180e5b82e,0x018060180e03806,0x4f80e0b80e5f806,0x05806098061f8e6,0x058060580605806,0x018060180e01806,0x018160180601816,0x01818b580e01816,0x018160180605806,0x0f7741180601806,0x0f7ec0f53c575bc,0x0f77c0f61c0f77c,0x4300c032dc0f57c,0x0701c0f0ec0703c,0x0701c0701c0701c,0x0300c0300c0701c,0x4300c0700c0b00c,0x0b01c0701c0703c,0xde07bb9aec0301c,0xbe07bf607a9e11a,0xbe07abe07b0e07b,0x1e1d81e0380607b,0x0e0380e0380e038,0x0e0380e0780e038,0x060180601806038,0xb48980603806058,0x2c1753e0f5bddf6,0xfc140dc1777c178,0x0c0701c5715c176,0x0c0300c0701c030,0x0c0303c1701c030,0x2c0300c0302c030,0x2c0302c0300c030,0x0c0c5cc0700c030,0x2c0300c0300c030,0xc0302c030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c108 : R 108 6 (readPacked [0xbbe2fcbeefad23a,0xcbe0bbbe0bc0e0b,0x806038ae0bb7e0b,0x8060380e0180603,0x8060380e0180601,0x806018160180609,0x8160180e0181601,0x2ee038060181601,0x806018060180606,0x644898060181601,0x9ec1777e6f65ddf,0x6cc140ac1777c17,0x00c0700c047cc17,0x001c700c0701c03,0x00c0301c0700c03,0x00c0b00c0302c03,0x00c0302c0700c0b,0x0317b01c0302c03,0x00c0300c0300c03,0xefa9226c0300c0b,0x0bbf60ba9e5fade,0x0bb0e0bb0e0bb0e,0x01806038060396e,0x01806018060380e,0x05806018060380e,0x0181e0380601806,0x058060180601806,0x018060181607806,0x5d8060181601816,0xcf6ad075dddf6b3,0xaf6fccf61ccf82c,0x1302c1702c773ec,0x0b02c731cc172fc,0x7b02c1302c1702c,0x3f29c7702c0b02c,0x0b02c0b02c0b04c,0xef29bd71c6bb02c,0x9f0d99efd99f219,0x2e5f9f67db1ec79,0x765d82e5f826058,0x260598e05816059,0xee05816058f6058,0x160581609930bf8,0x7d4977605816058,0x5dfb05d4f17d6f7,0x5d8f05d8705d870,0x0c0301c071bc6f0,0x0c0300c0301c070,0x2c0300c0303c030,0x9c072fc0300c030,0x2c0304c030fc0f2,0x2c0302c0302c030,0x2c0302c0302c030,0x4c0326c0c5fc070,0x2c0302c0302c030,0x2c0302c0302c030,0xc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c114 : R 114 6 (readPacked [0xa9e9dade95bbada,0xbbe95c3695bf695,0x8de4d8deefabe95,0x9760780e0780e39,0x80e038de3781e03,0x80e0780e0788603,0x80e5f80e0380e5f,0x80e0580e058de39,0x80e0580e0580e05,0x81e5f8260380e05,0x80e0380e0381e1d,0x8ee3d80e3b80e03,0x5bddf5255180e05,0x61c177ec1753c5f,0x1bc1757c1761c17,0x01c0300c0700c07,0x00c0300c0300c07,0x00c0b00c0300c07,0x01c1701cbf00c03,0x00c0b00c1300c3f,0x00c0b00c0b00c0b,0x60c0700c0b00c0b,0x02c0300c0300c0c,0x08c0300c0b00c03,0x03bee03c2691ad2,0x0205e03b0e03cee,0x0196e0202603abe,0x018060180601806,0x01806018060180e,0x9180e0180601806,0x018065d80601806,0x018160180605806,0xf91d6018065d806,0x4f04c0b05c0b1dc,0x0b02c731cc173ee,0x8302c1302c1702c,0x3c6124b02c0b02c,0x9f02c7b02c0b04c,0x8702c7b02c0b02c,0x7b1cd030fc9f3ed,0x0302c9f4021702c,0x877cc0b1ec0b27d,0xde63a929ec0b27d,0x360bbf60ba9e7da,0xde0bbbe0bbbe0bc,0x0e018060380e038,0x060180601806038,0x060580601806038,0x060782603806018,0x060180605806018,0x1e6380e3b806018,0x0605806098063b8,0x060580605806058,0x256580605806058,0x5c1753c775bcc75,0x7c1777c1786c143,0x0c0700c071bc177,0x0c0701c1f1dc030,0x0c0700c0300c030,0x0c0300c0b00c030,0x0c0300c0f04c070,0x0c0300c0b00c030,0x0c3f03cc701c770,0x0c0b00c0b00c730,0x0c0b00c0b00c0b0,0x300c0b0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c120 : R 120 6 (readPacked [0xa9e2fade63a929e,0xb0e0bb0e0bbf60b,0x806038de0bb0e0b,0x8060380e0180603,0x8060380e0180601,0x806018060580601,0x806018060782603,0x806058060180601,0x8063b81e6380e3b,0x806058060580609,0x806058060580605,0x5bddf5257980605,0x61c177ec1753c5f,0x15c1761c1761c17,0x01c0300c0700c07,0x00c0300c0300c07,0x00c0b00c0300c07,0x00c0303c0700c03,0x00c0300c0302c03,0x29c0302c0302c0b,0x02c0304c0302c0f,0x02c0302c0302c03,0x02c0b1ec0302c03,0x2fadeefa91c0c03,0xc3b0842116c3a9f,0x5f9f67c526c3b9e,0x7d98e5f9f65f98e,0x5f98e5f97e5f9f6,0x5f97e5e4165f9f6,0x3b9f63394e3b8d6,0x3b4be3a4ae3a426,0x31d4f3ed9731ddd,0x61dcf31d873106b,0x01c6f1bc9b31007,0x01c6f1bc0f01c0f,0x01c0f01c0f01c07,0x01c3f01c0701c77,0x01c0701c0f0ec0f,0x01c0701c0496c27,0x1bcfb01c0f09cc7,0x1dcbc98c0701c07,0xefa9276c0701c07,0x5fade21a9e21b0e,0x21abe21b0e21bf6,0x0183e0384e1d9a6,0x018060996e5b80e,0x0183e0182603836,0x018060180601826,0x098060f8060980e,0x018060180605806,0x0983e1c3360d806,0x018060180601806,0x7761cfb5253d806,0x2761c777ec7761c,0x0700c7405c7757d,0x0301c6f1bc030fc,0x0300c3f00c3f00c,0x032ec089bc0301c,0x3b00c0300c1300c,0x7300c030fc031bc,0x0300c0300c030fc,0x030fc0b00c6f0ec,0x0300c3f04c8300c,0x300c0300c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c126 : R 126 5 (readPacked [0xbf63ba9e7db2276,0xabec3c363bc263b,0x8de038063a0363b,0x80e019360180603,0x80603806018061f,0x806018060180605,0x80601806018de1d,0x806018061f8e601,0x80601806379f61d,0x8e6478060187e39,0x5b35d806018061f,0x7eccf611075ad0b,0x3ed8757ccf86ccf,0x1dc1302c1702c7f,0x02c0b02c132ec7f,0x02c7b02c1302c17,0x9fc7305c4302c0b,0x02c0b02c0b02c08,0x39a807fa8718a73,0x0da8037a86fda87,0x5b96e5bb0eafb0f,0x5b9f67c4f65b96e,0x5b96e5b87e7d96e,0x3d96e5b9f63f96e,0x9196e5b96e5d9f6,0x9198e3796e9196e,0x3793691a465ba46,0x5b8de5b8de3996e,0x5a5163796e37936,0x53d1b5b3714796e,0x86ddf52ceb7eceb,0x22c430fd8757ceb,0x07c9b3ec3f07c9b,0x07c4307c3f2ec3f,0x0fc1f0fc1f0fc9f,0x07c4f0fc1f10c5b,0x76c1f072971cc3f,0x5fbf65fa9e7db2a,0xc3abe5fc365e0e6,0x4d8de038065fbbe,0x018de37806018de,0x018e60180e01806,0x038760180601806,0x018060187e01806,0x39806018014d83e,0x1f8060180637806,0x3997647806018e6,0x180601806]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (chunkSafe Layer3.safe c0) (chunkSafe Layer3.safe c6)) (appendSafe (chunkSafe Layer3.safe c12) (appendSafe (chunkSafe Layer3.safe c18) (chunkSafe Layer3.safe c24)))) (appendSafe (appendSafe (chunkSafe Layer3.safe c30) (appendSafe (chunkSafe Layer3.safe c36) (chunkSafe Layer3.safe c42))) (appendSafe (chunkSafe Layer3.safe c48) (appendSafe (chunkSafe Layer3.safe c54) (chunkSafe Layer3.safe c60))))) (appendSafe (appendSafe (appendSafe (chunkSafe Layer3.safe c66) (chunkSafe Layer3.safe c72)) (appendSafe (chunkSafe Layer3.safe c78) (appendSafe (chunkSafe Layer3.safe c84) (chunkSafe Layer3.safe c90)))) (appendSafe (appendSafe (chunkSafe Layer3.safe c96) (appendSafe (chunkSafe Layer3.safe c102) (chunkSafe Layer3.safe c108))) (appendSafe (chunkSafe Layer3.safe c114) (appendSafe (chunkSafe Layer3.safe c120) (chunkSafe Layer3.safe c126))))))
end Layer2
end Step130104Sens.B10
namespace Step130104Sens.B10
open Step130104Sens Step130104Sens.SixInputPrefix Step130104Sens.SixInputCompact Step130104Sens.MorningSuffix
namespace Layer1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book1 page1 page2 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 6 (readPacked [0xa680fa2e69a725d,0xa2e7a0667ba2e79,0x99e6b99e6a04667,0xa8e6a0481fa8e79,0xa8e67aa67805e79,0x99e6ba2e67a6e67,0x9981b99e7999e6b,0x950eb99ea399eb7,0x9e024050239ae8b,0x9e6a38f0260763d,0xb9fe6ba6a6c863d,0xba8e6ba06b3a1e9,0x397e9ba0e6ba9e6,0x78f6779de0f9566,0xd8163782e639963,0x598e6383e6583e3,0x583e3d816378160,0x58f60582e0583e0,0xe0b6043b6058160,0x58160b946598e60,0x536605816058160,0x33dd0f4dcff35d3,0x335d4f3502735d0,0xf1ccab1aca74dd3,0xb07c7b02c6f1cce,0xb2405f05c6b07c6,0xb1bc0b02c6b1acc,0x702c1f02c1f1ec0,0xf02c0b02c7b02c1,0xb2cc7307cab021d,0xb02c0b02c0b1ac3,0x67f9ae8a9b302c0,0xea39ae819d6879f,0xe4da2e839ae8b9a,0x6379967783e5598,0xe6383e6383e3d81,0xe6583e3d8163782,0xe3d8160598e6383,0x63d8160b98e658d,0x831810f18160581,0x60582e179663983,0x55d816058160581,0xd6743d373fd1745,0xd174502b51d1740,0xcb3290d318d174c,0xc6f2ccb035cb32a,0x08b2c0872c05820,0xca82518c331e819,0x0a01a09f2c09b2c,0x0b32c0602bc6c1b,0x0701d0bb2c0b72c,0xc4f13c5f1408c2f,0x0903107c1e0c32c,0x3a6e7e9b2a0a432,0x39e6819e6879e6b,0x9a2e83acea79e6a,0x38d67782e559d87,0xb9de338de3b82e3,0x38ce0994e038de0,0x38de0b80e0380e3,0xf80e0980e0994e0,0x80ce5180e0380e3,0x38261b8265380e1,0x180e0380e0380e0]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : R 6 6 (readPacked [0xa1e79ace9ba12a4,0xa9e7805e79a8679,0x9587a3fe8ba66b3,0x8d6761de3595677,0x8ce538ce3798e33,0x94e359d8738ce33,0x9863394e338ce53,0x9863394e618de63,0x980759863f86e33,0x94e1b8603594633,0x86e3386e3386e33,0x74dcfd36718ce33,0x73cd033cd0f3cd1,0xf2ed3345d4f3cd4,0x71acef05cab3bcb,0x704ca701c6f05c0,0x701c6f1acef04c0,0x701c0719c6704ca,0x704ca701c6f05c0,0x701c071fc0704c0,0x70dc3329cb313c0,0x701c0701c0701c0,0x02b9f6ab9f6aca4,0xea6066a3a2eb59f,0xe7795e5fa2e99a2,0xe778de779de779d,0xe779de76406778d,0xe778de76336761d,0xe779b6779b6779d,0x07f9c6778de6d8d,0xe581ae519d8841f,0x6299462f9de518b,0xe4b9de502065196,0x99e68fa6e7e9da0,0x799ea399e819982,0x18d677a2e8399ea,0x38ce538163d988b,0x380e018160180e5,0x78de3394e338166,0x780e01816018063,0x18de01806378063,0x3868378d6018060,0x18060194e0187e0,0xd68601806018060,0x333d1759d0f4dcf,0x733d1733d4733d0,0xb3116b310fb45d0,0xf01ca700c6f02c7,0x701c031bc0b00c6,0xf00c6f30cc302cc,0x31bc0300c6f00c6,0x71fc031bc0b1ec0,0xf00c6f00c6f1bc0,0x7011241cc6b00c6,0x300c0300113001e,0xb0012300c3f00c0,0xe8bace89a6e946b,0xe9606eb9a2e93a2,0xe378f08d9007fa2,0xe362763d8d89b8f,0xe378fe3b8f08f8f,0x83a256378d89f8d,0x88b878862663e25,0x63b87]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : R 12 6 (readPacked [0xa2eb3a1e9b9fab2,0xa281da8e8ba068b,0x2ee342068ba0e8b,0x3e6538b6040b0a0,0x8160029e0394e32,0x8ce0428e03800a9,0x2ae0194e018de33,0x80e018160180600,0x800ad8008980637,0x0f0a5806018008b,0x800af81e038683e,0x575658060180601,0x45ccf45cf343d37,0x41ccf53ccf51ccf,0x32c6f1ec6b3bd17,0x19ca700c6f19c03,0x00c0319c671acc7,0x31cc700c6f00c6f,0x1bc6c4dc0319c03,0x1bc6c59c031bc03,0x0d0871ac0300c03,0x00c3f0014f00c07,0x00c03001730616f,0xb1a6e7eaf300c03,0xa399e8b99e8b9e6,0x77a2e8399ea799e,0x338de3b98e018d6,0x3598e6597e018de,0x018de01806338ce,0x63806018de378c6,0x378d89d80633806,0x378de3180637806,0xfa1163580601806,0x1f800a980603868,0x018060180623806,0xf343d373f4d9806,0xcf51ccf45ccf40c,0x6b3bd1741ccf53c,0xc45fc0700c0b00c,0x0729c6729c0b1ec,0x0b31c031bc031bc,0x0b00c0300c6719c,0x6f00c6f00c0700c,0x070d08f1ac031bc,0x0329c030fc0300c,0xfa94c0300c0300c,0x2e79a0679a1e9b9,0x0e8ba9e79a8e79a,0x0605806359de8ba,0x5677968c440e038,0x4e3394e53896059,0xde0194e018de039,0x0601806338ce059,0x063b80603806058,0x060180653806378,0x060180e1a120bd8,0x8e018060187e0d8,0x5d6b59d1f4dd354,0x5d4c050180fd474,0x1cef3b20345d074,0x2c9017cef31ccb3,0x6cc731cec39cef3,0xbcc71bcef29cec6,0x1cef31ccb31cc71,0x1c6f31cc73111f3,0x809b1a20b31c6f3,0xbc687b1471acef2,0x4c68601871ac3f3,0x6]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : R 18 6 (readPacked [0xa8679aae9ba327d,0xa9e7802679a8e79,0x8d6559de8ba0e8b,0x8d6778ce3398e33,0x336338ce3394e53,0x8de338de3595660,0x86e339866398633,0x986378ce619863b,0x868fc13e518ce37,0x87e3386e3386e33,0xa9ecb8ce3394e1b,0x667a2e79a7e9b9f,0xe67a9e67a2e67aa,0x605806359de8ba0,0xe338ce0598e0380,0x63d80637806378d,0x6018ce538063781,0xe3627e0180e0181,0xe018de01806018d,0x8518d6018de3633,0x601800ab8060386,0x601800d18061f80,0xd6743d373f52980,0xd174504351d1740,0xc2c41d1741d1745,0xc0864c0700c0b00,0x1a472c03000e065,0xc0729c2323c0818,0xc031bc0044c031b,0x1b302c006bc0329,0x1b70012300c0700,0xc202a0a46ac0300,0xc2b00c0300c0301,0xa1e9ba428ac006e,0xa9e67a8e67a06b3,0x9b68ba0e6601e67,0x98e038060598e6d,0x8f6018066198605,0x8de019860199637,0x94e018de0180601,0x8de018de018de61,0x908598d6018de01,0x806018060180603,0x878e18061f800d7,0x59d37424ed800e3,0x59ccf51ccf50cdf,0x36d1741ccf59ccf,0x31c0700c0b00cc7,0x00c0300cc330c0b,0x1bc0330c6f1dcc7,0x27c031bc0300c03,0x1bc031bc031bcc7,0x080b71ac031bc03,0x00c0300c0300c07,0x00c3300c3f001b3,0x8b9ce9fa6e7e9b3,0x8b99ea799ea399e,0x0187671a2e8399e,0x1b8166380e01816,0x01816018060186e,0x01806018de3780e,0x018de058f6018de,0x018de018de0394e,0xad806038485d8d6,0x1f8060180601800,0x180619806]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24 : R 24 6 (readPacked [0xa86b3a7e9b9fa80,0x01667a2e67ade67,0x806622168ba0e66,0x9860598e0380605,0x816018060198075,0x8de018de0180e01,0x8163d8063780637,0x806379865380637,0x808e817e3580637,0x36e018060180601,0x3b60039e0187e00,0x4dd032fd0f2fd35,0x4dd0745d4c11d47,0x1cc6b28ca32fd37,0x28c731a20b28c6b,0x1ac731ac6b1aca3,0x1ac6b1a12b1ac4f,0x0ec4f10c4f17c53,0x171ab0e17b0e14b,0x1bc3b0fca329c3b,0x0fc6b1bc3b0fc6b,0x5fa128ac6b1bc3b,0x25a8e8ba062ba96,0x2a00e2ba0e8ba98,0xfb9461b876518be,0x1a3f61d9461b868,0x1185e4386e1b86e,0x1a3a09225e1386e,0x1386e1994e27886,0x2f8461186e1386e,0x5384e1f9465f886,0x1f86e5384e1f86e,0x373f50184645846,0x7b51c7b45cab43d,0x7b45d174cc7b53c,0x0700c0b00c3b28c,0x0300c370dc0b1ac,0x3f00c0700c0b00c,0x2430c3b00c0300c,0x0300c0057c0f01c,0x7036c030fc0300c,0x030fc0729c030fc,0x6c6fc030fc031bc,0x3e9ba3276c030fc,0x9e3c09e3da0655a,0x463c0068ba663da,0xde03806058061d9,0x060186e1b816343,0x7e0180e01816018,0x486387601806018,0x061f83601806038,0xe06f8061f806018,0x061f86e538061f8,0x06378061f806378,0x0c9f43d373f4d98,0x5c7b45c7b51c7b4,0x0c6b25c7b45d174,0x9c0b1ac0700c0b0,0x0c0b00c0300c671,0x0c0300c3f00c070,0x0c0301c2032c3b0,0xfc006ec2b00c030,0x9c030fc732fc030,0xfc031bc030fc072,0xc031bc030]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (chunkSafe Layer2.safe c0) (chunkSafe Layer2.safe c6)) (appendSafe (chunkSafe Layer2.safe c12) (appendSafe (chunkSafe Layer2.safe c18) (chunkSafe Layer2.safe c24))))
end Layer1
end Step130104Sens.B10
namespace Step130104Sens.B10
open Step130104Sens Step130104Sens.SixInputPrefix Step130104Sens.SixInputCompact Step130104Sens.MorningSuffix
namespace Layer0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def R := chunk book0 page0 page1 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : R 0 1 (readPacked [0x81e1582e0f811a9,0x8260d848018460d,0x0700206e020460d,0x0980c090040880a,0x0be000b0060a812,0x020320783005016,0x080380603603834,0xa03a]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, page0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (chunkSafe Layer1.safe c0)
end Layer0
theorem final : ¬Possible full target (MorningSuffix.rootState 10 2) := Layer0.safe 0 _ (by decide +kernel)
end Step130104Sens.B10
namespace Step130104Sens
theorem coreLower : ∀ t, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17362502824783389438 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  MorningSuffix.exactLower B9.final B10.final
end Step130104Sens
namespace Step130104Sens
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def circuit : Circuit := ⟨[⟨.or, [0, 1]⟩,
  ⟨.and, [3, 1]⟩,
  ⟨.and, [0, 5]⟩,
  ⟨.or, [7, 8]⟩,
  ⟨.not, [9]⟩,
  ⟨.and, [6, 10]⟩,
  ⟨.or, [4, 8]⟩,
  ⟨.or, [3, 12]⟩,
  ⟨.not, [13]⟩,
  ⟨.and, [5, 4]⟩,
  ⟨.or, [14, 15]⟩,
  ⟨.and, [16, 2]⟩,
  ⟨.or, [11, 17]⟩], 18⟩
theorem upper : HasCircuitSize 6 (fun x : Fin 6 → Bool => (17362502824783389438 : Nat).testBit (tableIndex x)) 13 := by
  refine ⟨circuit, ?_, by decide +kernel, by decide +kernel⟩
  simp [FanInTwo, circuit]
end Step130104Sens

end PEqualNP.Outside.V_meta_130104__k13_aux

theorem PEqualNP.Outside.V_meta_130104__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17362502824783389438 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17362502824783389438 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_130104__k13_aux.Step130104Sens.upper, PEqualNP.Outside.V_meta_130104__k13_aux.Step130104Sens.coreLower⟩
