import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128042__k13

namespace Core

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
def target : Nat := 39141581151801088
def roots : List Nat := [12297829382473034410,14757395258967641292,17361641481138401520,
  18374966859414961920,18446462603027742720,18446744069414584320]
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
def rowGrid : Nat := 0x40000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001
def diagonalGrid : Nat := 0x8000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001
theorem rowGrid_eq : rowGrid = grid 66 := by decide +kernel
theorem diagonalGrid_eq : diagonalGrid = grid 65 := by decide +kernel
def rows (w : Nat) := rowGrid * clip w
def diagonal (w : Nat) := (diagonalGrid * clip w) &&& rowGrid
def cols (w : Nat) := diagonal w * full
private theorem clipBound (w : Nat) : clip w < 2^64 := Nat.and_lt_two_pow w (by decide)
private theorem clipBit (w r : Nat) (hr : r<64) : (clip w).testBit r = w.testBit r := by
  have f : full.testBit r = true := by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
  simp [clip,Nat.testBit_and,f]
theorem diagonal_eq (w : Nat) : diagonal w = tile 66 (fun q=> if (clip w).testBit q then 1 else 0) 64 := by
  apply Nat.eq_of_testBit_eq
  intro j
  let q:=j/66
  let p:=j % 66
  have hp : p<66 := Nat.mod_lt _ (by decide)
  have pos : 66*q+p=j := by dsimp [q,p];omega
  simp only [diagonal,diagonalGrid_eq,rowGrid_eq,grid,tileMul,Nat.one_mul,Nat.testBit_and]
  rw [←pos,tileBit 66 (fun _=>1) (by intro; decide) 64 q p hp,
    tileBit 66 (fun t => if (clip w).testBit t then 1 else 0) (by intro t;split <;> decide) 64 q p hp]
  by_cases hq : q<64
  · by_cases z : p=0
    · rw [z]
      have align : 66*q+0 = 65*q+q := by omega
      rw [align,tileBit 65 (fun _=>clip w) (by intro; exact lt_trans (clipBound w) (by decide)) 64 q q (by omega)]
      cases h : (clip w).testBit q <;> simp [hq,h]
    · have one : (1 : Nat).testBit p = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
      cases h : (clip w).testBit q <;> simp [hq,h,one]
  · simp [hq]
theorem rows_eq (w : Nat) : rows w = tile 66 (fun _=>clip w) 64 := by simp [rows,rowGrid_eq,grid,tileMul]
theorem cols_eq (w : Nat) : cols w = tile 66 (fun q=> if (clip w).testBit q then full else 0) 64 := by
  rw [cols,diagonal_eq,tileMul]
  congr 1
  funext q
  split <;> simp
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix
def sparseTarget : Nat := 0x22c3c3e22003c00008b0f0f88800f000022c3c3e22003c00008b0f0f88800f000022c3c3e22003c00008b0f0f88800f000022c3c3e22003c00008b0f0f88800f0000000000000000000008b0f0f88800f000022c3c3e22003c00008b0f0f88800f0000000000000000000008b0f0f88800f000000000000000000000000000000000000022c3c3e22003c00008b0f0f88800f000022c3c3e22003c00008b0f0f88800f000000000000000000000000000000000000000000000000000000000000000000000022c3c3e22003c00008b0f0f88800f000022c3c3e22003c00008b0f0f88800f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000008b0f0f88800f000022c3c3e22003c00008b0f0f88800f0000000000000000000008b0f0f88800f000022c3c3e22003c00008b0f0f88800f0000000000000000000008b0f0f88800f000022c3c3e22003c00008b0f0f88800f000022c3c3e22003c00008b0f0f88800f000022c3c3e22003c00008b0f0f88800f000022c3c3e22003c00008b0f0f88800f000022c3c3e22003c00008b0f0f88800f000000000000000000000000000000000000000000000000000000000000000000000022c3c3e22003c00008b0f0f88800f000022c3c3e22003c00008b0f0f88800f000022c3c3e22003c00008b0f0f88800f000022c3c3e22003c00008b0f0f88800f00
theorem sparseTarget_eq : sparseTarget = (rows target &&& cols (full ^^^ target)) := by decide +kernel
def bad (mono : Bool) : List Nat → Nat
  | [] => 0
  | w::ws => failureMask mono (rows w) (cols w) ||| bad mono ws
def cuts (mono : Bool) (ws : List Nat) : Bool := (sparseTarget &&& bad mono ws) != sparseTarget
private theorem rbit (w q p : Nat) (hq : q<64) (hp : p<66) :
    (rows w).testBit (66*q+p) = (clip w).testBit p := by
  rw [rows_eq,tileBit 66 (fun _=>clip w) (by intro;exact lt_trans (clipBound _) (by decide)) 64 q p hp]
  simp [hq]
private theorem cbit (w q p : Nat) (hq : q<64) (hp : p<64) :
    (cols w).testBit (66*q+p) = w.testBit q := by
  rw [cols_eq,tileBit 66 (fun t=>if (clip w).testBit t then full else 0) (by intro;split <;> decide) 64 q p (by omega),clipBit _ _ hq]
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
  let q:=j/66
  let p:=j % 66
  have hp0 : p<66 := Nat.mod_lt _ (by decide)
  have eq : 66*q+p=j := by dsimp [q,p];omega
  have hit := h.1
  rw [←eq,sparseTarget_eq,Nat.testBit_and,Bool.and_eq_true_iff] at hit
  have raw := hit.1
  rw [rows_eq,tileBit 66 _ (by intro; exact lt_trans (clipBound _) (by decide)) 64 q p hp0,Bool.and_eq_true_iff,decide_eq_true_eq] at raw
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
def pairTargets : Nat := 0x22c3c3e22003c00008b0f0f88800f000022c3c3e22003c00008b0f0f88800f000022c3c3e22003c00008b0f0f88800f000022c3c3e22003c00008b0f0f88800f003fdd3c3c1ddffc3fc008b0f0f88800f000022c3c3e22003c00008b0f0f88800f003fdd3c3c1ddffc3fc008b0f0f88800f003fdd3c3c1ddffc3fcff74f0f0777ff0ff0022c3c3e22003c00008b0f0f88800f000022c3c3e22003c00008b0f0f88800f003fdd3c3c1ddffc3fcff74f0f0777ff0ff3fdd3c3c1ddffc3fcff74f0f0777ff0ff0022c3c3e22003c00008b0f0f88800f000022c3c3e22003c00008b0f0f88800f003fdd3c3c1ddffc3fcff74f0f0777ff0ff3fdd3c3c1ddffc3fcff74f0f0777ff0ff3fdd3c3c1ddffc3fc008b0f0f88800f000022c3c3e22003c00008b0f0f88800f003fdd3c3c1ddffc3fc008b0f0f88800f000022c3c3e22003c00008b0f0f88800f003fdd3c3c1ddffc3fc008b0f0f88800f000022c3c3e22003c00008b0f0f88800f000022c3c3e22003c00008b0f0f88800f000022c3c3e22003c00008b0f0f88800f000022c3c3e22003c00008b0f0f88800f000022c3c3e22003c00008b0f0f88800f003fdd3c3c1ddffc3fcff74f0f0777ff0ff3fdd3c3c1ddffc3fcff74f0f0777ff0ff0022c3c3e22003c00008b0f0f88800f000022c3c3e22003c00008b0f0f88800f000022c3c3e22003c00008b0f0f88800f000022c3c3e22003c00008b0f0f88800f00
theorem pairTargets_eq : pairTargets = (rows full &&& (rows target ^^^ cols target)) := by decide +kernel
def difTable (ws : List Nat) := ws.map (fun w => (w,rows w ^^^ cols w))
def except (i : Nat) (ds : List (Nat × Nat)) : Nat :=
  ds.foldr (fun p acc => if p.1 = i then acc else p.2 ||| acc) 0
def sensitive (ds : List (Nat × Nat)) (i : Nat) :=
  collapse 66 6 (pairTargets ^^^ (pairTargets &&& except i ds)) &&& full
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
  have atBit (v : Nat) : (rows v).testBit (66*q+r)=v.testBit r ∧ (cols v).testBit (66*q+r)=v.testBit q := by
    have bound (n : Nat) : clip n < 2^64 := Nat.and_lt_two_pow _ (by decide)
    constructor
    · rw [rows_eq,tileBit 66 _ (by intro;exact lt_trans (bound _) (by decide)) 64 q r (by omega)]
      simp [hq,clip,Nat.testBit_and,hit.2]
    · rw [cols_eq,tileBit 66 _ (by intro;split <;> decide) 64 q r (by omega)]
      cases e : v.testBit q <;> simp [hq,clip,Nat.testBit_and,e,(dom q).mpr hq,hit.2]
  have good : pairTargets.testBit (66*q+r) = true ∧ (except w (difTable ws)).testBit (66*q+r) = false := by
    rw [Nat.testBit_xor,Nat.testBit_and] at yes
    cases a : pairTargets.testBit (66*q+r) <;> cases b : (except w (difTable ws)).testBit (66*q+r) <;> simp_all
  have yesPair := good.1
  simp only [pairTargets_eq,Nat.testBit_and,Nat.testBit_xor,(atBit full).1,(atBit target).1,(atBit target).2,hit.2,Bool.true_and] at yesPair
  refine ⟨hit.2,q,(dom q).mpr hq,?_,?_⟩
  · intro eq; simp [eq] at yesPair
  · intro v hv ne
    have inside : (v,rows v ^^^ cols v)∈difTable ws :=
      List.mem_map.mpr ⟨v,List.mem_toFinset.mp hv,rfl⟩
    by_contra diff
    have d : (rows v ^^^ cols v).testBit (66*q+r) = true := by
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
namespace MorningSuffix
open SixInputPrefix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def rootClique : List Nat := [14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320]
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 10 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateClique (rootState 9 u).words rootClique (rootState 9 u).bin = true := by
      change Matrix.binateClique roots rootClique 9 = true
      decide +kernel
    exact Matrix.binateClique_sound cert ⟨b,u,by change b ≤ 9; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 8) (xs := [24, 27, 59]) run (by decide +kernel)
    have drops : successiveDrops target 8 [24, 27, 59] = 2 := by decide +kernel
    rw [drops] at bound
    by_contra! small
    have cases : u = 0 ∨ u = 1 := by omega
    rcases cases with h0|h1 <;> simp_all

theorem counts {s : Nat} (ok : HasCircuitSize 6 (fun x : Fin 6 → Bool => target.testBit (tableIndex x)) s) :
    ∃ b u, b + u ≤ s ∧ 10 ≤ b ∧ 2 ≤ u ∧ TwoRun full target b u roots.toFinset := by
  obtain ⟨C,fan,size,eval⟩ := ok
  have sampleTarget : ∀ r : Fin 64, target.testBit (tableIndex (fun i : Fin 6 => r.val.testBit i.val)) = target.testBit r.val := by decide
  have rep (i : Fin 64) : C.eval (sample i) = target.testBit i.val :=
    (eval _).trans (sampleTarget i)
  obtain ⟨b,u,total,run⟩ := initial fan rep
  obtain ⟨binMin,notMin⟩ := rootLimits run
  exact ⟨b,u,total.trans size,binMin,notMin,run⟩
end MorningSuffix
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
    let code := s % 2048
    let tail := s >>> 11
    if code < 1024 then
      decide (next code = some t) && edges book next width ts tail
    else packedHint t (book.symbols[code-1024]?.getD 0) && edges book next width ts tail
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
  | k+1, v => if v == 0 then [] else dictionary[v % 512-1]?.getD 0 :: extras dictionary k (v/512)
def decodeState (dict : Array Nat) (total code : Nat) : State :=
  let u := code % 4
  let xs := wordsFor roots ((code/4) % 64) ++ extras dict 6 (code/256)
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

end Core


open Core Core.SixInputPrefix Core.SixInputCompact
namespace ExactFront
def book : Codebook := ⟨[], #[0x13,0x23,0x43,0xb,0x7,0x83,0x103,0x33,0x3b6d820,0x63,0x1b,0x2b,0x53,0xa3,0x143,0xc3,0x17,0x203,0x123,0x113,0x93,0x3bcf280,0xc20080,0x27,0x4b,0x136d820,0x3b6d35c,0x8b,0x1a6d924,0x268b2c0,0x2ca38c0,0x10b,0x3b,0x73,0x3b6da28,0x163,0x196da28,0x3bcf2c0,0x183,0xb3,0x47,0x2d,0x283,0x213,0x87,0xd,0xe3,0x223,0x6b,0x133,0x3bcf288,0x3b6cc20,0x9b,0x3f5c420,0x107,0x1e7cf2c,0x153,0x11b,0x243,0x420080,0x5b,0x37,0x1820080,0xab,0xd3,0x303,0x20b,0x165c524,0x3f5d4c0,0x25,0x3f7cc20,0x165c584,0x3bce480,0xcb,0x1c3,0x36df5c4,0x14b,0xf,0xc218c0,0x97,0x233,0x3f5c628,0x67,0x1a6cd24,0x1c7cf2c,0x34c3288,0x6d,0x403,0x3f5c688,0x7b,0x135c420,0x1e3,0xbb,0x173,0x12b,0x147,0xa7,0x3f5c480,0xf3,0x313,0x2c3,0x27cf2c0,0x293,0x1f,0x155c628,0x117,0x165c72c,0xc7,0x29,0x1d3,0x127,0x75d4c0,0x155c688,0x165c78c,0x165d5c4,0x19,0x1d,0xdb,0x1b3,0xeb,0x193,0x26df5c4,0xb7,0x77,0x196ce28,0x2ca32c0,0x3b5d4c0,0x1f3,0x1ab,0x13b,0x15b,0x1cb,0x1a3,0x253,0x18b,0x5f,0x8f,0x57,0x1d6da28,0x3b6d8c0,0x38c3288,0x248b2c0,0x1d6ce28,0x1a6d9c4,0x3f,0x2da7b6c,0x3b6da20,0x165cd24,0x3b6d220,0x3f5cc20,0x1a6cf2c,0x24c3288,0x2f]⟩
def extraWords : Array Nat := #[0xcccc0000cccc0000,0x3333ffff3333ffff,0xff000000ff000000,0x8888000088880000,0xfff0fff0fff0fff0,0xfffffffff0f0f0f0,0xfcfcf0f0fcfcf0f0,0xff00ff0000000000,0x8888888888888888,0xffffffffff00ff00,0xfffffffffff0fff0,0x7777ffff7777ffff,0xcccc000000000000,0xffffff00ffffff,0xcccccccc00000000,0xff00ffffffffff,0x3030f0f03030f0f,0xfff0f0f0fff0f0f0,0xfffff0f0fffff0f0,0xaaaa0000aaaa0000,0x3333ffffffffffff,0xf0f0f000f0f0f,0xbbbbffffbbbbffff,0xf0f00000f0f00000,0xfcfcf0f0f0f0f0f0,0xffccff00ffccff00,0xffccffccff00ff00,0xff0000ffff0000,0xf3f3fffff3f3ffff,0xfffffffffff0f0f0,0x3030f0f0f0f0f0f,0xffccff00ff00ff00,0xffff000000000000,0x3333ffff00000000,0xff33ffffff00ff00,0xfff00000fff00000,0xffff0000f0f00000,0xfffff000fffff,0x3300ff003300ff00,0xccccccccc0c0c0c0,0xfcfcfcfcf0f0f0f0,0xffffffff000f0f0f,0xffffffff3300ff00,0xbbbbffffbbb0fff0]
def p10u2d0 := pageBank extraWords 12 1 8 #[0xfe]
def p10u2d1 := pageBank extraWords 11 13 14 #[0x21fe23f8afe1bf8ffe0ff98fe4ff81fe07d94fa17f89fa]
def p10u2d2 := pageBank extraWords 10 61 23 #[0x49fc280f78500ff0a01f61429f50827e8804fd1409fa1813f47827c8304fd3009fa4c13f40827c80027d0a09fa,0x41bec1806d9300db3401f61c03ec0813c81017a8002f52029f45053e860a7d1e14fa4c2974002ff85046f0a0ffe,0x1dfa4063f8a0c7f300ffe4c1ffc4007f8a00ff0c01fe3c03ec1806f9300df0007fe0005fa4007d8a00fb0c01f6,0x10fd004bfc00a3f8610bf0c087e281efc303df800dff0029fe2807bc300ff80097f0012ee]
def p10u2d3 := pageBank extraWords 9 131 31 #[0x300413e4300826c800704f9001202f1002009f4005013e8006027d001e04f2004c0974000033e400b04fd141009da283c13e450182768a0104f9000a04fa,0x2c29f450405368a0f0a7d001210f900a013e4610825e8c0804bd003609f200a413e400483be501804fd283009fac03c13e5307827c900104f9280209f2,0x141dba005807f8a0800ef141e01f6280c033c00281fb8005017e801601f6282003ac500837d802400db14060196281c03cc500813c8a01017a800a02f5,0x845ea00180ad4013015a800427f5007405ea00b80bc4014087c9810147a503c28f4607851e801b0a7d4c1e14ba001421ba00583df8000137e801603de,0x9804096400d013c8007027900020cf1400405eaa0080bd4c01017a801a02f51804056b30080ad401a017a800e02f5001005e200400bd400a017a800c02f5,0x18041b6c009006d801200d300020eb598041b6da018065900700fb280e01f6301c03cc303806d800108faa00204f2500409e4600813c800d02790c0204b2,0x23fa00400bf400a017e800c02fd003c05ea00180af4013015e800210f5302002eca00835d8c0106bb004001f6006403cc000857d540300cb180601b6,0x1825dc00005bf401e0977002416ed00002dda00503b74006077e803010fd50601efc000843f4c0800bf281e0176303c02ec00d807d8001075ecc1e01b6,0x73f4006083e804a03be]
def p10u2d4 := pageBank extraWords 8 172 39 #[0x2019f200005033e400006067c80001e0cf100004c1972005048436400a09076c802c0209f250400413a4a03008264800a0704f100141202f100002c09f4005040136800a0f027900000a0cf9,0x583c28f400004873e400c09083c80601210f900082421e2c0800825c800209075880001211f100402405e200a0480bc400c090178800c1202b100001021f200604011e80001b0279004c1e04b2,0x283409e4a03008124800a0702710014020cf100580405eaa080080b5400a0d017aa80c02029500281c05ca0050200bc40000b017a80141002d5000090056a0050180a5400a17017880142810d9,0x282005ba0050780bd400a03014e80140210d50058041aec00500857d400001135a802c0601965018041b2c0050083a540160700f328200e01c650181c030c005008479401601027928200204d2,0x407405ea00a0e80bd40061d015a80202e02f100505c05e20060b80bc4006170158804c2e02b100305020f200002873740000b076e80140210dd00583c02ec0050083a740000508f680001602fd,0x301c05ca0030380ad401004017880280802f100301005e20030200ac4026040158801810027500008c05ea00a0180a5400c03015a800c0422b5000048056a0000900a940002b013a800c042795,0x980419620000d033c4000070678b02002027500503404ea00606809d400020017a80003202e5a01804052ac030080ad40060d015a80480202a5009834056a01a0180a5401007017a80280e02f5,0xa018040924c0300812c80060d025900480204a20008101d6201306812c801007027900280e04f200301c09c400303812c80000408f88020020cf100500419e200600833c40000d0678800c020cb1,0x98042b6a01a0083a5400e01087ab0200e0166a0181c032cc03038069800e01075a80200211f500500423ea00600847940060108da80040810f160400408e400010013c800019027100000815f1,0x43fca00a00855d400c010abad00c020d166018041a6c0030c80698006010ada80182401a60000042d6a01e09006980240106d300480216a50000042d4a00a0083a5400c01075a80041a0eb5,0x1838fa0000305bb40001e0b7680005416ed0000941d7a00600841f400c08013e80281e027500303c04ea0000d80bd40260f015a8018021075]
def p10u2d5 := pageBank extraWords 7 125 39 #[0x60402404e200602041e400c08063c8000360cf100983c19620050487365402090868a804120e9100282423c200b0480bc5410090168a80c12029100281021b200005833e400a08066c80141e0cf1,0x281c19c200b06809d6c0601014aa80c1a029500581c05caa080380b15406070142802c0802f150401005a2a030200a4401603014a802c2e02f150405c05a2a030b80a4400c090e3cb004121071,0x5038041d0a00b00847954100108e2a80c02118550081021a200502057c6c060102492804080e9100581c09c4a08038130940607024100140811e100580419e2a08008334400a0d0678a80c020c91,0xf048054a0120108a9405603010ad00c3a029560405c04e34030b80a4580617015880482e02a100583c04ea00b00855d6c0601068b280c0215950058041d2aa010683a5540e010862d80c0e0186,0x501c19e20060383384006070658d00c1a0215601834046a0030c80a940240d0152b0200e0265a0181c052ac030380a95810040138d00c08029160181005620120200a8404603014a80182402a5,0xa0181c0924c03038128800e04075880200811f100501023e200602047840060408d8b020020c7100008019e20000c83386806010648b00c020cb1001834196201200832840260d065880200e0cf1,0x6038041d4ac0800845968060108cab00c0211a560081020e20000207f84006190251000c0815b100903409440010205a86802040748b004080eb10068101d6201302056c400e040878b0200e0462,0xc021fa5a018042a2ac0300854d400c010b5280480215a500f0042d4a0010685a94054010b52d0041a0e156008341c6a0190083a9580e010832d01c020e95]
def p10u2d6 := pageBank extraWords 6 35 39 #[0xb01804230b6010203a4540e040860d80c0e04825038101d0200b02047854100408e0a80c081181b01804192200b0383385410070660a80c0e0c81b01834042b6030380a16c0604014880005802f1,0xc8101d42c07020418680e040748b01c080ea160401022c340302046458060408d0800c320ca10090341942c080383186806070648b00c0e0ca100908c050b6030085456c020d070ad81c020e85,0x30207e84024040ad080340816a1]
def p10u2d7 := pageBank extraWords 5 3 39 #[0x16070203a06c060408c0d80c0e0c81]
namespace Cp10u2d7
def R := chunk book p10u2d7 (fun _ => none) 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d7 i n := chunkSafe noNext ok
theorem c0 : R 0 3 0x0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp10u2d7
namespace Cp10u2d6
def R := chunk book p10u2d6 p10u2d7 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d6 i n := chunkSafe Cp10u2d7.safe ok
theorem c0 : R 0 8 0x101216800043002018000430000580080500a0102c80802c0040001711602016 = true := by decide +kernel
theorem c8 : R 8 8 0x202e1680202d00005c5a8900080080006e00a00c038040b2004000020840000180500a0102c = true := by decide +kernel
theorem c16 : R 16 8 0x100200c0080700205c038001620180b00100c0b00080700c10c038070020040080010a1680b85a02c0100b = true := by decide +kernel
theorem c24 : R 24 8 0x10020140480100e024038001620000b0050000b002800058000018020580080b80700a0040180102e0004d = true := by decide +kernel
theorem c32 : R 32 3 0x40480900e0240380210a0040180900201c048070060006380901201c0480900e0004d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (appendSafe (cs c24) (cs c32))))
end Cp10u2d6
namespace Cp10u2d5
def R := chunk book p10u2d5 p10u2d6 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d5 i n := chunkSafe Cp10u2d6.safe ok
theorem c0 : R 0 8 0x10060140080301602c0180100600c040f300600c008080b20240002d01200c0480101602842803012008218030060042d0590060081685b00602821 = true := by decide +kernel
theorem c8 : R 8 8 0x100005c0480205a0000b80700e01c0381900e01c038070160040310900200c0080100200c018070060040c80021200c04802086004028090041640080900201c0580301602058 = true := by decide +kernel
theorem c16 : R 16 8 0x1006000160030160040180b01602c0580b01602c05109012024018210120240480900e2286e802002004458080de00c0480208622c0380b01600c1080b01602c050dd0120081680501200821 = true := by decide +kernel
theorem c24 : R 24 8 0x30058010160640580a01202c0580b00600401803016028bb80800c0b40480200e018028000063605800701202405059006004010040b20240102c00a0240580b0160040380b01431c018030000082c = true := by decide +kernel
theorem c32 : R 32 8 0x4008070000643389107a1980a00c1ba1dc1e8b403404805084032014158770162d40501701404405008210050098010160640580a02202c0180100600c0580a29600c018010b403c0300c13600c038020141642d80311600c0580a10803c4580b00200c0580b0160280480b0160288f = true := by decide +kernel
theorem c40 : R 40 8 0x1080100a0140380b01602c050161ba00c0180203c0503701202c07c0280101602c0501100e024050dd00406c048020b216c018d900601c000850b40643582a03a0400100e1600742d80b012024028070160280b80b0160288f = true := by decide +kernel
theorem c48 : R 48 8 0x20240402c04a0242d0430b61a81181000c0944309a04a004008d80b200404801002008118030000840101c1e408c0080b0b41640001b0060082c01916a2401001e00a2184d = true := by decide +kernel
theorem c56 : R 56 8 0x809012024048510120240182f01202404809012024018002ee0040480300601c0080700a0081380300601c0180303058404809012024048090060240480905e0240480700205c0480900a014018030307ec000170120001688b00600c0080300200c0180618e22c0002d0020040280300605c00803002014058030620040180f0020141880100a010f2 = true := by decide +kernel
theorem c64 : R 64 8 0x1010014008080b0014008000860000b0030020040181300200c0080100601c468010004d00180100010c0080100a00c0180100619c0080501600c008030020c40280500a014098030320610880900e01c0080b0060140102700e004001090120240480901202401809012024048090060009a = true := by decide +kernel
theorem c72 : R 72 8 0x8030040340302a0de000068010060540080005a0040180005200400803002000bb02b00c0a4038030160280480501600c0c80b0060640280b016028d10070060140480301201c048030043700380205a0040580300a00c0c8070020006380300a00c0380900200c0c8030120140480300e024018022ee0000b = true := by decide +kernel
theorem c80 : R 80 8 0x100e01c0380703201c0380700e01c0580100c47c0380700e01c0080100201c0303100e00c0381900205407801016004038030007e80780100200c0080100614c0080300c0ac0080026803c0585b00200014085002004298010b60044580700200c0280205e01c0081900602c0003100073c0080100a00c0102f00200c0080501600c008310060040280502601402803032061088010060040080100614c018070060040c80023c0b00580700200037 = true := by decide +kernel
theorem c88 : R 88 8 0x1900e0441503a06a0d0150b003201c038911220401c0320503181d8000720040480b01405c0480500e02c0280b0160140217606c04c0080100c1bc010150040d02c80002a00c008010000dc018010000cc018010004d01a03300202c050110060140380b0060640180501602c0580b016028dc8070000b021 = true := by decide +kernel
theorem c96 : R 96 8 0x20040180900e0040b80700200c16802082014338020860081718d0120240404101202404807006024048510120240380b00a04c028050087380e80301202401805006014748050040ec04802268074058e6070164018031d239c038050b60040180900601c0580207e0240080300600c011cf00200c0480100e0040080300601c048070004781e01b00200c0106f0fa3f41903c06c0b042 = true := by decide +kernel
theorem c104 : R 104 8 0x210040e02103602c07c0280606a0003701e0640b01e80900410c048090120240480900e0040404501200c0980901202403801006008dc80700a0240180102e01c0082d0020440003f014114000302ee0040085300216c0480100e3640380300e0140104300200c0380900e000e7 = true := by decide +kernel
theorem c112 : R 112 8 0x4048010020140c80900200c0c80900201c008050060040080300468c0480901201c048090120202080901202403803002050b08010120840080501200c0480100201c0180223c08c048050160140480500a3a4018001e408c7380608600c0580900601c048010060081f8061e40f401802086020108030000e837 = true := by decide +kernel
theorem c120 : R 120 5 0x10120240380900e01404808088318128090060140280101200c0185300201c0011e04a00401809012168428090020140480301201c0480100a00c008030044d40180501202401807006004048210020040280300410c00807002008dc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c24))) (appendSafe (appendSafe (cs c32) (cs c40)) (appendSafe (cs c48) (cs c56)))) (appendSafe (appendSafe (appendSafe (cs c64) (cs c72)) (appendSafe (cs c80) (cs c88))) (appendSafe (appendSafe (cs c96) (cs c104)) (appendSafe (cs c112) (cs c120)))))
end Cp10u2d5
namespace Cp10u2d4
def R := chunk book p10u2d4 p10u2d5 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d4 i n := chunkSafe Cp10u2d5.safe ok
theorem c0 : R 0 8 0x4038050ee0f43501302002c6a0c700e01c0380301602c008770021ac0001100204406009002350c680300a0040180b01600c018030060140582d01a0f40586701619c0500f0164b0fd80001802c0580301a06c0080d0100240180905e0340480b00e0140080301600c0c803006014058050260340580b018bb40180300616c0882b076044088440083cc018770761a8038111440085885b00602c1683b022044088aa000374000040040040180101a00c0681b01a02c0380501a0040a80300600c0180501a0140680d01a03134 = true := by decide +kernel
theorem c8 : R 8 8 0x80100006c008010020040080100c00c0380300600c0380102a00c0380102a01c0080044e0040080f0020100280100603c008030020040080100200c298010020040080100e01c038010009a401801000014018050360040180300406c018030060142980300600c0180700200c0180300494c008010020042980300614c018190020040080500005c0180f00200c078170040040180003200c0080300a06c0280500603c0032f0020040080100a00c0101700200c0080100200c148010060a40d80301a06c0180106e00c0080500a06c028050060a41430300a02c0580b0160340101200c0540580b01602c0280501604c0280b02473c0280b0160240180d0000440680b01202c028070160140585100a02c098043ca00c0180300a01c018110560f40881001a1b88f = true := by decide +kernel
theorem c16 : R 16 8 0x80100007c00809002004048010120040300b00e00c0180300e0040a80300e0040a80b002001298090020840080401a00c008010060640080100200401801002004048210120040480100e01c02801000a54018010000340280100600c0d80300407c0180300a00c0180901200c0480300e00401803006009348090120840480901202404809006024048080120240480702e0040a8090121442c8a50120241080702e0040a809012034068030060a1ad8030040740180300a00c0180300001c0080300a0040280100600c0780300600c0780244e1f44483203a0445801a13601c0380700e0640380701601c0080105a0041d8010220040880d06a0000c1e500200c0480100601c018010320040182d00612c0183300a0d40192f004058f2 = true := by decide +kernel
theorem c24 : R 24 8 0x85b18627408811092194720b101200c0102300600c0080900600c0101500200c0080100a0040180301e00c0180301e0091e80501602c0580c0400701180b01602c0580b00a0140581300a02c091b901602c008050020140209b006008108030060140080100600401800026004018050160140080300600c0180f00600c0180f0049fc0287d1120c81081003e3885880100203c0080100a004018010060040080002200c0182104200c0080301e05c0680d0060040182f0020540281b00a0141780102e00c0180e70e00c0180b00a0140180f00a00c0280f0060340180502600c0281b0060140780300a028078050060140183100a04c0280502604c0280501e049c3 = true := by decide +kernel
theorem c32 : R 32 8 0x6c0d40180d036034060330120341780d01a03404805042014068030120140280501a0040380d0189fc0003005e0340180d0360040680c05a00c0681b01a034028010060340182900600c0280d00a06c0680d01a034062d7012024178090120241780901200c10809012024048090120240402b0120240480700c0a11e809012024048090120241780901201c0480901200c0280f00c098d18090120240480901202404805012024108090120242c85914a0240480502e00c048090120240380d0120240383700a0140281a65e0240402b01202404809012024068090120240681f01a024048590120240380d0120240383701a034060245560001402700e00c0681b002034060250060340d80d01a26c0580701a0040680303600c0180301a0140680c5560040080100200c0080101e004008010060040000700a02417801002058e7 = true := by decide +kernel
theorem c40 : R 40 8 0x85b00622c0180b0160b41e8110220402a04223c14c4580b0020040580b0160282580b0561dc0686b018144068110180b4060403f4138268010160640580a09602c0180300600c1582d01a0f40686701a19c060490180f91380008c1102180301a06c0080d0181040180d0360340683700a0340082900600c0180300a0340280d0180fc0680d018bb4028050120140180607a0181d80006e0001881026a014008090080d40002f0d42c01e8040720140480d006024060c60740e40480d00e034068030420340281f01a0340480d0020340480d0180cc0080d0520340680c05a0340680d01a1a976 = true := by decide +kernel
theorem c48 : R 48 8 0xd601c0588b0ee1a8328100701a4430f3002000338010001940080300200c0080d01a084018010060640b80301817c0180100606c0080c0a2034068010060097680300200c0106009e19c4883d0cc1701b8a623e0182687707a2d03105a06a2186306100e0140580b0160282582b0ee0345a80c0be0302c80c066034431b80b816c0180d0360340605901a0340380d00a0140080300a0140080501a030248070120311e80300600c2d05209e0441583d0220401804623e0082687707a1a82b81005c11063 = true := by decide +kernel
theorem c56 : R 56 8 0x40280900a0000580a1081bc0480900a024068030102c4048090120240480501202404803012024068090100240480900e030dc801002004008030020040080f002004008020c60002b8050120bc0080102c7903585b186274088100781b4470c60da010348050020140080100a0002a0f30020040080101600401801006004008010060340180100603c0080301607c0180100605c0081501607c0580b01605c0180263201c0380700c1ac008060c014c0086b0020ac000670020401d02b002218e7 = true := by decide +kernel
theorem c64 : R 64 8 0x80100200401801002004008010060000e8050120bc0080102c6340480100200400809002004078010020040080002a0140482f0020040b1cf0020240080100200c0080b0060040080100019c0080101200c021a300a0280980400e0140209b00e16c6189d0220443206f11c31c0080100200c0080900201c0180101a00c008020220040180101a020dc80501600c0280d01a0340380b00a0140080300a014008050160280780901479402805012014018060de01c0480001a01084 = true := by decide +kernel
theorem c72 : R 72 8 0x40480900600c0106f00a004048040f2020420790020240480b0420340680b01202c1080d01a0140d80b0120040080701a030fd8010001dc018010020040080100626c0080604e00c0180300601c0081500601c0081500c8f40080101e004020290060040180100200400803002004000750020040189b00201c0180647a00c00800052014008030060083b8030060140107300600c0289b00601c03803004844008000ea004008020e600c0b8010060040180c04a00c0d80100606c0080301a07c0d07100606c0080302e004068370020340632f0020040080100a00c0181700200c00801052004018290364c40182903600c0681b0060dc008030020141b80100a01176 = true := by decide +kernel
theorem c80 : R 80 8 0x20040080900201c0380100200410809002000418010020040380901a02400803002034038010009a4048080560240480303e024048210120240480905e024018090420240482f01202403801012024030790060083a2d70120240402b01202404809006024048090120240480901202403809010204038060e489c0180101200c0680500e004010830160103e80100e0040380d00600c038030060a108809012024048090a202040809012014048090420240480900a07c018090a20242c80901201c068090b20242880706e0140d80500a069ad8500fe1441785105c1f4178510b21641781b0521442883103e06c0d07039e0241080901202404809012024018090120841007b012024048210120840480304205c048090120240380102e0240480500a00c018286b601c0380700e01c0380500e0040382102c1ec0380706201c038010060bc0080704201c0380b0160040385900a0140d80100e05997 = true := by decide +kernel
theorem c88 : R 88 8 0x10040dc0180501e014008030042440180500a0084680300600c0280300201c0180242023c0080811a0240080504203406033016024068050360340281b0160340482100200c0380d0060340680c5560040008b002004008010020040102f00e00c0180300e0040a80300e0040a88d0020011380100203c0080406200c0080100606c0080100200401801002004000890020040180711a004002690060040003100a0040180303600c0108b00600c0280300421c0180300a0040180300600c01253002000448010020084380300200c08801006030168030020a40181b0020dc0180d03e0684280300203c018130020dc0680d01a034468030520a1ce8010020040080500600c008030360040082900200c1481b0060340d80300200c0083700a0140280503600c148285ae024048090120240480900e024048090120140180f00c1d8bb = true := by decide +kernel
theorem c96 : R 96 8 0x7600c0480304200c0281f00e00c018041320240280300e00c0a8050120040080101023c0088d0060084480300600c018106300ec068090060184b8070120040180300023400087020584018021320084b80300c0e4048010060840280b00824c0480100606c0380901a0084a80900601c04803004aac01803016014020930060bc0280300a19c018170160340281b0060a40280300a06c018290161440581f01600c0581901607c0281b0342140281b00a06c0281b03619a1080300a00c0380300600c028050120040480500606c0480300e0240180239e024048210120240480901202403809012024108090420240182102e024048510120240380101202403805006024102ec1220201a80900200c0180301031c028050100dc0008f01202058 = true := by decide +kernel
theorem c104 : R 104 8 0x20040080100201401802146004018010020a40080305206c5680301a06c0180106e00c0080500a06c028050060a4142ed00e01c0381500e01c038010020040380702a0dc3c80700e05c1b80700601c1b801062054018070520041b8290020340080702e00c0135b0060085009f00a05c018050042740280301826c0180502e00c0d80503600c0d80503607c028030520140603f00a00c0281b0360140281a6e200404802122000458c21360081e8030060084c80300600c0380900602403809006008bb03d00425c0280500a01c0480900a01c0480701201402161002024008070020040d809002004108010020040380901a0240080701200c0080100089c0080100200401803006004018010002540080500206c0180f00200c07817006034018010060040280100a00c0180f0060398c = true := by decide +kernel
theorem c112 : R 112 8 0x80009e00401815006000608010060085e801006244018910060f4088330042d40109c44c2fc030bd00e00c0580a09600c0580303202c0181900602c1582d01a044060bb0182cc068350182693f8030042e05b8050042d40280300a03c0180c16600c0281b00606c0280f03e00c0280c092014018050060a40281b00a0140d81b00a06c0d371002000588010020040080100200c0a04500e00c0180300e0040a80300e0040a0a10020011e80100203c0080408e0040180f00200c00801002004008030a6004008001560040080302a0184f801000a540180100011c01805036004018030042c4018030060142980215200c0180502e0040180213a00c0180252a0040080100214c018030a600c0c80100029c0080500028c0180f026008218030002bc018010060140d80e15a0140280301e001978010002ac008010042a4010a700200c008030181040180106e0a40181b00200c0681f0342940180106e03c3c8030260040680c136034068030520a1d9 = true := by decide +kernel
theorem c120 : R 120 8 0x530020040080100200c298030060185f80302200c158021960441a802112008552100a602c2d8010002f41582b0203240808615047c008010a60042d80911601c0080900a008678070020640080b00034c0080305a00c0880218e0441a8021a2008532d70020040280300433c00803002014058030020c40180100a0140980500a0ac1681a19a07c3381a10a068522ab006008658041920106380300a00c0280300a030288050060a42c8050061640281b06e034060bb01a034068590060a40281b00a04c02805024e1c00803012004018070060040c8010060b40184b0060cc02835004314010a23c8300268070020041683d0643085c8341404240180209e0185f8110560f4080b706827884 = true := by decide +kernel
theorem c128 : R 128 8 0x20102e80500e0186d80016e000638020ba0240280500600c010dd00a014018021b200c028030042d4038090047906d0d900601c0680c0b20140080b01e004068050360140080b01e0340480d01a0340680d0182cc0380900200c068285da00c010d700600c0280300600c0005700200c020c300a0040180301e00c0180301e009130c10fa224190d7020228580b100e01c0380703201c0380701601c0080105a0047d8010220040880d06a000571fb00e01c038070020040080700c34c0380300e0640080b00201c0180301e0b40783d0220cc0d0d501c2b14a8010020040085300600c2980300226c0180f0620006880100a0006280301e04c010550060040180102a0140280505e0040b803006039ad = true := by decide +kernel
theorem c136 : R 136 8 0x4018050120240180700600c0180505601400801002024108010060086280100e00401227012024108090120240480901201c008090120840482101200c108130120240480900e0bc008090b202402809006021760e300018c0080300e010618050083706087d1fa0c8710dc122238588060c2004030bf0220a8700db06823c1c1080c2004000bd122244080de1b02341c0f21c200c000df00200c0482101a0302f80901601c0680301e00c0680b0020540280d01a0340580d0182ec052aa1ba0002d80300600c008001720006e = true := by decide +kernel
theorem c144 : R 144 8 0x2004008010420007980b00200c008030020041080105200c0680300200c0780100606c0581f00606c008210020541080b03e02c0580b03e00c0139d00e01c0380306201c0380106201c0380700e00c0080100200415801056000778010ce0083f80114c9fc0180500e01c0180100200c0c80100a00c010cf00200c0282d0083b40586700824c020f100a29934801042000778010020140080300200c0c801056004108010520140f80303600c0d80104200c0680300200c0c80106e0140d80500a06c0281b0060a4018187be084100ed0420bc108161d60bc2c82f04205c1485819a1640f81f0360b8e780100019c0280104200c0080301e04c008010083a4008030260040180101e0087080300200c1780100832c0280500200c013190020040006701a0040180100600400801002000738030020040480100c37c018061920191e8050083a0738010020283280900600c0280f00a01c0180d0083940480300a010638010060140280500205955 = true := by decide +kernel
theorem c152 : R 152 8 0x40480901202404809012024038030103e40480905e0240281f0120240480901201c0180905e0b86a80900a014028085da00836809006014018021ee00c0180300a0840080900600c2980100e000e706d012014030f500a0140280b0420040280100a084028050a60040380039c1ac0380500200c018030a6004028110083a408835008264020f700a0e0e706b00616c3e8101ce0404b0f511c3740080b00e01401819002004000d30060b401811004394060f9004254018383ca00c010f70043d40480900601834801002014078010160107880300201407801002024108010060086880100e004012ed00e01c0380700601c0080700e01c018010020040082b0020ac000f3002044010810020e11e = true := by decide +kernel
theorem c160 : R 160 8 0x100201c008090020240380100201c0180701447c050210080740280410a0240180003e028378020de00c0180905e00c0180900600c0380901201c04803004630378030120140280900a0140380901201c0480701201402177002024008070020040d809002024108010020040380901a0240080701200c0080100089c018050060240180901200c0180500a0240080900a00c0d80900601c048030047ec0080100200c008010020040080100438c000d700a02417801002058dc = true := by decide +kernel
theorem c168 : R 168 4 0x20240080100202400801002004008000460140482f0020040b18d00200404809002014048030120040380900200402803002004008001e6004011fb0020040d80901200400805052024008030520240080700200402803002004008001de0040125300202400809042004028090060240080100e004000eb002008c6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (appendSafe (cs c24) (cs c32)))) (appendSafe (appendSafe (cs c40) (appendSafe (cs c48) (cs c56))) (appendSafe (cs c64) (appendSafe (cs c72) (cs c80))))) (appendSafe (appendSafe (appendSafe (cs c88) (cs c96)) (appendSafe (cs c104) (appendSafe (cs c112) (cs c120)))) (appendSafe (appendSafe (cs c128) (appendSafe (cs c136) (cs c144))) (appendSafe (cs c152) (appendSafe (cs c160) (cs c168))))))
end Cp10u2d4
namespace Cp10u2d3
def R := chunk book p10u2d3 p10u2d4 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d3 i n := chunkSafe Cp10u2d4.safe ok
theorem c0 : R 0 8 0x8010020040080500600810801006004008010060a40080301a06c0180106e00c0080500a06c028050560b41284b04a0cc0e83504a1141201670e03c0701e03a0480d81203203c0980f04e09c0e82602e04c2780f02610c3082400204c0786904a03c0e8190fe0740e81309e1399780500604c0080500a04c0080500a04c0080b00a02c0280b0a602c0201000e0140280b02202c1584b07602c0880b02202c2280b0dcd140280b01602c0580201c0140580300a02c0280b0160343b84b0760343580c02a0340880d1460346a27f0020140585301602c058090060040580301400c0180b01607c0280100600c0280b00a02c0580d05a12c1d80d0220340880d0220345580d150e1c0280b0160040180d00c0340680b00602c0280b00a02c068770460ec0686b01804c0681101a28c068d452a0000800f01600c0681b0020340300d00601c0b80d00e0140580106201400803006014058050160300580d0160ac1682307a08c0882302208c0882201208c373f5000018020030060040680301a06c0680501a0040a80500200c0180501a0140680d0560b41183b0460441181104604411845044001a2 = true := by decide +kernel
theorem c8 : R 8 8 0x8030020000880300a06c008050020081a80300600c0281300a01c0380300e0040180301e00c018050560141580507a04419805022010158050dce740380702a01c0380700e00c0380100e01c0300d0020040a81500201c038070620dc308010020c40784100201c0a80d01a0040380305200c0782d01e044070330220d41202901e1ba3c80300602c0280502e00c0280301e0140180d0060140b80300a04c0180503600c028030620140500b00a00c0281300a05c0281300a07c1681d07a0441981e06207c1a81f1511340780e05c0b40902b02603c0984301e0981482703a09c4f81309e03c3d8130861841200902603c1280f0f20740c81d03a23409813086139b8801000094008010020040000500e00c0180300e0040a80300e0040a8070060b40183b0060cc010270220d4018450040798180100203c0080400e0040180f00200c00801002004008030a600c0080100201c0380302200c1580307600c0881106a00c22802038d140180100001c0180503600402801004094018030060142980500600c00803006014158050560141d8110660140880508a0100d32f002004008010a600c018530060044d8010020140002100603c0080200600c00023006004018050360140280300603c0982d0260ec088330220d4098ab024061fa = true := by decide +kernel
theorem c16 : R 16 8 0x401803016014028170060140780300a00c0580300a06c018050060a40281b0060140581f00a02c0280300a0140b80500a07c1681d2360441981f23207c0881f15102c0180300600c098050160140d80300a00c0281b00603c018030da0bc1180300a0940c0330060141280300a06c2880501804c02803052014018050360fc068030520340180d03e164528030520140981b086014098050260140959701602c0180300600c0382d0760c81c8110221143714b00a0140180500a16c038110560ec088110221143714b0b60140180300a04c0480100a014028030160340280300a014098050020140582d0160ec08833016044058110162ac058a8632004008010060240080100200c0780100200c078010020140080100408401807006004148010060b40184b00632c0183300a0d4018ab0062a1c38010000d4008070020040380100c03c0380300600c0380102a00c0380102a02c008010060b40183d0060cc010370220d40102f0061b9ad807002054008040220040180f00200c008010020040080303200c0080702a01c0080700e014008010060440182b0060f4018110220d40102d0061b9d9 = true := by decide +kernel
theorem c24 : R 24 8 0x40380702e01c0380502e01c0380102e01c0380700c0fc0080700e0180380102200415801076004088010221142480112cc0c0380700e01c0380702e01c038010060040480600a0043b80107600435800082004088a31a20044b27e07e0140280101a0000182d076044088110921944b14b00600c0180302606c0280a0760140d80300a00c0281b03a00c010390060101b80300809c0180407a00c07805018054028030520140180503607c068030520340180d03e00c0c80502606c218050260140981b0860140956b00600c0580500a00c0280f0060140180b0060140180503600c0281b0060140580501607c0280300a0140980500a0140280f03e0b40e83b0220cc0f81103e2ac0f86e8420040580300600c058030060140980500200c0287d00a12c0284b01a0cc0281100a2c4028e24a60140580b0140d01280b01600c0280b00a02c0580d0fa2246f80d0660301d80d0220345880d1c49a40380700e0540380702e01c0080500201c0382900e01c0b80701a01c0002300e0040581f00201c0a8010160040780701601c1482d0960ec14811052044268350522a210 = true := by decide +kernel
theorem c32 : R 32 8 0x100e01c0380700e01c0381700e01c00803002020340610021dc0083d0021ac000790020402a0490022194a0770081bc028050020340080c0be0b41e811022040290750706340380700e01c0380700a01c0080700e0540380700e0dc1b86100a00c0780100e01c0380101a0040380100a06c0080700a06c0282b05a0983982702209c0881c08e09c1c43700e0183880700e01c0306f00e0040380d01a0540080700e01c1b80101a0040380101819c008070181740682b0ee09c358260da09c0805008a09c433b20d41a40180d0360340606700e0340b80d00e0140a80d00a0140380500a0140680d01816c1582d0460f41186704619c1106504413c118a66e2000310600be00c0681b0020340605d0060340d80501a0041480500200c0180501a0140680c0b60341582d0460f41181104604411811044134110587660082b0540a60241180700a08c0e803046088288050460741182304609c1180b03a08c0182501600c1180503a08c0282500a0140480b03a08c0580104602c0e8090460882780104609c118230441341182304608c085550120240482f01012c040490120240480901208c048090da1b0238090420243686c08a0240480905e1b4608090da0241186d07e0242880904208c0e82304a024288510121b4048070460740480900e0fc1182304410aaa = true := by decide +kernel
theorem c40 : R 40 8 0x1002004008001160040080d00200c00803052004008010420040080f0460984206d00200c138010060a40b80d01a00c0080303205c0180d0060040181904a10c0080c0260340681f00200c138029a20140280700a01c0208701601c0201000e0441583d022044220810706e402801002028070050ee0f4350890222883f88626821c0380700a004068050020180182d07a044088110c81f41c18d00e01c0380100e01c0380100e0140080701a01c0000d00e034008770021ac00085002044008a30441ec008865820140580300a0340380d01a01c028150160140280700a0140280b01602c0500b01a0b41183d01a19c0686701820c0691d01a299978021001f83e80901a01c0282303a00c118080f60141181d0460240482301a01c1180b03a08c0180f01600c1180503a0340281b00a0140480b03a08c0580101a02c0f8090460041182701a08c110090460040382301a08c2658100e01c0b80700e0140b80700e0040b80700e01c0307700201c0307100e018350630020440082b0020f4008110020402b04b0020e1a2 = true := by decide +kernel
theorem c48 : R 48 8 0x40103f00e00c01803006004018030a60040281100a274028110220d40284900a1940291e4780fc0380500a0140080100a014298010161f4058890220cc05811016124058650163911380100e0040380100206c038010020040380d0060040080100600c0080004600c1680307600c0880302208c1a80309200c4b3190060140380700600c038050020040080500606c018020420040180505a0142580506602c1a805092014328051e4b5c008010020040c8290020041480d00200c0080305209400801002004070880f2004010410020084680101a034018010060a40d80301a00c008030320040601501a0340f85914a00401819052184014e701602c0380b01421c0503f00202c058530020346188913a0340880d0220342480d0ca03447253002084008010020040080b00200c008030320040b8010020840080104209c058270981cc0080304e0041080305205c008010060140180100603c0081700602c0180100603c0b80102a02c0e80b016074058130060640180eb0201c0380700e01c03807016004038060e201c038050021ac0082b0020ec0008b002044058d10022193f = true := by decide +kernel
theorem c56 : R 56 8 0x100604c018030060140280505200c018210260085480301600c0e80502600c0281303201409803042014118050060140180502e0085780b00602c0580506202c0e8050260140980502e0140981309d39c1082015a0841086c1560bc100a90420bc3604505e0840b0a104e0bc368d614c2941782102e1841386d0420f84d8250482498c8210420841085105e0bc1081d0420844f82105e27c1082513e48c1786d1820bc1081704e1441083103a094120905ae01c0380700e01c0380700e0140380102e01c1081614601c0b81614201c0380702e01c0b80700a05c0c80102e0643080704201c038070a201c0181905e01c0380b0160040b8070da0140282500205c0382f02e1ea9f8050082784e80b0320141780b00a02c0280b00a0884d805016074268d70160140e80b03a0140581d09a02c1080504a02c1180b00a02c0280b0a202c0c80b01602c1383f0160740581c91e03c0709812e0484a8130c203c0980f04c24c1381d04c2440984f0ba484098430c2090218250fe03c1280f03a1fc0c81d038c64008010020040780f0020004780500200c0080301e04c008010020040780501e0040180f0020540080008200c0180300200c0781300600c018010060640081500809c028050260bc3d80102e00c0780f08200c0753f00e01c0380700e01c0380100a004040250021f4008890020cc0008f002044588e10023911e = true := by decide +kernel
theorem c64 : R 64 8 0x1006008678030060106680419600c108050060140880302a0141105100a0bc018270483140280300a03c0e82b00609c0282309a0706480505e00c1381309e0140180501e07c2180304e08c3682217a08c0182304e08c4680504a0905a80504a0141280504a0940867300600c01803016014020c70060840280300a074018150060940180504a00c0282503a4940282303a0141780304e0140180501e00c1380b0a202c0e80b00602c0c80b03a014128241660141280504a014128250214fc0080100203c00821002004018030060040180102e0040782709e0041080104e0986280100a0041380304e0040182902e0142880104a00c138511820040780303205c018230060fc008030320040c8050020140280304e00c1359700a010610c1016064028210160105f80b00a02c0282217a0140581900a0840e89f0160740281d0160740280b03a1340582100a0940582209e02c0280b00a02c0e82f0f602c0c80b0260c40581d01602c0980b03a02c0e80b03965c0780e1742e4090b702603c0981101e0985a82703a0985981309e1741204d02609c1280f0d20740e81d03a2340984f09cc0c04809012084108090102c4048090060240482101202410809042024048210120840480304205c04808092024048070020241780905e024178091360846780702e0041880f0820240480613e00c010989fa024108210f6024108090a20202580905e0241080303a02410809042024048210420240480905e024018090420241082015a02404809042024108090060840b809012024048070020240480613a00c01096a260241780904202410808096024288090420140e80905e024178090102c40480905e0bc048510120140482f0102ac048090120bc0482f012014178310120240480900e00c0480900e05c0280500825273 = true := by decide +kernel
theorem c72 : R 72 8 0x200400801002014018021ea004018010020a40080301a06c0180106e00c0080500a06c028050560b41284b04a0cc0e8350482cc120de6b601c0380702a01c038070020040080700e0541b87900e01c0b83700e00c0383700601c1480101a0042c80700600c1582d04e3ec1381104e0cc1283504c371ef8030043c87880502e00c028021de0140180c1da00c0281700606c0281b00606c028030520140605b00a00c0281b00a0ac1681d07a0441981c1d60741a81c1b4fd40780e1d039c090e502438c0781301e0987082703a0986f81309e174598240b204c130dd04a03c0e81c1b60740e81309e1398c8030043640180900601c0180300600c0180300a0382a8090020040080500a0240282f00200c0780500200c0780100a03c0080301e0206180111a00c010bb00600c018030211340180302600c0505700601409809006084028030060140e8070060540180300600c020d7012014018070060540180219e00c0180300a03c04801002004040c10022340180217200c01803006042688050060082b8050160740480304202c0180500a0740380502e0106c80500a014050d501202c0280700a0586680500a0140581901200c00803012014020bf0020140780500a0105b80500a014028109ce00c0180300435c028041aa0140180503600c0a80219600c0580218e0140980300a04c188040a6014178021a6014018050060141780b03a0486880b00602c0580505e0140980302a0840281300a04a73 = true := by decide +kernel
theorem c80 : R 80 8 0x8020d600c0280f0020140280223200c028050084540180300600c010ef00a2440289100a0f408833008434020bf00a0e1811170020188a8070020140a80d01819c0280701a0140d80d00a06c0280d0020540080301a0340680c1da0ac168230220888982221608c1a82217a08c1c3c900a0108810f0160108680b00a02c0280b0260140a8222160140581d00a0740581d00a02c0984d0860140a80b044194058050160140580f00a0940585103a02c0581d01602c0e81d0160740e0eb01602c1885101603c0581303a13ad680100041c008010020040006100e00c0180300e0040a80300e0040a0f30060b40183d0060cc011090220d4010bb0043a18180100203c008040c60040180f00200c00801002004008030a600c008001fe004030f10060440182b0060f4018110220d4010b9004399ad8030020003180300a06c008050020088380300600c028530083f4018010060087780300a0ac0282b00a0f40883300a044020b7008391ad8010020040085300600c2980300226c000fb002014000f500417c0180020a00c0080300a06c0710300a0140180301e04c1681307a0441981106a048808121c4fd4008001fe004008021fa0087d8010060040180c0ba00c0083705200c008290060340f81a1f200c0083701e1e40180101e034060ed01a0341582d04a044120f70220d4120b50483823c = true := by decide +kernel
theorem c88 : R 88 8 0x200c011390044dc038060de004008010060540580425600c0080100606c0080d0044d4018021f60040180505a014088042420441a80419601099805070f240380700e01c0383100c4c40280700201c0381500e0140181b00201c0383100e0dc0080d00201c0082900a06c0082900e0c40281b00a0ac1682625e09c088270220705382707118c1812d0620589581703205c188370360a41481703207c0c8310343e40d82b0584a0938810cc3205288114caac0780e24a0989112101e04c0781301e0641306d0260908e81301e04c2787f04844c1280f04a304078690383dc0e81d0321840981268a00c0280700e00c018050020040080500606c018021ea0040180505a0142580506602c1a80418e0108f805070b040380702a01c0380700e0040380100e01c038150020540380700e0c40080100201c0080500201c0182900e03c1680f2560388e8192520906280f24cec88c8060d201c0080300600c030f305a0f41911a2220d06183831a014028060d60008b80700c3c40882b07a040878341820e0bb = true := by decide +kernel
theorem c96 : R 96 8 0x40380700e01c0380700e01c008050020208c1070021f4008890020cc001410020406c0b1002239348020ee01c0180227200c0180100600c018530020140880513a0140881106a0106b80427a0141c2680ee0189b80500a0040280100a0140285300202c3e80b1120441980b0220286a80a27602c4725300201c008070020040d8070020040a80100201c0680300200400803006004001050060b40183d006044018110460d4010d30060e1a28010020040080300600c008030020009a80100a0040d80301e0040180d0060040180100a0140280100603c0710300604c1681307a0441981c27e04868813070fd4018030060089e8050084ec028030421440280300a04c1b80226600c0580223e0140980300a04c0f8430081d40280300a00c0280f00603c0580b01600c058190a21ec0181900a04c0910100a0140781700a03c02812aaa01c0307100601c0a80100e01c0a80700e01c0113900e0040780700e01c0b8010020040380022e004038021fe00c0781101e0ac071250220d0670ad01e0e1ef80700e0183880700e0340380100e01c0380700e0189b80100e01c038062620088a0fd0020ac0082b00204400123002040660ab0020e1ad = true := by decide +kernel
theorem c104 : R 104 8 0x40280501a02c0580502602c0280b00a02c0980502a08c0280b03e0140581d00a02c0e80501604c028150160304180b00a02c0280b01e0141480b0a207c0580b03e02c0581f03e02c0f81e06202c0580f0160c42880b01e02c0981f08570c0180229600c0480300e0240180300600c0480900600c0307f0120040080100a0140480505e0040180f00a0040180f0020140780100603c048010020340180205e00c0080700600c0182894a00c018130060284080300a04c048030420140180300a06c0380302a00c01803006010a480900a00c0380302a00c0482f00600c0480900600c0380900200400809002004058030040b40180100e00c018030314a4028030042040280b03a0240182101600c0280503a01c0281700852c0280500a028a38090160140380502e024028050120240280500e024018010060240280100a03c028050080ac0280100e0140280502544c01803006008a480500851c0280300a06c018150060bc0180b00450c028130060841780502600c028130620103e80505e008a28050060140180505e02c0e80b00602c0580505e0140980502e00c0a82100a04c02812aaa0240482f012024048090120bc04821012024028090120203d80905e0241080901201c1880301e024048590da35c0482f0120841780901201c1880301e02436809042024048230460241782e0520241780505e05c028050496040180300600c0580500850c0182100a00c028030060bc0180504a00c1082f00a0940180504a0740282303a0141780304e0140180500602c2880b03a02c0180b03202c0282505e27c0282500a03c0b80504a0141253f0020040080101e03c008002820140080300200c0781300203c0080100203c0180f00200c0780102a0040007900600c0180100603c0980223600c008030320040a8042120140281305e1ec0081700603c0784100603aaa = true := by decide +kernel
theorem c112 : R 112 8 0x101616c0889d022044088490ca0e06e8050085340280100a0040280b0020140080100a0140108900600c0180300a02c018030060340580300a0101b80500a0140980500205c0280404e014028050260140081700a0140980491e0040080a0680943e889064534088b02962388f80210e01c0180702e00c018070060040180300200c0185300a0440289d00a0440883500a1940214900a0e15508700e01c0280500e0140080100a0140280100a0142980b0fa02c4481106602c0880b0ca028a380b11ca540080700201c0080103601c0080702a0040080701a00c0080100200c0180100008c0182d0060f401811006044118350045140183868a004008190020040081900203c0580100600401801002000428030260040780300a0bc3680300200c0c83f0060940080f04608c018010060bc0081700606409033002064018130020c40c8610160740580b0a2004188030056040180500e01c0180700e00c028010020040280303600c0180100600c0102100a0b40284b00a0cc0583500a1940214300a0e18c = true := by decide +kernel
theorem c120 : R 120 8 0x80700e01c0380702a01c0380700601c0080700e01c038070060040380626201c0080105600415801076000aa80102200c24801070d140080100200400859000554058010060040181900205c0080100209c0082101609c1312f00200c138010060a400815002084008270060140180100603c0081700609405859006094008210020541080b03a02c0581f01604c0181900603aec80700e0a40380700e01c0183700e01c0083700e01c0380700e00c0080700c4b4038010020ac0082b0020ec0015300219c018f9002299ad8010020042c8002a60040080500200c0080303e0041580104e00410801002014138262520040182700200c1380102e0041080104e0140e8030b200c1280104200c0180300200c0c80107e0141280500a0940282500609c01818b2e084108210421641082f0420d8a88210421b44f89e24e0841789f0420941082f0b20bc1081704e1646b85903a1641282e606004008210020004580500200c0080301e04c0080f0020040080503e0040181300200c0780101e0040080501e0609280100603c0080301e144018030060040182f0020140980500a004018029760040014f00200400800116034008030020040182900e0040a8010020040080101a00c0080700205c04809002000918010020240080100e0040180f00e02c028070020021b801002004008010020a4008030020040080100201c00801002004148010060040380300600c00801006064038010280e4058090a201c00801062001d9 = true := by decide +kernel
theorem c128 : R 128 3 0x4008210020040080f01e0040015700a0040180100603c008150020bc0080100203c0280f00200c078010020004680300600c0080301e0040a80300600c008030320040a80407a0140281305e1ec0081700603c0784100603ac0801002004008190520340080300200c14825002004008002985040080211e0040115700200400829006034018010060a40d80301a00c008030320040603b01a0340f85914a00401819052184014d100e01c0380700e01c0b80700e01c0380b0020b40083b0020440014f002044068490020e11e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c24))) (appendSafe (appendSafe (cs c32) (cs c40)) (appendSafe (cs c48) (cs c56)))) (appendSafe (appendSafe (appendSafe (cs c64) (cs c72)) (appendSafe (cs c80) (cs c88))) (appendSafe (appendSafe (cs c96) (cs c104)) (appendSafe (cs c112) (appendSafe (cs c120) (cs c128))))))
end Cp10u2d3
namespace Cp10u2d2
def R := chunk book p10u2d2 p10u2d3 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d2 i n := chunkSafe Cp10u2d3.safe ok
theorem c0 : R 0 8 0x4018250060640582900802c0281303c0dc0180f00a07c0180f0040d40180a066014028130260140981f15a00c0281f00602c018050060100f80300804c018050160140181900a00c028050260140281f05607c1584b0760441981f02207c2281f0dd86c0780f052064568130262b40980f19e0a40c02604a04c2180f0240440781a00e04c1403102603c0981e05e07c0c81302610c2e82d0960ec088330220d42e8ab0ba2a210801002004008190020a40080f00602c0182900200c0080103203c1180100609c0b01d00200c13801006030028030020dc0180100604c0681f04a174018130020dc0787900604c0080f01a0041b80d0020941685f0760940882405a0441a82508a0943763100a010150290160140581300a04c0502700a02c0282300a0141381d0160740280b03a0140582301604c1184d0160141280b00a02c0581d01602c0581d0160740c861016074058190560b42a83b0220cc2a8110aa0442a8450aa1bad680101e0040c8010020040080500600812801006004008290020640182702610c0080f00609c0984300203c0080100a09c0e80304e0943480100609c1200f00200c118250060041f8030020140282500a0141582d0be12c2f8cb0be0cc3a8350be1142f86ec8e03c070220420480f81308603c0980f04c0741381d04e1a40984f01e1041200302609c4981301e0740e01b03a0640984f02610c1582d08e0f4088330220d42301908e1ba1b80f01c0580a8120260480880f02603c1382703a0980781309e03c1200102603c3481304e0740c87f03a0741582d08e0ec088330220d42384508c031d980d0160340780a0160300480b01a02c060070160340582304a02c0c80c00a02c1182304a0880180b0440040580d03e0342680f0f20340f80d01e0340d81b01a07c0684d01a07c0680d01a1340680d0560b42583b10604441811106044418451061bb0d = true := by decide +kernel
theorem c8 : R 8 8 0x40383100e01c0b80702e01c0380700e0140380100e01c0383100e01c0b83f00a0fc0e04b00e0041f80706201c0a80706e01c1880707e0fc3f80503a00c0780103201c0a80700e0040180100e0040280100e014128050560b42b83b0ac18c2b8110ae0443a8490ae0e34480700e01c0306100e0dc0380700e0340380100e01c0381500e01c0b82307c158248070020fc0380d01a0040380706201c1f80103e0340082700e0040680100e0300280d0561dc2b83b0ae1ac2b05f0ae044518d10ae21ab58020b81682c80701a01c0282303a00c118060ae0141181d00e01c118230160741180301e08c0581d01a00c1480b006014028010160741180101607c0680b00208c0080d0441541182200608c118220020341582d15e0f45781115e0445781115e1145705315e0e33980700e01c0b8060a20182780700e0182680700201c0383f07c12c0381500e0fc1f04900e01c0381707e1fc0083f00e08c0e82304a0040c80702a01c188310020741180104e01c0082208e0040382208a08c1582d0ae0f42b8110ae0442b8100841042b838c8e01c0380702e0181f80607a01c0380607601c0080700e0fc0381500e0fc0380700e05c1f87f0460fc0382303a08c0780103201c0a8070620c40081d0460041380700208c00807062088008230560b42b83b0ae0442b8110ae044228490ae25af780101e03c0080105200c0103500603c008030020040080500200c0780100603c008010520040c80302600c0980301e04c2180101e00c0980101e00c068030020540180100a0040b80500204c1681309604c258250660441a81308a04c375d90020040081905200c050330060a400803002004008010520040702b0020081180100405c008030180240180106e00c008030260340d8030260041b80f0f200c0980106e03c3c80d0020dc0680104a0b42583b04a0cc120390220d41284504a1bb0280101e0040c80b03e0100580303204c2180101e00c0980101e004148010020641480300a00c0c81b15a0040181b0020040c800052004010210020080a80100602c0180106200c0080b0020c4058010360440d82b0960ec0d8110220d40d8450361bb0d = true := by decide +kernel
theorem c16 : R 16 8 0x100e01c0381502a01c0307100601c0080700e01c0381500e0540380702a00c0a80700e0181e8010020040380702e01c0b80101e0041880f08200407807136054678010020040380202e00c0782d01e0ec0783301c1cc0883508a12407896bb201c0a81508201c0a8070620181f80302601c0a80101e01c0a80702a01c0381502a01c038020de01c0080f00e01c0a80700e01c0a80302a01c0380700200400807002004008070040540180f02203c1580f07603c0881106a1142480f12d7640381700e0540381500c0fc0281d00e0540081900e0540381700e0183880700e05c0b8040da01c0081900e01c0380700e05c0281700e01c038010060040380100a004038040260140c82b0320ac0c83b0220cc0c81108a1240c896b5a00c018030041bc028040da00c0a81700a00c018030160083480502600c028130060540203b00a00c0280f0041ac0280301600c0280f0160740580300a04c0901100a0140780502607c1681f0760441981106a07c2481f0ca07c4b5ad02a0540a8150620583481501e0540a81504a1a40a81707e1fc0782701e0540c81d0320541200f04a0ac1686309618c1987106a114248631e4e1c0383102e184038150160c40f86100e054008310321840381500e0dc038070620dc0380700e028328070020a4038060c201c038060b81440380007e01c0380700202c0080700202c0080701402c058290220a41584b0760a4088290221142482907186c0380700e01c1883700e01c1b80d00e0040380700e01c1b80700e01c0b05a09e01c0003d00e0340680100e01c188070020640681b0020640385900203400807018024068270ee12c1d8270d60983382702228c6882710d5ac0180b0181940680d01a01c038050060340205901a0181d80d01607c0180100a03c0680d09a02c0180500a02c0080b0320340580101a034060070020341182d0960ec1181104604411811046124118650460e294 = true := by decide +kernel
theorem c24 : R 24 8 0x80300600c010cd00a0106580302a0c4028030042fc0180b0042dc0281300601026805006014078021920140180b0160140780b03a0486380b006014098121460140280f00a04c0f82d03e0f4088330220d40f09103c3140f838b2e0540a0c302a0541f0c017e0540781502e0f82480f04c2d40781502e0fc490bc17603c1384f01e054130ad04e054120a104a0ac168630221885c8110682383e8630710840a81502a0541881616e0540781502a1a40a80f0d20540b83f0fe03c1380f02a0640e81902a0904f8250560b43184b0c60cc388341181ec3183873a0040080101e0040a80100200c0180300205c0180100203c1384f0020540082704c2d40080500209c018270020141880104a00c138190fe0040780304600c0c83f0061b40080500a0140080304e0984e8030560b42f83d0be0442f8330ea0d42f08b0be0e3238050082c85880b0320140a80b0082bc05805016014110ad00a02c0c80502a0743480b03a0140e80b03a0140581500a0940582208e02c0280b00a02c0e80f08202c0c80b0260740581d01602c0e81c13602c1582d0aa0f4088330a82ac2a8350a82242a838c8e03c070a814e0485281214603c0980f04c2841381d04c27c120450260984e81304e0740e09b03a0741582d08e0f4088330220d42308708c261c38130242584a81e126078488130f607c0981f02204c2085e11e17c2a85e11a07c2381303e11c4a8c50e810c0f8470bc22c0f8130ea0ac098630aa2fc2a0890aa06c2a8710aa2340f84708c21c0f84703e11c0f84708e042b587b0f4210418be1022943d07f0f63483e8d317e3483d8a51ea1ec238f51de370208dd0f41e4318bf2262603b84708c1d181 = true := by decide +kernel
theorem c32 : R 32 8 0x4018030060087480500839c0280302a05c0280300605c0180b004384028130060540b80502600c0205900a03c010e500a00c0280300a03c0581d01602c0580300a04c028130261040280f00a04c028130240440281f05a07c1e8110660441a81f0ca0786b81f0719cc0380702e01c0380700e01c0b80702a0140380100e01c0305700203c0381500200c0781700201c0380706e0fc4980101e01c0a81700200c148130860040380104e01c0a8230460040380102e0380e80702e014128050320b40c81103038c088350321143a0d50320e34480300600c0180b00a0107080302a0140180500600c0b80300a0940181502e0141280300a08c0e80501e00c138050060140180b03202c0e80b03202c0580300a0940786900a0940282504803c0282b05a1d4258750661541a87508a1d0698750718140280501a02c0581900a0540580502602c0280b00a08c0280b0320140a80b03e0140581d00a02c0e805016054028290160302a80b00a02c0280b03e04c2080b03202c0f80f08202c0c80b02607c0580b03e02c0581f03c06c0584d05a1541e8110661306f84d06a1348a84d071b2c098121b836c0f0d903c35c0987b03e04c0f85d0261042f0d50be1542f0d303e11c0987b14a07c2381303e174498740a607c238130c607c0987505604c2785517e06c388550361543885511a07c2384603207c2381f0861840f84703e174238c4c0a01c0380702a0540380619e00c0380100e01c0a80700e0540381500e01c0a80102a01c0380609e0040080100e01c0b80702e0040780106203c2080101e01c4d81519e0005980100e0085480301e0b40783d01e0cc070d10220d04b08501e0e2f780702a0542080702a01c188060a200c0980702a0040780702a01c0a80700e0540a80700e0086680700203c0380702a0506180700e01c0a80102a01c03807002004008070002c40080700429c0180f02203c1580f07a03c088110682504180f0718140381700e0540381500c1440281d00e0540081900e0540381700e0186780700e05c0b80419601c0081900e0186080700e01c0b80102e01c0380700200c008070020105780100e010528050320ac0c82b0320f408833032040490810320e2ec = true := by decide +kernel
theorem c40 : R 40 8 0x80f01e03c070f50ac3cc0e80f02603c0984f01e1040780f1a61ec2b80f0ea188710b901e04c3180f02613c308190ac17c0982502603c0986317a17c1285f01e17c408dd1ee03c3981c05a0740e85d0321740986302610ab580700e01c0380700e0dc0380700e01c0380700e01c0380706e01c0380700e05c0380702e004058050260040480705e0040080100c0ac0082d0020ec008330003c400811002044228490020e25d80700e0c40380700e0c40380700e0c40380706202c0380100e01c0380700e0187780100e01c0380700e01c03801002004030290020440082b0020ec008110020440081108a1240083891c3bc0580500a02c0f80700e00c0580b01601c0580501a0041180101602c0180100a03c0580b03e02c0180b01409c0080b01a0b40683b0220cc0681101a0440684901a194068388c600c0180300a01c0380300600c0281300600c0281300e00c0a80300a04c0180301600c020e100601c018040d2014008010020140182500600812801006014168050960146580506602c1a805092014328050714a4018021d600c0380300e01c0180300601c038020b6004008010020140280100a03c0080301e0040280f00200c0780500200c078010020040680300408c0180300405c0180505a0141e8050660107681106a014228041ba0141c59700600c098030141740180502601c01815006014098070060540280300600c018030083a40380300a06c0380500601c0b80300e01c01801002004008010020040580300408401803004054018050220141580507a0140881106a014228041b60141c61b00a00c0105d00a02c0e8070060540280b03a01c0181501600c020eb00a0140280a1ce01c0280b03e01c0580700a01c0380500200c008030020140080500a04c0280403e014028040260140582b0160ac0583d0220cc05811016114050d90160e302 = true := by decide +kernel
theorem c48 : R 48 8 0x200c0180d0141940280302e01401803036008778030083a40180503600c0206f006014068050060140780300a00c0680300a0340680300a06c0d8ad00a0140780503a0448b89d03a0440883503a1240e86503a0e29f80500a034050650160140b80b00a0340280b00a0287380501607c0280a0da0140580d0160140581901a02c0280b01602c0780b01602c0581f03e2b40580b03202c2687d11237c0883309a0442684909a1942688ea7e0040080101e0040a8010520040180b0060040b8030020041280102a00414801046004010e50020083580100605c0684d00604c0080f00603c0080f0060340181300200c0980101a004068010060a4140310060941684b0760940882502220c1a8250920941c65d00a0140680b0160640281701604c0280b00a02c0280d00a02c0e80502a02c028250160740280b03a0140581501a1340580d0160140580501607c058190160640581901607c0580b01602c0f81e05e02c2682d0aa0ec0883309a1942681109a12426838c6201c0381500e0183080300e0040380702a01c0381502a01c0380700606c0380101e01c038070060540b0c300e0040a80700e01c0b801002004038010020040380303200c0781101e0ac0783b01c3d40883503612407838ad601c0310100e01c038060c201c0381500e01c0b80d00e0040380700e01c0380706e01c0380701a0040380700e0186080700e01c038061fe0040180100e02c0082b0020ac0083b002044000f3002044068490020e29f80700e01c0b80702e01c0380707e0187f80500e0040380707e01c0a80700e01c1f80702e0141f83e17a01c0083f00e01c0a80706e0140f80301e0040c80702a01c1880707e0040180100e0041380504a00413807062014128050560b42b83b0ac3f42b8110ae0443a8490ae0e36581702e0787d83102e07c0b81902e0fc0b83102e0943f89217605c0c87f02e0c41f82504e09c0b81904e064188250ba0941582d0e20e87c0f70e219c4a8f90e229a05 = true := by decide +kernel
theorem c56 : R 56 5 0x101e03c0780f08613c138282060740781301e04c2784701e0387880e1d8344078120e603c0910501e1040c8260ce04c1281301e04c2785d04a0941280f04a204078790380e40e81d0ba3047b8190c204c2184f16604c2156b00e01c0b80702a01c0b80700e01c0380500e0040380620201c0380702e0140b80700205c0380702a01c1880706201c0b80503a01c0a80103201c0a80700e0040180100e0040280100e014128050320b40c84b03212c088330320443a8490320e30280500a0340580b00a02c0281701604c02817016014068050160140581d00a02c0e80502a02c0e8050160340581f00a02c0780d09a02c0280b01607c0581901607c0580b01607c0f03701602c0c80b026134168550760441984d0221342484d0ca1341c63100e01c0a80700e0dc0280700201c0380700e01c0281700e0040b80700e0dc0380702e01c0281f00e0040c80700e01c0080300201c0080500201c0203500a0643e81909606425827066064088b11c20644751300e01c038070620dc0680700201c0380700e0dc0380700c3a8678070001c40380700e0dc0080d00201c0381700e0040c80d03e0040c8070b20040680100e0301980d04e1f4448df04e0cc1310304e044588e104e23aaa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c24))) (appendSafe (appendSafe (cs c32) (cs c40)) (appendSafe (cs c48) (cs c56))))
end Cp10u2d2
namespace Cp10u2d1
def R := chunk book p10u2d1 p10u2d2 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d1 i n := chunkSafe Cp10u2d2.safe ok
theorem c0 : R 0 8 0x81502a0540a06702a1a40a8411081941281501e0540a8730822140a85f0e41301e81501e1cc0a8171080740782701e0540b86110a2603106101e1741384f01e18c0a8410ae09c2b81504802c1282b05a2841d8a10222802f81106a114248a1071814188300b816c1b83106e24c188600b20c41483110a0c4188731321544c8310522641883710a0dc3088521a1543a8570620a42a82906e0a4388551020a4388370f2150048550560b46683b0220cc6681119a0442284919a0e2c08150820543481502a0540a83102c15c0a80f02a054398150f217c3985d1660542080f0e610c5c8150820540a8310e62642f8720940ec0a80f0e61881381502e2145e80f0ae03c0a8190ea0640a85e00e17c1582d14212c508cb1420cc8583508a12450838c8e04c090540a60782881e09e04c2081f0ba04c2081f0261782685f0aa178258130821840f8470261d00d81f08e04c3181f0ba17c7881f0261543881b0e2154388540921540d81f08e1180281f08e07c2384600607c2e82b05a3241e8110660441a8c908a320238c9071a242084008810c4c04007e104218410e40f4398990e40ec218b90822f00c84607218c2087006e1c43c84606a11c1582d1760f4088330220d0190311760e1e48410800b8168980540a4208430821cc398990e409c238b90822f00b8470c618c398710e21c43984600611c1582d1760ec088330220d422849176259d983f07e0fc3f83604a0f81183707e0d81084d04e0dc4201f06e1e44201d06e214428bc0340644285602e0dc4189510613c1388107e1041f89312620c4a88304e3c41f82710609c1f88200220c1582d0960ec6381118e0446381108a12463838bdc054210120221700785c01a10c2e8420161c00400708c0142184600610c840010ba13c7585d09e254408ef12a2041582d0960ec088330220d45b84516e1b9ef = true := by decide +kernel
theorem c8 : R 8 5 0x40a8410820540a8690620583981302a03c0a81502a0c40a8130820540784102a054348150f20c4498170c204c2e81508203c2181508205c1f80f01e03c0a8190320640a81202a04c2182d08612c2184b0c60cc0883508a12421838b5a0540a8150f21a41f8360e20940a80f02a0540a8150d20542005d0281502281501c0bc0a81707c08c0782701e0540b86107e1fc0784304e24c278b301e10c0a91108243c1382704e0541201304a18c1684b07618c198620f20441a84509218c1c60502a1040a87906e24c180250361740a84101e10c0a84102a1a40a8150f21a41b8310341bc0a80f09e0540a06702816c0a0520860540702d02a05c1b80f05203c0a8290520a40a81a02206c2781109e0ac2583b09e0440883508a12427838bb20583b8170d20dc3483004a0783a817082064408170820583981706c1c4188310c21840f06d02e064408160ca05c188160a01040b81805605c1883703e06c1481703207c0c83103c03c0f8810562041584b07604419881022114248810717640981304a0683781f03c1b4098410c207c098250341602b81e09e04c0f85d0261040f0290260701081f02607c218240d607c0984d03607c2184c0d21340d81f0ba1700681f03e10c0f85d12a0b42583b0220cc0883512a1244a86512a0e2ec = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (cs c0) (cs c8))
end Cp10u2d1
namespace Cp10u2d0
def R := chunk book p10u2d0 p10u2d1 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d0 i n := chunkSafe Cp10u2d1.safe ok
theorem c0 : R 0 1 0x645c01602a4180901118a3145900f2080300500800e40c5d005166400018b71da3b45c8db1b636c758b60022dc1582d0960ec088330220d4228491fe0e1ef = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp10u2d0
theorem close10u2 : ¬Possible full target (MorningSuffix.rootState 10 2) := Cp10u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13 : Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [9, 8]⟩, ⟨.not, [10]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [8, 5]⟩, ⟨.not, [13]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [16, 14]⟩, ⟨.and, [17, 15]⟩], 18⟩
theorem upper13 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (39141581151801088 : ℕ).testBit (tableIndex x)) 13 :=
  ⟨witness13, by simp [witness13, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_128042__k13

open PEqualNP.Outside.V_meta_128042__k13 in
theorem PEqualNP.Outside.V_meta_128042__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (39141581151801088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (39141581151801088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
  refine ⟨upper13, ?_⟩
  intro s ok
  obtain ⟨b,u,total,bm,um,run⟩ := Core.MorningSuffix.counts ok
  by_contra! short
  apply ExactFront.close10u2
  exact ⟨b,u,by change b ≤ 10; omega,by change u ≤ 2; omega,run⟩
