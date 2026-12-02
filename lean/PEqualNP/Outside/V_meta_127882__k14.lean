import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127882__k14
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, bit_neg, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, bit_neg, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, Live.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Constant (inv a) from fun x => h (this.mp x), ite_false]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [combine, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [combine, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.or_true]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => available_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1, rootsW, List.length_map] at this
  omega
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he, her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCut, Nat.zero_add] using b1, b2, lo⟩
def rowEq (vs : List Nat) (src dst r : Nat) : Nat :=
  if tbF (rowOf vs 0 r) src then Nat.lor (rowOf vs 0 r) (Nat.pow 2 dst) else rowOf vs 0 r
theorem rowEq_lt (vs : List Nat) (src dst r : Nat) (hv : ∀ v ∈ vs, v < 6) (hd : dst < 6) :
    rowEq vs src dst r < 64 := by
  have hq : rowOf vs 0 r < 2 ^ 6 := rowOf_lt vs 0 r (by decide) hv
  unfold rowEq
  split_ifs
  · exact Nat.or_lt_two_pow hq (Nat.pow_lt_pow_right (by omega) hd)
  · exact hq
theorem rowEq_tb_mem (vs : List Nat) (src dst r i : Nat) (hi : i ≠ dst) :
    (rowEq vs src dst r).testBit i = (rowOf vs 0 r).testBit i := by
  unfold rowEq
  split_ifs
  · rw [tb_lor]
    have hp : (Nat.pow 2 dst).testBit i = false := by
      have htb := tb_bit_add dst i true
      simp only [↓reduceIte, Bool.true_and, decide_eq_false hi] at htb
      exact htb
    rw [hp, Bool.or_false]
  · rfl
theorem rowEq_tb_dst (vs : List Nat) (src dst r : Nat) (hd : dst ∉ vs) :
    (rowEq vs src dst r).testBit dst = (rowOf vs 0 r).testBit src := by
  have h0 : (rowOf vs 0 r).testBit dst = false := by
    rw [rowOf_tb_not_mem vs 0 r dst hd]; exact Nat.zero_testBit dst
  unfold rowEq
  rw [tbF_eq]
  cases hb : (rowOf vs 0 r).testBit src
  · simp only [Bool.false_eq_true, ↓reduceIte, h0]
  · simp only [↓reduceIte, tb_lor]
    change ((rowOf vs 0 r).testBit dst || (2 ^ dst).testBit dst) = true
    rw [h0, Bool.false_or, Nat.testBit_two_pow_self]
def eqSliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat)
    (src dst : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt dst 6 &&
  vs.contains src &&
  !(vs.contains dst) &&
  R.all (fun i => Nat.blt i 6 && (vs.contains i || i == dst)) &&
  vs.all (fun v => R.contains v) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowEq vs src dst r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkEqSlice {u R T E R' E' G d L vs src dst flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : eqSliceChk u R T R' G d vs src dst flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [eqSliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfu, hdst⟩, hsrc⟩, hndst⟩, hR⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => (hR v (hvs v hv')).1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowEq vs src dst r.val, rowEq_lt vs src dst r.val hv6 hdst⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hi6, hid⟩ := hR i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have hneq : vs[j] ≠ dst := fun e => hndst (e ▸ List.getElem_mem hj)
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        change (rowEq vs src dst r.val).testBit vs[j] = r.val.testBit j
        rw [rowEq_tb_mem vs src dst r.val vs[j] hneq]
        exact rowOf_tb_get vs 0 r.val j hj nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have hidst : i = dst := by
        rcases hid with hm | he
        · exact absurd hm hiv
        · exact he
      obtain ⟨js, hjs, hs_eq⟩ := List.mem_iff_getElem.mp hsrc
      obtain ⟨hjs6, hjsR'⟩ := hR' js hjs
      have e : restrictRows f (observe (W (xN i))) = observe (W (xN js)) := by
        funext r
        change bit (f r) (W (xN i)) = bit r (W (xN js))
        rw [fe, bit_W, xN_tb ⟨i, hi6⟩ (f r), xN_tb ⟨js, hjs6⟩ r]
        change (rowEq vs src dst r.val).testBit i = r.val.testBit js
        rw [hidst, rowEq_tb_dst vs src dst r.val hndst, ← hs_eq]
        exact rowOf_tb_get vs 0 r.val js hjs nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjsR'))
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => hvs v hv'⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true, Bool.and_false, Bool.or_false]
    · rw [h3]; simp only [Bool.and_false, Bool.or_false, Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]
    simp only [Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_or, Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false, Bool.false_or, Bool.and_true]
    · rw [h3]; simp only [Bool.and_false, Bool.false_or, Bool.and_true]
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨Finset.mem_singleton_self _, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_, Or.inr ⟨?_, rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v, Or.inl ⟨hm, hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm, hv⟩ | ⟨hv, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), (H.valid hv).2⟩
    · obtain ⟨_, hp, hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true] at hp hn ⊢
        cases hna : bit n a
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hp.1, hna⟩
        · rw [hna] at hn; simp only [Bool.true_and, Bool.true_eq_false, ite_false] at hn ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn ⊢
        cases hpa : bit p a
        · rw [hpa] at hp; simp only [Bool.false_eq_true, ite_false] at hp ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.elim False.elim id, hn.2⟩
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hpa, hn.1⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, rfl⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, e1⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, e2⟩
    · exact Or.inl ⟨vU, H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h : d = 0
      · simp only [h, ite_true] at e2 ⊢; exact e2
      · simp only [h, ite_false] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d = 0 ∨ d = 1 := by
      rcases hd with h | ⟨h, _⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false, 0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv
theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not, Ne.symm h, not_false_eq_true]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp, shl1_tb_self]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; rfl
        · rw [shl1_tb_ne hip, shl1_tb_ne hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, tb_lor, hwq, shl1_tb_self, Bool.or_true, Bool.true_and, shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e
theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1, ih2, ih3⟩ := ih a h
      refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc, ↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
        · simp only [haw, ↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1, ih2, ih3⟩ := ih a h
          refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0, Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0, ↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1, ih2, _⟩ := ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l, Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hp, hn⟩, fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn, hwp, hwn]; rfl), Nat.beq_refl]
    · left; right; rfl
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, tbF_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hn⟩, hq1⟩, hp1⟩, hq2⟩, hp2⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  have ne_T : ∀ x y, T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this, Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc, Bool.cond_true, Bool.not_eq_true', bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [bit_W, bit_W] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | c :: rest => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb c then some hs else
      match rest with
      | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some ((bif Nat.blt h n0 then h else c) :: hs') else none
      | [] => none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi
def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCov_lor hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons c rest =>
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb c
      · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hbr
        cases rest with
        | nil => simp at hbr
        | cons h hs'' =>
          cases hi2 : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
          · simp [hi2] at hbr
          · exact hint_sound ht hn ho4 nk sub hi2
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkKwM)
  set nx := toC16 next
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo, xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa, hxa, e⟩ := List.mem_map.mp ham
      exact ⟨xa, hxa, e⟩
    have hc_ex : ∃ xc ∈ winfo, xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc, hxc, e⟩ := List.mem_map.mp hcm
      exact ⟨xc, hxc, e⟩
    obtain ⟨xa, hxa, exa⟩ := ha_ex
    obtain ⟨xc, hxc, exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0
def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [sample_eq]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0
  set a1 := bif b1 then 1 else 0
  set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0
  set a4 := bif b4 then 1 else 0
  set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1, h2, h3, h4, h5, Nat.mod_eq_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  match i with
  | ⟨0, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem sample_surj (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp only [Tp, hb0, Bool.false_eq_true, ite_false]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp, hb0, ite_true]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [isNot, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by rw [eq]; rfl, hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, fun _ h' => False.elim (List.not_mem_nil h'), ?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil, List.headD_nil, GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
private lemma nm2_two_nots {T p0 p1 p2 p3 : Nat} (hnm : nm2OK T p0 p1 p2 p3 = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) :
    2 ≤ C.gates.countP isNot := by
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  by_contra hlt2
  have hle1 : C.gates.countP isNot ≤ 1 := by omega
  let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
  have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
    intro p hp
    rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
  rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
  · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
    have hw : (C.wires (x p1)).getD C.output false = true :=
      wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
        ((eval_bit p0 hp0).trans ht0 ▸ rfl)
    have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
    simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  · have h1 : C.gates.countP isNot = 1 := by omega
    obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
    have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
      fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
    have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
      fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
    have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
    let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
    let preW := fun p : Nat => pre.foldl stepW (x p)
    let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
    have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
      intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
    have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
      wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
    have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
      wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
    have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
      wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
    have l01 : (preW p0).length = (preW p1).length := by
      dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
    have l23 : (preW p2).length = (preW p3).length := by
      dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
    cases hv1 : gval p1
    · have hv2 : gval p2 = false := by
        by_contra hv2t
        have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
        have := not_eval_anti g hgop hpre12 h2t
        change gval p1 = true at this
        rw [hv1] at this; exact Bool.noConfusion this
      have hv3 : gval p3 = false := by
        by_contra hv3t
        have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
        have := not_eval_anti g hgop hpre23 h3t
        change gval p2 = true at this
        rw [hv2] at this; exact Bool.noConfusion this
      have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
      have hw : (C.wires (x p3)).getD C.output false = true := by
        rw [wsplit p3]
        apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
        rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
      have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
      have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
      have hw : (C.wires (x p1)).getD C.output false = true := by
        rw [wsplit p1]
        apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
        rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := nm2_two_nots hnm C legal correct
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def Qa : Nat := 18374966859414961920
def Qb : Nat := 17361641481138401520
def Qc : Nat := 18446462603027742720
def Qd : Nat := 18446744069414584320
def Qe : Nat := 14757395258967641292
def Qf : Nat := 12297829382473034410
def Qg : Nat := 14757170082422194176
def Qh : Nat := 12297641735351828480
def Qi : Nat := 9838263505978427528
def Qj : Nat := 17294086455919964160
def Qk : Nat := 17216961135462248174
def Ql : Nat := 71776119077928960
def Qm : Nat := 18374686483949813760
def Qn : Nat := 3689292520605548544
def Qo : Nat := 6148820867675914240
def Qp : Nat := 67555025218437360
def Qq : Nat := 17216698429492559872
def Qr : Nat := 1152657617521213440
def Qs : Nat := 2459565876494606882
def Qt : Nat := 4919131752989213764
def Qu : Nat := 1152640029898506240
def Qv : Nat := 17361376567555522560
def Qw : Nat := 17361641477096079360
def Qx : Nat := 18442521884617670400
def Qy : Nat := 12249977906276641280
def Qz : Nat := 14699973487531969536
def QA : Nat := 1081144286285725440
def QB : Nat := 18446727516610621680
def QC : Nat := 18446742978492890880
def QD : Nat := 8608349214746279936
def QE : Nat := 18378908608601456640
def QF : Nat := 280375465148160
def QG : Nat := 71777214277877760
def QH : Nat := 18374966855136706560
def QI : Nat := 18442520853841248000
def QJ : Nat := 13527405908887011328
def QK : Nat := 15986934255957377024
def QL : Nat := 67553994426286080
def QN : Nat := 67818908009165040
def QO : Nat := 17293822573129236480
def QP : Nat := 17294087486712115440
def QQ : Nat := 1080880407521591040
def QR : Nat := 3674993371882992384
def QS : Nat := 6124988953138320640
def QT : Nat := 18446744073441177600
def QU : Nat := 47851476196393130
def QV : Nat := 57421771435671756
def QW : Nat := 17216886076613765802
def QX : Nat := 17216923606038006988
def QY : Nat := 1075813776603614958
def QZ : Nat := 17361377598347673840
def Q0 : Nat := 18432388630850633676
def Q1 : Nat := 13889313184910721216
def Q2 : Nat := 18422818335611355050
def Q3 : Nat := 2459715994191571626
def Q4 : Nat := 4919281870686178508
def Q5 : Nat := 18446726485818470400
def Q6 : Nat := 1080880403494997760
def Q7 : Nat := 768438411859724970
def Q8 : Nat := 922126094231669964
def Q9 : Nat := 11574427654092267680
def Ja : Nat := 17149969068787297792
def Jb : Nat := 868082074056920076
def Jc : Nat := 18389322083230547712
def Jd : Nat := 18398892232440938240
def Je : Nat := 71776123356119040
def Jf : Nat := 1085086039514480640
def Jg : Nat := 12250071364765024000
def Jh : Nat := 14700029562624999168
def Ji : Nat := 72056494543077120
def Jj : Nat := 13527593556008217258
def Jk : Nat := 15987159432502824140
def Jl : Nat := 18442521884633399280
def Jm : Nat := 9838301035402668714
def Jn : Nat := 9838338564826909900
def Jo : Nat := 723401728380766730
def Jp : Nat := 17216699451694776558
def Jq : Nat := 3675217672255110912
def Jr : Nat := 6125175870115086080
def Js : Nat := 18422817605466914560
def Jt : Nat := 18432387754677305088
def Ju : Nat := 18389041707765399552
def Jv : Nat := 18398611856975790080
def Jw : Nat := 7378585041211097088
def Jx : Nat := 1075797361238605824
def Jy : Nat := 18446463633819894000
def Jz : Nat := 17149707385019826176
def JA : Nat := 18374686483966525440
def JB : Nat := 18446463693949501440
def JC : Nat := 264913582878960
def JD : Nat := 281470681743360
def JE : Nat := 18446462598732840960
def JF : Nat := 3472328296227680304
def JG : Nat := 5787213827046133840
def JH : Nat := 16203951463051821056
def JI : Nat := 17216960113260031488
def JJ : Nat := 12321567108377804800
def JK : Nat := 14771525306237779968
def JL : Nat := 18422537230001766400
def JM : Nat := 18432107379212156928
def JN : Nat := 17908837185407744136
def JO : Nat := 18216198479838769152
def JP : Nat := 18062513142518968320
def JQ : Nat := 18062524867779689130
def JR : Nat := 18216212550151634124
def JS : Nat := 3746713415867891712
def JT : Nat := 6196671613727866880
def JU : Nat := 1012762419733073422
def JV : Nat := 17510262536618963712
def JW : Nat := 66991044472733696
def JX : Nat := 4539697694678990592
def JY : Nat := 11574515958619894000
def JZ : Nat := 13889366167627297008
def J0 : Nat := 14757395255531667456
def J1 : Nat := 12297829379609722880
def J2 : Nat := 4222124667371520
def J3 : Nat := 1075809086499326634
def J4 : Nat := 1075811431551470796
def J5 : Nat := 1152921500311944960
def J6 : Nat := 17365598688180633600
def J7 : Nat := 17365863601763450880
def J8 : Nat := 18379188984082333440
def J9 : Nat := 71776119061217280
def Ka : Nat := 18374967950353367040
def Kb : Nat := 1152921500311879680
def Kc : Nat := 18442240478360371200
def Kd : Nat := 72057589742960640
def Ke : Nat := 17524614461899665408
def Kf : Nat := 17678299799219466240
def Kg : Nat := 12297828652328593920
def Kh : Nat := 14757394382794312704
def Ki : Nat := 18374686479671623680
def Kj : Nat := 187647121205930
def Kk : Nat := 225176545447116
def Kl : Nat := 3472540227093983472
def Km : Nat := 5787390436101386480
def Kn : Nat := 18229723555195321596
def Ko : Nat := 3732415143318664140
def Kp : Nat := 6172840429334713770
def Kq : Nat := 12297642465496268970
def Kr : Nat := 14757170958595522764
def Ks : Nat := 3526372316402430192
def Kt : Nat := 17654379923751630080
def Ku : Nat := 18442521880339415040
def Kv : Nat := 2234065791161007872
def Kw : Nat := 1080863914847109120
def Kx : Nat := 14714104410975436800
def Ky : Nat := 12273716362325852160
def Kz : Nat := 17294102944567852800
def KA : Nat := 18442505391943188480
def KB : Nat := 17361640450346250240
def KC : Nat := 18374686483949879040
def KD : Nat := 18374702976624234240
def KE : Nat := 18374967890207113200
def KF : Nat := 18374967954631622400
def KG : Nat := 6845575888801652480
def KH : Nat := 4557361348983324672
def KI : Nat := 3689348813882916864
def KJ : Nat := 6148914689804861440
def KK : Nat := 13474975696904305408
def KL : Nat := 15924971278159633664
def KM : Nat := 17366145149486297344
def KN : Nat := 17207390840222969548
def KO : Nat := 17197820544983690922
def KP : Nat := 18226345803934399728
def KQ : Nat := 18085043209519168250
def KR : Nat := 18438017254212828928
def KS : Nat := 17216944720097239040
def KT : Nat := 18379471558555009024
def KU : Nat := 768426686599004160
def KV : Nat := 922112023918804992
def KW : Nat := 66992070667988718
def KX : Nat := 1012762423505907438
def KY : Nat := 66992066674950382
def KZ : Nat := 5832250510525092080
def K0 : Nat := 17307597460963651632
def K1 : Nat := 17316604797659443280
def K2 : Nat := 18420003542893920160
def K3 : Nat := 18429010879589711808
def K4 : Nat := 14916149568230969088
def K5 : Nat := 1220740412884447472
def K6 : Nat := 1296755218007916544
def K7 : Nat := 16140901068253954048
def K8 : Nat := 17153648034694692864
def K9 : Nat := 17370665241789136896
def Va : Nat := 1075812814530940430
def Vb : Nat := 1076060067208294126
def Vc : Nat := 3732358192052305920
def Vd : Nat := 6172746240701890560
def Ve : Nat := 17524350579108937728
def Vf : Nat := 17678035916428738560
def Vg : Nat := 3689330050029789730
def Vh : Nat := 3689348595698578176
def Vi : Nat := 6148895926524396612
def Vj : Nat := 6148914326164296960
def Vk : Nat := 12297679264776069666
def Vl : Nat := 12297791853048793224
def Vm : Nat := 14757245141270676548
def Vn : Nat := 14757320200119158920
def Vo : Nat := 14757432788391882478
def Vp : Nat := 14757451334060670924
def Vq : Nat := 12297904441321516782
def Vr : Nat := 12297922840961417130
def Vs : Nat := 18446650250148948650
def Vt : Nat := 18446687779573189836
def Vu : Nat := 6872211557990727680
def Vv : Nat := 11596945995831746800
def Vw : Nat := 12610271374108307200
def Vx : Nat := 17339123139398922400
def Vy : Nat := 18397485201154441040
def Vz : Nat := 13902824189954408688
def VA : Nat := 17348130476094714048
def VB : Nat := 18388477864458649392
def VC : Nat := 18082228416801733360
def VD : Nat := 63050394797867008
def VE : Nat := 537898680619302912
def VF : Nat := 17298591086340534512
def VG : Nat := 17831985136539267072
def VH : Nat := 17447774138291909154
def VI : Nat := 17601461820663854148
def VJ : Nat := 18062249259728240640
def VK : Nat := 18215934597048041472
def VL : Nat := 14699974363705298124
def VM : Nat := 12249978636421081770
def VN : Nat := 47850746051952640
def VO : Nat := 14757170082422246604
def VP : Nat := 14757183328101338124
def VQ : Nat := 48038393173158570
def VR : Nat := 14699749187159851008
def VS : Nat := 57420895262343168
def VT : Nat := 12297641735351872170
def VU : Nat := 12297652773417781770
def VV : Nat := 57646071807790284
def VW : Nat := 12249790989299875840
def VX : Nat := 12249977907702726400
def VY : Nat := 12659337080509235200
def VZ : Nat := 18398892597507587840
def V0 : Nat := 14699973488387620608
def V1 : Nat := 14974187289516638208
def V2 : Nat := 18389322302270537472
def V3 : Nat := 16204198715729174752
def V4 : Nat := 17153909778591706638
def V5 : Nat := 15046755950319947984
def V6 : Nat := 2497847057451721386
def V7 : Nat := 4957412933946328268
def V8 : Nat := 17506321826814554866
def V9 : Nat := 17651002172490708212
def Ya : Nat := 1085102592318504960
def Yb : Nat := 17153909718476844544
def Yc : Nat := 17365598692207165440
def Yd : Nat := 17216699391565234400
def Ye : Nat := 12605026480304295116
def Yf : Nat := 14910867145002715818
def Yg : Nat := 18139355811178868736
def Yh : Nat := 18293041148498669568
def Yi : Nat := 18369883817158569984
def Yj : Nat := 66991048465711104
def Yk : Nat := 230528005979701248
def Yl : Nat := 384213343299502080
def Ym : Nat := 1012746970213515264
def Yn : Nat := 3689345297163694080
def Yo : Nat := 6148908828606156800
def Yp : Nat := 12297817657212313600
def Yq : Nat := 14757381188654776320
def Yr : Nat := 17216698429492621038
def Ys : Nat := 17216713882784894478
def Yt : Nat := 14355223815585792
def Yu : Nat := 23925373025976320
def Yv : Nat := 12321754755499010730
def Yw : Nat := 6124895494649937920
def Yx : Nat := 14771750482783227084
def Yy : Nat := 3674937296789962752
def Yz : Nat := 3674993375305596672
def YA : Nat := 3743336746938728688
def YB : Nat := 3746714511071182848
def YC : Nat := 4539644918120845056
def YD : Nat := 17578658684998975488
def YE : Nat := 18389322079807930368
def YF : Nat := 18429011085748142064
def YG : Nat := 6124988955990490880
def YH : Nat := 6193857894752256240
def YI : Nat := 6196672708933386240
def YJ : Nat := 6845487927871409920
def YK : Nat := 17723336823600906240
def YL : Nat := 18398892229588746240
def YM : Nat := 18420003886491303920
def YN : Nat := 18422724877122972330
def YO : Nat := 12316782909945938124
def YP : Nat := 12320160764286075120
def YQ : Nat := 12321568203588894720
def YR : Nat := 12610095452247822080
def YS : Nat := 16927554084232937664
def YT : Nat := 17197782431443897344
def YU : Nat := 18085032170105733120
def YV : Nat := 18397485888349208560
def YW : Nat := 18422817604040785920
def YX : Nat := 18432388630837264128
def YY : Nat := 18432332555757604044
def YZ : Nat := 14766740961777025194
def Y0 : Nat := 14770681912099602672
def Y1 : Nat := 14771526401451098112
def Y2 : Nat := 14915938461998386944
def Y3 : Nat := 17072196900484849824
def Y4 : Nat := 17207315197258934784
def Y5 : Nat := 18229710308707663872
def Y6 : Nat := 18388478689092370416
def Y7 : Nat := 18422818335600213760
def Y8 : Nat := 18432387753821601792
def Y9 : Nat := 12252792698994076170
def Za : Nat := 12320347724212513530
def Zb : Nat := 14703351238792891404
def Zc : Nat := 14770906264011328764
def Zd : Nat := 8574984534393648896
def Ze : Nat := 12731870419501494448
def Zf : Nat := 1008821709928664576
def Zg : Nat := 1011636502646099466
def Zh : Nat := 1012199461189586444
def Zi : Nat := 17213020425657839328
def Zj : Nat := 11038065953290
def Zk : Nat := 13245679143948
def Zl : Nat := 12541590431802895884
def Zm : Nat := 14846905667382070794
def Zn : Nat := 17577817561837401072
def Zo : Nat := 17721934948970067440
def Zp : Nat := 9982943851654580874
def Zq : Nat := 11719107999768421026
def Zr : Nat := 17366160542649089792
def Zs : Nat := 18442521944763924480
def Zt : Nat := 18378907509089828608
def Zu : Nat := 18379188984066604800
def Zv : Nat := 1152656522572926720
def Zw : Nat := 17365862574997893120
def Zx : Nat := 16602203370818035712
def Zy : Nat := 4222124651642880
def Zz : Nat := 1012746966440738816
def ZA : Nat := 1085086035472220160
def ZB : Nat := 17365863605790044400
def ZC : Nat := 1075798387198918894
def ZD : Nat := 1075808399304559114
def ZE : Nat := 1075810606917749772
def ZF : Nat := 1075985008359811754
def ZG : Nat := 1076022537784052940
def ZH : Nat := 16415365009134
def ZI : Nat := 66991048465772270
def ZJ : Nat := 66991778610195114
def ZK : Nat := 66991924639091916
def ZL : Nat := 67253754435399406
def ZM : Nat := 845269355258904576
def ZN : Nat := 998954692578705408
def ZO : Nat := 1012758008279509674
def ZP : Nat := 1012760215892708556
def ZQ : Nat := 3732583368597753036
def ZR : Nat := 6172933887823096490
def ZS : Nat := 12273904009447058090
def ZT : Nat := 14714329587520883916
def ZU : Nat := 13511829677408496
def ZV : Nat := 14355224671223808
def ZW : Nat := 17732923536900096
def ZX : Nat := 22519028934246640
def ZY : Nat := 23925374452039680
def ZZ : Nat := 26740122793738240
def Z0 : Nat := 45037027076342000
def Z1 : Nat := 47850748904079360
def Z2 : Nat := 48076068626287854
def Z3 : Nat := 48115702584504570
def Z4 : Nat := 48131851661541290
def Z5 : Nat := 48132216733696170
def Z6 : Nat := 49258120935833600
def Z7 : Nat := 54044226333180144
def Z8 : Nat := 57420898684895232
def Z9 : Nat := 57608834441325294
def Xa : Nat := 57685860384829692
def Xb : Nat := 57702146900819916
def Xc : Nat := 57702365944086732
def Xd : Nat := 58265320192671744
def Xe : Nat := 66991774617174186
def Xf : Nat := 66991920646062284
def Xg : Nat := 67253750442421998
def Xh : Nat := 3689292726763978800
def Xi : Nat := 6148821211273298000
def Xj : Nat := 12297642422546596000
def Xk : Nat := 14757170907055915200
def Xl : Nat := 67741985144875770
def Xm : Nat := 67779377130163452
def Xn : Nat := 217017207902896128
def Xo : Nat := 361695346504826880
def Xp : Nat := 723390693009653760
def Xq : Nat := 723577650241251850
def Xr : Nat := 868068831611584512
def Xs : Nat := 868293180289502220
def Xt : Nat := 1013009672410427118
def Xu : Nat := 1080933180053143296
def Xv : Nat := 1080968364425240320
def Xw : Nat := 1081056325355482880
def Xx : Nat := 1081091509727579904
def Xy : Nat := 1083695200249511850
def Xz : Nat := 1083959766197927850
def XA : Nat := 1084258158795096012
def XB : Nat := 1084522862180368332
def XC : Nat := 1098596834357477376
def XD : Nat := 1107604033614315520
def XE : Nat := 1130122031756410880
def XF : Nat := 1139129231013249024
def XG : Nat := 1152651755159227050
def XH : Nat := 1152654100211371212
def XI : Nat := 1225259474395135744
def XJ : Nat := 2233819500556328704
def XK : Nat := 2242511139975921664
def XL : Nat := 2450238573325123328
def XM : Nat := 2521734316937904128
def XN : Nat := 3386758597617659648
def XO : Nat := 3399936244479623168
def XP : Nat := 3459028397416574976
def XQ : Nat := 3459044890090995456
def XR : Nat := 3472555895134682928
def XS : Nat := 3526319539844284656
def XT : Nat := 3530540633703776256
def XU : Nat := 3530593616420352048
def XV : Nat := 3675205508907725808
def XW : Nat := 3675217671399472896
def XX : Nat := 3675218767471719168
def XY : Nat := 13835321941294116864
def XZ : Nat := 17307597254805221376
def X0 : Nat := 3746713415012253696
def X1 : Nat := 3746769490960921344
def X2 : Nat := 4539628425446424576
def X3 : Nat := 4543850550098067456
def X4 : Nat := 4557430618215890688
def X5 : Nat := 4900196771185098496
def X6 : Nat := 4971692514797879296
def X7 : Nat := 5692636791740321536
def X8 : Nat := 5714786453487026176
def X9 : Nat := 5764871407167139840
def Ua : Nat := 5764887899841560320
def Ub : Nat := 5787406241581039440
def Uc : Nat := 5832162549594849520
def Ud : Nat := 5836383643454341120
def Ue : Nat := 5836471947981967440
def Uf : Nat := 6125165905790957040
def Ug : Nat := 6125175868689022720
def Uh : Nat := 6125176965331703040
def Ui : Nat := 11529478931543552000
def Uj : Nat := 17316604454062059520
def Uk : Nat := 6196671612301803520
def Ul : Nat := 6196765072216249600
def Um : Nat := 6845471435196989440
def Un : Nat := 6849693559848632320
def Uo : Nat := 6872316011595390720
def Up : Nat := 9800113166905048832
def Uq : Nat := 9871608910517829632
def Ur : Nat := 10304393179985645312
def Us : Nat := 10344486871501832192
def Ut : Nat := 11529495424217972480
def Uu : Nat := 11574511543393512684
def Uv : Nat := 11574532107696930720
def Uw : Nat := 11595820078744772844
def Ux : Nat := 11596770073971261680
def Uy : Nat := 11600991167830753280
def Uz : Nat := 11601167776886005920
def UA : Nat := 12250053549240676044
def UB : Nat := 12250066897999035120
def UC : Nat := 12250071361912897280
def UD : Nat := 12250072459981662720
def UE : Nat := 16204163393918124224
def UF : Nat := 17149931685391944704
def UG : Nat := 17216923604892647424
def UH : Nat := 17339122452204154880
def UI : Nat := 12321567105525678080
def UJ : Nat := 12321754025354570240
def UK : Nat := 12610078959573401600
def UL : Nat := 12614301084225044480
def UM : Nat := 12659529495044140800
def UN : Nat := 13835338433968537344
def UO : Nat := 13889359544787725034
def UP : Nat := 13889382454143287232
def UQ : Nat := 13901135314323947754
def UR : Nat := 13902613083721826544
def US : Nat := 13906834177581318144
def UT : Nat := 13907046108447621312
def UU : Nat := 14700011601071763114
def UV : Nat := 14700027294882266352
def UW : Nat := 14700029559202447104
def UX : Nat := 14700030657841646592
def UY : Nat := 16204128072107073696
def UZ : Nat := 17149894301996591616
def U0 : Nat := 17216886076041068544
def U1 : Nat := 17348129651460993024
def U2 : Nat := 14771525302815227904
def U3 : Nat := 14771749606609898496
def U4 : Nat := 14915921969323966464
def U5 : Nat := 14920144093975609344
def U6 : Nat := 14974414888423640832
def U7 : Nat := 16915778314696714944
def U8 : Nat := 17050888365133589664
def U9 : Nat := 17149969068802895598
def Ga : Nat := 17149970090989514478
def Gb : Nat := 17294098181180684970
def Gc : Nat := 17294100526232829132
def Gd : Nat := 18084955248588925690
def Ge : Nat := 18229670778637176060
def Gf : Nat := 17364192047467724970
def Gg : Nat := 17364456269824000170
def Gh : Nat := 17364755143450165452
def Gi : Nat := 17365019228369584332
def Gj : Nat := 17577605424812667648
def Gk : Nat := 17577817558600397568
def Gl : Nat := 17721757996317431040
def Gm : Nat := 17721934946269943040
def Gn : Nat := 18082139425079339520
def Go : Nat := 18082228415443806720
def Gp : Nat := 18226291996584102912
def Gq : Nat := 18226345803113352192
def Gr : Nat := 18379095568527895050
def Gs : Nat := 18379132960513182732
def Gt : Nat := 18384256633160204288
def Gu : Nat := 18388197282835070976
def Gv : Nat := 18388250265551646768
def Gw : Nat := 18389041707762057216
def Gx : Nat := 18389322083243917056
def Gy : Nat := 18392699782951862016
def Gz : Nat := 18393826782370594816
def GA : Nat := 18397204482091909120
def GB : Nat := 18397292786619535440
def GC : Nat := 18398611856970219520
def GD : Nat := 18398892232452079360
def GE : Nat := 18401706982208700160
def GF : Nat := 18406492537850232688
def GG : Nat := 18408462381651328768
def GH : Nat := 18412967080791375872
def GI : Nat := 18419722480234004480
def GJ : Nat := 18419899089289257120
def GK : Nat := 18422537229990625280
def GM : Nat := 18422537230001831850
def GN : Nat := 18422537960146206890
def GO : Nat := 18422553765625859850
def GP : Nat := 18422817605472485120
def GQ : Nat := 18424224980350795520
def GR : Nat := 18424507211241815984
def GS : Nat := 18427602680072109824
def GT : Nat := 18428729679490842624
def GU : Nat := 18428941610357145792
def GV : Nat := 18432107379198787584
def GW : Nat := 18432107379212222412
def GX : Nat := 18432108255385485516
def GY : Nat := 18432123923426184972
def GZ : Nat := 18432387754680647424
def G0 : Nat := 18433232179607633664
def G1 : Nat := 18433514547937607632
def G2 : Nat := 18437172829282500352
def G3 : Nat := 18438018216285503456
def G4 : Nat := 18441957903887695616
def G5 : Nat := 18442521059999678256
def G6 : Nat := 18442521197438631760
def G7 : Nat := 18442521541036015520
def G8 : Nat := 18442521678474969024
def G9 : Nat := 71776849222369450
def Ha : Nat := 71776995251257548
def Hb : Nat := 723578337436019370
def Hc : Nat := 868294004923223244
def Hd : Nat := 14757451549668016128
def He : Nat := 3689292524041469952
def Hf : Nat := 3689573990428311552
def Hg : Nat := 12297923203170304000
def Hh : Nat := 6148820870539182080
def Hi : Nat := 6149102336926023680
def Hj : Nat := 8102099357864587376
def Hk : Nat := 12297641736783462400
def Hl : Nat := 14757170083281174528
def Hm : Nat := 18084954904991541930
def Hn : Nat := 18229670572478745804
def Ho : Nat := 17361429550272098352
def Hp : Nat := 17361464872083148880
def Hq : Nat := 17361553176610775200
def Hr : Nat := 17361588498421825728
def Hs : Nat := 18374742559042843392
def Ht : Nat := 18374779942438196480
def Hu : Nat := 18374873400926579200
def Hv : Nat := 18374910784321932288
def Hw : Nat := 18374967589559402410
def Hx : Nat := 18374967735588290508
def Hy : Nat := 18384537154654240546
def Hz : Nat := 18394107449893519172
def HA : Nat := 18413248040372076424
def HB : Nat := 14757448241684217084
def HC : Nat := 14757451553103989964
def HD : Nat := 12297917687000660730
def HE : Nat := 12297923206033615530
def HF : Nat := 18446727585330098432
def HG : Nat := 15453292334606
def HH : Nat := 17438203843052630528
def HI : Nat := 17582321230185296896
def HJ : Nat := 18154287110368066544
def HK : Nat := 18298404497500732912
def HL : Nat := 18370463191067066096
def HM : Nat := 18446729724223812338
def HN : Nat := 18446731931837002996
def HO : Nat := 3038287259199220266
def HP : Nat := 3684563667122271010
def HQ : Nat := 3688504376926679856
def HR : Nat := 5497853135693827148
def HS : Nat := 6144129543616877892
def HT : Nat := 6147507294877799760
def HU : Nat := 12259548201515919906
def HV : Nat := 12288259087233755784
def HW : Nat := 12295014589755599520
def HX : Nat := 14719114078010526788
def HY : Nat := 14738254668489084040
def HZ : Nat := 14754017507706719424
def H0 : Nat := 18014673391583296000
def H1 : Nat := 18158790778715962368
def H2 : Nat := 18446515585744318512
def H3 : Nat := 18446550907555369040
def H4 : Nat := 18446639212082995360
def H5 : Nat := 18446674533894045888
def H6 : Nat := 18446738554676574970
def H7 : Nat := 18446740762289765628
def H8 : Nat := 14766965554206919918
def H9 : Nat := 17072280789786094828
def Ba : Nat := 12316969972951591662
def Bb : Nat := 16927600444109941482
def Bc : Nat := 10127624197330734220
def Bd : Nat := 14178673876263027908
def Be : Nat := 14902075604643794638
def Bf : Nat := 15914838024376868060
def Bg : Nat := 12587190073825341102
def Bh : Nat := 13455272147882261178

def c3_T : Nat := 7378697629483820646
def c3_R : List Nat := [0,1]
def c3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem c3_B : baseOK c3_T c3_R c3_E = true := by decide +kernel
def c3_Z : List SliceD := []
theorem c3_Z_ok : ∀ s ∈ c3_Z, SliceProp true c3_R c3_T s := fun _ h => by cases h
def c3_C : List (Nat × List (Nat × Nat × Nat)) := []
def c3_t : Tabs := (c3_C.map (mkCut true c3_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem c3_tp : TabsP true c3_R c3_T c3_t := mkTabsP (cutsGood c3_Z_ok (by decide +kernel)) (by decide +kernel)
def c3_PM : List Nat := [2,4]
def c3_QM : List Nat := [1,8]
def c3_C16 := toC16 c3_t.cuts
def c3_K16 := toC16 (c3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c3_cfg : DagCfg true c3_R c3_T c3_E c3_t 0 0 3 2 2 4 5 15 c3_PM c3_QM c3_C16 c3_K16 := mkDagCfg c3_B c3_tp (by decide +kernel)
def c3_P : List (List Nat) := [[1048576]]
def c3_d_2 : List (List Nat) := [[Qf,Qe]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c3_l_2 : LevelN true c3_T 2 c3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints c3_P 1 [0]) c3_cfg (LevelN_nil true c3_T 1) rfl rfl (by decide +kernel)
def c3_x_2 := toC16 c3_d_2
set_option maxRecDepth 32768 in
theorem c3_n_2 : 1 = c3_d_2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c3_L : LowN true c3_R c3_T 3 := lowSearch c3_B c3_l_2 (by decide +kernel)

def c4_T : Nat := 6655295901103053916
def c4_R : List Nat := [0,1,2]
def c4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem c4_B : baseOK c4_T c4_R c4_E = true := by decide +kernel
def c4_Z : List SliceD := []
theorem c4_Z_ok : ∀ s ∈ c4_Z, SliceProp true c4_R c4_T s := fun _ h => by cases h
def c4_C : List (Nat × List (Nat × Nat × Nat)) := []
def c4_t : Tabs := (c4_C.map (mkCut true c4_Z),[],[[]],[2,3,4,6],[0,1,5,7])
set_option maxHeartbeats 0 in
theorem c4_tp : TabsP true c4_R c4_T c4_t := mkTabsP (cutsGood c4_Z_ok (by decide +kernel)) (by decide +kernel)
def c4_PM : List Nat := [4,8,16,64]
def c4_QM : List Nat := [1,2,32,128]
def c4_C16 := toC16 c4_t.cuts
def c4_K16 := toC16 (c4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c4_cfg : DagCfg true c4_R c4_T c4_E c4_t 0 0 15 4 4 16 4369 65535 c4_PM c4_QM c4_C16 c4_K16 := mkDagCfg c4_B c4_tp (by decide +kernel)
def c4_P : List (List Nat) := [[1048576]]
def c4_d_2 : List (List Nat) := [[Qf,Qe,Qb]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c4_l_2 : LevelN true c4_T 2 c4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints c4_P 1 [0]) c4_cfg (LevelN_nil true c4_T 1) rfl rfl (by decide +kernel)
def c4_x_2 := toC16 c4_d_2
set_option maxRecDepth 32768 in
theorem c4_n_2 : 1 = c4_d_2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c4_L : LowN true c4_R c4_T 3 := lowSearch c4_B c4_l_2 (by decide +kernel)

def c2_T : Nat := 1869022364376766960
def c2_R : List Nat := [0,1,2,3]
def c2_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem c2_B : baseOK c2_T c2_R c2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c2_s_0 : SliceProp true c2_R c2_T (9838263505978427528,3,[2,3],false) := mkSlice (w := 3) c2_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c2_s_1 : SliceProp true c2_R c2_T (1080880403494997760,3,[0,1],true) := mkSlice (w := 8) c2_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c2_s_2 : SliceProp true c2_R c2_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) c2_B c4_B c4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c2_s_3 : SliceProp true c2_R c2_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) c2_B c4_B c4_L (by decide +kernel)
def c2_Z : List SliceD := [(9838263505978427528,3,[2,3],false),(1080880403494997760,3,[0,1],true),(6148914691236517205,3,[1,2,3],false),(3689348814741910323,3,[0,2,3],false)]
theorem c2_Z_ok : ∀ s ∈ c2_Z, SliceProp true c2_R c2_T s := by
  intro s hs
  unfold c2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c2_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c2_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c2_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c2_s_3
  exact absurd hs (by simp)
def c2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def c2_t : Tabs := (c2_C.map (mkCut true c2_Z),[],[[]],[4,5,6,7,8,11,12],[0,1,2,3,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem c2_tp : TabsP true c2_R c2_T c2_t := mkTabsP (cutsGood c2_Z_ok (by decide +kernel)) (by decide +kernel)
def c2_PM : List Nat := [16,32,64,128,256,2048,4096]
def c2_QM : List Nat := [1,2,4,8,512,1024,8192,16384,32768]
def c2_C16 := toC16 c2_t.cuts
def c2_K16 := toC16 (c2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c2_cfg : DagCfg true c2_R c2_T c2_E c2_t 4 4 511 7 9 512 18049651735527937 9223372036854775807 c2_PM c2_QM c2_C16 c2_K16 := mkDagCfg c2_B c2_tp (by decide +kernel)
def c2_P : List (List Nat) := [[1,0,2,3,5,4,8,9,7,10,11,6]]
def c2_d_4 : List (List Nat) := [[V6,Qf,Qz,Qb,Qa],[V7,Qy,Qe,Qb,Qa]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c2_l_4 : LevelN true c2_T 4 c2_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints c2_P 1 [1]) c2_cfg (LevelN_nil true c2_T 3) rfl rfl (by decide +kernel)
def c2_x_4 := toC16 c2_d_4
set_option maxRecDepth 32768 in
theorem c2_n_4 : 2 = c2_d_4.length := by decide +kernel
def c2_d_5 : List (List Nat) := [[Jo,Qf,Qe,Qb,Qa],[Jb,Qf,Qe,Qb,Qa],[QR,Qf,Qb,Qa],[QS,Qe,Qb,Qa],[Qy,Qf,Qe,Qb,Qa],[Qy,Qe,Qb,Qa],[Qf,Qz,Qe,Qb,Qa],[Qf,Qz,Qb,Qa]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c2_l_5 : LevelN true c2_T 5 c2_d_5 := levelStep_fast (nl := 2) (nx := c2_x_4) (decHints c2_P 41 [72340181681766689,72343544387404033,273756417]) c2_cfg c2_l_4 c2_n_4 rfl (by decide +kernel)
def c2_x_5 := toC16 c2_d_5
set_option maxRecDepth 32768 in
theorem c2_n_5 : 8 = c2_d_5.length := by decide +kernel
def c2_d_6 : List (List Nat) := [[Qf,Qe,Qb,Qa]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c2_l_6 : LevelN true c2_T 6 c2_d_6 := levelStep_fast (nl := 8) (nx := c2_x_5) (decHints c2_P 18 [1200562278562681089,11]) c2_cfg c2_l_5 c2_n_5 rfl (by decide +kernel)
def c2_x_6 := toC16 c2_d_6
set_option maxRecDepth 32768 in
theorem c2_n_6 : 1 = c2_d_6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c2_L : LowN true c2_R c2_T 7 := lowSearch c2_B c2_l_6 (by decide +kernel)

def c6_T : Nat := 8246779703540740722
def c6_R : List Nat := [0,1,2]
def c6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem c6_B : baseOK c6_T c6_R c6_E = true := by decide +kernel
def c6_Z : List SliceD := []
theorem c6_Z_ok : ∀ s ∈ c6_Z, SliceProp true c6_R c6_T s := fun _ h => by cases h
def c6_C : List (Nat × List (Nat × Nat × Nat)) := []
def c6_t : Tabs := (c6_C.map (mkCut true c6_Z),[],[[]],[1,4,5,6],[0,2,3,7])
set_option maxHeartbeats 0 in
theorem c6_tp : TabsP true c6_R c6_T c6_t := mkTabsP (cutsGood c6_Z_ok (by decide +kernel)) (by decide +kernel)
def c6_PM : List Nat := [2,16,32,64]
def c6_QM : List Nat := [1,4,8,128]
def c6_C16 := toC16 c6_t.cuts
def c6_K16 := toC16 (c6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c6_cfg : DagCfg true c6_R c6_T c6_E c6_t 0 0 15 4 4 16 4369 65535 c6_PM c6_QM c6_C16 c6_K16 := mkDagCfg c6_B c6_tp (by decide +kernel)
def c6_P : List (List Nat) := [[1048576]]
def c6_d_2 : List (List Nat) := [[Qf,Qe,Qb]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c6_l_2 : LevelN true c6_T 2 c6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints c6_P 1 [0]) c6_cfg (LevelN_nil true c6_T 1) rfl rfl (by decide +kernel)
def c6_x_2 := toC16 c6_d_2
set_option maxRecDepth 32768 in
theorem c6_n_2 : 1 = c6_d_2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c6_L : LowN true c6_R c6_T 3 := lowSearch c6_B c6_l_2 (by decide +kernel)

def c5_T : Nat := 9177350175924715356
def c5_R : List Nat := [0,1,2,3]
def c5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem c5_B : baseOK c5_T c5_R c5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c5_s_0 : SliceProp true c5_R c5_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) c5_B c6_B c6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c5_s_1 : SliceProp true c5_R c5_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) c5_B c4_B c4_L (by decide +kernel)
def c5_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false),(71777214294589695,3,[0,1,2],false)]
theorem c5_Z_ok : ∀ s ∈ c5_Z, SliceProp true c5_R c5_T s := by
  intro s hs
  unfold c5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c5_s_1
  exact absurd hs (by simp)
def c5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def c5_t : Tabs := (c5_C.map (mkCut true c5_Z),[],[[]],[2,3,4,6,8,9,10,11,12,13,14],[0,1,5,7,15])
set_option maxHeartbeats 0 in
theorem c5_tp : TabsP true c5_R c5_T c5_t := mkTabsP (cutsGood c5_Z_ok (by decide +kernel)) (by decide +kernel)
def c5_PM : List Nat := [4,8,16,64,256,512,1024,2048,4096,8192,16384]
def c5_QM : List Nat := [1,2,32,128,32768]
def c5_C16 := toC16 c5_t.cuts
def c5_K16 := toC16 (c5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c5_cfg : DagCfg true c5_R c5_T c5_E c5_t 2 2 31 11 5 32 1162219258676257 36028797018963967 c5_PM c5_QM c5_C16 c5_K16 := mkDagCfg c5_B c5_tp (by decide +kernel)
def c5_P : List (List Nat) := [[0,2,3,1]]
def c5_d_3 : List (List Nat) := [[Q9,Qe,Qb,Qa],[Qf,Qe,Qb,Q0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c5_l_3 : LevelN true c5_T 3 c5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints c5_P 1 [0]) c5_cfg (LevelN_nil true c5_T 2) rfl rfl (by decide +kernel)
def c5_x_3 := toC16 c5_d_3
set_option maxRecDepth 32768 in
theorem c5_n_3 : 2 = c5_d_3.length := by decide +kernel
def c5_d_4 : List (List Nat) := [[Qf,Qe,Qb,Qa]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c5_l_4 : LevelN true c5_T 4 c5_d_4 := levelStep_fast (nl := 2) (nx := c5_x_3) (decHints c5_P 4 [12816]) c5_cfg c5_l_3 c5_n_3 rfl (by decide +kernel)
def c5_x_4 := toC16 c5_d_4
set_option maxRecDepth 32768 in
theorem c5_n_4 : 1 = c5_d_4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c5_L : LowN true c5_R c5_T 5 := lowSearch c5_B c5_l_4 (by decide +kernel)

def c1_T : Nat := 2305590053356640752
def c1_R : List Nat := [0,1,2,3,4]
def c1_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem c1_B : baseOK c1_T c1_R c1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c1_s_0 : SliceProp true c1_R c1_T (281470681808895,7,[0,1,2,3],false) := mkSlice (w := 0) c1_B c2_B c2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c1_s_1 : SliceProp true c1_R c1_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) c1_B c5_B c5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c1_s_2 : SliceProp true c1_R c1_T (150117696964744,3,[2,3],false) := mkSlice (w := 3) c1_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c1_s_3 : SliceProp true c1_R c1_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) c1_B c5_B c5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c1_s_4 : SliceProp true c1_R c1_T (16492674420480,3,[0,1],true) := mkSlice (w := 8) c1_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c1_s_5 : SliceProp true c1_R c1_T (2459565876494606882,3,[2,3,4],false) := mkSlice (w := 1) c1_B c6_B c6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c1_s_6 : SliceProp true c1_R c1_T (4919131752989213764,3,[2,3,4],false) := mkSlice (w := 2) c1_B c6_B c6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c1_s_7 : SliceProp true c1_R c1_T (56294136361779,3,[0,2,3],false) := mkSlice (w := 0) c1_B c4_B c4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c1_s_8 : SliceProp true c1_R c1_T (93823560602965,3,[1,2,3],false) := mkSlice (w := 0) c1_B c4_B c4_L (by decide +kernel)
def c1_Z : List SliceD := [(281470681808895,7,[0,1,2,3],false),(6148914691236517205,5,[1,2,3,4],false),(150117696964744,3,[2,3],false),(3689348814741910323,5,[0,2,3,4],false),(16492674420480,3,[0,1],true),(2459565876494606882,3,[2,3,4],false),(4919131752989213764,3,[2,3,4],false),(56294136361779,3,[0,2,3],false),(93823560602965,3,[1,2,3],false)]
theorem c1_Z_ok : ∀ s ∈ c1_Z, SliceProp true c1_R c1_T s := by
  intro s hs
  unfold c1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c1_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c1_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c1_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c1_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c1_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c1_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c1_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c1_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c1_s_8
  exact absurd hs (by simp)
def c1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,3)]),(2,[]),(3,[]),(4,[]),(0,[(0,1,3)]),(0,[(2,0,2)]),(0,[(2,1,2)]),(0,[(3,1,3)]),(0,[(3,0,3)]),(1,[(1,1,3)]),(3,[(1,1,3)]),(5,[]),(6,[]),(1,[(0,0,2)]),(3,[(0,0,2)]),(0,[(0,1,3),(2,0,4)]),(0,[(0,0,3),(2,1,4)]),(7,[]),(8,[])]
def c1_t : Tabs := (c1_C.map (mkCut true c1_Z),[],[[]],[4,5,6,7,8,11,12,16,17,18,19,20,21,22,23,24,25,26,27,28],[0,1,2,3,9,10,13,14,15,29,30,31])
set_option maxHeartbeats 0 in
theorem c1_tp : TabsP true c1_R c1_T c1_t := mkTabsP (cutsGood c1_Z_ok (by decide +kernel)) (by decide +kernel)
def c1_PM : List Nat := [16,32,64,128,256,2048,4096,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456]
def c1_QM : List Nat := [1,2,4,8,512,1024,8192,16384,32768,536870912,1073741824,2147483648]
def c1_C16 := toC16 c1_t.cuts
def c1_K16 := toC16 (c1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c1_cfg : DagCfg true c1_R c1_T c1_E c1_t 21 21 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) c1_PM c1_QM c1_C16 c1_K16 := mkDagCfg c1_B c1_tp (by decide +kernel)
def c1_P : List (List Nat) := [[5,3,1,4,13,14,11,15,16,0,12,22,21,2,23,6],[37,49,25,30,29,31,36,38,33,48,41,47,43,26,28,44],[42,32,35,27,34,39,24,58,65,66,89,80,50,46,45,56],[57,59,69,70,40,52,53,54,60,71,72,73,79,82,91,55],[101,87,92,74,83,114,105,85,63,61,86,64,67,81,113,115],[102,100,7,8,9,10,62,68,93,117,84,51,94,95,17,107],[112,18,77,78,76,116,118,90,97,96,99,104,98,88,75,103],[111,108,109,110,106,124,127,19,20,136,139,140,137,128,120,129],[119,130,121,138,131,123,141,132,126,133,122,125,134,135]]
def c1_d_3 : List (List Nat) := [[Q6,Qi,Ja,QB],[Qy,Qe,KM,QB],[Qf,Qz,KM,QB]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c1_l_3 : LevelN true c1_T 3 c1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints c1_P 1 [9]) c1_cfg (LevelN_nil true c1_T 2) rfl rfl (by decide +kernel)
def c1_x_3 := toC16 c1_d_3
set_option maxRecDepth 32768 in
theorem c1_n_3 : 3 = c1_d_3.length := by decide +kernel
def c1_d_4 : List (List Nat) := [[Jo,Jb,Qk,Qa,QB],[Zf,Qf,Qe,Qa,QB],[Zg,Qf,Qz,Qa,QB],[Zh,Qy,Qe,Qa,QB],[JU,Qy,Qe,Qa,QB],[JU,Qf,Qz,Qa,QB],[JU,Qf,Qe,Qa,Jy],[QY,Qf,Qe,Qa,QB],[Q6,Qi,Ja,Qb,Qc],[Q6,Qi,Qk,Qa,QB],[Q6,Qf,Qe,Ja,QB],[Qi,Ja,Qb,Qa,QB],[Qi,Ja,Qb,Jl,Qc],[Qi,V4,Qb,Qa,Qc],[Qi,Zi,Qb,Qa,Qc],[Qi,Qk,Qj,Qa,QB],[Qi,Qk,Qb,Qa,Jy],[Qi,Qk,Qb,Qa,Q5],[Qy,Qe,Qb,KM,Qc],[Qy,KN,Qb,JV,Qc],[Qy,Qk,Qb,JV,Qc],[Qf,KK,Qe,Qj,QB],[Qf,Qz,Qb,KM,Qc],[Qf,Qe,KL,Qj,QB],[Qf,Qe,Qb,Qa,HF],[Qf,Qe,KM,Qa,QB],[Qf,Ja,Qb,JV,Qc],[Qz,KO,Qb,Kt,Qc],[Qz,Qk,Qb,Kt,Qc],[Qe,Ja,Qb,Kt,Qc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c1_l_4 : LevelN true c1_T 4 c1_d_4 := levelStep_fast (nl := 3) (nx := c1_x_3) (decHints c1_P 12 [801107555101225913,3869499]) c1_cfg c1_l_3 c1_n_3 rfl (by decide +kernel)
def c1_x_4 := toC16 c1_d_4
set_option maxRecDepth 32768 in
theorem c1_n_4 : 30 = c1_d_4.length := by decide +kernel
def c1_d_5 : List (List Nat) := [[Zj,Qe,Qk,Qb,Qa,QB],[Zk,Qf,Qk,Qb,Qa,QB],[HG,Qf,Qe,Qb,Qa,QB],[Qp,JU,Qf,Qe,Qa,Qc],[Qp,Qi,Qk,Qb,Qa,Qc],[Qp,Qf,KK,Qe,Qb,Qc],[Qp,Qf,Qe,KL,Qb,Qc],[Jo,Jb,Qf,Qe,Qa,QB],[Jo,Jb,Qk,Qb,Qa,Qc],[Jo,Qz,KO,Qb,Qa,Qc],[Jo,Qz,Qk,Qb,Qa,Qc],[Jo,Qe,Ja,Qb,Qa,Qc],[Jo,Qe,Qk,Qb,Qa,QB],[Jb,Qy,KN,Qb,Qa,Qc],[Jb,Qy,Qk,Qb,Qa,Qc],[Jb,Qf,Ja,Qb,Qa,Qc],[Jb,Qf,Qk,Qb,Qa,QB],[Zf,Qf,Qe,Qb,Qa,Qc],[Zg,Qf,Qz,Qb,Qa,Qc],[Zh,Qy,Qe,Qb,Qa,Qc],[JU,Qy,Qe,Qb,Qa,Qc],[JU,Qf,Qz,Qb,Qa,Qc],[JU,Qf,Qe,Qb,Qa,QB],[JU,Qf,Qe,Qa,Jl,Qc],[JU,Qf,Qe,Qa,QB],[QY,Qf,Qe,Qb,Qa,Qc],[Q6,Qs,Qf,Qe,Qa,QB],[Q6,Qt,Qf,Qe,Qa,QB],[Q6,Qi,Qf,Qe,Qa,QB],[Q6,Qi,Qk,Qb,Qa,Qc],[Q6,Qf,Qe,Ja,Qb,Qc],[Q6,Qf,Qe,Qk,Qa,QB],[Qs,Qf,Qz,Qb,Qa,QB],[Qs,Qf,Qe,Qj,Qa,QB],[Qs,Qf,Qe,Qb,Qa,Jy],[Qs,Qf,Qe,Qb,Qa,Q5],[V6,Qf,Qz,Qb,Qa,QB],[QR,Qy,Qz,Qb,Qc],[QR,Qf,Qz,Qb,QB],[Qt,Qy,Qe,Qb,Qa,QB],[Qt,Qf,Qe,Qj,Qa,QB],[Qt,Qf,Qe,Qb,Qa,Jy],[Qt,Qf,Qe,Qb,Qa,Q5],[V7,Qy,Qe,Qb,Qa,QB],[QS,Qy,Qz,Qb,Qc],[QS,Qy,Qe,Qb,QB],[Qi,Qf,Qe,Qj,Qa,QB],[Qi,Qf,Qe,Qb,Qa,Jy],[Qi,Qf,Qe,Qb,Qa,Q5],[Qi,Ja,Qb,Qa,Qc],[Qi,Qk,Qj,Qb,Qa,Qc],[Qi,Qk,Qb,Qa,Jl,Qc],[Qi,Qk,Qb,Qa,QB],[Qy,Qf,Qe,Qb,JV,Qc],[Qy,Zl,Qe,Qb,Qa,Qc],[Qy,Qz,Ja,Qb,Qa,Qc],[Qy,Qz,KO,Qb,Qa,Qc],[Qy,Qz,KN,Qb,Qa,Qc],[Qy,Qz,Qk,Qb,Qa,Qc],[Qy,Qe,Ja,Qb,Qa,Qc],[Qy,Qe,KN,Qb,Qa,QB],[Qy,Qe,Qk,Qb,Qa,QB],[Qy,Qe,Qb,JV,Qc],[Qf,Zl,Qe,Qb,Qa,Qc],[Qf,KK,Qe,Qj,Qb,Qc],[Qf,KK,Qe,Qb,Qa,QB],[Qf,Qz,Qe,Qb,Kt,Qc],[Qf,Qz,Zm,Qb,Qa,Qc],[Qf,Qz,Ja,Qb,Qa,Qc],[Qf,Qz,KO,Qb,Qa,QB],[Qf,Qz,Qk,Qb,Qa,QB],[Qf,Qz,Qb,Kt,Qc],[Qf,Qe,Zm,Qb,Qa,Qc],[Qf,Qe,KL,Qj,Qb,Qc],[Qf,Qe,KL,Qb,Qa,QB],[Qf,Qe,Ja,Qb,Qa,QB],[Qf,Qe,Ja,Qb,Jl,Qc],[Qf,Qe,V4,Qb,Qa,Qc],[Qf,Qe,Zi,Qb,Qa,Qc],[Qf,Qe,Qk,Qj,Qa,QB],[Qf,Qe,Qk,Qb,Qa,Jy],[Qf,Qe,Qk,Qb,Qa,Q5],[Qf,Qe,Qb,KM,Qa,Qc],[Qf,Qe,Qb,HH,Qa,Qc],[Qf,Qe,Qb,V8,Qa,QB],[Qf,Qe,Qb,HI,Qa,Qc],[Qf,Qe,Qb,V9,Qa,QB],[Qf,Qe,Qb,HJ,Qa,Qc],[Qf,Qe,Qb,HK,Qa,Qc],[Qf,Qe,Qb,HL,Qa,Qc],[Qf,Qe,Qb,Qa,QB,HM],[Qf,Qe,Qb,Qa,QB,HN],[Qf,KO,Qb,KP,Qa,Qc],[Qf,Qk,Qb,JV,Qa,Qc],[Qf,Qk,Qb,KP,Qa,Qc],[Qe,KN,Qb,VC,Qa,Qc],[Qe,Qk,Qb,Kt,Qa,Qc],[Qe,Qk,Qb,VC,Qa,Qc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c1_l_5 : LevelN true c1_T 5 c1_d_5 := levelStep_fast (nl := 30) (nx := c1_x_4) (decHints c1_P 185 [1565498451332301161,1285614876532781395,1972871854482915766,14392039630942879920,10032942977422922433,13308149730556746514,13524327572754683082,14638609455377382581,13168913883868507057,6989992826827159739,13096750882910923712,12727578273026263570,7011013975126229091,12324945909764606992,10113744164128145883,1379231589868547275,2021721690039]) c1_cfg c1_l_4 c1_n_4 rfl (by decide +kernel)
def c1_x_5 := toC16 c1_d_5
set_option maxRecDepth 32768 in
theorem c1_n_5 : 98 = c1_d_5.length := by decide +kernel
def c1_d_6 : List (List Nat) := [[Zj,Qf,Qe,Qb,Qa,QB],[Zk,Qf,Qe,Qb,Qa,QB],[Qp,Qs,Qf,Qe,Qb,Qa,Qc],[Qp,Qt,Qf,Qe,Qb,Qa,Qc],[Qp,Qi,Qf,Qe,Qb,Qa,Qc],[Qp,Qf,Qe,Qk,Qb,Qa,Qc],[Jo,Jb,Qf,Qe,Qb,Qa,Qc],[Jo,QR,Qf,Qb,Qa,Qc],[Jo,QS,Qe,Qb,Qa,Qc],[Jo,Qf,Qz,Qe,Qb,Qa,Qc],[Jo,Qf,Qz,Qb,Qa,Qc],[Jo,Qf,Qe,Qb,Qa,QB],[Jo,Qe,Qk,Qb,Qa,Qc],[Jb,QR,Qf,Qb,Qa,Qc],[Jb,QS,Qe,Qb,Qa,Qc],[Jb,Qy,Qf,Qe,Qb,Qa,Qc],[Jb,Qy,Qe,Qb,Qa,Qc],[Jb,Qf,Qe,Qb,Qa,QB],[Jb,Qf,Qk,Qb,Qa,Qc],[JU,Qf,Qe,Qb,Qa,Qc],[Q6,Qs,Qf,Qe,Qb,Qa,Qc],[Q6,Qt,Qf,Qe,Qb,Qa,Qc],[Q6,Qi,Qf,Qe,Qb,Qa,Qc],[Q6,Qf,Qe,Qk,Qb,Qa,Qc],[Q6,Qf,Qe,Qa,QB],[Qs,Qf,Qz,Qb,Qa,Qc],[Qs,Qf,Qe,Qj,Qb,Qa,Qc],[Qs,Qf,Qe,Qb,Qa,Jl,Qc],[Qs,Qf,Qe,Qb,Qa,QB],[V6,Qf,Qz,Qb,Qa,Qc],[HO,Qe,Qb,Qa,Qc],[QR,QS,Qb,Qa,Qc],[QR,Qy,Qf,Qb,Qa,Qc],[QR,Qy,Qe,Qb,Qa,Qc],[QR,Qy,Qb,Qa,Qc],[QR,Qf,Qz,Qb,Qa,Qc],[QR,Qf,Qz,Qb,Qc],[QR,Qf,Qe,Qb,Qa,QB],[QR,Qf,Qb,Zn,Qa,Qc],[QR,Qf,Qb,Qa,QB],[HP,Qf,Qb,Qa,Qc],[HQ,Qf,Qb,Qa,Qc],[Qt,Qy,Qe,Qb,Qa,Qc],[Qt,Qf,Qe,Qj,Qb,Qa,Qc],[Qt,Qf,Qe,Qb,Qa,Jl,Qc],[Qt,Qf,Qe,Qb,Qa,QB],[V7,Qy,Qe,Qb,Qa,Qc],[HR,Qf,Qb,Qa,Qc],[QS,Qy,Qe,Qb,Qa,Qc],[QS,Qy,Qe,Qb,Qc],[QS,Qf,Qz,Qb,Qa,Qc],[QS,Qf,Qe,Qb,Qa,QB],[QS,Qz,Qe,Qb,Qa,Qc],[QS,Qz,Qb,Qa,Qc],[QS,Qe,Qb,Zo,Qa,Qc],[QS,Qe,Qb,Qa,QB],[HS,Qe,Qb,Qa,Qc],[HT,Qe,Qb,Qa,Qc],[Qi,Qf,Qe,Qj,Qb,Qa,Qc],[Qi,Qf,Qe,Qb,Qa,Jl,Qc],[Qi,Qf,Qe,Qb,Qa,QB],[Qi,Qk,Qb,Qa,Qc],[Qy,Qf,Qz,Qe,Qb,Qa,Qc],[Qy,Qf,Qz,Qb,Qa,Qc],[Qy,Qf,Qe,Qb,Qa,QB],[Qy,Qz,Qe,Qb,Qa,Qc],[Qy,Qz,Qb,Qa,Qc],[Qy,Qe,KN,Qb,Qa,Qc],[Qy,Qe,Qk,Qb,Qa,Qc],[Qy,Qe,Qb,VC,Qa,Qc],[Qy,Qe,Qb,KQ,Qa,Qc],[Qy,Qe,Qb,Kn,Qa,Qc],[Qy,Qe,Qb,Qa,QB],[Y9,Qe,Qb,Qa,Qc],[HU,Qe,Qb,Qa,Qc],[HV,Qe,Qb,Qa,Qc],[HW,Qe,Qb,Qa,Qc],[Qf,KK,Qe,Qb,Qa,Qc],[Qf,Qz,Qe,Qb,Qa,QB],[Qf,Qz,KO,Qb,Qa,Qc],[Qf,Qz,Qk,Qb,Qa,Qc],[Qf,Qz,Qb,KQ,Qa,Qc],[Qf,Qz,Qb,KP,Qa,Qc],[Qf,Qz,Qb,Kn,Qa,Qc],[Qf,Qz,Qb,Qa,QB],[Qf,Zb,Qb,Qa,Qc],[Qf,HX,Qb,Qa,Qc],[Qf,HY,Qb,Qa,Qc],[Qf,HZ,Qb,Qa,Qc],[Qf,Qe,KL,Qb,Qa,Qc],[Qf,Qe,Ja,Qb,Qa,Qc],[Qf,Qe,Qk,Qj,Qb,Qa,Qc],[Qf,Qe,Qk,Qb,Qa,Jl,Qc],[Qf,Qe,Qk,Qb,Qa,QB],[Qf,Qe,Qj,Qa,QB],[Qf,Qe,Qb,V8,Qa,Qc],[Qf,Qe,Qb,JV,Qa,Qc],[Qf,Qe,Qb,Zn,Qa,Qc],[Qf,Qe,Qb,V9,Qa,Qc],[Qf,Qe,Qb,Kt,Qa,Qc],[Qf,Qe,Qb,Zo,Qa,Qc],[Qf,Qe,Qb,H0,Qa,Qc],[Qf,Qe,Qb,VC,Qa,Qc],[Qf,Qe,Qb,KQ,Qa,QB],[Qf,Qe,Qb,H1,Qa,Qc],[Qf,Qe,Qb,KP,Qa,Qc],[Qf,Qe,Qb,Kn,Qa,QB],[Qf,Qe,Qb,Qa,Jy],[Qf,Qe,Qb,Qa,H2],[Qf,Qe,Qb,Qa,H3],[Qf,Qe,Qb,Qa,H4],[Qf,Qe,Qb,Qa,H5],[Qf,Qe,Qb,Qa,Q5],[Qf,Qe,Qb,Qa,QB,H6],[Qf,Qe,Qb,Qa,QB,H7],[Qf,H8,Qb,Qa,Qc],[Qf,Zc,Qb,Qa,Qc],[Qf,H9,Qb,Qa,Qc],[Ba,Qe,Qb,Qa,Qc],[Za,Qe,Qb,Qa,Qc],[Qe,Bb,Qb,Qa,Qc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c1_l_6 : LevelN true c1_T 6 c1_d_6 := levelStep_fast (nl := 98) (nx := c1_x_5) (decHints c1_P 947 [7016626231210778985,1095804079030603802,3171011271245479956,4544190826885887297,14533699957392363761,2242827867791560787,17804887811681169725,6922165354894918691,2243164507173749153,1157665995002452766,1314803838784389168,9457314609478766338,1587545929373745282,17515677712145297574,915833516087423392,4403601571824997439,12813324690673156388,15472908370554171718,8364311512836124874,14777667248554396625,4549462528076366400,291833595311820821,6707908523872751732,5769128783836619567,1161014308546564480,11559916778240655376,1157442765522472976,72428473323802640,3585129280081237269,1171764131960659215,18021959920021139696,6210270443056786400,1157484679758633041,1658710125103136784,72345670410567940,72580978769461740,72598558070604033,3445537466111414561,67942126412238868,16057814435500071446,1117482127440598975,9741127733580601457,1107903793621483536,8660282251847732690,13873672339936251928,1189787861637213389,13957487722073427357,17442177534061973751,1157460392088306338,140209035848732704,5859834164070592192,17495375226980417281,72352070143186672,1158303919765132141,1223485120830307500,3526617325228868084,1663854795590729988,14049545355061637168,2395967847579177053,13920362871411262273,18162291697047642872,15200153984896383763,2246469612938129455,18243884183803748853,17704127391338656242,76050183222201136,14799374968871318449,1441221909952990735,4111513845633268239,3553357767170376688,2318825033352299249,954605823746715952,72340172838076673,1157460370529628913,3755738275425292304,17298343830444053010,2310376429888802753,1161101103693549584,17366162742043414544,4521260802379905]) c1_cfg c1_l_5 c1_n_5 rfl (by decide +kernel)
def c1_x_6 := toC16 c1_d_6
set_option maxRecDepth 32768 in
theorem c1_n_6 : 121 = c1_d_6.length := by decide +kernel
def c1_d_7 : List (List Nat) := [[QU,Qf,Qe,Qb,Qa,Qc],[QV,Qf,Qe,Qb,Qa,Qc],[Qp,Qf,Qe,Qb,Qa,Qc],[Jo,Qf,Qe,Qb,Qa,Qc],[Jb,Qf,Qe,Qb,Qa,Qc],[Q6,Qf,Qe,Qb,Qa,Qc],[Qs,Qf,Qe,Qb,Qa,Qc],[JF,Qf,Qe,Qb,Qa,Qc],[QR,Qf,Qe,Qb,Qa,Qc],[QR,Qf,Qb,Qa,Qc],[Qt,Qf,Qe,Qb,Qa,Qc],[JG,Qf,Qe,Qb,Qa,Qc],[QS,Qf,Qe,Qb,Qa,Qc],[QS,Qe,Qb,Qa,Qc],[Qi,Qf,Qe,Qb,Qa,Qc],[Q9,Qf,Qe,Qb,Qa,Qc],[Qy,Qf,Qe,Qb,Qa,Qc],[Qy,Qe,Qb,Qa,Qc],[Qf,Q1,Qe,Qb,Qa,Qc],[Qf,Qz,Qe,Qb,Qa,Qc],[Qf,Qz,Qb,Qa,Qc],[Qf,Qe,Qk,Qb,Qa,Qc],[Qf,Qe,Qj,Qb,Qa,Qc],[Qf,Qe,Qb,KQ,Qa,Qc],[Qf,Qe,Qb,Kn,Qa,Qc],[Qf,Qe,Qb,Qa,Q2,Qc],[Qf,Qe,Qb,Qa,Q0,Qc],[Qf,Qe,Qb,Qa,Jl,Qc],[Qf,Qe,Qb,Qa,QB]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c1_l_7 : LevelN true c1_T 7 c1_d_7 := levelStep_fast (nl := 121) (nx := c1_x_6) (decHints c1_P 483 [2324687737628797737,73380456619261712,1508988652058112257,4263918815534464816,2248688204689514684,12361127605198445351,1378967291097529360,13908149293864317699,12726099663061892024,13961176643463578108,17438511904444501940,13813594148467450243,3509132046298795782,14700037070458522833,15258478435707455185,17406973107462226171,2239363174296981588,114365765411130816,637217226547557617,13319343344493334225,12470609136729198610,1302123111220482800,2052248421614559759,5695961930556056095,3103161503387353753,15551494675437256642,15064293986136031928,3391758347366305547,13190764832008011020,17305997447768568053,13285076659022801,5833044506913296131,1085632462694584365,72127089579216688,2248632322628113617,15424813307850064342,17714012224618201342,15789885600954338193,1176558603802225916,1223307068617913647,3463303366572033327,17514235154473280752,8138302834052366929,1154594634621533968,76015165632028432,17352529828652245745,9435073307089890097,11597366839530176259,15933666172847778923,3444044190699197183,4751493731688689919,2365]) c1_cfg c1_l_6 c1_n_6 rfl (by decide +kernel)
def c1_x_7 := toC16 c1_d_7
set_option maxRecDepth 32768 in
theorem c1_n_7 : 29 = c1_d_7.length := by decide +kernel
def c1_d_8 : List (List Nat) := [[Qf,Qe,Qb,Qa,Qc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c1_l_8 : LevelN true c1_T 8 c1_d_8 := levelStep_fast (nl := 29) (nx := c1_x_7) (decHints c1_P 30 [14683084687958984649,15765358133680846262,13380388899140126643,7364857999816]) c1_cfg c1_l_7 c1_n_7 rfl (by decide +kernel)
def c1_x_8 := toC16 c1_d_8
set_option maxRecDepth 32768 in
theorem c1_n_8 : 1 = c1_d_8.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c1_L : LowN true c1_R c1_T 9 := lowSearch c1_B c1_l_8 (by decide +kernel)

def c8_T : Nat := 9114861777597660798
def c8_R : List Nat := [0,1,2]
def c8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem c8_B : baseOK c8_T c8_R c8_E = true := by decide +kernel
def c8_Z : List SliceD := []
theorem c8_Z_ok : ∀ s ∈ c8_Z, SliceProp true c8_R c8_T s := fun _ h => by cases h
def c8_C : List (Nat × List (Nat × Nat × Nat)) := []
def c8_t : Tabs := (c8_C.map (mkCut true c8_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem c8_tp : TabsP true c8_R c8_T c8_t := mkTabsP (cutsGood c8_Z_ok (by decide +kernel)) (by decide +kernel)
def c8_PM : List Nat := [2,4,8,16,32,64]
def c8_QM : List Nat := [1,128]
def c8_C16 := toC16 c8_t.cuts
def c8_K16 := toC16 (c8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c8_cfg : DagCfg true c8_R c8_T c8_E c8_t 0 0 3 6 2 4 1365 4095 c8_PM c8_QM c8_C16 c8_K16 := mkDagCfg c8_B c8_tp (by decide +kernel)
def c8_P : List (List Nat) := [[1048576,0,3,6,11,7,4,9,8,1,10,5,2,13,14,12]]
def c8_d_2 : List (List Nat) := [[Qi,Qk,Qb],[Zp,Qe,Qb],[Bc,Qf,Qb],[Q9,Qe,KQ],[Zq,Qe,Qb],[Qf,Ze,Qe],[Qf,Q1,Kn],[Qf,Bd,Qb],[Qf,Qe,V5],[Qf,Qe,V8],[Qf,Qe,V9],[Qf,Be,Qb],[Qf,Bf,Qb],[Bg,Qe,Qb],[Bh,Qe,Qb]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c8_l_2 : LevelN true c8_T 2 c8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints c8_P 1 [0]) c8_cfg (LevelN_nil true c8_T 1) rfl rfl (by decide +kernel)
def c8_x_2 := toC16 c8_d_2
set_option maxRecDepth 32768 in
theorem c8_n_2 : 15 = c8_d_2.length := by decide +kernel
def c8_d_3 : List (List Nat) := [[Jo,Qf,Qe,Qb],[Jb,Qf,Qe,Qb],[Qs,Qf,Qe,Qb],[JF,Qf,Qe,Qb],[Qt,Qf,Qe,Qb],[JG,Qf,Qe,Qb],[Qi,Qf,Qe,Qb],[Q9,Qf,Qe,Qb],[Qf,Q1,Qe,Qb],[Qf,Qe,Qk,Qb],[Qf,Qe,Qb,KQ],[Qf,Qe,Qb,Kn]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c8_l_3 : LevelN true c8_T 3 c8_d_3 := levelStep_fast (nl := 15) (nx := c8_x_2) (decHints c8_P 19 [5407601850727970112,840114459]) c8_cfg c8_l_2 c8_n_2 rfl (by decide +kernel)
def c8_x_3 := toC16 c8_d_3
set_option maxRecDepth 32768 in
theorem c8_n_3 : 12 = c8_d_3.length := by decide +kernel
def c8_d_4 : List (List Nat) := [[Qf,Qe,Qb]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c8_l_4 : LevelN true c8_T 4 c8_d_4 := levelStep_fast (nl := 12) (nx := c8_x_3) (decHints c8_P 13 [185914985101244208]) c8_cfg c8_l_3 c8_n_3 rfl (by decide +kernel)
def c8_x_4 := toC16 c8_d_4
set_option maxRecDepth 32768 in
theorem c8_n_4 : 1 = c8_d_4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c8_L : LowN true c8_R c8_T 5 := lowSearch c8_B c8_l_4 (by decide +kernel)

def c9_T : Nat := 9078269472271007228
def c9_R : List Nat := [0,1,2,3]
def c9_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem c9_B : baseOK c9_T c9_R c9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c9_s_0 : SliceProp true c9_R c9_T (12249977906276641280,3,[1,2],false) := mkSlice (w := 9) c9_B c3_B c3_L (by decide +kernel)
def c9_Z : List SliceD := [(12249977906276641280,3,[1,2],false)]
theorem c9_Z_ok : ∀ s ∈ c9_Z, SliceProp true c9_R c9_T s := by
  intro s hs
  unfold c9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c9_s_0
  exact absurd hs (by simp)
def c9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def c9_t : Tabs := (c9_C.map (mkCut true c9_Z),[],[[]],[2,3,4,5,6,7,8,10,11,12,13,14],[0,1,9,15])
set_option maxHeartbeats 0 in
theorem c9_tp : TabsP true c9_R c9_T c9_t := mkTabsP (cutsGood c9_Z_ok (by decide +kernel)) (by decide +kernel)
def c9_PM : List Nat := [4,8,16,32,64,128,256,1024,2048,4096,8192,16384]
def c9_QM : List Nat := [1,2,512,32768]
def c9_C16 := toC16 c9_t.cuts
def c9_K16 := toC16 (c9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c9_cfg : DagCfg true c9_R c9_T c9_E c9_t 1 1 15 12 4 16 18764998447377 281474976710655 c9_PM c9_QM c9_C16 c9_K16 := mkDagCfg c9_B c9_tp (by decide +kernel)
def c9_P : List (List Nat) := [[0,3,2,1,4,5]]
def c9_d_3 : List (List Nat) := [[Zp,Qe,Qb,Qa],[Zq,Qe,Qb,Qa],[Qf,Q1,Kn,Qa],[Qf,Qe,K4,Qb],[Qf,Qe,Qb,JV]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c9_l_3 : LevelN true c9_T 3 c9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints c9_P 1 [0]) c9_cfg (LevelN_nil true c9_T 2) rfl rfl (by decide +kernel)
def c9_x_3 := toC16 c9_d_3
set_option maxRecDepth 32768 in
theorem c9_n_3 : 5 = c9_d_3.length := by decide +kernel
def c9_d_4 : List (List Nat) := [[Jb,Qf,Qe,Qb,Qa],[JF,Qf,Qe,Qb,Qa],[Qf,Q1,Qe,Qb,Qa],[Qf,Qe,Qb,Kn,Qa]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c9_l_4 : LevelN true c9_T 4 c9_d_4 := levelStep_fast (nl := 5) (nx := c9_x_3) (decHints c9_P 7 [18101536]) c9_cfg c9_l_3 c9_n_3 rfl (by decide +kernel)
def c9_x_4 := toC16 c9_d_4
set_option maxRecDepth 32768 in
theorem c9_n_4 : 4 = c9_d_4.length := by decide +kernel
def c9_d_5 : List (List Nat) := [[Qf,Qe,Qb,Qa]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c9_l_5 : LevelN true c9_T 5 c9_d_5 := levelStep_fast (nl := 4) (nx := c9_x_4) (decHints c9_P 5 [144400]) c9_cfg c9_l_4 c9_n_4 rfl (by decide +kernel)
def c9_x_5 := toC16 c9_d_5
set_option maxRecDepth 32768 in
theorem c9_n_5 : 1 = c9_d_5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c9_L : LowN true c9_R c9_T 6 := lowSearch c9_B c9_l_5 (by decide +kernel)

def c10_T : Nat := 16142836234489094150
def c10_R : List Nat := [0,1,2,3]
def c10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem c10_B : baseOK c10_T c10_R c10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c10_s_0 : SliceProp true c10_R c10_T (4919131752989213764,3,[2,3],true) := mkSlice (w := 2) c10_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c10_s_1 : SliceProp true c10_R c10_T (2459565876494606882,3,[2,3],true) := mkSlice (w := 1) c10_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c10_s_2 : SliceProp true c10_R c10_T (4222189076152335,3,[0,1],false) := mkSlice (w := 0) c10_B c3_B c3_L (by decide +kernel)
def c10_Z : List SliceD := [(4919131752989213764,3,[2,3],true),(2459565876494606882,3,[2,3],true),(4222189076152335,3,[0,1],false)]
theorem c10_Z_ok : ∀ s ∈ c10_Z, SliceProp true c10_R c10_T s := by
  intro s hs
  unfold c10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c10_s_2
  exact absurd hs (by simp)
def c10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def c10_t : Tabs := (c10_C.map (mkCut true c10_Z),[],[[]],[1,2,13,14,15],[0,3,4,5,6,7,8,9,10,11,12])
set_option maxHeartbeats 0 in
theorem c10_tp : TabsP true c10_R c10_T c10_t := mkTabsP (cutsGood c10_Z_ok (by decide +kernel)) (by decide +kernel)
def c10_PM : List Nat := [2,4,8192,16384,32768]
def c10_QM : List Nat := [1,8,16,32,64,128,256,512,1024,2048,4096]
def c10_C16 := toC16 c10_t.cuts
def c10_K16 := toC16 (c10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c10_cfg : DagCfg true c10_R c10_T c10_E c10_t 3 3 2047 5 11 2048 17600780175361 36028797018963967 c10_PM c10_QM c10_C16 c10_K16 := mkDagCfg c10_B c10_tp (by decide +kernel)
def c10_P : List (List Nat) := [[0,1,2]]
def c10_d_6 : List (List Nat) := [[Qf,Qe,Qb,Qa]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c10_l_6 : LevelN true c10_T 6 c10_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints c10_P 13 [580683890237456]) c10_cfg (LevelN_nil true c10_T 5) rfl rfl (by decide +kernel)
def c10_x_6 := toC16 c10_d_6
set_option maxRecDepth 32768 in
theorem c10_n_6 : 1 = c10_d_6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c10_L : LowN true c10_R c10_T 7 := lowSearch c10_B c10_l_6 (by decide +kernel)

def c7_T : Nat := 2304154091170430960
def c7_R : List Nat := [0,1,2,3,4]
def c7_E : List (Nat × Nat × Nat) := [(0,16,17),(1,16,18),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem c7_B : baseOK c7_T c7_R c7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c7_s_0 : SliceProp true c7_R c7_T (9838263505978427528,5,[2,3,4],false) := mkSlice (w := 3) c7_B c8_B c8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c7_s_1 : SliceProp true c7_R c7_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) c7_B c9_B c9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c7_s_2 : SliceProp true c7_R c7_T (18446462603027742720,7,[0,1,2,3],true) := mkSlice (w := 16) c7_B c10_B c10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c7_s_3 : SliceProp true c7_R c7_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) c7_B c9_B c9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c7_s_4 : SliceProp true c7_R c7_T (4222124651642880,3,[0,1],true) := mkSlice (w := 16) c7_B c3_B c3_L (by decide +kernel)
def c7_Z : List SliceD := [(9838263505978427528,5,[2,3,4],false),(6148914691236517205,6,[1,2,3,4],false),(18446462603027742720,7,[0,1,2,3],true),(3689348814741910323,6,[0,2,3,4],false),(4222124651642880,3,[0,1],true)]
theorem c7_Z_ok : ∀ s ∈ c7_Z, SliceProp true c7_R c7_T s := by
  intro s hs
  unfold c7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c7_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c7_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c7_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c7_s_4
  exact absurd hs (by simp)
def c7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(2,[(2,2,3)]),(0,[(2,0,1)]),(2,[(3,2,3)]),(0,[(3,0,1)]),(0,[(0,0,1)]),(1,[(0,1,2)]),(3,[(0,1,2)]),(0,[(1,0,1)]),(1,[(1,1,2)]),(3,[(1,1,2)]),(0,[(0,0,1),(1,0,1)]),(0,[(3,0,1),(2,2,3)]),(0,[(2,0,1),(2,2,3)])]
def c7_t : Tabs := (c7_C.map (mkCut true c7_Z),[],[[]],[4,5,6,7,8,9,10,11,12,13,14,15,16,19,20,21,22,23,24,25,26,27,28],[0,1,2,3,17,18,29,30,31])
set_option maxHeartbeats 0 in
theorem c7_tp : TabsP true c7_R c7_T c7_t := mkTabsP (cutsGood c7_Z_ok (by decide +kernel)) (by decide +kernel)
def c7_PM : List Nat := [16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456]
def c7_QM : List Nat := [1,2,4,8,131072,262144,536870912,1073741824,2147483648]
def c7_C16 := toC16 c7_t.cuts
def c7_K16 := toC16 (c7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c7_cfg : DagCfg true c7_R c7_T c7_E c7_t 18 18 511 23 9 512 (ofL [18049651735527937,144397213884223496,2256206466940992,262657]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) c7_PM c7_QM c7_C16 c7_K16 := mkDagCfg c7_B c7_tp (by decide +kernel)
def c7_P : List (List Nat) := [[4,0,1,3,18,20,19,2,15,16,17,5,6,7,8,9],[10,11,12,13,14,21]]
def c7_d_6 : List (List Nat) := [[Qf,Qe,Qj,Jl,Qc],[Qf,Qe,Qb,Yc,Qa],[Qf,Qe,Qb,Qa,QE]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c7_l_6 : LevelN true c7_T 6 c7_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints c7_P 7 [10522753]) c7_cfg (LevelN_nil true c7_T 5) rfl rfl (by decide +kernel)
def c7_x_6 := toC16 c7_d_6
set_option maxRecDepth 32768 in
theorem c7_n_6 : 3 = c7_d_6.length := by decide +kernel
def c7_d_7 : List (List Nat) := [[Qp,Qf,Qe,Qb,Qa,Qc],[Q6,Qf,Qe,Qb,Qa,Qc],[Qf,Qe,Qj,Qb,Qa,Qc],[Qf,Qe,Qb,Qa,Jl,Qc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c7_l_7 : LevelN true c7_T 7 c7_d_7 := levelStep_fast (nl := 3) (nx := c7_x_6) (decHints c7_P 46 [1968085144690622721,267404183618986000,1187613755322339403,1083904139]) c7_cfg c7_l_6 c7_n_6 rfl (by decide +kernel)
def c7_x_7 := toC16 c7_d_7
set_option maxRecDepth 32768 in
theorem c7_n_7 : 4 = c7_d_7.length := by decide +kernel
def c7_d_8 : List (List Nat) := [[Qf,Qe,Qb,Qa,Qc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c7_l_8 : LevelN true c7_T 8 c7_d_8 := levelStep_fast (nl := 4) (nx := c7_x_7) (decHints c7_P 23 [1374463687886184737,1688950547]) c7_cfg c7_l_7 c7_n_7 rfl (by decide +kernel)
def c7_x_8 := toC16 c7_d_8
set_option maxRecDepth 32768 in
theorem c7_n_8 : 1 = c7_d_8.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c7_L : LowN true c7_R c7_T 9 := lowSearch c7_B c7_l_8 (by decide +kernel)

def c12_T : Nat := 7929834043557572108
def c12_R : List Nat := [0,1,2,3]
def c12_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem c12_B : baseOK c12_T c12_R c12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c12_s_0 : SliceProp true c12_R c12_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) c12_B c6_B c6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c12_s_1 : SliceProp true c12_R c12_T (17294086455919964160,3,[0,1],false) := mkSlice (w := 12) c12_B c3_B c3_L (by decide +kernel)
def c12_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false),(17294086455919964160,3,[0,1],false)]
theorem c12_Z_ok : ∀ s ∈ c12_Z, SliceProp true c12_R c12_T s := by
  intro s hs
  unfold c12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c12_s_1
  exact absurd hs (by simp)
def c12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def c12_t : Tabs := (c12_C.map (mkCut true c12_Z),[],[[]],[2,3,9,10,11,13,14],[0,1,4,5,6,7,8,12,15])
set_option maxHeartbeats 0 in
theorem c12_tp : TabsP true c12_R c12_T c12_t := mkTabsP (cutsGood c12_Z_ok (by decide +kernel)) (by decide +kernel)
def c12_PM : List Nat := [4,8,512,1024,2048,8192,16384]
def c12_QM : List Nat := [1,2,16,32,64,128,256,4096,32768]
def c12_C16 := toC16 c12_t.cuts
def c12_K16 := toC16 (c12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c12_cfg : DagCfg true c12_R c12_T c12_E c12_t 2 2 511 7 9 512 18049651735527937 9223372036854775807 c12_PM c12_QM c12_C16 c12_K16 := mkDagCfg c12_B c12_tp (by decide +kernel)
def c12_P : List (List Nat) := [[0,1,3,2,4]]
def c12_d_3 : List (List Nat) := [[Zd,Qf,Qe,Qb],[Qf,Qe,V5,Qa]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c12_l_3 : LevelN true c12_T 3 c12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints c12_P 1 [0]) c12_cfg (LevelN_nil true c12_T 2) rfl rfl (by decide +kernel)
def c12_x_3 := toC16 c12_d_3
set_option maxRecDepth 32768 in
theorem c12_n_3 : 2 = c12_d_3.length := by decide +kernel
def c12_d_4 : List (List Nat) := [[Qs,Qf,Qe,Qb,Qa],[Qi,Qf,Qe,Qb,Qa],[Qf,Q1,Qe,Qa]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c12_l_4 : LevelN true c12_T 4 c12_d_4 := levelStep_fast (nl := 2) (nx := c12_x_3) (decHints c12_P 4 [12816]) c12_cfg c12_l_3 c12_n_3 rfl (by decide +kernel)
def c12_x_4 := toC16 c12_d_4
set_option maxRecDepth 32768 in
theorem c12_n_4 : 3 = c12_d_4.length := by decide +kernel
def c12_d_5 : List (List Nat) := [[Qf,Qe,Qb,Qa]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c12_l_5 : LevelN true c12_T 5 c12_d_5 := levelStep_fast (nl := 3) (nx := c12_x_4) (decHints c12_P 5 [267040]) c12_cfg c12_l_4 c12_n_4 rfl (by decide +kernel)
def c12_x_5 := toC16 c12_d_5
set_option maxRecDepth 32768 in
theorem c12_n_5 : 1 = c12_d_5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c12_L : LowN true c12_R c12_T 6 := lowSearch c12_B c12_l_5 (by decide +kernel)

def c11_T : Nat := 9078225440266278384
def c11_R : List Nat := [0,1,2,3,4]
def c11_E : List (Nat × Nat × Nat) := [(0,8,9),(1,16,18),(2,0,4),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem c11_B : baseOK c11_T c11_R c11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c11_s_0 : SliceProp true c11_R c11_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) c11_B c12_B c12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c11_s_1 : SliceProp true c11_R c11_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) c11_B c5_B c5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c11_s_2 : SliceProp true c11_R c11_T (12249790989299875840,3,[1,2],false) := mkSlice (w := 25) c11_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c11_s_3 : SliceProp true c11_R c11_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) c11_B c9_B c9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c11_s_4 : SliceProp true c11_R c11_T (56294136361779,3,[0,2,3],false) := mkSlice (w := 0) c11_B c4_B c4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c11_s_5 : SliceProp true c11_R c11_T (225176545447116,3,[0,2,3],false) := mkSlice (w := 2) c11_B c4_B c4_L (by decide +kernel)
def c11_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false),(14757395258967641292,5,[0,2,3,4],false),(12249790989299875840,3,[1,2],false),(18446462603027742720,6,[0,1,2,3],false),(56294136361779,3,[0,2,3],false),(225176545447116,3,[0,2,3],false)]
theorem c11_Z_ok : ∀ s ∈ c11_Z, SliceProp true c11_R c11_T s := by
  intro s hs
  unfold c11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c11_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c11_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c11_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c11_s_5
  exact absurd hs (by simp)
def c11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(2,0,1)]),(4,[]),(1,[(0,0,2)]),(0,[(0,0,1)]),(3,[(0,1,2)]),(0,[(0,1,2)]),(0,[(0,0,1),(2,3,4)]),(5,[]),(0,[(2,0,1),(2,2,4)])]
def c11_t : Tabs := (c11_C.map (mkCut true c11_Z),[],[[]],[4,5,6,7,8,10,12,14,18,19,20,21,22,23,24,26,27,28,29,30],[0,1,2,3,9,11,13,15,16,17,25,31])
set_option maxHeartbeats 0 in
theorem c11_tp : TabsP true c11_R c11_T c11_t := mkTabsP (cutsGood c11_Z_ok (by decide +kernel)) (by decide +kernel)
def c11_PM : List Nat := [16,32,64,128,256,1024,4096,16384,262144,524288,1048576,2097152,4194304,8388608,16777216,67108864,134217728,268435456,536870912,1073741824]
def c11_QM : List Nat := [1,2,4,8,512,2048,8192,32768,65536,131072,33554432,2147483648]
def c11_C16 := toC16 c11_t.cuts
def c11_K16 := toC16 (c11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c11_cfg : DagCfg true c11_R c11_T c11_E c11_t 13 13 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) c11_PM c11_QM c11_C16 c11_K16 := mkDagCfg c11_B c11_tp (by decide +kernel)
def c11_P : List (List Nat) := [[5,2,1,0,13,14,15,12,4,19,17,18,16,3,10,11],[20,6,7,8,21,9]]
def c11_d_4 : List (List Nat) := [[JX,Qy,Qe,Qb,Qc],[KH,Qy,Qe,Qb,Qa]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c11_l_4 : LevelN true c11_T 4 c11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints c11_P 1 [3]) c11_cfg (LevelN_nil true c11_T 3) rfl rfl (by decide +kernel)
def c11_x_4 := toC16 c11_d_4
set_option maxRecDepth 32768 in
theorem c11_n_4 : 2 = c11_d_4.length := by decide +kernel
def c11_d_5 : List (List Nat) := [[Jb,Qy,Qe,Qb,Qa,Qc],[Q6,Qy,Qe,Qb,Qc],[Q6,Qf,Qe,Qj,Qb,Qc],[Ks,Qf,Qe,Qb,Qa,Qc],[JX,Qf,Qe,Qb,Qa,Qc],[KH,Qf,Qe,Qb,Qa],[Qy,Q1,Qe,Qb,Qa,Qc],[Qf,Qe,Qb,JV,Qa,Qc],[Qf,Qe,Qb,KP,Qa,Qc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c11_l_5 : LevelN true c11_T 5 c11_d_5 := levelStep_fast (nl := 2) (nx := c11_x_4) (decHints c11_P 12 [33004060725821459]) c11_cfg c11_l_4 c11_n_4 rfl (by decide +kernel)
def c11_x_5 := toC16 c11_d_5
set_option maxRecDepth 32768 in
theorem c11_n_5 : 9 = c11_d_5.length := by decide +kernel
def c11_d_6 : List (List Nat) := [[Jb,Qf,Qe,Qb,Qa,Qc],[Q6,Qf,Qe,Qb,Qa,Qc],[Qy,Qe,Qb,Qa,Qc],[Qf,Q1,Qe,Qb,Qa,Qc],[Qf,Qz,Qe,Qb,Qa,Qc],[Qf,Qe,Qj,Qb,Qa,Qc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c11_l_6 : LevelN true c11_T 6 c11_d_6 := levelStep_fast (nl := 9) (nx := c11_x_5) (decHints c11_P 59 [2314995482970038403,13048172313832333328,72632676100612247,2315038293946866587,1633]) c11_cfg c11_l_5 c11_n_5 rfl (by decide +kernel)
def c11_x_6 := toC16 c11_d_6
set_option maxRecDepth 32768 in
theorem c11_n_6 : 6 = c11_d_6.length := by decide +kernel
def c11_d_7 : List (List Nat) := [[Qf,Qe,Qb,Qa,Qc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c11_l_7 : LevelN true c11_T 7 c11_d_7 := levelStep_fast (nl := 6) (nx := c11_x_6) (decHints c11_P 13 [13047124598506789731,2]) c11_cfg c11_l_6 c11_n_6 rfl (by decide +kernel)
def c11_x_7 := toC16 c11_d_7
set_option maxRecDepth 32768 in
theorem c11_n_7 : 1 = c11_d_7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c11_L : LowN true c11_R c11_T 8 := lowSearch c11_B c11_l_7 (by decide +kernel)

def c14_T : Nat := 12442509728149187756
def c14_R : List Nat := [0,1,2]
def c14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem c14_B : baseOK c14_T c14_R c14_E = true := by decide +kernel
def c14_Z : List SliceD := []
theorem c14_Z_ok : ∀ s ∈ c14_Z, SliceProp true c14_R c14_T s := fun _ h => by cases h
def c14_C : List (Nat × List (Nat × Nat × Nat)) := []
def c14_t : Tabs := (c14_C.map (mkCut true c14_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem c14_tp : TabsP true c14_R c14_T c14_t := mkTabsP (cutsGood c14_Z_ok (by decide +kernel)) (by decide +kernel)
def c14_PM : List Nat := [4,8,32,128]
def c14_QM : List Nat := [1,2,16,64]
def c14_C16 := toC16 c14_t.cuts
def c14_K16 := toC16 (c14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c14_cfg : DagCfg true c14_R c14_T c14_E c14_t 0 0 15 4 4 16 4369 65535 c14_PM c14_QM c14_C16 c14_K16 := mkDagCfg c14_B c14_tp (by decide +kernel)
def c14_P : List (List Nat) := [[1048576]]
def c14_d_2 : List (List Nat) := [[Qf,Qe,Qb]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c14_l_2 : LevelN true c14_T 2 c14_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints c14_P 1 [0]) c14_cfg (LevelN_nil true c14_T 1) rfl rfl (by decide +kernel)
def c14_x_2 := toC16 c14_d_2
set_option maxRecDepth 32768 in
theorem c14_n_2 : 1 = c14_d_2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c14_L : LowN true c14_R c14_T 3 := lowSearch c14_B c14_l_2 (by decide +kernel)

def c13_T : Nat := 4538549735819848432
def c13_R : List Nat := [0,1,2,3,4]
def c13_E : List (Nat × Nat × Nat) := [(0,8,9),(1,13,15),(2,0,4),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem c13_B : baseOK c13_T c13_R c13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c13_s_0 : SliceProp true c13_R c13_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) c13_B c12_B c12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c13_s_1 : SliceProp true c13_R c13_T (12297641735351828480,5,[1,2,3],false) := mkSlice (w := 17) c13_B c8_B c8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c13_s_2 : SliceProp true c13_R c13_T (150117696964744,3,[2,3],false) := mkSlice (w := 3) c13_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c13_s_3 : SliceProp true c13_R c13_T (6124895494649937920,3,[1,2],false) := mkSlice (w := 24) c13_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c13_s_4 : SliceProp true c13_R c13_T (56294136361779,3,[0,2,3],false) := mkSlice (w := 0) c13_B c14_B c14_L (by decide +kernel)
def c13_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false),(12297641735351828480,5,[1,2,3],false),(150117696964744,3,[2,3],false),(6124895494649937920,3,[1,2],false),(56294136361779,3,[0,2,3],false)]
theorem c13_Z_ok : ∀ s ∈ c13_Z, SliceProp true c13_R c13_T s := by
  intro s hs
  unfold c13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c13_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c13_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c13_s_4
  exact absurd hs (by simp)
def c13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(0,[(2,0,1)]),(0,[(0,0,1)]),(1,[(0,0,1)]),(0,[(0,1,2)]),(0,[(2,0,1),(2,2,4)])]
def c13_t : Tabs := (c13_C.map (mkCut true c13_Z),[],[[]],[4,5,6,7,9,11,13,18,19,20,21,22,23,25,26,27,28,29],[0,1,2,3,8,10,12,14,15,16,17,24,30,31])
set_option maxHeartbeats 0 in
theorem c13_tp : TabsP true c13_R c13_T c13_t := mkTabsP (cutsGood c13_Z_ok (by decide +kernel)) (by decide +kernel)
def c13_PM : List Nat := [16,32,64,128,512,2048,8192,262144,524288,1048576,2097152,4194304,8388608,33554432,67108864,134217728,268435456,536870912]
def c13_QM : List Nat := [1,2,4,8,256,1024,4096,16384,32768,65536,131072,16777216,1073741824,2147483648]
def c13_C16 := toC16 c13_t.cuts
def c13_K16 := toC16 (c13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c13_cfg : DagCfg true c13_R c13_T c13_E c13_t 10 10 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) c13_PM c13_QM c13_C16 c13_K16 := mkDagCfg c13_B c13_tp (by decide +kernel)
def c13_P : List (List Nat) := [[2,4,3,10,0,1,9,13,12,14,11,5,6,7,8]]
def c13_d_5 : List (List Nat) := [[Q6,Qf,Qe,Qj,Qb,Qc],[Ks,Qf,Qe,Qb,Qa,Qc],[JX,Qf,Qe,Qb,Qa,Qc],[Qf,Qe,Qb,JV,Qa,Qc],[Qf,Qe,Qb,KP,Qa,Qc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c13_l_5 : LevelN true c13_T 5 c13_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints c13_P 4 [25892]) c13_cfg (LevelN_nil true c13_T 4) rfl rfl (by decide +kernel)
def c13_x_5 := toC16 c13_d_5
set_option maxRecDepth 32768 in
theorem c13_n_5 : 5 = c13_d_5.length := by decide +kernel
def c13_d_6 : List (List Nat) := [[Jb,Qf,Qe,Qb,Qa,Qc],[Q6,Qf,Qe,Qb,Qa,Qc],[Qf,Q1,Qe,Qb,Qa,Qc],[Qf,Qz,Qe,Qb,Qa,Qc],[Qf,Qe,Qj,Qb,Qa,Qc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c13_l_6 : LevelN true c13_T 6 c13_d_6 := levelStep_fast (nl := 5) (nx := c13_x_5) (decHints c13_P 49 [2310364248391352580,13267887083972927745,82102874180493570,209409]) c13_cfg c13_l_5 c13_n_5 rfl (by decide +kernel)
def c13_x_6 := toC16 c13_d_6
set_option maxRecDepth 32768 in
theorem c13_n_6 : 5 = c13_d_6.length := by decide +kernel
def c13_d_7 : List (List Nat) := [[Qf,Qe,Qb,Qa,Qc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c13_l_7 : LevelN true c13_T 7 c13_d_7 := levelStep_fast (nl := 5) (nx := c13_x_6) (decHints c13_P 12 [99132181252180]) c13_cfg c13_l_6 c13_n_6 rfl (by decide +kernel)
def c13_x_7 := toC16 c13_d_7
set_option maxRecDepth 32768 in
theorem c13_n_7 : 1 = c13_d_7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c13_L : LowN true c13_R c13_T 8 := lowSearch c13_B c13_l_7 (by decide +kernel)

def c15_T : Nat := 11092535140867414512
def c15_R : List Nat := [0,1,2,3]
def c15_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem c15_B : baseOK c15_T c15_R c15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c15_s_0 : SliceProp true c15_R c15_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) c15_B c4_B c4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c15_s_1 : SliceProp true c15_R c15_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) c15_B c14_B c14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c15_s_2 : SliceProp true c15_R c15_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) c15_B c14_B c14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c15_s_3 : SliceProp true c15_R c15_T (1080880403494997760,3,[0,1],true) := mkSlice (w := 8) c15_B c3_B c3_L (by decide +kernel)
def c15_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(14757395258967641292,3,[0,2,3],false),(12297829382473034410,3,[1,2,3],false),(1080880403494997760,3,[0,1],true)]
theorem c15_Z_ok : ∀ s ∈ c15_Z, SliceProp true c15_R c15_T s := by
  intro s hs
  unfold c15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c15_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c15_s_3
  exact absurd hs (by simp)
def c15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def c15_t : Tabs := (c15_C.map (mkCut true c15_Z),[],[[]],[4,5,6,7,8,11,12,15],[0,1,2,3,9,10,13,14])
set_option maxHeartbeats 0 in
theorem c15_tp : TabsP true c15_R c15_T c15_t := mkTabsP (cutsGood c15_Z_ok (by decide +kernel)) (by decide +kernel)
def c15_PM : List Nat := [16,32,64,128,256,2048,4096,32768]
def c15_QM : List Nat := [1,2,4,8,512,1024,8192,16384]
def c15_C16 := toC16 c15_t.cuts
def c15_K16 := toC16 (c15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c15_cfg : DagCfg true c15_R c15_T c15_E c15_t 4 4 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) c15_PM c15_QM c15_C16 c15_K16 := mkDagCfg c15_B c15_tp (by decide +kernel)
def c15_P : List (List Nat) := [[0,1,2,3]]
def c15_d_5 : List (List Nat) := [[Qf,Qe,Qb,Qa]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c15_l_5 : LevelN true c15_T 5 c15_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints c15_P 4 [12816]) c15_cfg (LevelN_nil true c15_T 4) rfl rfl (by decide +kernel)
def c15_x_5 := toC16 c15_d_5
set_option maxRecDepth 32768 in
theorem c15_n_5 : 1 = c15_d_5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c15_L : LowN true c15_R c15_T 6 := lowSearch c15_B c15_l_5 (by decide +kernel)

def c0_T : Nat := 2304154091063475968
def c0_R : List Nat := [0,1,2,3,4,5]
def c0_E : List (Nat × Nat × Nat) := [(0,16,17),(1,16,18),(2,27,31),(3,0,8),(4,0,16),(5,4,36)]
set_option maxHeartbeats 0 in
theorem c0_B : baseOK c0_T c0_R c0_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem c0_s_0 : SliceProp true c0_R c0_T (17361641481138401520,9,[0,1,3,4,5],false) := mkSlice (w := 4) c0_B c1_B c1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_1 : SliceProp true c0_R c0_T (18446744069414584320,9,[0,1,2,3,4],false) := mkSlice (w := 32) c0_B c7_B c7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_2 : SliceProp true c0_R c0_T (6148914691236517205,8,[1,2,3,4,5],false) := mkSlice (w := 0) c0_B c11_B c11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_3 : SliceProp true c0_R c0_T (14757395258967641292,8,[0,2,3,4,5],false) := mkSlice (w := 2) c0_B c13_B c13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_4 : SliceProp true c0_R c0_T (3689348814741910323,8,[0,2,3,4,5],false) := mkSlice (w := 0) c0_B c11_B c11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_5 : SliceProp true c0_R c0_T (18446462598732840960,7,[0,1,2,3],true) := mkSlice (w := 48) c0_B c10_B c10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_6 : SliceProp true c0_R c0_T (4919131752989213764,6,[2,3,4,5],false) := mkSlice (w := 2) c0_B c12_B c12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_7 : SliceProp true c0_R c0_T (12297829382473034410,8,[1,2,3,4,5],false) := mkSlice (w := 1) c0_B c13_B c13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_8 : SliceProp true c0_R c0_T (2459565876494606882,6,[2,3,4,5],false) := mkSlice (w := 1) c0_B c12_B c12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_9 : SliceProp true c0_R c0_T (4042322160,7,[0,1,3,4],false) := mkSlice (w := 4) c0_B c2_B c2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_10 : SliceProp true c0_R c0_T (252645135,6,[0,1,3,4],false) := mkSlice (w := 0) c0_B c15_B c15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_11 : SliceProp true c0_R c0_T (9838263503687778304,5,[2,3,4],false) := mkSlice (w := 35) c0_B c8_B c8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_12 : SliceProp true c0_R c0_T (3689348813882916864,6,[0,2,3,4],false) := mkSlice (w := 32) c0_B c9_B c9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_13 : SliceProp true c0_R c0_T (251658240,3,[0,1],true) := mkSlice (w := 24) c0_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_14 : SliceProp true c0_R c0_T (2459528346497712128,3,[2,3],false) := mkSlice (w := 49) c0_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_15 : SliceProp true c0_R c0_T (15728640,3,[0,1],true) := mkSlice (w := 20) c0_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_16 : SliceProp true c0_R c0_T (983040,3,[0,1],true) := mkSlice (w := 16) c0_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_17 : SliceProp true c0_R c0_T (4919056692995424256,3,[2,3],false) := mkSlice (w := 50) c0_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_18 : SliceProp true c0_R c0_T (6148914689804861440,6,[1,2,3,4],false) := mkSlice (w := 32) c0_B c9_B c9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_19 : SliceProp true c0_R c0_T (2155905152,3,[3,4],false) := mkSlice (w := 7) c0_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_20 : SliceProp true c0_R c0_T (202116108,3,[0,3,4],false) := mkSlice (w := 2) c0_B c14_B c14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_21 : SliceProp true c0_R c0_T (168430090,3,[1,3,4],false) := mkSlice (w := 1) c0_B c14_B c14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_22 : SliceProp true c0_R c0_T (84215045,3,[1,3,4],false) := mkSlice (w := 0) c0_B c4_B c4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_23 : SliceProp true c0_R c0_T (4222124650659840,3,[0,1],true) := mkSlice (w := 48) c0_B c3_B c3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_24 : SliceProp true c0_R c0_T (3472328296227680304,5,[0,3,4,5],false) := mkSlice (w := 4) c0_B c5_B c5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_25 : SliceProp true c0_R c0_T (50529027,3,[0,3,4],false) := mkSlice (w := 0) c0_B c4_B c4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_26 : SliceProp true c0_R c0_T (5787213827046133840,5,[1,3,4,5],false) := mkSlice (w := 4) c0_B c5_B c5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_27 : SliceProp true c0_R c0_T (4629771061636907072,3,[3,4,5],false) := mkSlice (w := 6) c0_B c6_B c6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem c0_s_28 : SliceProp true c0_R c0_T (808464432,3,[0,3,4],false) := mkSlice (w := 4) c0_B c4_B c4_L (by decide +kernel)
def c0_Z : List SliceD := [(17361641481138401520,9,[0,1,3,4,5],false),(18446744069414584320,9,[0,1,2,3,4],false),(6148914691236517205,8,[1,2,3,4,5],false),(14757395258967641292,8,[0,2,3,4,5],false),(3689348814741910323,8,[0,2,3,4,5],false),(18446462598732840960,7,[0,1,2,3],true),(4919131752989213764,6,[2,3,4,5],false),(12297829382473034410,8,[1,2,3,4,5],false),(2459565876494606882,6,[2,3,4,5],false),(4042322160,7,[0,1,3,4],false),(252645135,6,[0,1,3,4],false),(9838263503687778304,5,[2,3,4],false),(3689348813882916864,6,[0,2,3,4],false),(251658240,3,[0,1],true),(2459528346497712128,3,[2,3],false),(15728640,3,[0,1],true),(983040,3,[0,1],true),(4919056692995424256,3,[2,3],false),(6148914689804861440,6,[1,2,3,4],false),(2155905152,3,[3,4],false),(202116108,3,[0,3,4],false),(168430090,3,[1,3,4],false),(84215045,3,[1,3,4],false),(4222124650659840,3,[0,1],true),(3472328296227680304,5,[0,3,4,5],false),(50529027,3,[0,3,4],false),(5787213827046133840,5,[1,3,4,5],false),(4629771061636907072,3,[3,4,5],false),(808464432,3,[0,3,4],false)]
theorem c0_Z_ok : ∀ s ∈ c0_Z, SliceProp true c0_R c0_T s := by
  intro s hs
  unfold c0_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact c0_s_28
  exact absurd hs (by simp)
def c0_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(0,[(2,0,3)]),(5,[]),(6,[]),(7,[]),(0,[(2,1,3)]),(8,[]),(0,[(2,2,3)]),(9,[]),(0,[(2,0,2)]),(1,[(2,0,3)]),(0,[(2,1,2)]),(1,[(2,1,3)]),(10,[]),(1,[(2,2,3)]),(0,[(3,2,3)]),(0,[(2,0,1)]),(1,[(2,0,1)]),(1,[(3,1,2)]),(11,[]),(0,[(3,1,2)]),(1,[(3,1,3)]),(0,[(3,1,3)]),(0,[(3,0,1)]),(1,[(3,0,1)]),(1,[(3,0,2)]),(0,[(3,0,2)]),(1,[(3,0,3)]),(0,[(3,0,3)]),(0,[(0,0,1)]),(1,[(0,0,1)]),(1,[(0,0,2)]),(0,[(0,0,2)]),(1,[(0,0,3)]),(0,[(0,0,3)]),(12,[]),(1,[(0,1,2)]),(0,[(0,1,2)]),(1,[(0,1,3)]),(0,[(0,1,3)]),(1,[(1,0,1)]),(0,[(1,0,1)]),(1,[(0,2,3)]),(0,[(0,2,3)]),(0,[(1,0,2)]),(1,[(1,0,3)]),(0,[(1,1,2)]),(1,[(1,1,3)]),(0,[(1,0,3)]),(0,[(1,1,3)]),(0,[(1,2,3)]),(4,[(0,0,3)]),(13,[]),(5,[(2,1,3)]),(14,[]),(5,[(2,2,3)]),(2,[(2,1,2)]),(3,[(2,1,2)]),(4,[(2,1,2)]),(6,[(2,0,1)]),(15,[]),(16,[]),(3,[(0,1,2)]),(4,[(0,1,2)]),(5,[(0,2,3)]),(2,[(0,1,2)]),(2,[(0,0,3)]),(5,[(2,0,3)]),(7,[(2,1,2)]),(8,[(2,0,1)]),(17,[]),(7,[(0,1,2)]),(2,[(2,1,3)]),(4,[(2,1,3)]),(5,[(2,0,1)]),(3,[(2,1,3)]),(5,[(3,1,3)]),(5,[(3,0,1)]),(7,[(2,1,3)]),(5,[(3,0,3)]),(5,[(0,0,1)]),(5,[(0,0,3)]),(5,[(0,1,3)]),(5,[(1,0,1)]),(5,[(1,0,3)]),(5,[(1,1,3)]),(2,[(2,2,3)]),(4,[(2,2,3)]),(3,[(2,2,3)]),(2,[(0,2,3)]),(0,[(2,0,1),(2,2,3)]),(5,[(3,1,2)]),(7,[(2,2,3)]),(7,[(0,2,3)]),(0,[(3,0,1),(2,2,3)]),(5,[(3,0,2)]),(0,[(0,0,1),(2,2,3)]),(5,[(0,0,2)]),(5,[(0,1,2)]),(0,[(1,0,1),(2,2,3)]),(18,[]),(19,[]),(9,[(0,0,1)]),(9,[(1,0,1)]),(7,[(3,2,3)]),(2,[(3,2,3)]),(3,[(3,2,3)]),(11,[(3,1,2)]),(4,[(3,2,3)]),(9,[(2,0,2)]),(0,[(2,0,2),(3,1,3)]),(9,[(3,1,3)]),(0,[(2,0,2),(3,0,3)]),(9,[(3,0,3)]),(0,[(2,0,2),(0,1,2)]),(0,[(2,0,2),(0,1,3)]),(9,[(0,1,3)]),(2,[(0,1,3)]),(3,[(0,1,3)]),(4,[(0,1,3)]),(3,[(0,2,3)]),(4,[(0,2,3)]),(2,[(1,2,3)]),(9,[(2,1,2)]),(0,[(2,1,2),(3,1,3)]),(0,[(3,0,3),(2,1,2)]),(0,[(0,0,2),(2,1,2)]),(0,[(0,0,3),(2,1,2)]),(9,[(0,0,3)]),(7,[(0,1,3)]),(4,[(1,2,3)]),(0,[(1,0,1),(3,2,5)]),(10,[(2,0,1)]),(11,[(2,0,1)]),(1,[(2,0,1),(2,2,3)]),(20,[]),(10,[(3,0,1)]),(1,[(3,0,1),(2,2,3)]),(21,[]),(10,[(0,0,1)]),(1,[(0,0,1),(2,2,3)]),(22,[]),(1,[(1,0,1),(2,2,3)]),(10,[(1,0,1)]),(23,[]),(9,[(3,2,3)]),(0,[(2,0,1),(3,2,3)]),(0,[(3,1,3),(3,2,3)]),(0,[(3,0,1),(3,2,3)]),(0,[(3,0,3),(3,2,3)]),(0,[(0,0,1),(3,2,3)]),(0,[(0,0,3),(3,2,3)]),(0,[(0,1,3),(3,2,3)]),(0,[(1,0,1),(3,2,3)]),(0,[(1,0,3),(3,2,5)]),(0,[(1,1,3),(3,2,5)]),(9,[(2,0,1)]),(9,[(3,0,1)]),(9,[(0,2,3)]),(9,[(1,0,2)]),(9,[(1,1,2)]),(6,[(0,0,1)]),(8,[(0,0,1)]),(5,[(3,2,3)]),(0,[(2,0,1),(3,0,3)]),(0,[(2,0,1),(0,1,3)]),(1,[(2,0,1),(0,2,3)]),(0,[(2,0,1),(0,2,3)]),(0,[(2,0,1),(1,2,3)]),(3,[(1,2,3)]),(0,[(0,1,3),(2,0,5)]),(0,[(3,0,3),(3,1,2)]),(0,[(0,0,3),(3,1,2)]),(0,[(3,1,2),(0,1,3)]),(9,[(3,1,2)]),(0,[(0,1,3),(2,2,5)]),(0,[(3,0,1),(3,1,3)]),(0,[(3,0,2),(3,1,3)]),(0,[(3,0,3),(3,1,3)]),(0,[(0,0,1),(3,1,3)]),(0,[(3,1,3),(2,0,5)]),(0,[(0,0,2),(3,1,3)]),(0,[(0,0,3),(3,1,3)]),(0,[(3,1,3),(1,0,5)]),(0,[(0,1,2),(3,1,3)]),(0,[(3,1,3),(2,2,5)]),(0,[(0,1,3),(3,1,3)]),(6,[(0,1,2)]),(0,[(3,1,3),(1,2,5)]),(0,[(1,0,3),(3,1,5)]),(0,[(1,2,3),(3,1,5)]),(0,[(0,1,2),(2,3,5)]),(0,[(3,0,1),(0,0,3)]),(1,[(3,0,1),(0,2,3)]),(0,[(3,0,1),(0,2,3)]),(0,[(3,0,1),(1,2,3)]),(7,[(1,2,3)]),(0,[(0,0,3),(2,1,5)]),(0,[(3,0,2),(0,0,3)]),(0,[(3,0,2),(0,1,3)]),(9,[(3,0,2)]),(0,[(0,0,3),(2,2,5)]),(0,[(0,0,1),(3,0,3)]),(0,[(3,0,3),(2,1,5)]),(0,[(0,0,2),(3,0,3)]),(0,[(3,0,3),(2,2,5)]),(0,[(0,0,3),(3,0,3)]),(0,[(3,0,3),(0,1,3)]),(8,[(0,1,2)]),(0,[(3,0,3),(0,1,2)]),(0,[(3,0,3),(1,1,5)]),(0,[(3,0,3),(1,2,5)]),(0,[(1,1,3),(3,0,5)]),(0,[(1,2,3),(3,0,5)]),(0,[(0,0,2),(2,3,5)]),(0,[(0,0,1),(2,2,5)]),(0,[(0,0,1),(2,3,5)]),(1,[(0,0,1),(0,2,3)]),(0,[(0,0,1),(0,2,3)]),(0,[(0,0,1),(1,2,3)]),(0,[(0,0,1),(1,0,1)]),(0,[(0,0,2),(0,1,3)]),(9,[(0,0,2)]),(0,[(0,0,3),(0,1,2)]),(0,[(0,0,3),(0,1,3)]),(0,[(0,0,3),(1,1,5)]),(0,[(1,0,1),(0,0,3)]),(0,[(0,0,3),(1,2,5)]),(0,[(1,0,2),(0,0,3)]),(0,[(2,2,3),(2,0,5)]),(0,[(2,1,3),(2,0,5)]),(0,[(1,1,3),(0,0,5)]),(0,[(1,2,3),(0,0,5)]),(0,[(3,0,2),(2,3,5)]),(0,[(3,0,1),(2,2,5)]),(0,[(3,0,1),(2,3,5)]),(9,[(0,1,2)]),(0,[(0,1,3),(1,0,5)]),(0,[(1,0,1),(0,1,3)]),(0,[(0,1,3),(1,2,5)]),(0,[(1,1,2),(0,1,3)]),(0,[(2,2,3),(2,1,5)]),(0,[(2,0,3),(2,1,5)]),(0,[(1,0,3),(0,1,5)]),(0,[(1,2,3),(0,1,5)]),(0,[(3,1,2),(2,3,5)]),(0,[(2,0,1),(2,2,5)]),(0,[(2,0,1),(2,3,5)]),(0,[(1,0,1),(0,2,5)]),(0,[(1,0,1),(0,3,5)]),(1,[(1,0,1),(0,2,3)]),(0,[(1,0,1),(0,2,3)]),(0,[(1,0,1),(1,2,3)]),(0,[(1,2,4)]),(0,[(2,1,3),(2,2,5)]),(0,[(2,0,3),(2,2,5)]),(0,[(1,0,3),(0,2,5)]),(0,[(1,1,3),(0,2,5)]),(0,[(2,0,3),(1,2,5)]),(0,[(2,1,3),(1,2,5)]),(1,[(2,2,3),(2,4,5)]),(0,[(2,1,2),(2,3,5)]),(0,[(2,0,2),(2,3,5)]),(0,[(1,0,2),(0,3,5)]),(0,[(1,1,2),(0,3,5)]),(5,[(1,2,3)]),(9,[(1,2,3)]),(1,[(1,2,3)]),(0,[(2,0,3),(1,1,5)]),(0,[(2,2,3),(1,1,5)]),(0,[(2,1,3),(1,0,5)]),(0,[(2,2,3),(1,0,5)]),(4,[(0,1,2),(2,4,5)]),(2,[(0,1,2),(2,4,5)]),(24,[]),(11,[(2,1,2)]),(2,[(0,2,3),(3,2,3)]),(7,[(0,2,3),(3,2,3)]),(9,[(2,2,3)]),(25,[]),(0,[(0,0,1),(1,0,1),(2,2,3)]),(0,[(3,0,1),(2,2,3),(2,3,5)]),(0,[(2,0,1),(2,2,3),(2,3,5)]),(11,[(0,1,2)]),(26,[]),(0,[(1,0,1),(3,2,3),(0,5,6)]),(2,[(3,2,3),(3,1,5)]),(7,[(3,2,3),(3,1,5)]),(2,[(2,1,2),(0,3,5)]),(3,[(2,1,2),(0,3,5)]),(7,[(2,1,2),(0,3,5)]),(4,[(2,1,2),(0,3,5)]),(2,[(0,0,3),(2,1,2)]),(9,[(0,1,3),(2,0,4)]),(4,[(0,0,3),(2,1,2)]),(9,[(0,0,3),(2,1,4)]),(2,[(2,1,2),(2,3,5)]),(11,[(1,1,2)]),(7,[(2,1,2),(2,3,5)]),(2,[(0,2,3),(1,1,5)]),(2,[(0,2,3),(2,1,5)]),(3,[(0,2,3),(2,1,5)]),(7,[(0,2,3),(1,1,5)]),(7,[(0,2,3),(2,1,5)]),(4,[(0,2,3),(2,1,5)]),(9,[(2,0,1),(3,2,3)]),(9,[(3,0,1),(3,2,3)]),(9,[(0,0,1),(3,2,3)]),(9,[(1,0,1),(3,2,3)]),(2,[(0,0,3),(3,2,3)]),(3,[(0,2,3),(3,2,3)]),(0,[(0,1,3),(3,1,3),(3,2,3)]),(4,[(0,0,3),(3,2,3)]),(4,[(0,2,3),(3,2,3)]),(0,[(0,0,3),(3,0,3),(3,2,3)]),(0,[(0,0,1),(1,0,1),(3,2,3)]),(0,[(1,0,1),(3,2,3),(0,3,5)]),(0,[(0,2,3),(3,2,3)]),(0,[(1,2,3),(3,2,3)]),(9,[(2,0,1),(0,1,3)]),(9,[(0,1,3),(3,1,3)]),(9,[(3,0,1),(0,0,3)]),(9,[(0,0,3),(3,0,3)]),(9,[(0,0,3),(1,1,4)]),(9,[(1,0,1),(0,0,3)]),(9,[(0,1,3),(1,0,4)]),(9,[(1,0,1),(0,1,3)]),(4,[(0,1,2),(2,3,5)]),(2,[(0,1,2),(2,3,5)]),(7,[(0,1,2),(2,3,5)]),(3,[(0,1,2),(2,3,5)]),(0,[(2,0,2),(2,1,2)]),(6,[(3,0,1)]),(2,[(0,0,3),(0,1,2)]),(0,[(1,0,1),(2,0,2)]),(4,[(0,0,3),(0,1,2)]),(0,[(1,0,1),(2,1,2)]),(11,[(0,0,1)]),(18,[(3,1,2)]),(12,[(3,1,2)]),(8,[(3,0,1)]),(2,[(0,1,3),(1,2,5)]),(2,[(0,1,3),(2,2,5)]),(3,[(0,1,3),(2,2,5)]),(0,[(3,1,3),(2,2,3)]),(7,[(0,1,3),(2,2,5)]),(4,[(0,1,3),(2,2,5)]),(7,[(0,1,3),(1,2,5)]),(0,[(3,0,3),(2,2,3)]),(0,[(0,0,3),(2,2,3)]),(0,[(0,1,3),(2,2,3)]),(0,[(0,2,3),(2,2,3)]),(2,[(0,1,2),(1,3,5)]),(2,[(0,2,3),(3,1,5)]),(3,[(0,1,2),(0,3,5)]),(2,[(0,1,2),(0,3,5)]),(18,[(0,1,2)]),(2,[(0,2,3),(0,1,5)]),(2,[(0,1,2),(1,2,3)]),(0,[(2,0,1),(1,2,4)]),(3,[(3,2,3),(2,1,5)]),(2,[(3,2,3),(2,1,5)]),(3,[(2,1,2),(2,3,5)]),(11,[(2,0,1),(2,2,3)]),(3,[(0,1,3),(1,2,5)]),(18,[(1,1,2)]),(0,[(0,0,3),(0,1,3),(3,1,3)]),(0,[(3,2,3),(0,1,5)]),(4,[(2,1,2),(2,3,5)]),(6,[(2,0,1),(2,2,4)]),(4,[(0,1,3),(1,2,5)]),(12,[(1,1,2)]),(27,[]),(4,[(0,2,3),(3,1,5)]),(4,[(0,1,2),(0,3,5)]),(12,[(0,1,2)]),(4,[(0,2,3),(0,1,5)]),(4,[(0,1,2),(1,3,5)]),(4,[(0,1,2),(1,2,3)]),(0,[(3,0,1),(1,2,4)]),(4,[(3,2,3),(2,1,5)]),(0,[(0,0,3),(3,0,3),(0,1,3)]),(7,[(0,1,2),(0,3,5)]),(7,[(3,2,3),(2,1,5)]),(0,[(3,2,3),(0,0,5)]),(8,[(2,0,1),(2,2,4)]),(0,[(0,0,1),(1,2,4)]),(0,[(0,0,1),(1,0,1),(0,3,6)]),(0,[(0,0,1),(1,0,1),(0,2,3)]),(0,[(0,0,1),(1,0,1),(1,2,3)]),(0,[(3,2,3),(3,0,5)]),(0,[(0,0,3),(2,1,2),(2,3,6)]),(0,[(0,0,3),(2,1,2),(1,5,6)]),(0,[(0,0,3),(0,1,3),(1,5,6)]),(0,[(0,0,3),(0,1,3),(1,0,6)]),(0,[(0,0,3),(0,1,3),(1,1,5)]),(0,[(1,0,1),(0,0,3),(0,1,3)]),(0,[(3,0,1),(0,2,3),(2,3,5)]),(0,[(2,0,2),(0,1,3),(2,3,5)]),(0,[(2,0,2),(0,1,3),(1,5,6)]),(0,[(2,0,1),(0,2,3),(2,3,5)]),(0,[(1,0,1),(1,2,3),(0,3,5)]),(0,[(1,0,1),(2,2,3),(2,5,6)]),(0,[(1,0,1),(1,2,3),(0,5,6)]),(0,[(1,0,1),(1,2,4)]),(1,[(1,0,1),(1,2,3)]),(0,[(2,0,1),(1,2,5)]),(0,[(3,0,1),(1,2,5)]),(1,[(0,2,3),(1,2,3)]),(5,[(2,1,2)]),(0,[(1,0,1),(2,2,3),(3,2,5)]),(8,[(0,0,1),(2,3,4)]),(6,[(0,0,1),(2,3,4)]),(28,[]),(3,[(0,1,2),(2,1,2)]),(3,[(2,1,2),(0,1,3)]),(7,[(2,1,2),(0,1,3)]),(2,[(0,1,2),(2,1,2)]),(7,[(2,1,2),(1,3,5)]),(4,[(0,1,2),(2,1,2)]),(2,[(2,1,2),(1,3,5)]),(0,[(0,0,1),(3,2,3),(2,3,5)]),(0,[(1,0,1),(2,0,2),(2,1,2)]),(2,[(0,0,3),(0,1,2),(2,4,6)]),(4,[(0,0,3),(0,1,2),(2,4,6)]),(0,[(0,1,3),(1,0,5),(3,2,6)]),(0,[(0,0,3),(1,1,5),(3,2,6)]),(0,[(1,0,1),(0,3,5),(1,2,6)]),(0,[(1,0,1),(0,0,3),(3,2,5)]),(0,[(1,0,1),(0,1,3),(3,2,5)]),(0,[(1,0,1),(0,2,3),(3,2,5)]),(7,[(0,1,2),(1,3,5)]),(3,[(0,1,2),(1,2,3)]),(0,[(1,0,1),(1,2,3),(3,2,5)]),(0,[(1,0,1),(1,2,4),(3,2,5)]),(7,[(0,2,3),(3,1,5)]),(0,[(1,0,1),(0,2,3),(2,5,6)]),(11,[(2,1,2),(2,0,3)]),(5,[(1,0,1),(3,2,3)]),(2,[(0,0,3),(0,1,2),(2,3,6)]),(4,[(0,0,3),(0,1,2),(2,3,6)]),(0,[(1,0,1),(0,3,5),(3,2,6)]),(0,[(1,0,1),(0,3,5),(0,2,6)]),(0,[(1,0,1),(0,3,5),(2,2,6)]),(11,[(0,0,1),(1,0,1)]),(11,[(3,1,2),(2,0,3)]),(18,[(0,1,2),(1,1,2)]),(0,[(0,0,1),(1,0,1),(1,2,4)]),(12,[(2,1,2),(2,3,4)]),(0,[(2,0,1),(1,2,3),(2,3,5)]),(1,[(1,0,1),(0,2,3),(1,2,3)]),(5,[(1,0,1),(1,2,3)]),(0,[(1,0,1),(3,2,5),(2,3,6)]),(12,[(0,1,2),(1,1,2)])]
def c0_t : Tabs := (c0_C.map (mkCut true c0_Z),[],[[]],[8,9,10,11,12,13,14,15,16,19,20,23,24,27,28,36,37,38,39,40,41,42,43,44,45,46,47,48,51,52,53,54,55,56,57,58,59,60],[0,1,2,3,4,5,6,7,17,18,21,22,25,26,29,30,31,32,33,34,35,49,50,61,62,63])
set_option maxHeartbeats 0 in
theorem c0_tp : TabsP true c0_R c0_T c0_t := mkTabsP (cutsGood c0_Z_ok (by decide +kernel)) (by decide +kernel)
def c0_PM : List Nat := [256,512,1024,2048,4096,8192,16384,32768,65536,524288,1048576,8388608,16777216,134217728,268435456,68719476736,137438953472,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,140737488355328,281474976710656,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968,72057594037927936,144115188075855872,288230376151711744,576460752303423488,1152921504606846976]
def c0_QM : List Nat := [1,2,4,8,16,32,64,128,131072,262144,2097152,4194304,33554432,67108864,536870912,1073741824,2147483648,4294967296,8589934592,17179869184,34359738368,562949953421312,1125899906842624,2305843009213693952,4611686018427387904,9223372036854775808]
def c0_C16 := toC16 c0_t.cuts
def c0_K16 := toC16 (c0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c0_cfg : DagCfg true c0_R c0_T c0_E c0_t 458 458 67108863 38 26 67108864 (ofL [4503599694479361,17592186306560,68719477760,18014398777917444,70368745226240,274877911040,72057595111669776,281474980904960,1099511644160,288230380446679104,1125899923619840,4398046576640,17179869440,4503599694479361,17592186306560,68719477760,4]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,268435455]) c0_PM c0_QM c0_C16 c0_K16 := mkDagCfg c0_B c0_tp (by decide +kernel)
def c0_P : List (List Nat) := [[56,58,64,105,74,23,6,7,10,17,139,2,4,65,3,8],[12,145,39,142,283,165,166,66,104,67,108,63,120,132,60,148],[61,75,70,55,93,69,97,68,38,73,43,109,140,62,136,110],[143,26,32,124,72,0,276,341,125,333,112,59,331,191,212,121],[115,117,277,122,332,87,334,111,123,19,133,415,47,278,416,287],[45,373,300,347,302,1,81,345,389,346,20,33,369,71,27,443],[280,83,57,11,288,78,84,427,137,281,337,351,448,171,198,222],[255,157,88,85,86,80,339,152,154,392,147,150,89,459,284,319],[428,297,299,360,94,103,349,174,366,201,54,98,100,21,479,465],[368,190,460,535,501,502,296,313,342,210,13,467,470,472,471,478],[497,505,514,229,241,289,350,379,253,228,15,36,458,461,462,464],[500,469,519,529,480,483,487,527,504,509,525,712,552,559,598,30],[41,48,50,496,506,477,520,463,466,476,468,486,511,516,526,314],[316,551,548,444,615,616,662,269,725,256,298,239,173,24,521,517],[473,484,532,488,530,492,493,498,510,518,537,538,531,539,391,541],[545,560,567,587,592,374,375,665,668,670,372,704,705,711,688,719],[718,172,199,223,169,196,230,242,251,46,126]]
def c0_d_4 : List (List Nat) := [[Qu,Qi,Qq,Qa,Ku],[Qu,Qi,Qq,Qx,Qd],[Qi,Qq,Qj,Ku,QC]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_4 : LevelN true c0_T 4 c0_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints c0_P 1 [173]) c0_cfg (LevelN_nil true c0_T 3) rfl rfl (by decide +kernel)
def c0_x_4 := toC16 c0_d_4
set_option maxRecDepth 32768 in
theorem c0_n_4 : 3 = c0_d_4.length := by decide +kernel
def c0_d_5 : List (List Nat) := [[J2,Qi,Qq,Qb,Qa,Qd],[VD,QD,Qq,Qb,Qa,Qd],[JW,QD,Jz,Qb,Qa,Qd],[QL,QD,Qq,Qb,Qa,Qd],[Qp,Qu,Qi,Qq,Qa,Qd],[Qp,Jw,JH,Qa,Qc,Qd],[Qp,QD,JH,Qq,Qa,Qd],[Qp,QD,Qq,Qj,Qa,Qd],[Qp,QD,Qq,Qv,Qa,Qd],[QN,QD,Qq,Qb,Qa,Qd],[Ql,QQ,Qi,Qq,Qb,Qd],[Ql,Qr,Qi,Qq,Qb,Qa],[Ql,Kv,Qi,Qq,Qb,Qd],[Ql,Jw,JH,Qb,Qa,Qd],[Ql,Jw,Jz,Qb,Qa,Qd],[Ql,Qi,Qq,Qb,Zr,Qd],[Ql,Qi,Qq,Qb,Qa,Ku],[Ql,Qi,Qq,Qb,Qa,Zs],[Ql,Qi,Qq,Qb,Zt,Qd],[Ql,Qi,Qq,Qb,Zu,Qd],[Ql,Qi,Qq,Qb,KR,Qd],[Ql,Qi,Qq,Qb,QI,Qd],[Ql,Qi,Qq,Qb,Qx,Qd],[VE,Qu,Qq,Qb,Qa,Qd],[Jx,QD,Qq,Qb,Qa,Qd],[Jx,Qf,Qe,Qx,Qc,Qd],[J3,Qf,Qg,Qx,Qc,Qd],[J4,Qh,Qe,Qx,Qc,Qd],[QY,Qh,Qe,Qx,Qc,Qd],[QY,Qf,Qg,Qx,Qc,Qd],[QA,QD,Qq,Qb,Qa,Qd],[Ya,Qu,Qi,Qq,Qa,Qd],[Qu,Qr,Qi,Qq,Qb,Qa],[Qu,Jw,Qq,Qb,Qa,Qd],[Qu,QD,Qq,Qb,Qa,Qd],[Qu,Qi,Qq,Qw,Qa,Qd],[Qu,Qi,Qq,Qb,Qa,QT],[Qu,Qi,Qq,Qa,Jl,Qd],[Qu,Qi,Jp,Qb,Qa,Qd],[Qu,Qi,Qk,Qx,Qc,Qd],[Qu,Qf,Qe,Qq,Qx,Qd],[Qu,Qq,Qb,JN,Qa,Qd],[Zv,Qi,Qq,Qb,Qa,Qd],[Qr,Qi,Qq,Qb,Qa,Q5],[Qr,Qi,Qq,Qb,Qa,QC],[Qr,Qi,Jp,Qb,Qa,Qc],[Qr,Qi,KS,Qb,Qa,Qc],[Qr,Qi,JI,Qb,Qa,Qc],[J5,Qi,Qk,Qb,Qa,Qc],[J5,Qf,QJ,Qe,Qb,Qa],[J5,Qf,Qe,QK,Qb,Qa],[K5,Jw,Qb,Qa,Qc,Qd],[K5,QD,Qq,Qb,Qa,Qd],[K6,Jw,Jz,Qb,Qa,Qd],[Kv,Jw,Qb,Qa,Qc,Qd],[Kv,QD,Qq,Qb,Qa,Qd],[Jw,K7,Qb,Qa,Qc,Qd],[Jw,K8,Qb,Qa,Qc,Qd],[QD,K7,Qq,Qb,Qa,Qd],[QD,K8,Qq,Qb,Qa,Qd],[QD,Qq,QO,Qb,Qa,Qd],[QD,Qq,QP,Qb,Qa,Qd],[QD,Qq,VF,Qb,Qa,Qd],[QD,Qq,Qb,Qa,QE,Qd],[QD,Qq,Qb,Qa,KR,Qd],[QD,Qq,Qb,Qa,QI,Qd],[Qi,Yb,Qb,Qa,Qc,Qd],[Qi,Qq,Qj,Qx,Qc,Qd],[Qi,Qq,Qj,Jl,QC,Qd],[Qi,Qq,Qb,J6,Qa,Qd],[Qi,Qq,Qb,Zw,Qa,Qd],[Qi,Qq,Qb,J7,Qa,Qd],[Qi,Qq,Qb,Qa,J8,Qd],[Qi,Qq,Qb,Qa,Ku,QC],[Qi,Jp,Qb,Yc,Qa,Qd],[Qi,Jp,Qb,Qa,Ku,Qc],[Qi,JI,Qb,Qa,Ku,Qc],[Qh,Qg,Qb,K9,Qa,Qd],[Zx,Qj,Qb,Qa,Qc,Qd],[Qq,Qj,Qb,VG,Qa,Qd],[Qq,Qb,JN,Qa,Q5,Qd],[KS,Qb,JN,Qa,Qc,Qd]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_5 : LevelN true c0_T 5 c0_d_5 := levelStep_fast (nl := 3) (nx := c0_x_4) (decHints c0_P 29 [5699290276039831981,3401754969384363250,3544744087030920020]) c0_cfg c0_l_4 c0_n_4 rfl (by decide +kernel)
def c0_x_5 := toC16 c0_d_5
set_option maxRecDepth 32768 in
theorem c0_n_5 : 82 = c0_d_5.length := by decide +kernel
def c0_d_6_0 : List (List Nat) := [[QF,Qu,Qi,Qk,Qb,Qa,Qd],[QF,Qr,Qi,Qk,Qb,Qa,Qc],[QF,Qr,Qf,QJ,Qe,Qb,Qa],[QF,Qr,Qf,Qe,QK,Qb,Qa],[Zy,Ql,Qi,Qq,Qb,Qa,Qd],[J2,Qi,Qk,Qb,Qa,Qc,Qd],[J2,Qf,Qe,Qq,Qb,Qa,Qd],[VD,Qi,Qq,Qb,Qa,Qc,Qd],[JW,QD,Qq,Qb,Qa,Qd],[JW,Qi,Jz,Qb,Qa,Qc,Qd],[JW,Qi,Qq,Qb,Qa,KT,Qd],[QL,Ql,Qi,Qq,Qb,Qa,Qd],[QL,QD,Qk,Qb,Qa,Qc,Qd],[QL,Qi,Qq,Qb,Qa,Qc,Qd],[Qp,Ql,Qi,Qq,Qb,Qa,Qd],[Qp,Jx,Qf,Qe,Qa,Qc,Qd],[Qp,J3,Qf,Qg,Qa,Qc,Qd],[Qp,J4,Qh,Qe,Qa,Qc,Qd],[Qp,QY,Qh,Qe,Qa,Qc,Qd],[Qp,QY,Qf,Qg,Qa,Qc,Qd],[Qp,QA,Qi,Qk,Qa,Qc,Qd],[Qp,Qu,Qi,Qk,Qa,Qc,Qd],[Qp,Qu,Qf,Qe,Qq,Qa,Qd],[Qp,Jw,Qq,Qb,Qa,Qc,Qd],[Qp,QD,Qq,Qb,Qa,Qc,Qd],[Qp,QD,Qq,Qb,Qa,Qd],[Qp,QD,Qk,Qj,Qa,Qc,Qd],[Qp,QD,Qk,Qv,Qa,Qc,Qd],[Qp,Qi,JH,Qq,Qa,Qc,Qd],[Qp,Qi,Qq,Qj,Qa,Qc,Qd],[Qp,Qi,Qq,Qv,Qa,Qc,Qd],[Qp,Qi,Qq,Qb,Qa,QC,Qd],[Qp,Qi,Yd,Qb,Qa,Qc,Qd],[Qp,Qi,Jp,Qb,Qa,Qc,Qd],[Qp,Qi,JI,Qb,Qa,Qc,Qd],[QN,QD,Qk,Qb,Qa,Qc,Qd],[QN,Qi,Qq,Qb,Qa,Qc,Qd],[J9,Ql,Qi,Qq,Qb,Qa,Qd],[Ql,QG,Qi,Qq,Qb,Qa,Qd],[Ql,Ji,Qi,Qk,Qb,Qa,Qd],[Ql,Zz,Qi,Qq,Qb,Qa,Qd],[Ql,Q6,Qi,Qq,Qb,Qa,Qd],[Ql,QQ,Qi,Qk,Qb,Qc,Qd],[Ql,QQ,Qf,Qe,Qq,Qb,Qd],[Ql,QA,Qi,Qk,Qb,Qc,Qd],[Ql,ZA,Qi,Qq,Qb,Qa,Qd],[Ql,Ya,Qi,Qq,Qb,Qa,Qd],[Ql,Qr,Qi,Qk,Qb,Qa,Qc],[Ql,Qr,Qf,Qe,Qq,Qb,Qa],[Ql,Kv,Qf,Qe,Qq,Qb,Qd],[Ql,Jw,Qq,Qb,Qa,Qd],[Ql,QD,Qq,Qb,Qa,Qd],[Ql,QD,Qk,Qv,Qb,Qa,Qd],[Ql,QD,Qk,Qb,Qm,Qa,Qd],[Ql,Qi,JH,Qq,Qb,Qa,Qd],[Ql,Qi,Jz,Qq,Qb,Qa,Qd],[Ql,Qi,Qq,Qj,Qb,Qa,Qd],[Ql,Qi,Qq,QP,Qb,Qa,Qd],[Ql,Qi,Qq,Qv,Qb,Qa,Qd],[Ql,Qi,Qq,Qw,Qb,Qa,Qd],[Ql,Qi,Qq,Qb,ZB,Qa,Qd],[Ql,Qi,Qq,Qb,Qm,Qa,Qd],[Ql,Qi,Qq,Qb,QH,Qa,Qd],[Ql,Qi,Qq,Qb,Qa,Ka,Qd],[Ql,Qi,Qq,Qb,Qa,Jl,Qd],[Ql,Qi,Jp,Qb,Qa,Qd],[Ql,Qi,Qk,Qb,JA,Qa,Qd],[Ql,Qi,Qk,Qb,Qa,QE,Qd],[Ql,Qi,Qk,Qb,QI,Qc,Qd],[Ql,Qi,Qk,Qb,Qx,Qc,Qd],[Ql,Qf,Qe,Qq,Qb,KR,Qd],[Ql,Qf,Qe,Qq,Qb,QI,Qd],[Ql,Qf,Qe,Qq,Qb,Qx,Qd],[Je,Qi,Qq,Qb,Qa,Qd],[Je,Qi,Qk,Qb,Qm,Qa,Qd],[Ji,Qi,Qk,Qb,Qm,Qa,Qd],[Ji,Qi,Qk,Qb,Qa,Qd],[VE,Qu,Qk,Qb,Qa,Qc,Qd],[KU,KV,Qk,Qb,Qa,Qc,Qd],[KU,Qu,Qe,Qq,Qb,Qa,Qd],[Q7,Q8,Qq,Qb,Qa,Qc,Qd],[Q7,Qu,Qe,Qq,Qb,Qa,Qd],[Q7,Qr,Qg,QW,Qb,Qa,Qc],[Q7,Qr,Qg,Qk,Qb,Qa,Qc],[Q7,Qr,Qe,Qq,Qb,Qa,Qc],[KV,Qu,Qf,Qq,Qb,Qa,Qd],[Q8,Qu,Qf,Qq,Qb,Qa,Qd],[Q8,Qr,Qh,QX,Qb,Qa,Qc],[Q8,Qr,Qh,Qk,Qb,Qa,Qc],[Q8,Qr,Qf,Qq,Qb,Qa,Qc],[Jx,Qr,Qf,Qe,Qb,Qa,Qc],[Jx,Qi,Qq,Qb,Qa,Qc,Qd],[Jx,Qh,Qg,Qb,Qa,Qc,Qd],[Jx,Qh,Qe,Qb,Qa,Qc,Qd],[Jx,Qf,Qg,Qb,Qa,Qc,Qd],[Jx,Qf,Qe,Qw,Qa,Qc,Qd],[Jx,Qf,Qe,Qb,Qa,Qc,QT],[ZC,Qf,Qe,Qb,Qa,Qc,Qd],[ZD,Qf,Qg,Qb,Qa,Qc,Qd],[J3,Qr,Qf,Qg,Qb,Qa,Qc],[J3,Qh,Qg,Qb,Qa,Qc,Qd],[J3,Qf,Qg,Qw,Qa,Qc,Qd],[J3,Qf,Qg,Qb,Qa,Qc,QT],[ZE,Qh,Qe,Qb,Qa,Qc,Qd],[J4,Qr,Qh,Qe,Qb,Qa,Qc],[J4,Qh,Qg,Qb,Qa,Qc,Qd],[J4,Qh,Qe,Qw,Qa,Qc,Qd],[J4,Qh,Qe,Qb,Qa,Qc,QT],[Va,Qh,Qe,Qb,Qa,Qc,Qd],[Va,Qf,Qg,Qb,Qa,Qc,Qd],[QY,Qr,Qh,Qe,Qb,Qa,Qc],[QY,Qr,Qf,Qg,Qb,Qa,Qc],[QY,Qh,Qg,Qb,Qa,Qc,Qd],[QY,Qh,Qe,Qw,Qa,Qc,Qd],[QY,Qh,Qe,Qb,Qa,Qc,QT],[QY,Qf,Qg,Qw,Qa,Qc,Qd],[QY,Qf,Qg,Qb,Qa,Qc,QT],[QY,Qf,Qe,Qa,Qx,Qc,Qd],[QY,Qf,Qe,Qx,Qc,Qd],[ZF,Qf,Qg,Qb,Qa,Qc,Qd],[ZG,Qh,Qe,Qb,Qa,Qc,Qd],[Vb,Qh,Qe,Qb,Qa,Qc,Qd],[Vb,Qf,Qg,Qb,Qa,Qc,Qd],[Kw,Qi,Qk,Qb,Qa,Qc,Qd],[Q6,Qi,Qq,Qb,Qa,QC,Qd],[Q6,Qi,Jp,Qb,Qa,Qc,Qd],[Q6,Qi,JI,Qb,Qa,Qc,Qd],[QQ,Qi,Qq,Qb,Qa,Qc,Qd],[QQ,Qi,Qk,Qb,Qm,Qc,Qd],[QQ,Qf,QJ,Qe,Qb,Qm,Qd],[QQ,Qf,Qe,QK,Qb,Qm,Qd],[QA,QD,Qk,Qb,Qa,Qc,Qd],[QA,Qi,Qq,Qb,Qa,Qc,Qd],[QA,Qi,Qk,QZ,Qa,Qc,Qd],[QA,Qi,Qk,Qw,Qa,Qc,Qd],[QA,Qi,Qk,Qb,Qm,Qc,Qd],[QA,Qf,QJ,Qe,Qb,Qm,Qd],[QA,Qf,Qe,QK,Qb,Qm,Qd],[Jf,Qi,Qq,Qb,Qa,Qd],[Jf,Qi,Qk,Qb,Qm,Qa,Qd],[Qu,Qr,Qi,Qk,Qb,Qa,Qc],[Qu,Qr,Qf,Qe,Qq,Qb,Qa],[Qu,Qs,Qf,Qe,Qx,Qc,Qd],[Qu,Qt,Qf,Qe,Qx,Qc,Qd],[Qu,QD,Qk,Qb,Qa,Qc,Qd],[Qu,Qi,Qf,Qe,Qx,Qc,Qd],[Qu,Qi,Qq,Qj,Qb,Qa,Qd],[Qu,Qi,Qq,Qb,Qa,Qc,Qd],[Qu,Qi,Qq,Qb,Qa,Qd],[Qu,Qi,Qk,Qw,Qa,Qc,Qd],[Qu,Qi,Qk,Qb,Qm,Qa,Qd],[Qu,Qi,Qk,Qb,Qa,Qc,QT],[Qu,Qh,Qg,Qq,Qb,Qa,Qd],[Qu,Qh,Qg,QW,Qb,Qa,Qd],[Qu,Qh,Qg,QX,Qb,Qa,Qd],[Qu,Qh,Qg,Qk,Qb,Qa,Qd],[Qu,Qh,Qe,Qq,Qb,Qa,Qd],[Qu,Qf,Qg,Qq,Qb,Qa,Qd],[Qu,Qf,Qe,Qq,Qw,Qa,Qd],[Qu,Qf,Qe,Qq,Qb,Qa,QT]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_6_0 : LevelN true c0_T 6 c0_d_6_0 := levelStep_fast (nl := 82) (nx := c0_x_5) (decHints c0_P 230 [2157258553594253229,17428651264553493375,9168152222596280828,5725747642372134897,17536865179317014322,17381629017470435111,4247219889272270893,17529686157373160847,18199003149999824711,8015720225691792199,9176927083787519728,2774121708109428981,2806709205826205311,8013859850276516479,13902632799333062388,17906089961712478193,2022108508175732503,10949200306337946639,1374463311507485807,12157259337833766763,9524894117813038923,16115414024983949115,17775573565182440161,13254269101056057221,18122256887880560959,8858914799624647443,12624024007307377791,2158186369340076824,17963920964578303918,17545816288761156438,12318522948148260381,16087686703668650463,16121465547175885793,16275821516706789857,18135787845602067198,3994940874]) c0_cfg c0_l_5 c0_n_5 rfl (by decide +kernel)
def c0_d_6_1 : List (List Nat) := [[Qu,Qf,Qe,Jp,Qb,Qa,Qd],[Qu,Qf,Qe,Qk,Qx,Qc,Qd],[Qu,Qk,Qb,JN,Qa,Qc,Qd],[Qr,Qn,Qh,Qg,Qb,Qa],[Qr,Qo,Qh,Qg,Qb,Qa],[Qr,Qi,Qq,Qj,Qb,Qa,Qc],[Qr,Qi,Qq,Qb,Qa,Qc],[Qr,Qi,Qk,Qb,Qm,Qa,Qc],[Qr,Qi,Qk,Qb,Qa,Qc,Q5],[Qr,Qi,Qk,Qb,Qa,Qc,QC],[Qr,Qh,Ye,Qe,Qb,Qa,Qc],[Qr,Qh,Qg,Qq,Qb,Qa,Qc],[Qr,Qh,Qg,QW,Qb,Qa,Qc],[Qr,Qh,Qg,QX,Qb,Qa,Qc],[Qr,Qh,Qg,Qk,Qb,Qa,Qc],[Qr,Qh,Qe,Qq,Qb,Qa,Qc],[Qr,Qf,QJ,Qe,Qb,Qm,Qa],[Qr,Qf,Qg,Yf,Qb,Qa,Qc],[Qr,Qf,Qg,Qq,Qb,Qa,Qc],[Qr,Qf,Qe,QK,Qb,Qm,Qa],[Qr,Qf,Qe,Qq,Qb,Qa,Q5],[Qr,Qf,Qe,Qq,Qb,Qa,QC],[Qr,Qf,Qe,Jp,Qb,Qa,Qc],[Qr,Qf,Qe,KS,Qb,Qa,Qc],[Qr,Qf,Qe,JI,Qb,Qa,Qc],[Qr,Qf,Qe,Qb,Yg,Qa,Qc],[Qr,Qf,Qe,Qb,Yh,Qa,Qc],[Qr,Qf,Qe,Qb,Yi,Qa,Qc],[Qr,Qf,QW,Qb,JO,Qa,Qc],[Qr,Qf,Qk,Qb,JO,Qa,Qc],[Qr,Qe,QX,Qb,JP,Qa,Qc],[Qr,Qe,Qk,Qb,JP,Qa,Qc],[Kb,Qi,Qk,Qb,Qm,Qa,Qc],[Kb,Qf,QJ,Qe,Qb,Qm,Qa],[Kb,Qf,Qe,QK,Qb,Qm,Qa],[J5,Qs,Qf,Qe,Qb,Qa,Qc],[J5,Qt,Qf,Qe,Qb,Qa,Qc],[J5,Qi,Qf,Qe,Qb,Qa,Qc],[J5,Qf,Qe,Qk,Qb,Qa,Qc],[K5,Qi,Qq,Qb,Qa,Qc,Qd],[K6,Qi,Jz,Qq,Qb,Qa,Qd],[Kv,Qi,Qq,Qb,Qa,Qc,Qd],[Qs,Qf,Qg,Qj,Qx,Qc,Qd],[Q3,Qf,Qg,Qj,Qx,Qc,Qd],[Qn,Qf,Qg,Qj,Qx,Qd],[Vc,Ko,Qf,Kx,Qb,Qa,Qd],[Vc,Qf,Kx,Qb,Qa,Qd],[Ko,Qh,Kx,Qb,Qa,Qd],[Qt,Qh,Qe,Qj,Qx,Qc,Qd],[Q4,Qh,Qe,Qj,Qx,Qc,Qd],[Qo,Qh,Qe,Qj,Qx,Qd],[Vd,Kp,Ky,Qe,Qb,Qa,Qd],[Vd,Ky,Qe,Qb,Qa,Qd],[Kp,Ky,Qg,Qb,Qa,Qd],[Jw,JH,Qb,Qa,Qc,Qd],[Jw,Jz,Qb,Qa,Qc,Qd],[Jw,Qq,Qj,Qb,Qa,Qc,Qd],[QD,JH,Qq,Qb,Qa,Qd],[QD,Jz,Qq,Qb,Qa,Qd],[QD,Qq,Qj,Qb,Qa,Qc,Qd],[QD,Qq,Qj,Qb,Qa,Qd],[QD,Qq,Qv,Qb,Qa,Qd],[QD,Qq,Qb,Qm,Qa,Qd],[QD,Qk,QO,Qb,Qa,Qc,Qd],[QD,Qk,QP,Qb,Qa,Qc,Qd],[QD,Qk,Qb,Qa,QE,Qc,Qd],[QD,Qk,Qb,Qa,QI,Qc,Qd],[Qi,K7,Qq,Qb,Qa,Qc,Qd],[Qi,K8,Qq,Qb,Qa,Qc,Qd],[Qi,Qq,QO,Qb,Qa,Qc,Qd],[Qi,Qq,Qj,Qw,Qa,Qc,Qd],[Qi,Qq,Qj,Qb,Qa,Qc,QT],[Qi,Qq,Qj,Qb,Qa,Q5,Qd],[Qi,Qq,Qj,Qb,Qa,QC,Qd],[Qi,Qq,QP,Qb,Qa,Qc,Qd],[Qi,Qq,VF,Qb,Qa,Qc,Qd],[Qi,Qq,Qb,Qa,QE,Qc,Qd],[Qi,Qq,Qb,Qa,KR,Qc,Qd],[Qi,Qq,Qb,Qa,QI,Qc,Qd],[Qi,Qq,Qb,Qa,Qx,Qc,Qd],[Qi,Qq,Qb,Qa,Jl,QC,Qd],[Qi,Jp,Qj,Qb,Qa,Qc,Qd],[Qi,Jp,Qb,Qa,Jl,Qc,Qd],[Qi,KS,Qj,Qb,Qa,Qc,Qd],[Qi,JI,Qj,Qb,Qa,Qc,Qd],[Qi,JI,Qb,Qa,Jl,Qc,Qd],[Qi,Qk,Qj,Qa,Qx,Qc,Qd],[Qi,Qk,Qj,Qx,Qc,Qd],[Qi,Qk,Kz,Qb,Qa,Qc,Qd],[Qi,Qk,Qv,Qa,Qx,Qc,Qd],[Qi,Qk,Qb,J6,Qa,Qc,Qd],[Qi,Qk,Qb,J7,Qa,Qc,Qd],[Qi,Qk,Qb,Qm,QI,Qc,Qd],[Qi,Qk,Qb,Qm,Qx,Qc,Qd],[Qi,Qk,Qb,Qa,QE,QC,Qd],[Qi,Qk,Qb,Qa,J8,Qc,Qd],[Qi,Qk,Qb,Qa,Kc,Qc,Qd],[Qi,Qk,Qb,Qa,KA,Qc,Qd],[Ky,Qg,Qb,Qa,Qd],[Qh,Kx,Qb,Qa,Qd],[Qh,Qe,QX,Qj,Qx,Qc,Qd],[Qh,Qe,Qk,Qj,Qx,Qc,Qd],[Qh,Qe,Qb,K9,Qa,Qc,Qd],[Qf,QJ,Qe,Qj,Qx,Qc,Qd],[Qf,QJ,Qe,Qb,Qm,Qx,Qd],[Qf,QJ,Qe,Qb,Qa,Kc,Qd],[Qf,Qg,QW,Qj,Qx,Qc,Qd],[Qf,Qg,Qk,Qj,Qx,Qc,Qd],[Qf,Qg,Qb,K9,Qa,Qc,Qd],[Qf,Qe,QK,Qj,Qx,Qc,Qd],[Qf,Qe,QK,Qb,Qm,Qx,Qd],[Qf,Qe,QK,Qb,Qa,Kc,Qd],[Qf,Qe,Yb,Qb,Qa,Qc,Qd],[Qf,Qe,Qq,Qj,Qx,Qc,Qd],[Qf,Qe,Qq,Qb,J6,Qa,Qd],[Qf,Qe,Qq,Qb,J7,Qa,Qd],[Qf,Qe,Qq,Qb,Qa,J8,Qd],[Qq,Qj,Qb,JN,Qa,Qc,Qd],[Qk,Qj,Qb,VG,Qa,Qc,Qd],[Qk,Qb,JN,Qa,Qc,Q5,Qd]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_6_1 : LevelN true c0_T 6 c0_d_6_1 := levelStep_fast (nl := 82) (nx := c0_x_5) (decHints c0_P 293 [5533504949444380917,3472821131090456847,10805194281270116848,11958115787802862047,17540350639768778367,17511054128350392229,17329602852327650242,18226594386923646935,15780190439351500573,17366688304957954545,4625461834006085654,3959166493440997231,2806198996164866575,11462714512402479797,1373648405089234418,2138984008484210675,2283108059908626271,14786548128239659507,2880899547376207347,1184234148857854127,3311183080795138805,3311094409758963632,1395797779705802544,16275759266474471373,2159862082295611198,8447057862399570386,3311183360006477695,1396028120906362784,4175707605906618355,2159633350571004351,2161023222979682175,3548614486076617170,4553490341058573163,206972861230348817,17775743945217317628,17636270974974254621,703088667395294597,16082471940806462335,17639051216786754562,862256464100360138,2283185570456007135,372366052339]) c0_cfg c0_l_5 c0_n_5 rfl (by decide +kernel)
def c0_d_6 : List (List Nat) := (c0_d_6_0 ++ c0_d_6_1)
theorem c0_l_6 : LevelN true c0_T 6 c0_d_6 := (LevelN_append c0_l_6_0 c0_l_6_1)
def c0_x_6 := toC16 c0_d_6
set_option maxRecDepth 32768 in
theorem c0_n_6 : 280 = c0_d_6.length := by decide +kernel
def c0_d_7_0 : List (List Nat) := [[ZH,QY,Qf,Qe,Qb,Qa,Qc,Qd],[QF,Qp,Qi,Qk,Qb,Qa,Qc,Qd],[QF,Qp,Qf,QJ,Qe,Qb,Qa,Qd],[QF,Qp,Qf,Qe,QK,Qb,Qa,Qd],[QF,Ql,Qi,Qk,Qb,Qa,Qd],[QF,QY,Qf,Qe,Qb,Qa,Qc,Qd],[QF,Qu,Qs,Qf,Qe,Qb,Qa,Qd],[QF,Qu,Qt,Qf,Qe,Qb,Qa,Qd],[QF,Qu,Qi,Qf,Qe,Qb,Qa,Qd],[QF,Qu,Qf,Qe,Qk,Qb,Qa,Qd],[QF,Qr,Qs,Qf,Qe,Qb,Qa,Qc],[QF,Qr,Qt,Qf,Qe,Qb,Qa,Qc],[QF,Qr,Qi,Qf,Qe,Qb,Qa,Qc],[QF,Qr,Qf,Qe,Qk,Qb,Qa,Qc],[QF,Qi,Qk,Qj,Qb,Qa,Qc,Qd],[QF,Qf,QJ,Qe,Qj,Qb,Qa,Qd],[QF,Qf,Qe,QK,Qj,Qb,Qa,Qd],[J2,Qs,Qf,Qe,Qb,Qa,Qc,Qd],[J2,Qt,Qf,Qe,Qb,Qa,Qc,Qd],[J2,Qi,Qf,Qe,Qb,Qa,Qc,Qd],[J2,Qf,Qe,Qk,Qb,Qa,Qc,Qd],[QU,JJ,Qg,Qb,Qa,Qd],[QV,Qh,JK,Qb,Qa,Qd],[VD,Qf,Qe,Qq,Qb,Qa,Qc,Qd],[JW,Qi,Qq,Qb,Qa,Qc,Qd],[JW,Qf,Qe,Jz,Qb,Qa,Qc,Qd],[JW,Qf,Qe,Qq,Qb,Qa,KT,Qd],[Yj,Je,Qf,Qe,Qb,Qa,Qc,Qd],[Yj,Qf,Qe,Qb,Qa,Qc,Qd],[ZI,Ql,Qf,Qe,Qb,Qa,Qc,Qd],[ZJ,Qf,Qg,Qb,Qa,Qc,Qd],[ZK,Qh,Qe,Qb,Qa,Qc,Qd],[KW,Ql,Qf,Qe,Qb,Qa,Qc,Qd],[KW,Qh,Qe,Qb,Qa,Qc,Qd],[KW,Qf,Qg,Qb,Qa,Qc,Qd],[KW,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[ZL,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[QL,Ql,Qi,Qk,Qb,Qa,Qc,Qd],[QL,Ql,Qf,Qe,Qq,Qb,Qa,Qd],[QL,Qs,Qo,Qe,Qb,Qa,Qc,Qd],[QL,Qs,Qf,Qg,Qb,Qa,Qc,Qd],[QL,Q3,Qf,Qg,Qb,Qa,Qc,Qd],[QL,Qn,Qt,Qf,Qb,Qa,Qc,Qd],[QL,Qn,Qi,Qf,Qb,Qa,Qc,Qd],[QL,Qn,Jm,Qf,Qb,Qa,Qc,Qd],[QL,Qn,Qf,Jj,Qb,Qa,Qc,Qd],[QL,Qn,Qf,Qg,Qb,Qa,Qd],[QL,Qt,Qh,Qe,Qb,Qa,Qc,Qd],[QL,Q4,Qh,Qe,Qb,Qa,Qc,Qd],[QL,Qo,Qi,Qe,Qb,Qa,Qc,Qd],[QL,Qo,Jn,Qe,Qb,Qa,Qc,Qd],[QL,Qo,Qh,Qe,Qb,Qa,Qd],[QL,Qo,Qe,Jk,Qb,Qa,Qc,Qd],[QL,QD,Qf,Qe,Qb,Qa,Qc,Qd],[QL,Qi,Qk,Qb,Qa,Qc,Qd],[QL,Qh,Qe,QX,Qb,Qa,Qc,Qd],[QL,Qh,Qe,Qk,Qb,Qa,Qc,Qd],[QL,Qf,QJ,Qe,Qb,Qa,Qc,Qd],[QL,Qf,Qg,QW,Qb,Qa,Qc,Qd],[QL,Qf,Qg,Qk,Qb,Qa,Qc,Qd],[QL,Qf,Qe,QK,Qb,Qa,Qc,Qd],[QL,Qf,Qe,Qq,Qb,Qa,Qc,Qd],[Qp,Ql,Qi,Qk,Qb,Qa,Qc,Qd],[Qp,Ql,Qf,Qe,Qq,Qb,Qa,Qd],[Qp,QY,Qf,Qe,Qa,Qc,Qd],[Qp,QA,Qs,Qf,Qe,Qa,Qc,Qd],[Qp,QA,Qt,Qf,Qe,Qa,Qc,Qd],[Qp,QA,Qi,Qf,Qe,Qa,Qc,Qd],[Qp,QA,Qf,Qe,Qk,Qa,Qc,Qd],[Qp,Qu,Qs,Qf,Qe,Qa,Qc,Qd],[Qp,Qu,Qt,Qf,Qe,Qa,Qc,Qd],[Qp,Qu,Qi,Qf,Qe,Qa,Qc,Qd],[Qp,Qu,Qf,Qe,Qk,Qa,Qc,Qd],[Qp,Qs,Qo,Qe,Qj,Qa,Qc,Qd],[Qp,Qs,Qo,Qe,Qv,Qa,Qc,Qd],[Qp,Qs,Qf,Qg,Qj,Qa,Qc,Qd],[Qp,Qs,Qf,Qg,Qv,Qa,Qc,Qd],[Qp,Q3,Qf,Qg,Qj,Qa,Qc,Qd],[Qp,Q3,Qf,Qg,Qv,Qa,Qc,Qd],[Qp,Qn,Qt,Qf,Qj,Qa,Qc,Qd],[Qp,Qn,Qt,Qf,Qv,Qa,Qc,Qd],[Qp,Qn,Qo,Qh,Qb,Qa,Qd],[Qp,Qn,Qo,Qg,Qb,Qa,Qd],[Qp,Qn,Qi,Qf,Qj,Qa,Qc,Qd],[Qp,Qn,Qi,Qf,Qv,Qa,Qc,Qd],[Qp,Qn,Jm,Qf,Qj,Qa,Qc,Qd],[Qp,Qn,Jm,Qf,Qv,Qa,Qc,Qd],[Qp,Qn,Qh,Qg,Qb,Qa,Qd],[Qp,Qn,Qf,Jj,Qj,Qa,Qc,Qd],[Qp,Qn,Qf,Jj,Qv,Qa,Qc,Qd],[Qp,Qn,Qf,Qg,Qj,Qa,Qd],[Qp,Qn,Qf,Qg,Qv,Qa,Qd],[Qp,Qt,Qh,Qe,Qj,Qa,Qc,Qd],[Qp,Qt,Qh,Qe,Qv,Qa,Qc,Qd],[Qp,Q4,Qh,Qe,Qj,Qa,Qc,Qd],[Qp,Q4,Qh,Qe,Qv,Qa,Qc,Qd],[Qp,Qo,Qi,Qe,Qj,Qa,Qc,Qd],[Qp,Qo,Qi,Qe,Qv,Qa,Qc,Qd],[Qp,Qo,Jn,Qe,Qj,Qa,Qc,Qd],[Qp,Qo,Jn,Qe,Qv,Qa,Qc,Qd],[Qp,Qo,Qh,Qg,Qb,Qa,Qd],[Qp,Qo,Qh,Qe,Qj,Qa,Qd],[Qp,Qo,Qh,Qe,Qv,Qa,Qd],[Qp,Qo,Qe,Jk,Qj,Qa,Qc,Qd],[Qp,Qo,Qe,Jk,Qv,Qa,Qc,Qd],[Qp,QD,Qf,Qe,Qj,Qa,Qc,Qd],[Qp,QD,Qf,Qe,Qv,Qa,Qc,Qd],[Qp,QD,Qk,Qb,Qa,Qc,Qd],[Qp,Qi,Qq,Qb,Qa,Qc,Qd],[Qp,Qi,Qk,Qj,Qa,Qc,Qd],[Qp,Qi,Qk,Qv,Qa,Qc,Qd],[Qp,Qi,Qk,Qb,Qm,Qa,Qc,Qd],[Qp,Qi,Qk,Qb,Qa,QE,Qc,Qd],[Qp,Qi,Qk,Qb,Qa,Qc,Jy,Qd],[Qp,Qi,Qk,Qb,Qa,Qc,QC,Qd],[Qp,Qh,Qg,Qq,Qb,Qa,Qc,Qd],[Qp,Qh,Qg,QW,Qb,Qa,Qc,Qd],[Qp,Qh,Qg,QX,Qb,Qa,Qc,Qd],[Qp,Qh,Qg,Qk,Qb,Qa,Qc,Qd],[Qp,Qh,Qe,Qq,Qb,Qa,Qc,Qd],[Qp,Qh,Qe,QX,Qj,Qa,Qc,Qd],[Qp,Qh,Qe,QX,Qv,Qa,Qc,Qd],[Qp,Qh,Qe,Qk,Qj,Qa,Qc,Qd],[Qp,Qh,Qe,Qk,Qv,Qa,Qc,Qd],[Qp,Qf,QJ,Qe,Qj,Qa,Qc,Qd],[Qp,Qf,QJ,Qe,Qv,Qa,Qc,Qd],[Qp,Qf,QJ,Qe,Qb,Qm,Qa,Qd],[Qp,Qf,QJ,Qe,Qb,Qa,QE,Qd],[Qp,Qf,QJ,Qe,Qb,Qa,Jy,Qd],[Qp,Qf,Qg,Qq,Qb,Qa,Qc,Qd],[Qp,Qf,Qg,QW,Qj,Qa,Qc,Qd],[Qp,Qf,Qg,QW,Qv,Qa,Qc,Qd],[Qp,Qf,Qg,Qk,Qj,Qa,Qc,Qd],[Qp,Qf,Qg,Qk,Qv,Qa,Qc,Qd],[Qp,Qf,Qe,QK,Qj,Qa,Qc,Qd],[Qp,Qf,Qe,QK,Qv,Qa,Qc,Qd],[Qp,Qf,Qe,QK,Qb,Qm,Qa,Qd],[Qp,Qf,Qe,QK,Qb,Qa,QE,Qd],[Qp,Qf,Qe,QK,Qb,Qa,Jy,Qd],[Qp,Qf,Qe,JH,Qq,Qa,Qc,Qd],[Qp,Qf,Qe,Qq,Qj,Qa,Qc,Qd],[Qp,Qf,Qe,Qq,Qv,Qa,Qc,Qd],[Qp,Qf,Qe,Qq,Qb,Qa,QC,Qd],[Qp,Qf,Qe,Yd,Qb,Qa,Qc,Qd],[Qp,Qf,Qe,Jp,Qb,Qa,Qc,Qd],[Qp,Qf,Qe,JI,Qb,Qa,Qc,Qd],[QN,Qs,Qo,Qe,Qb,Qa,Qc,Qd],[QN,Qs,Qf,Qg,Qb,Qa,Qc,Qd],[QN,Q3,Qf,Qg,Qb,Qa,Qc,Qd],[QN,Qn,Qt,Qf,Qb,Qa,Qc,Qd],[QN,Qn,Qi,Qf,Qb,Qa,Qc,Qd],[QN,Qn,Jm,Qf,Qb,Qa,Qc,Qd],[QN,Qn,Qf,Jj,Qb,Qa,Qc,Qd],[QN,Qn,Qf,Qg,Qb,Qa,Qd],[QN,Qt,Qh,Qe,Qb,Qa,Qc,Qd],[QN,Q4,Qh,Qe,Qb,Qa,Qc,Qd],[QN,Qo,Qi,Qe,Qb,Qa,Qc,Qd],[QN,Qo,Jn,Qe,Qb,Qa,Qc,Qd],[QN,Qo,Qh,Qe,Qb,Qa,Qd],[QN,Qo,Qe,Jk,Qb,Qa,Qc,Qd]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_7_0 : LevelN true c0_T 7 c0_d_7_0 := levelStep_fast (nl := 280) (nx := c0_x_6) (decHints c0_P 640 [17348960855591218605,13948174974828396061,1359901205782404606,13522966168778845686,4742639954037034403,17401814826807820125,4412352390844373037,2248174992332105712,9430385818877959667,15105600030752323263,852059047986144501,18064784888150109683,16085972641635089197,1996026079944316689,17384364951266090772,11200938810354556711,9207884469355738805,14041977488401101316,17411069010313867789,14956196745513819910,3388661830099242779,1374463274895100414,1374533652671828755,4175702253221647187,9189580093067165567,1968556101721358518,16102804231588194138,10019199054330406177,9400901528774740853,12229156929076846471,17397242249336564767,17807759761994091062,17454715375211557009,5917149827906355741,9158494114705782514,6555784371816036927,17438570708917283066,2683941928336039987,17536835475321538288,1063711735538660503,4187768391717678083,3531033266234640922,1780225732305250738,1063109060189023371,1852869159462267683,8028497134588141040,3323079540093411089,6896688754852559487,3959719294360805140,16275927635021475313,14105003529427885553,18005918573091862517,11797173086233193254,2159118040535012191,3817421858597960286,3403223912093448762,3731656562187472669,13110559309391585759,13979967640712514796,270902124978382592,17297211106621718722,2157904938693258118,10077959919155867738,2159958538313636717,2421689725055004881,2159961382790810463,1913756758470930861,13246405672025764507,10998317016537870278,17555184182275458847,1837287207015799991,11393529469118302383,16275764109958312467,8680751688125673371,9977908979886569272,13283561394638621111,2273474232]) c0_cfg c0_l_6 c0_n_6 rfl (by decide +kernel)
def c0_d_7_1 : List (List Nat) := [[QN,QD,Qf,Qe,Qb,Qa,Qc,Qd],[QN,Qi,Qk,Qb,Qm,Qa,Qc,Qd],[QN,Qi,Qk,Qb,Qa,Qc,Qd],[QN,Qh,Qe,QX,Qb,Qa,Qc,Qd],[QN,Qh,Qe,Qk,Qb,Qa,Qc,Qd],[QN,Qf,QJ,Qe,Qb,Qm,Qa,Qd],[QN,Qf,QJ,Qe,Qb,Qa,Qc,Qd],[QN,Qf,Qg,QW,Qb,Qa,Qc,Qd],[QN,Qf,Qg,Qk,Qb,Qa,Qc,Qd],[QN,Qf,Qe,QK,Qb,Qm,Qa,Qd],[QN,Qf,Qe,QK,Qb,Qa,Qc,Qd],[QN,Qf,Qe,Qq,Qb,Qa,Qc,Qd],[J9,Ql,Qi,Qk,Qb,Qa,Qc,Qd],[J9,Ql,Qf,Qe,Qq,Qb,Qa,Qd],[Ql,QG,Qi,Qk,Qb,Qa,Qc,Qd],[Ql,QG,Qf,Qe,Qq,Qb,Qa,Qd],[Ql,Ji,Qs,Qf,Qe,Qb,Qa,Qd],[Ql,Ji,Qt,Qf,Qe,Qb,Qa,Qd],[Ql,Ji,Qi,Qf,Qe,Qb,Qa,Qd],[Ql,Ji,Qf,Qe,Qk,Qb,Qa,Qd],[Ql,KX,Qf,Qe,Qb,Qa,Qc,Qd],[Ql,Va,Qf,Qe,Qb,Qa,Qc,Qd],[Ql,QY,Qf,Qe,Qb,Qa,Qc,Qd],[Ql,QQ,Qs,Qf,Qe,Qb,Qc,Qd],[Ql,QQ,Qt,Qf,Qe,Qb,Qc,Qd],[Ql,QQ,Qi,Qf,Qe,Qb,Qc,Qd],[Ql,QQ,Qf,Qe,Qk,Qb,Qc,Qd],[Ql,QA,Qs,Qf,Qe,Qb,Qc,Qd],[Ql,QA,Qt,Qf,Qe,Qb,Qc,Qd],[Ql,QA,Qi,Qf,Qe,Qb,Qc,Qd],[Ql,QA,Qf,Qe,Qk,Qb,Qc,Qd],[Ql,Qr,Qs,Qf,Qe,Qb,Qa,Qc],[Ql,Qr,Qt,Qf,Qe,Qb,Qa,Qc],[Ql,Qr,Qi,Qf,Qe,Qb,Qa,Qc],[Ql,Qr,Qf,Qe,Qk,Qb,Qa,Qc],[Ql,Qs,Qo,Qe,Qb,Qm,Qa,Qd],[Ql,Qs,Qf,Qg,Qb,Qm,Qa,Qd],[Ql,Qs,Qf,Qe,Qb,JA,Qa,Qd],[Ql,Qs,Qf,Qe,Qb,Qa,QE,Qd],[Ql,Qs,Qf,Qe,Qb,QI,Qc,Qd],[Ql,Qs,Qf,Qe,Qb,Qx,Qc,Qd],[Ql,Q3,Qf,Qg,Qb,Qm,Qa,Qd],[Ql,Jq,Qh,Qg,Qb,Qd],[Ql,Qn,Qt,Qf,Qb,Qm,Qa,Qd],[Ql,Qn,Qi,Qf,Qb,Qm,Qa,Qd],[Ql,Qn,Jm,Qf,Qb,Qm,Qa,Qd],[Ql,Qn,Qf,Jj,Qb,Qm,Qa,Qd],[Ql,Qt,Qh,Qe,Qb,Qm,Qa,Qd],[Ql,Qt,Qf,Qe,Qb,JA,Qa,Qd],[Ql,Qt,Qf,Qe,Qb,Qa,QE,Qd],[Ql,Qt,Qf,Qe,Qb,QI,Qc,Qd],[Ql,Qt,Qf,Qe,Qb,Qx,Qc,Qd],[Ql,Q4,Qh,Qe,Qb,Qm,Qa,Qd],[Ql,Jr,Qh,Qg,Qb,Qd],[Ql,Qo,Qi,Qe,Qb,Qm,Qa,Qd],[Ql,Qo,Jn,Qe,Qb,Qm,Qa,Qd],[Ql,Qo,Qe,Jk,Qb,Qm,Qa,Qd],[Ql,QD,Qf,Qe,Qv,Qb,Qa,Qd],[Ql,QD,Qf,Qe,Qb,Qm,Qa,Qd],[Ql,QD,Qk,Qb,Qa,Qc,Qd],[Ql,Qi,Qf,Qe,Qb,JA,Qa,Qd],[Ql,Qi,Qf,Qe,Qb,Qa,QE,Qd],[Ql,Qi,Qf,Qe,Qb,QI,Qc,Qd],[Ql,Qi,Qf,Qe,Qb,Qx,Qc,Qd],[Ql,Qi,Qq,Qb,Qa,Qc,Qd],[Ql,Qi,Qq,Qb,Qa,Qd],[Ql,Qi,Qk,Qj,Qb,Qa,Qc,Qd],[Ql,Qi,Qk,QP,Qb,Qa,Qc,Qd],[Ql,Qi,Qk,Qv,Qb,Qa,Qc,Qd],[Ql,Qi,Qk,Qw,Qb,Qa,Qc,Qd],[Ql,Qi,Qk,Qb,Qm,Qa,Qc,Qd],[Ql,Qi,Qk,Qb,Qm,Qa,Qd],[Ql,Qi,Qk,Qb,QH,Qa,Qc,Qd],[Ql,Qi,Qk,Qb,Qa,Ka,Qc,Qd],[Ql,Qh,Qg,Qq,Qb,Qa,Qd],[Ql,Qh,Qg,QW,Qb,Qa,Qd],[Ql,Qh,Qg,QX,Qb,Qa,Qd],[Ql,Qh,Qg,Qk,Qb,Qa,Qd],[Ql,Qh,Qg,Qb,Js,Qd],[Ql,Qh,Qg,Qb,Jt,Qd],[Ql,Qh,Qe,Qq,Qb,Qa,Qd],[Ql,Qh,Qe,QX,Qb,Qm,Qa,Qd],[Ql,Qh,Qe,Qk,Qb,Qm,Qa,Qd],[Ql,Qf,QJ,Qe,Qb,Qm,Qa,Qd],[Ql,Qf,Qg,Qq,Qb,Qa,Qd],[Ql,Qf,Qg,QW,Qb,Qm,Qa,Qd],[Ql,Qf,Qg,Qk,Qb,Qm,Qa,Qd],[Ql,Qf,Qe,QK,Qb,Qm,Qa,Qd],[Ql,Qf,Qe,JH,Qq,Qb,Qa,Qd],[Ql,Qf,Qe,Jz,Qq,Qb,Qa,Qd],[Ql,Qf,Qe,Qq,Qj,Qb,Qa,Qd],[Ql,Qf,Qe,Qq,QP,Qb,Qa,Qd],[Ql,Qf,Qe,Qq,Qv,Qb,Qa,Qd],[Ql,Qf,Qe,Qq,Qw,Qb,Qa,Qd],[Ql,Qf,Qe,Qq,Qb,Qm,Qa,Qd],[Ql,Qf,Qe,Qq,Qb,QH,Qa,Qd],[Ql,Qf,Qe,Qq,Qb,Qa,Ka,Qd],[Ql,Qf,Qe,Jp,Qb,Qa,Qd],[Ql,Qf,Qe,Qk,Qb,JA,Qa,Qd],[Ql,Qf,Qe,Qk,Qb,Qa,QE,Qd],[Ql,Qf,Qe,Qk,Qb,QI,Qc,Qd],[Ql,Qf,Qe,Qk,Qb,Qx,Qc,Qd],[Je,Qs,Qf,Qe,Qb,Qm,Qa,Qd],[Je,Qt,Qf,Qe,Qb,Qm,Qa,Qd],[Je,Qi,Qf,Qe,Qb,Qm,Qa,Qd],[Je,Qi,Qk,Qb,Qa,Qc,Qd],[Je,Qf,Qe,Qq,Qb,Qa,Qd],[Je,Qf,Qe,Qk,Qb,Qm,Qa,Qd],[QG,Qi,Qq,Qb,Qa,Qc,Qd],[QG,Qi,Qk,Qb,Qm,Qa,Qc,Qd],[QG,Qf,QJ,Qe,Qb,Qm,Qa,Qd],[QG,Qf,Qe,QK,Qb,Qm,Qa,Qd],[Ji,Qs,Qf,Qe,Qb,Qm,Qa,Qd],[Ji,Qs,Qf,Qe,Qb,Qa,Qd],[Ji,Qt,Qf,Qe,Qb,Qm,Qa,Qd],[Ji,Qt,Qf,Qe,Qb,Qa,Qd],[Ji,Qi,Qf,Qe,Qb,Qm,Qa,Qd],[Ji,Qi,Qf,Qe,Qb,Qa,Qd],[Ji,Qf,Qe,Qk,Qb,Qm,Qa,Qd],[Ji,Qf,Qe,Qk,Qb,Qa,Qd],[Kd,Qi,Qk,Qb,Qm,Qa,Qc,Qd],[Kd,Qf,QJ,Qe,Qb,Qm,Qa,Qd],[Kd,Qf,Qe,QK,Qb,Qm,Qa,Qd],[Yk,Qu,Qt,Qf,Qb,Qa,Qc,Qd],[Yl,Qu,Qs,Qe,Qb,Qa,Qc,Qd],[VE,Qu,Qf,Qe,Qb,Qa,Qc,Qd],[KU,KV,Qf,Qe,Qb,Qa,Qc,Qd],[KU,Qu,Qe,Qk,Qb,Qa,Qc,Qd],[Q7,Q8,Qk,Qb,Qa,Qc,Qd],[Q7,Qu,Qe,Qk,Qb,Qa,Qc,Qd],[Q7,Qr,Qn,Qf,Qb,Qa,Qc],[Q7,Qr,Qo,Qe,Qb,Qa,Qc],[Q7,Qr,Qf,Qg,Qe,Qb,Qa,Qc],[Q7,Qr,Qf,Qg,Qb,Qa,Qc],[Q7,Qr,Qe,Qk,Qb,Qa,Qc],[Q7,Qf,Qe,Qb,Ve,Qa,Qc,Qd],[Q7,Qg,QW,Qj,Qb,Qa,Qc,Qd],[Q7,Qg,Qk,Qj,Qb,Qa,Qc,Qd],[Q7,Qe,Qq,Qj,Qb,Qa,Qc,Qd],[ZM,Qu,Qf,Qe,Qb,Qa,Qc,Qd],[KV,Qu,Qf,Qk,Qb,Qa,Qc,Qd],[Q8,Qu,Qf,Qk,Qb,Qa,Qc,Qd],[Q8,Qr,Qn,Qf,Qb,Qa,Qc],[Q8,Qr,Qo,Qe,Qb,Qa,Qc],[Q8,Qr,Qh,Qf,Qe,Qb,Qa,Qc],[Q8,Qr,Qh,Qe,Qb,Qa,Qc],[Q8,Qr,Qf,Qk,Qb,Qa,Qc],[Q8,Qh,QX,Qj,Qb,Qa,Qc,Qd],[Q8,Qh,Qk,Qj,Qb,Qa,Qc,Qd],[Q8,Qf,Qe,Qb,Vf,Qa,Qc,Qd],[Q8,Qf,Qq,Qj,Qb,Qa,Qc,Qd],[ZN,Qu,Qf,Qe,Qb,Qa,Qc,Qd],[Ym,Jf,Qf,Qe,Qb,Qa,Qc,Qd],[Ym,Qf,Qe,Qb,Qa,Qc,Qd],[ZO,Qf,Qg,Qb,Qa,Qc,Qd],[ZP,Qh,Qe,Qb,Qa,Qc,Qd],[KX,Qh,Qe,Qb,Qa,Qc,Qd],[KX,Qf,Qg,Qb,Qa,Qc,Qd],[KX,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[Jx,QY,Qf,Qe,Qb,Qa,Qc,Qd]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_7_1 : LevelN true c0_T 7 c0_d_7_1 := levelStep_fast (nl := 280) (nx := c0_x_6) (decHints c0_P 703 [16427506047782953368,13432955607688936043,4588675362274851574,17366560928382527246,4252131596893204625,2423054277858568626,3310446966680248799,18311056972941489088,616795825200357139,2315137658015268897,18186062191762015599,10805682657836583846,3599222660287040095,11022119334258353085,2175029993020715297,17375241225275327647,2139097801427186146,17413781431266680592,13847990098110349081,17422157893686648703,2044484634081620790,6879239574034972287,9217450612959870908,17559532876694826483,14623469662565949381,11542153476665574111,10365022100931867247,8570843743721064699,206914959789667951,11468976857060164851,3865153863075997171,5977824577184537615,16354029428557738399,4247388076599525617,72386485929579024,12826569501951787297,72342032561012994,167461261842706724,6484162094690215215,3256629208790462753,17299134310547398720,2157807032163483421,206929802376474457,17692389002230043667,11164776741413575981,4247259001449347423,206896387242005012,4177686992706536652,5519990428790818943,8859455614694698817,12623926969492509745,4075497435316817959,12844548720725974833,288989125107859714,194235464917316098,144767395873087250,17514546368913207585,12752047258177936193,9308360707197832987,12612191315920228171,860939288676186815,13513913793631624698,12695700333111983879,7727002396190796550,18118790253769847999,219602988580248514,3310792185455179535,13496082610649801697,13781220793706012480,13783842767342662388,16114177690132622834,1223589252293494802,13619733005994068666,12928635678915297776,7711100385932328246,5718428495654449887,2459773786732089397,13767692192153019103,13308738190285937333,4319788473445466544,3310184067704602506,2315167010390153778,2850076412157985]) c0_cfg c0_l_6 c0_n_6 rfl (by decide +kernel)
def c0_d_7_2 : List (List Nat) := [[Jx,Qu,Qf,Qe,Qb,Qa,Qc,Qd],[Jx,Qf,Qe,Qq,Qb,Qa,Qc,Qd],[Jx,Qf,Qe,Qj,Qb,Qa,Qc,Qd],[Jx,Qf,Qe,Qb,Qa,Qc,Qd],[J3,Qf,Qg,Qj,Qb,Qa,Qc,Qd],[J3,Qf,Qg,Qb,Qa,Qc,Qd],[J4,Qh,Qe,Qj,Qb,Qa,Qc,Qd],[J4,Qh,Qe,Qb,Qa,Qc,Qd],[Va,Qf,Qe,Qb,Qa,Qc,Qd],[QY,Qu,Qf,Qe,Qb,Qa,Qc,Qd],[QY,Qr,Qf,Qe,Qb,Qa,Qc],[QY,Qh,Qe,Qj,Qb,Qa,Qc,Qd],[QY,Qh,Qe,Qb,Qa,Qc,Qd],[QY,Qf,Qg,Qj,Qb,Qa,Qc,Qd],[QY,Qf,Qg,Qb,Qa,Qc,Qd],[QY,Qf,Qe,Qw,Qa,Qc,Qd],[QY,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[QY,Qf,Qe,Qb,Qa,Qc,Q5,Qd],[QY,Qf,Qe,Qb,Qa,Qc,QC,Qd],[QY,Qf,Qe,Qb,Qa,Qc,QT],[Vb,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[Vb,Qf,Qe,Qb,Qa,Qc,Qd],[Kw,Qs,Qf,Qe,Qb,Qa,Qc,Qd],[Kw,Qt,Qf,Qe,Qb,Qa,Qc,Qd],[Kw,Qi,Qf,Qe,Qb,Qa,Qc,Qd],[Kw,Qf,Qe,Qk,Qb,Qa,Qc,Qd],[QQ,Qs,Qf,Qg,Qb,Qa,Qc,Qd],[QQ,Qs,Qf,Qe,Qb,Qm,Qc,Qd],[QQ,Q3,Qf,Qg,Qb,Qa,Qc,Qd],[QQ,Qn,Qf,Qg,Qb,Qa,Qd],[QQ,Qt,Qh,Qe,Qb,Qa,Qc,Qd],[QQ,Qt,Qf,Qe,Qb,Qm,Qc,Qd],[QQ,Q4,Qh,Qe,Qb,Qa,Qc,Qd],[QQ,Qo,Qh,Qe,Qb,Qa,Qd],[QQ,Qi,Qf,Qe,Qb,Qm,Qc,Qd],[QQ,Qi,Qk,Qb,Qa,Qc,Qd],[QQ,Qh,Qe,QX,Qb,Qa,Qc,Qd],[QQ,Qh,Qe,Qk,Qb,Qa,Qc,Qd],[QQ,Qf,QJ,Qe,Qb,Qa,Qc,Qd],[QQ,Qf,Qg,QW,Qb,Qa,Qc,Qd],[QQ,Qf,Qg,Qk,Qb,Qa,Qc,Qd],[QQ,Qf,Qe,QK,Qb,Qa,Qc,Qd],[QQ,Qf,Qe,Qq,Qb,Qa,Qc,Qd],[QQ,Qf,Qe,Qk,Qb,Qm,Qc,Qd],[QA,Qs,Qo,Qe,Qb,Qa,Qc,Qd],[QA,Qs,Qf,Qg,Qb,Qa,Qc,Qd],[QA,Qs,Qf,Qe,QZ,Qa,Qc,Qd],[QA,Qs,Qf,Qe,Qw,Qa,Qc,Qd],[QA,Qs,Qf,Qe,Qb,Qm,Qc,Qd],[QA,Q3,Qf,Qg,Qb,Qa,Qc,Qd],[QA,Qn,Qt,Qf,Qb,Qa,Qc,Qd],[QA,Qn,Qi,Qf,Qb,Qa,Qc,Qd],[QA,Qn,Jm,Qf,Qb,Qa,Qc,Qd],[QA,Qn,Qf,Jj,Qb,Qa,Qc,Qd],[QA,Qn,Qf,Qg,Qb,Qa,Qd],[QA,Qt,Qh,Qe,Qb,Qa,Qc,Qd],[QA,Qt,Qf,Qe,QZ,Qa,Qc,Qd],[QA,Qt,Qf,Qe,Qw,Qa,Qc,Qd],[QA,Qt,Qf,Qe,Qb,Qm,Qc,Qd],[QA,Q4,Qh,Qe,Qb,Qa,Qc,Qd],[QA,Qo,Qi,Qe,Qb,Qa,Qc,Qd],[QA,Qo,Jn,Qe,Qb,Qa,Qc,Qd],[QA,Qo,Qh,Qe,Qb,Qa,Qd],[QA,Qo,Qe,Jk,Qb,Qa,Qc,Qd],[QA,QD,Qf,Qe,Qb,Qa,Qc,Qd],[QA,Qi,Qf,Qe,QZ,Qa,Qc,Qd],[QA,Qi,Qf,Qe,Qw,Qa,Qc,Qd],[QA,Qi,Qf,Qe,Qb,Qm,Qc,Qd],[QA,Qi,Qk,Qv,Qb,Qa,Qc,Qd],[QA,Qi,Qk,Qb,Qa,Qc,Qd],[QA,Qh,Qe,QX,Qb,Qa,Qc,Qd],[QA,Qh,Qe,Qk,Qb,Qa,Qc,Qd],[QA,Qf,QJ,Qe,Qb,Qa,Qc,Qd],[QA,Qf,Qg,QW,Qb,Qa,Qc,Qd],[QA,Qf,Qg,Qk,Qb,Qa,Qc,Qd],[QA,Qf,Qe,QK,Qb,Qa,Qc,Qd],[QA,Qf,Qe,Qq,Qb,Qa,Qc,Qd],[QA,Qf,Qe,Qk,QZ,Qa,Qc,Qd],[QA,Qf,Qe,Qk,Qw,Qa,Qc,Qd],[QA,Qf,Qe,Qk,Qb,Qm,Qc,Qd],[Jf,Qs,Qf,Qe,Qb,Qm,Qa,Qd],[Jf,Qt,Qf,Qe,Qb,Qm,Qa,Qd],[Jf,Qi,Qf,Qe,Qb,Qm,Qa,Qd],[Jf,Qi,Qk,Qb,Qa,Qc,Qd],[Jf,Qf,Qe,Qq,Qb,Qa,Qd],[Jf,Qf,Qe,Qk,Qb,Qm,Qa,Qd],[Qu,Qr,Qs,Qf,Qe,Qb,Qa,Qc],[Qu,Qr,Qt,Qf,Qe,Qb,Qa,Qc],[Qu,Qr,Qi,Qf,Qe,Qb,Qa,Qc],[Qu,Qr,Qf,Qe,Qk,Qb,Qa,Qc],[Qu,Qs,Qo,Qe,Qb,Qa,Qc,Qd],[Qu,Qs,Qf,Qg,Qb,Qa,Qc,Qd],[Qu,Qs,Qf,Qe,Qw,Qa,Qc,Qd],[Qu,Qs,Qf,Qe,Qb,Qm,Qa,Qd],[Qu,Qs,Qf,Qe,Qb,Qa,Qc,QT],[Qu,Qs,Qe,Qb,JQ,Qa,Qc,Qd],[Qu,Q3,Qf,Qg,Qb,Qa,Qc,Qd],[Qu,Qn,Qt,Qf,Qb,Qa,Qc,Qd],[Qu,Qn,Qi,Qf,Qb,Qa,Qc,Qd],[Qu,Qn,Jm,Qf,Qb,Qa,Qc,Qd],[Qu,Qn,Qf,Jj,Qb,Qa,Qc,Qd],[Qu,Qn,Qf,Qg,Qb,Qa,Qd],[Qu,Qt,Qh,Qe,Qb,Qa,Qc,Qd],[Qu,Qt,Qf,Qe,Qw,Qa,Qc,Qd],[Qu,Qt,Qf,Qe,Qb,Qm,Qa,Qd],[Qu,Qt,Qf,Qe,Qb,Qa,Qc,QT],[Qu,Qt,Qf,Qb,JR,Qa,Qc,Qd],[Qu,Q4,Qh,Qe,Qb,Qa,Qc,Qd],[Qu,Qo,Qi,Qe,Qb,Qa,Qc,Qd],[Qu,Qo,Jn,Qe,Qb,Qa,Qc,Qd],[Qu,Qo,Qh,Qe,Qb,Qa,Qd],[Qu,Qo,Qe,Jk,Qb,Qa,Qc,Qd],[Qu,QD,Qf,Qe,Qb,Qa,Qc,Qd],[Qu,Qi,Qf,Qe,Qw,Qa,Qc,Qd],[Qu,Qi,Qf,Qe,Qb,Qm,Qa,Qd],[Qu,Qi,Qf,Qe,Qb,Qa,Qc,QT],[Qu,Qi,Qk,Qj,Qb,Qa,Qc,Qd],[Qu,Qi,Qk,Qb,Qa,Qc,Qd],[Qu,Qh,Qf,Qg,Qe,Qb,Qa,Qd],[Qu,Qh,Qf,Qg,Qb,Qa,Qd],[Qu,Qh,Qg,Qe,Qb,Qa,Qd],[Qu,Qh,Qg,Qb,Qa,Qd],[Qu,Qh,Qe,QX,Qb,Qa,Qc,Qd],[Qu,Qh,Qe,Qk,Qb,Qa,Qc,Qd],[Qu,Qf,QJ,Qe,Qb,Qa,Qc,Qd],[Qu,Qf,Qg,QW,Qb,Qa,Qc,Qd],[Qu,Qf,Qg,Qk,Qb,Qa,Qc,Qd],[Qu,Qf,Qe,QK,Qb,Qa,Qc,Qd],[Qu,Qf,Qe,Qq,Qj,Qb,Qa,Qd],[Qu,Qf,Qe,Qq,Qb,Qa,Qc,Qd],[Qu,Qf,Qe,Qq,Qb,Qa,Qd],[Qu,Qf,Qe,Qk,Qw,Qa,Qc,Qd],[Qu,Qf,Qe,Qk,Qb,Qm,Qa,Qd],[Qu,Qf,Qe,Qk,Qb,Qa,Qc,QT],[Qu,Qf,Qe,Qb,VH,Qa,Qc,Qd],[Qu,Qf,Qe,Qb,Ve,Qa,Qd],[Qu,Qf,Qe,Qb,VI,Qa,Qc,Qd],[Qu,Qf,Qe,Qb,Vf,Qa,Qd],[Qu,Qf,Qe,Qb,JN,Qa,Qc,Qd],[Qu,Qf,Qe,Qb,VJ,Qa,Qd],[Qu,Qf,Qe,Qb,VK,Qa,Qd],[Qu,Qf,Qe,Qx,Qc,Qd],[Qr,Qs,Qf,Qg,Qj,Qb,Qa,Qc],[Qr,Qs,Qf,Qg,Qb,Qa,Qc],[Qr,Qs,Qf,Qe,Qb,Qm,Qa,Qc],[Qr,Qs,Qf,Qe,Qb,Qa,Qc,Q5],[Qr,Qs,Qf,Qe,Qb,Qa,Qc,QC],[Qr,Q3,Qf,Qg,Qj,Qb,Qa,Qc],[Qr,Q3,Qf,Qg,Qb,Qa,Qc],[Qr,Qn,Qo,Qb,Qa,Qc],[Qr,Qn,Qh,Qf,Qb,Qa,Qc],[Qr,Qn,Qh,Qe,Qb,Qa,Qc],[Qr,Qn,Qh,Qb,Qa,Qc],[Qr,Qn,Qf,Qg,Qj,Qb,Qa],[Qr,Qn,Qf,Qg,Qb,Qa],[Qr,Qn,Qf,Qg,Qb,Qa,Qc],[Qr,Qn,Qf,Qb,Ke,Qa,Qc],[Qr,Vg,Qf,Qb,Qa,Qc],[Qr,Yn,Qf,Qb,Qa,Qc],[Qr,Vh,Qf,Qb,Qa,Qc]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_7_2 : LevelN true c0_T 7 c0_d_7_2 := levelStep_fast (nl := 280) (nx := c0_x_6) (decHints c0_P 910 [7635047086162835578,2512827111198265325,12308521378837789178,12750130269910317599,15122956856602589807,15716995064345357306,16070539823078805435,12474405414562938402,16092256453106037391,7394818135179309618,18064838464578310879,10034914954292750877,13128801786854514170,17549154297432407032,12192052573710033017,12358772363643316471,949686031416865247,17343889568250590048,3665834386474065896,18208530342918434302,11758318499073488408,3665834377727691707,16085506430280589117,4382075967056510258,2161404749905178061,16115837361391905595,14797453971974436017,16115746634991055327,7718601190018694194,2281276285361266170,4818723182535699752,815634598946004900,4275092456089141983,5899495093130096712,4422315449496114983,16074827971491454736,3312752527482500290,513460243685277604,13795965963057769823,17310464945978017832,4818623821727138517,667341767136313644,190327599882314499,8309949457861462027,2239828464579844936,8036425013070350456,9390813381362394635,16283695831584806167,4157349237315756152,2157706899059125744,11239098440341123227,2264070492054019851,16114429419901125118,17879257480873441665,18321451983489392609,11957429605993049908,16280801962715189362,16120336576134884610,266278312719426130,17357418410455261681,3311007858448064385,17298891875795923172,2157270121859707949,3311063887605063595,10348196575202718037,3311066214669495804,3311412282679039061,2247337251920064837,10305135330002417328,17550254653174673651,17904125812434236717,1086516604316893506,13191311793542379193,4826468421311732561,12751809308547119163,8883525604690903792,11173699485786788575,13749688723526092619,8651090594988218192,17298599364967565808,17999897123521275181,445276625519506733,16074449975508448635,18029594116107598946,817507858778101293,18361473878809923565,16128848213105106704,16137855363050700370,3312573108306047074,4647788416320417622,3904044934770956784,7124420869132650655,621288890998688246,621257252412524296,5056971799537874955,1082728102150693599,17370109309514821105,17836243476179035933,8113783809659432984,17681940350850626488,652747488423358617,17491960908865420047,10821579805915537328,15361208442508759775,18090847488224669168,17084881270986501626,18362973244412001039,17978092764159217561,17667041423871423657,7124426012606909087,7124424280415223840,18019177609595071985,1120148330128543760,1069249094382317833,12752418406329478539,3313350663818047643,140458145180999557,3387252492361088047,7710708183745896508,373833313526231071,17748618993071222815,14046761336053321473,3598429085794054175,18258401043343693040,698908980720562225,3310198759622974963,217020518514230230]) c0_cfg c0_l_6 c0_n_6 rfl (by decide +kernel)
def c0_d_7_3 : List (List Nat) := [[Qr,Qt,Qh,Qe,Qj,Qb,Qa,Qc],[Qr,Qt,Qh,Qe,Qb,Qa,Qc],[Qr,Qt,Qf,Qe,Qb,Qm,Qa,Qc],[Qr,Qt,Qf,Qe,Qb,Qa,Qc,Q5],[Qr,Qt,Qf,Qe,Qb,Qa,Qc,QC],[Qr,Q4,Qh,Qe,Qj,Qb,Qa,Qc],[Qr,Q4,Qh,Qe,Qb,Qa,Qc],[Qr,Qo,Qh,Qe,Qj,Qb,Qa],[Qr,Qo,Qh,Qe,Qb,Qa],[Qr,Qo,Qh,Qe,Qb,Qa,Qc],[Qr,Qo,Qf,Qg,Qb,Qa,Qc],[Qr,Qo,Qg,Qe,Qb,Qa,Qc],[Qr,Qo,Qg,Qb,Qa,Qc],[Qr,Qo,Qe,Qb,Kf,Qa,Qc],[Qr,Vi,Qe,Qb,Qa,Qc],[Qr,Yo,Qe,Qb,Qa,Qc],[Qr,Vj,Qe,Qb,Qa,Qc],[Qr,Qi,Qf,Qe,Qb,Qm,Qa,Qc],[Qr,Qi,Qf,Qe,Qb,Qa,Qc,Q5],[Qr,Qi,Qf,Qe,Qb,Qa,Qc,QC],[Qr,Qi,Qk,Qj,Qb,Qa,Qc],[Qr,Qi,Qk,Qb,Qa,Qc],[Qr,Qh,Qf,Qg,Qe,Qb,Qa,Qc],[Qr,Qh,Qf,Qg,Qb,Qa,Qc],[Qr,Qh,Qg,Qe,Qb,Qa,Qc],[Qr,Qh,Qg,Qb,Qa,Qc],[Qr,Qh,Qe,QX,Qj,Qb,Qa,Qc],[Qr,Qh,Qe,QX,Qb,Qa,Qc],[Qr,Qh,Qe,Qk,Qj,Qb,Qa,Qc],[Qr,Qh,Qe,Qk,Qb,Qa,Qc],[Qr,Qh,Qe,Qb,JP,Qa,Qc],[Qr,Qh,Qe,Qb,JQ,Qa,Qc],[Qr,Qh,Qe,Qb,JR,Qa,Qc],[Qr,Kq,Qe,Qb,Qa,Qc],[Qr,Vk,Qe,Qb,Qa,Qc],[Qr,Vl,Qe,Qb,Qa,Qc],[Qr,Yp,Qe,Qb,Qa,Qc],[Qr,Kg,Qe,Qb,Qa,Qc],[Qr,Qf,QJ,Qe,Qj,Qb,Qa,Qc],[Qr,Qf,QJ,Qe,Qb,Qa,Qc],[Qr,Qf,Qg,QW,Qj,Qb,Qa,Qc],[Qr,Qf,Qg,QW,Qb,Qa,Qc],[Qr,Qf,Qg,Qk,Qj,Qb,Qa,Qc],[Qr,Qf,Qg,Qk,Qb,Qa,Qc],[Qr,Qf,Qg,Qb,JQ,Qa,Qc],[Qr,Qf,Qg,Qb,JO,Qa,Qc],[Qr,Qf,Qg,Qb,JR,Qa,Qc],[Qr,Qf,Kr,Qb,Qa,Qc],[Qr,Qf,Vm,Qb,Qa,Qc],[Qr,Qf,Vn,Qb,Qa,Qc],[Qr,Qf,Yq,Qb,Qa,Qc],[Qr,Qf,Kh,Qb,Qa,Qc],[Qr,Qf,Qe,QK,Qj,Qb,Qa,Qc],[Qr,Qf,Qe,QK,Qb,Qa,Qc],[Qr,Qf,Qe,Qq,Qj,Qb,Qa,Qc],[Qr,Qf,Qe,Qq,Qb,Qa,Qc],[Qr,Qf,Qe,Qk,Qb,Qm,Qa,Qc],[Qr,Qf,Qe,Qk,Qb,Qa,Qc,Q5],[Qr,Qf,Qe,Qk,Qb,Qa,Qc,QC],[Qr,Qf,Qe,Qb,VH,Qa,Qc],[Qr,Qf,Qe,Qb,Ve,Qa,Qc],[Qr,Qf,Qe,Qb,Ke,Qa,Qc],[Qr,Qf,Qe,Qb,VI,Qa,Qc],[Qr,Qf,Qe,Qb,Vf,Qa,Qc],[Qr,Qf,Qe,Qb,Kf,Qa,Qc],[Qr,Qf,Qe,Qb,VJ,Qa,Qc],[Qr,Qf,Qe,Qb,JP,Qa,Qc],[Qr,Qf,Qe,Qb,VK,Qa,Qc],[Qr,Qf,Qe,Qb,JO,Qa,Qc],[Qr,Qf,Vo,Qb,Qa,Qc],[Qr,Qf,Vp,Qb,Qa,Qc],[Qr,Vq,Qe,Qb,Qa,Qc],[Qr,Vr,Qe,Qb,Qa,Qc],[Kb,Qs,Qf,Qe,Qb,Qm,Qa,Qc],[Kb,Qt,Qf,Qe,Qb,Qm,Qa,Qc],[Kb,Qi,Qf,Qe,Qb,Qm,Qa,Qc],[Kb,Qf,Qe,Qk,Qb,Qm,Qa,Qc],[J5,Qf,Qe,Qb,Qa,Qc],[K5,Qf,Qe,Qq,Qb,Qa,Qc,Qd],[K6,Qf,Qe,Jz,Qq,Qb,Qa,Qd],[Kv,Qf,Qe,Qq,Qb,Qa,Qc,Qd],[Qs,Qo,Qe,QO,Qb,Qa,Qc,Qd],[Qs,Qo,Qe,QP,Qb,Qa,Qc,Qd],[Qs,Qo,Qe,Qb,Qa,QE,Qc,Qd],[Qs,Qo,Qe,Qb,Qa,QI,Qc,Qd],[Qs,Qf,Qg,QO,Qb,Qa,Qc,Qd],[Qs,Qf,Qg,Qj,Qw,Qa,Qc,Qd],[Qs,Qf,Qg,Qj,Qb,Qa,Qc,QT],[Qs,Qf,Qg,QP,Qb,Qa,Qc,Qd],[Qs,Qf,Qg,Qb,Qa,QE,Qc,Qd],[Qs,Qf,Qg,Qb,Qa,QI,Qc,Qd],[Qs,Qf,Qg,Qb,Qa,Qx,Qc,Qd],[Qs,Qf,Qe,Qj,Qa,Qx,Qc,Qd],[Qs,Qf,Qe,Qj,Qx,Qc,Qd],[Qs,Qf,Qe,Kz,Qb,Qa,Qc,Qd],[Qs,Qf,Qe,Qv,Qa,Qx,Qc,Qd],[Qs,Qf,Qe,Qb,J6,Qa,Qc,Qd],[Qs,Qf,Qe,Qb,J7,Qa,Qc,Qd],[Qs,Qf,Qe,Qb,Qm,QI,Qc,Qd],[Qs,Qf,Qe,Qb,Qm,Qx,Qc,Qd],[Qs,Qf,Qe,Qb,Qa,QE,QC,Qd],[Qs,Qf,Qe,Qb,Qa,J8,Qc,Qd],[Qs,Qf,Qe,Qb,Qa,Kc,Qc,Qd],[Qs,Qf,Qe,Qb,Qa,KA,Qc,Qd],[Qs,Qe,Qj,Qb,Kf,Qa,Qc,Qd],[Q3,Qf,Qg,QO,Qb,Qa,Qc,Qd],[Q3,Qf,Qg,Qj,Qw,Qa,Qc,Qd],[Q3,Qf,Qg,Qj,Qb,Qa,Qc,QT],[Q3,Qf,Qg,QP,Qb,Qa,Qc,Qd],[Q3,Qf,Qg,Qb,Qa,QE,Qc,Qd],[Q3,Qf,Qg,Qb,Qa,QI,Qc,Qd],[Q3,Qf,Qg,Qb,Qa,Qx,Qc,Qd],[QR,Qh,Qb,Qa,Ju,Qd],[Jq,Qn,Qh,Qb,Qa,Qd],[Jq,Qo,Qg,Qb,Qm,Qd],[Qn,Qt,Qf,QO,Qb,Qa,Qc,Qd],[Qn,Qt,Qf,QP,Qb,Qa,Qc,Qd],[Qn,Qt,Qf,Qb,Qa,QE,Qc,Qd],[Qn,Qt,Qf,Qb,Qa,QI,Qc,Qd],[Qn,Jr,Qh,Qb,Qm,Qd],[Qn,Qo,Qh,Qj,Qb,Qa,Qd],[Qn,Qo,Qg,Qj,Qb,Qa,Qd],[Qn,Kp,Qb,Qa,Qc,Qd],[Qn,Qi,Qf,QO,Qb,Qa,Qc,Qd],[Qn,Qi,Qf,QP,Qb,Qa,Qc,Qd],[Qn,Qi,Qf,Qb,Qa,QE,Qc,Qd],[Qn,Qi,Qf,Qb,Qa,QI,Qc,Qd],[Qn,Jm,Qf,QO,Qb,Qa,Qc,Qd],[Qn,Jm,Qf,QP,Qb,Qa,Qc,Qd],[Qn,Jm,Qf,Qb,Qa,QE,Qc,Qd],[Qn,Jm,Qf,Qb,Qa,QI,Qc,Qd],[Qn,Qy,Qb,Qa,JL,Qd],[Qn,Jg,Qh,Qb,Qa,Qd],[Qn,Qh,Qf,Qb,Qa,QE,Qd],[Qn,Qh,Jh,Qb,Qm,Qd],[Qn,Qh,Qg,Qj,Qb,Qa,Qd],[Qn,Qh,Qe,Qb,Qa,QE,Qd],[Qn,Qh,Qb,Qm,Jc,Qd],[Qn,Qh,Qb,Qm,Js,Qd],[Qn,Qh,Qb,Qa,QE,Qd],[Qn,Qh,Qb,Qa,Ju,Qd],[Qn,Qh,Qb,Qa,JL,Qd],[Qn,Qf,Jj,QO,Qb,Qa,Qc,Qd],[Qn,Qf,Jj,QP,Qb,Qa,Qc,Qd],[Qn,Qf,Jj,Qb,Qa,QE,Qc,Qd],[Qn,Qf,Jj,Qb,Qa,QI,Qc,Qd],[Qn,Qf,Qg,QO,Qb,Qa,Qd],[Qn,Qf,Qg,Qj,Qw,Qa,Qd],[Qn,Qf,Qg,Qj,Qb,Qa,QT],[Qn,Qf,Qg,QP,Qb,Qa,Qd],[Qn,Qf,Qg,Qb,Qa,QE,Qd],[Qn,Qf,Qg,Qb,Qa,QI,Qd],[Qn,Qf,Qg,Qb,Qa,Qx,Qd],[Qn,Qf,Qe,Qj,Qx,Qc,Qd],[Qn,Qf,Qj,Qx,Qc,Qd],[Qn,Qf,Qb,Qm,Js,Qd],[Vc,Ko,Qf,Qb,Qa,Qc,Qd],[Vc,Qf,Qb,Qa,Qc,Qd],[Ko,Qo,Qb,Qa,Qc,Qd],[Ko,Qh,Qb,Qa,Qc,Qd]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_7_3 : LevelN true c0_T 7 c0_d_7_3 := levelStep_fast (nl := 280) (nx := c0_x_6) (decHints c0_P 872 [1095869160286711888,2320848263961583671,17307367667329037023,2257696627776036657,2316907609326572787,12739612375589789443,247965590829938360,17294368194816836355,3476324672344170434,280962535605153840,16077889165555073795,2263946315988119922,141497744260870640,16114916730848662477,3311198193680183922,17460234950802595591,16092758618586463590,3313470878251153522,6122207048830747591,8277452304621105200,3841503375210271993,3313576022778064944,15433271198670475095,3484646053455460021,8277390850262184671,3312033834322567207,3665701545060802456,2317228311243092216,12712404104068559583,2234633152950921990,1082850758397202179,17546832920726408967,17524051722408638769,6892528279587136305,15457162891881594199,7434866556459152139,7733743985272959007,3311003171288992755,157660652409961875,17294367935254965746,3511967420264441901,15041181659339411504,2254102165382444299,2233819985149555600,17665366733196755504,3311005625264174637,16658242860464601394,10893627449840980703,16082573269612551984,17982863613838240882,17802490930306094893,17516801263351493377,3310184217464223533,4192885798351331319,13619847598132174602,4085817314219408336,13190769596932681867,217020520259108152,4310906944950034179,12942070092877803568,17438553690661253174,3310721332787857453,16138699782263857064,2161308769100624018,12817139583803060955,16139245136139968286,17344752193285332913,10446112031372149377,12685463605559212085,5857263316690811778,12698974405040767809,1437528119294425090,17540174552548712611,17515616410590333229,15194865878144432147,2321618252491518936,5221981746522346207,3405074644547671631,3100554608243083148,3310194445367041920,1221111301318262748,13123210156132483511,3894118548860178177,13087583894565302320,13339411536229540689,8477183730084082945,125343346816670261,2604209029116813813,1201091173746345503,3310252052238609168,1301261437028933590,2373962178890899696,9733219459158642433,12709705363276767111,6967343190242696690,4160441631938392112,7057706666751129760,17522027858684223520,11169774853563216059,148541754170082051,3310217501779888007,9884820920329232249,638435810739685128]) c0_cfg c0_l_6 c0_n_6 rfl (by decide +kernel)
def c0_d_7_4 : List (List Nat) := [[Ko,Qf,Kx,Qb,Qa,Qc,Qd],[ZQ,Qf,Qb,Qa,Qc,Qd],[JS,Qf,Qe,Qb,Qa,Jv,Qd],[JS,Qf,Qb,Qa,JM,Qd],[Qt,Qh,Qe,QO,Qb,Qa,Qc,Qd],[Qt,Qh,Qe,Qj,Qw,Qa,Qc,Qd],[Qt,Qh,Qe,Qj,Qb,Qa,Qc,QT],[Qt,Qh,Qe,QP,Qb,Qa,Qc,Qd],[Qt,Qh,Qe,Qb,Qa,QE,Qc,Qd],[Qt,Qh,Qe,Qb,Qa,QI,Qc,Qd],[Qt,Qh,Qe,Qb,Qa,Qx,Qc,Qd],[Qt,Qf,Qe,Qj,Qa,Qx,Qc,Qd],[Qt,Qf,Qe,Qj,Qx,Qc,Qd],[Qt,Qf,Qe,Kz,Qb,Qa,Qc,Qd],[Qt,Qf,Qe,Qv,Qa,Qx,Qc,Qd],[Qt,Qf,Qe,Qb,J6,Qa,Qc,Qd],[Qt,Qf,Qe,Qb,J7,Qa,Qc,Qd],[Qt,Qf,Qe,Qb,Qm,QI,Qc,Qd],[Qt,Qf,Qe,Qb,Qm,Qx,Qc,Qd],[Qt,Qf,Qe,Qb,Qa,QE,QC,Qd],[Qt,Qf,Qe,Qb,Qa,J8,Qc,Qd],[Qt,Qf,Qe,Qb,Qa,Kc,Qc,Qd],[Qt,Qf,Qe,Qb,Qa,KA,Qc,Qd],[Qt,Qf,Qj,Qb,Ke,Qa,Qc,Qd],[Q4,Qh,Qe,QO,Qb,Qa,Qc,Qd],[Q4,Qh,Qe,Qj,Qw,Qa,Qc,Qd],[Q4,Qh,Qe,Qj,Qb,Qa,Qc,QT],[Q4,Qh,Qe,QP,Qb,Qa,Qc,Qd],[Q4,Qh,Qe,Qb,Qa,QE,Qc,Qd],[Q4,Qh,Qe,Qb,Qa,QI,Qc,Qd],[Q4,Qh,Qe,Qb,Qa,Qx,Qc,Qd],[QS,Qg,Qb,Qa,Jv,Qd],[Jr,Qo,Qg,Qb,Qa,Qd],[Qo,Qi,Qe,QO,Qb,Qa,Qc,Qd],[Qo,Qi,Qe,QP,Qb,Qa,Qc,Qd],[Qo,Qi,Qe,Qb,Qa,QE,Qc,Qd],[Qo,Qi,Qe,Qb,Qa,QI,Qc,Qd],[Qo,Jn,Qe,QO,Qb,Qa,Qc,Qd],[Qo,Jn,Qe,QP,Qb,Qa,Qc,Qd],[Qo,Jn,Qe,Qb,Qa,QE,Qc,Qd],[Qo,Jn,Qe,Qb,Qa,QI,Qc,Qd],[Qo,Jg,Qg,Qb,Qm,Qd],[Qo,Qh,Qg,Qj,Qb,Qa,Qd],[Qo,Qh,Qe,QO,Qb,Qa,Qd],[Qo,Qh,Qe,Qj,Qw,Qa,Qd],[Qo,Qh,Qe,Qj,Qb,Qa,QT],[Qo,Qh,Qe,QP,Qb,Qa,Qd],[Qo,Qh,Qe,Qb,Qa,QE,Qd],[Qo,Qh,Qe,Qb,Qa,QI,Qd],[Qo,Qh,Qe,Qb,Qa,Qx,Qd],[Qo,Qf,Qg,Qb,Qa,QE,Qd],[Qo,Qf,Qe,Qj,Qx,Qc,Qd],[Qo,Qz,Qb,Qa,JM,Qd],[Qo,Jh,Qg,Qb,Qa,Qd],[Qo,Qg,Qe,Qb,Qa,QE,Qd],[Qo,Qg,Qb,Qm,Jd,Qd],[Qo,Qg,Qb,Qm,Jt,Qd],[Qo,Qg,Qb,Qa,QE,Qd],[Qo,Qg,Qb,Qa,Jv,Qd],[Qo,Qg,Qb,Qa,JM,Qd],[Qo,Qe,Jk,QO,Qb,Qa,Qc,Qd],[Qo,Qe,Jk,QP,Qb,Qa,Qc,Qd],[Qo,Qe,Jk,Qb,Qa,QE,Qc,Qd],[Qo,Qe,Jk,Qb,Qa,QI,Qc,Qd],[Qo,Qe,Qj,Qx,Qc,Qd],[Qo,Qe,Qb,Qm,Jt,Qd],[Vd,Kp,Qe,Qb,Qa,Qc,Qd],[Vd,Qe,Qb,Qa,Qc,Qd],[Kp,Ky,Qe,Qb,Qa,Qc,Qd],[Kp,Qg,Qb,Qa,Qc,Qd],[ZR,Qe,Qb,Qa,Qc,Qd],[JT,Qf,Qe,Qb,Qa,Ju,Qd],[JT,Qe,Qb,Qa,JL,Qd],[Jw,Qq,Qb,Qa,Qc,Qd],[QD,Qf,Qe,QO,Qb,Qa,Qc,Qd],[QD,Qf,Qe,QP,Qb,Qa,Qc,Qd],[QD,Qf,Qe,Qb,Qa,QE,Qc,Qd],[QD,Qf,Qe,Qb,Qa,QI,Qc,Qd],[QD,Qq,Qb,Qa,Qc,Qd],[QD,Qq,Qb,Qa,Qd],[QD,Qk,Qj,Qb,Qa,Qc,Qd],[QD,Qk,Qv,Qb,Qa,Qc,Qd],[QD,Qk,Qb,Qm,Qa,Qc,Qd],[Qi,Qf,Qe,Qj,Qa,Qx,Qc,Qd],[Qi,Qf,Qe,Qj,Qx,Qc,Qd],[Qi,Qf,Qe,Kz,Qb,Qa,Qc,Qd],[Qi,Qf,Qe,Qv,Qa,Qx,Qc,Qd],[Qi,Qf,Qe,Qb,J6,Qa,Qc,Qd],[Qi,Qf,Qe,Qb,J7,Qa,Qc,Qd],[Qi,Qf,Qe,Qb,Qm,QI,Qc,Qd],[Qi,Qf,Qe,Qb,Qm,Qx,Qc,Qd],[Qi,Qf,Qe,Qb,Qa,QE,QC,Qd],[Qi,Qf,Qe,Qb,Qa,J8,Qc,Qd],[Qi,Qf,Qe,Qb,Qa,Kc,Qc,Qd],[Qi,Qf,Qe,Qb,Qa,KA,Qc,Qd],[Qi,JH,Qq,Qb,Qa,Qc,Qd],[Qi,Jz,Qq,Qb,Qa,Qc,Qd],[Qi,Qq,Qj,Qb,Qa,Qc,Qd],[Qi,Qq,Qv,Qb,Qa,Qc,Qd],[Qi,Qq,Qw,Qb,Qa,Qc,Qd],[Qi,Qq,Qb,Qm,Qa,Qc,Qd],[Qi,Qq,Qb,QH,Qa,Qc,Qd],[Qi,Qq,Qb,Qa,QC,Qd],[Qi,Yr,Qb,Qa,Qc,Qd],[Qi,Jp,Qb,Qa,Qc,Qd],[Qi,Ys,Qb,Qa,Qc,Qd],[Qi,JI,Qb,Qa,Qc,Qd],[Qi,Qk,QO,Qb,Qm,Qa,Qc,Qd],[Qi,Qk,QO,Qb,Qa,Qc,Qd],[Qi,Qk,Qj,Qw,Qa,Qc,Qd],[Qi,Qk,Qj,Qb,Qm,Qa,Qc,Qd],[Qi,Qk,Qj,Qb,Qa,Qc,Q5,Qd],[Qi,Qk,Qj,Qb,Qa,Qc,QC,Qd],[Qi,Qk,Qj,Qb,Qa,Qc,QT],[Qi,Qk,QP,Qb,Qa,Qc,Qd],[Qi,Qk,Qv,Qw,Qa,Qc,Qd],[Qi,Qk,Qv,Qb,Qm,Qa,Qc,Qd],[Qi,Qk,Qv,Qb,Qa,QI,Qc,Qd],[Qi,Qk,QZ,Qb,Qa,Qc,Qd],[Qi,Qk,QZ,Qa,Qc,Qd],[Qi,Qk,KB,Qb,Qa,Qc,Qd],[Qi,Qk,Qw,Qb,Qm,Qa,Qc,Qd],[Qi,Qk,Qb,Ki,Qm,Qa,Qc,Qd],[Qi,Qk,Qb,Qm,QH,Qa,Qc,Qd],[Qi,Qk,Qb,Qm,Qa,QC,Qd],[Qi,Qk,Qb,KC,Qa,Qc,Qd],[Qi,Qk,Qb,JA,Qa,Qc,Qd],[Qi,Qk,Qb,KD,Qa,Qc,Qd],[Qi,Qk,Qb,Qa,KE,Qc,Qd],[Qi,Qk,Qb,Qa,KF,Qc,Qd],[Qi,Qk,Qb,Qa,QE,Qc,Qd],[Qi,Qk,Qb,Qa,QI,Qc,Qd],[Qi,Qk,Qb,Qa,Qx,Qc,Qd],[Qi,Qk,Qb,Qa,Qc,JB],[Ky,Qe,Qb,Qa,Qc,Qd],[ZS,Qe,Qb,Qa,Qc,Qd],[Qh,Qf,Qe,Qj,Qx,Qc,Qd],[Qh,JJ,Qg,Qb,Qa,Qd],[Qh,Ye,Qe,Qj,Qb,Qa,Qc,Qd],[Qh,Qg,JK,Qb,Qa,Qd],[Qh,Qg,Qq,Qj,Qb,Qa,Qc,Qd],[Qh,Qg,QW,Qj,Qb,Qa,Qc,Qd],[Qh,Qg,QX,Qj,Qb,Qa,Qc,Qd],[Qh,Qg,Qk,Qj,Qb,Qa,Qc,Qd],[Qh,Qg,Qb,Qa,Jc,Qd],[Qh,Qg,Qb,Qa,Jd,Qd],[Qh,Qe,Qq,Qj,Qb,Qa,Qc,Qd],[Qh,Qe,QX,QO,Qb,Qa,Qc,Qd],[Qh,Qe,QX,Qj,Qw,Qa,Qc,Qd],[Qh,Qe,QX,Qj,Qb,Qa,Qc,QT],[Qh,Qe,QX,QP,Qb,Qa,Qc,Qd],[Qh,Qe,QX,Qb,Qa,QE,Qc,Qd],[Qh,Qe,QX,Qb,Qa,QI,Qc,Qd],[Qh,Qe,QX,Qb,Qa,Qx,Qc,Qd],[Qh,Qe,Qk,QO,Qb,Qa,Qc,Qd],[Qh,Qe,Qk,Qj,Qw,Qa,Qc,Qd],[Qh,Qe,Qk,Qj,Qb,Qa,Qc,QT],[Qh,Qe,Qk,QP,Qb,Qa,Qc,Qd],[Qh,Qe,Qk,Qb,Qa,QE,Qc,Qd],[Qh,Qe,Qk,Qb,Qa,QI,Qc,Qd]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_7_4 : LevelN true c0_T 7 c0_d_7_4 := levelStep_fast (nl := 280) (nx := c0_x_6) (decHints c0_P 1055 [8688252342705865024,5157430590292686968,1455072483964358721,609313271845655263,6526524482864330271,16069723677586829827,16077069718273339858,12786202113391982930,13123239919062360104,12916390998841722625,10583200141843919642,7057289631404998987,10583300979470499103,1598720890414976859,17344922599827223058,4598726077976615965,17895250307088449712,4598726077976615965,13492990242856284288,7124419782806535088,609871070424866302,15472325148082963206,171682725232313100,10096793227538649586,909687474415940272,12696213400243216131,2387192644132417590,4832085533456993567,3526392240473690608,7059259942830049028,18284336367037779231,90592258856288304,2215490924333339359,17331978645592207380,17334234977299061037,1158569132172507437,3310324805165654034,16073876893805502234,11199214420495371505,7758063877305471029,8213337425210897051,2290693877691236287,3323079668712713212,16715289095973776881,15633299285493820917,1021740260489863903,17772012657968409393,4384908305359888234,16112241158484072111,16275794935760223394,11736251084085072661,5476968622383148857,7719287620570763099,3941158998566194224,16082705791709467547,5490217996637655745,5489313067407957851,14042043515539313163,795151441056433350,17654307904746086224,15835464451282938925,16074255464000577301,4120217925039553954,12931398998364947,3310268090506388191,18098047091097859034,11736366270900012785,17699955720121560562,13052239988452715053,12889295733827549180,5971726024400101138,16086685105278607166,12889087709426741362,18420531141748553459,13768599371810573101,17515366645658389235,5971512630133627693,3310485127638011700,9160007041079762826,17379726524990562231,4264329753383605019,13133305333566583519,16126033449791197983,4322051426142256097,16116975360224734705,1526145649454741570,7774332821766693599,18057796196417623738,17556619384323045933,14788962919495461859,4382511567138381731,16074279001181659085,17429739399438790754,12516311690963535389,16127986142713680975,5758747073224587873,5750419553627856660,7124441972389838040,2158749960118591281,4545454597633925078,1399287950918436094,4544998176636115962,18020360021847524606,3817384867997497908,2252608656147297530,1916314563527672287,17672933887072998431,17556529840545521452,8858916101342032193,1375057355660923615,4968002535485805331,11736224468739158321,17532482523079086587,13978999379687603976,16069965671856992319,11487607303832467634,3544109926258843123,17515327772375495391,3310479736912690221,3536155920164254124,14712679650912305473,5545816845399556417,1302135948490478303,13195317266078364075,17414120333615216715,9260560498445723181,3311098861413343967,12336254343316614247,9520248366307880433,17681940392896028528,586295061108524845,11461849648080559919,9765696745024925174,16069271126026674032,16091383552503247922,1382032276307260722,13976392588684893984,13979738397425543938,16100518121625181428,18100775049973945154,4337774926138494852,2242901663499710827,3099252769295589879,112]) c0_cfg c0_l_6 c0_n_6 rfl (by decide +kernel)
def c0_d_7_5 : List (List Nat) := [[Qh,Qe,Qk,Qb,Qa,Qx,Qc,Qd],[Qh,Qe,Qj,Qx,Qc,Qd],[Qh,Qe,Qb,Qm,Jc,Qd],[Qh,Qe,Qb,Qa,KT,Qd],[Kg,Qe,Qb,Qa,Ju,Qd],[Qf,QJ,Qe,QO,Qb,Qm,Qa,Qd],[Qf,QJ,Qe,QO,Qb,Qa,Qc,Qd],[Qf,QJ,Qe,Qj,Qw,Qa,Qc,Qd],[Qf,QJ,Qe,Qj,Qb,Qm,Qa,Qd],[Qf,QJ,Qe,Qj,Qb,Qa,Qc,QT],[Qf,QJ,Qe,QP,Qb,Qa,Qc,Qd],[Qf,QJ,Qe,Qv,Qb,Qm,Qa,Qd],[Qf,QJ,Qe,Qw,Qb,Qm,Qa,Qd],[Qf,QJ,Qe,Qb,Ki,Qm,Qa,Qd],[Qf,QJ,Qe,Qb,Qm,QH,Qa,Qd],[Qf,QJ,Qe,Qb,JA,Qa,Qd],[Qf,QJ,Qe,Qb,Qa,QE,Qc,Qd],[Qf,QJ,Qe,Qb,Qa,QE,Qd],[Qf,QJ,Qe,Qb,Qa,QI,Qc,Qd],[Qf,QJ,Qe,Qb,Qa,Qx,Qc,Qd],[Qf,Jj,Qj,Qb,Ke,Qa,Qc,Qd],[Qf,Kx,Qb,Qa,Qc,Qd],[Qf,ZT,Qb,Qa,Qc,Qd],[Qf,Qg,Qe,Qj,Qx,Qc,Qd],[Qf,Qg,Yf,Qj,Qb,Qa,Qc,Qd],[Qf,Qg,Qq,Qj,Qb,Qa,Qc,Qd],[Qf,Qg,QW,QO,Qb,Qa,Qc,Qd],[Qf,Qg,QW,Qj,Qw,Qa,Qc,Qd],[Qf,Qg,QW,Qj,Qb,Qa,Qc,QT],[Qf,Qg,QW,QP,Qb,Qa,Qc,Qd],[Qf,Qg,QW,Qb,Qa,QE,Qc,Qd],[Qf,Qg,QW,Qb,Qa,QI,Qc,Qd],[Qf,Qg,QW,Qb,Qa,Qx,Qc,Qd],[Qf,Qg,Qk,QO,Qb,Qa,Qc,Qd],[Qf,Qg,Qk,Qj,Qw,Qa,Qc,Qd],[Qf,Qg,Qk,Qj,Qb,Qa,Qc,QT],[Qf,Qg,Qk,QP,Qb,Qa,Qc,Qd],[Qf,Qg,Qk,Qb,Qa,QE,Qc,Qd],[Qf,Qg,Qk,Qb,Qa,QI,Qc,Qd],[Qf,Qg,Qk,Qb,Qa,Qx,Qc,Qd],[Qf,Qg,Qj,Qx,Qc,Qd],[Qf,Qg,Qb,Qm,Jd,Qd],[Qf,Qg,Qb,Qa,KT,Qd],[Qf,Kh,Qb,Qa,Jv,Qd],[Qf,Qe,QK,QO,Qb,Qm,Qa,Qd],[Qf,Qe,QK,QO,Qb,Qa,Qc,Qd],[Qf,Qe,QK,Qj,Qw,Qa,Qc,Qd],[Qf,Qe,QK,Qj,Qb,Qm,Qa,Qd],[Qf,Qe,QK,Qj,Qb,Qa,Qc,QT],[Qf,Qe,QK,QP,Qb,Qa,Qc,Qd],[Qf,Qe,QK,Qv,Qb,Qm,Qa,Qd],[Qf,Qe,QK,Qw,Qb,Qm,Qa,Qd],[Qf,Qe,QK,Qb,Ki,Qm,Qa,Qd],[Qf,Qe,QK,Qb,Qm,QH,Qa,Qd],[Qf,Qe,QK,Qb,JA,Qa,Qd],[Qf,Qe,QK,Qb,Qa,QE,Qc,Qd],[Qf,Qe,QK,Qb,Qa,QE,Qd],[Qf,Qe,QK,Qb,Qa,QI,Qc,Qd],[Qf,Qe,QK,Qb,Qa,Qx,Qc,Qd],[Qf,Qe,K7,Qq,Qb,Qa,Qc,Qd],[Qf,Qe,K8,Qq,Qb,Qa,Qc,Qd],[Qf,Qe,Qq,QO,Qb,Qa,Qc,Qd],[Qf,Qe,Qq,Qj,Qw,Qa,Qc,Qd],[Qf,Qe,Qq,Qj,Qb,Qa,Qc,QT],[Qf,Qe,Qq,Qj,Qb,Qa,Q5,Qd],[Qf,Qe,Qq,Qj,Qb,Qa,QC,Qd],[Qf,Qe,Qq,QP,Qb,Qa,Qc,Qd],[Qf,Qe,Qq,VF,Qb,Qa,Qc,Qd],[Qf,Qe,Qq,Qb,Qa,QE,Qc,Qd],[Qf,Qe,Qq,Qb,Qa,KR,Qc,Qd],[Qf,Qe,Qq,Qb,Qa,QI,Qc,Qd],[Qf,Qe,Qq,Qb,Qa,Qx,Qc,Qd],[Qf,Qe,Jp,Qj,Qb,Qa,Qc,Qd],[Qf,Qe,KS,Qj,Qb,Qa,Qc,Qd],[Qf,Qe,JI,Qj,Qb,Qa,Qc,Qd],[Qf,Qe,Qk,Qj,Qa,Qx,Qc,Qd],[Qf,Qe,Qk,Qj,Qx,Qc,Qd],[Qf,Qe,Qk,Kz,Qb,Qa,Qc,Qd],[Qf,Qe,Qk,Qv,Qa,Qx,Qc,Qd],[Qf,Qe,Qk,Qb,J6,Qa,Qc,Qd],[Qf,Qe,Qk,Qb,J7,Qa,Qc,Qd],[Qf,Qe,Qk,Qb,Qm,QI,Qc,Qd],[Qf,Qe,Qk,Qb,Qm,Qx,Qc,Qd],[Qf,Qe,Qk,Qb,Qa,QE,QC,Qd],[Qf,Qe,Qk,Qb,Qa,J8,Qc,Qd],[Qf,Qe,Qk,Qb,Qa,Kc,Qc,Qd],[Qf,Qe,Qk,Qb,Qa,KA,Qc,Qd],[Qf,Qe,Qj,Qb,VG,Qa,Qc,Qd],[Qf,Qe,Qj,Qb,Yg,Qa,Qc,Qd],[Qf,Qe,Qj,Qb,Yh,Qa,Qc,Qd],[Qf,Qe,Qj,Qb,Yi,Qa,Qc,Qd],[Qf,Qe,Qb,K9,Qa,Qc,Qd],[Qf,Qe,Qb,JN,Qa,Qc,Q5,Qd],[Qf,JK,Qb,Qa,Ju,Qd],[Qf,QW,Qj,Qb,JO,Qa,Qc,Qd],[Qf,Qk,Qj,Qb,JO,Qa,Qc,Qd],[JJ,Qe,Qb,Qa,Jv,Qd],[Qe,Jk,Qj,Qb,Kf,Qa,Qc,Qd],[Qe,QX,Qj,Qb,JP,Qa,Qc,Qd],[Qe,Qk,Qj,Qb,JP,Qa,Qc,Qd],[Qk,Qj,Qb,JN,Qa,Qc,Qd]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_7_5 : LevelN true c0_T 7 c0_d_7_5 := levelStep_fast (nl := 280) (nx := c0_x_6) (decHints c0_P 722 [6111186920226689783,2143444673092187827,5971513638598484208,16100666672825249266,15195082420081875569,1859153709659063313,16084342783426885012,1449949232977088641,3549190499920433887,17735702175274889232,5484813395180265467,16117241725821402881,2102613399085190417,4384871326032253663,16130818474702279700,17993766633369323666,5449077385638109145,5455986908682122427,14352402049213205688,12921182333328652443,5561378669230848841,1965991896787483461,3251594472989056896,13544578834971480560,12922185087329509408,12922026757367904134,15707552553160964934,5218332981454732101,15129595697553453083,17559582237962096386,12924661654928498706,5449080202511330809,3310167786146295872,531951975213691189,12666461043463447007,15957061689883307505,7052496524133041404,5855019462029756941,4702111796792185567,18239311444580503601,72332961316469460,16081048178196941855,15194899414804008465,16082808565090410327,3885938541090340258,16117625679464276703,2159540929945079714,2288758539024723302,13631827211376012794,17411286193479463647,1347384676102152749,8277352515241068228,2160796838729035262,3311713492111585540,8005856081881641035,8408320757163220890,12031888801300459659,16117625542022705887,16069605840042002354,626808695725957025,17390964353324220479,144839779286179719,5184095026311722178,17381946244506267123,1214615035517576749,9430290039308227588,12816985072215993841,16109603638580717300,2086032988077829938,3313228746514975994,13118409283445326340,3548755339978916319,16085452380315709759,13846664697376418594,14784741097636814756,15937662602203377136,5476989507954668736,9275659170613430522,17090584144668197435,13559761991039639344,16347875296929587232,17634750535878524112,10040825885133654061,1377528446600663775,8045733114553310714,13457286610503212970,4736015198447889243,3311301979828290271,822780716475155064,16073547944288595441,18023958487450466690,15396858119527981]) c0_cfg c0_l_6 c0_n_6 rfl (by decide +kernel)
def c0_d_7 : List (List Nat) := (((((c0_d_7_0 ++ c0_d_7_1) ++ c0_d_7_2) ++ c0_d_7_3) ++ c0_d_7_4) ++ c0_d_7_5)
theorem c0_l_7 : LevelN true c0_T 7 c0_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append c0_l_7_0 c0_l_7_1) c0_l_7_2) c0_l_7_3) c0_l_7_4) c0_l_7_5)
def c0_x_7 := toC16 c0_d_7
set_option maxRecDepth 32768 in
theorem c0_n_7 : 901 = c0_d_7.length := by decide +kernel
def c0_d_8_0 : List (List Nat) := [[Kj,Qr,Qf,Qe,Qb,Qa,Qc],[Kj,Qf,Qe,Qb,Qa,Ju,Qd],[Kk,Qr,Qf,Qe,Qb,Qa,Qc],[Kk,Qf,Qe,Qb,Qa,Jv,Qd],[JC,Qi,Qk,Qb,Qa,Qc,Qd],[QF,KY,Qf,Qe,Qb,Qc,Qd],[QF,Qp,Qs,Qf,Qe,Qb,Qa,Qc,Qd],[QF,Qp,Qt,Qf,Qe,Qb,Qa,Qc,Qd],[QF,Qp,Qi,Qf,Qe,Qb,Qa,Qc,Qd],[QF,Qp,Qf,Qe,Qk,Qb,Qa,Qc,Qd],[QF,Ql,Qs,Qf,Qe,Qb,Qa,Qd],[QF,Ql,Qt,Qf,Qe,Qb,Qa,Qd],[QF,Ql,Qi,Qf,Qe,Qb,Qa,Qd],[QF,Ql,Qf,Qe,Qk,Qb,Qa,Qd],[QF,Qu,Qf,Qe,Qb,Qa,Qd],[QF,Qr,Qf,Qe,Qb,Qa,Qc],[QF,Qs,Qf,Qe,Qj,Qb,Qa,Qc,Qd],[QF,JS,Qf,Qe,Qb,Qa,Qd],[QF,Qt,Qf,Qe,Qj,Qb,Qa,Qc,Qd],[QF,JT,Qf,Qe,Qb,Qa,Qd],[QF,Qi,Qf,Qe,Qj,Qb,Qa,Qc,Qd],[QF,Qi,Qk,Qb,Qa,Qc,Qd],[QF,Qf,JJ,Qe,Qb,Qa,Qd],[QF,Qf,QJ,Qe,Qb,Qa,Qd],[QF,Qf,Qe,JK,Qb,Qa,Qd],[QF,Qf,Qe,QK,Qb,Qa,Qd],[QF,Qf,Qe,Ja,Qb,Qc,Qd],[QF,Qf,Qe,Qk,Qj,Qb,Qa,Qc,Qd],[JD,Qi,Qk,Qb,Qa,Qc,Qd],[J2,Qf,Qe,Qb,Qa,Qc,Qd],[ZU,Qf,Qg,Qb,Qa,Qc,Qd],[Yt,Qf,VL,Qb,Qa,Qc,Qd],[ZV,Je,Qf,Qe,Qb,Qa,Qc,Qd],[ZW,Qf,Qe,Qb,Qa,Qc,Qd],[ZX,Qh,Qe,Qb,Qa,Qc,Qd],[Yu,VM,Qe,Qb,Qa,Qc,Qd],[ZY,Je,Qf,Qe,Qb,Qa,Qc,Qd],[ZZ,Qf,Qe,Qb,Qa,Qc,Qd],[Z0,Qo,Qe,Qb,Qa,Qc,Qd],[VN,Qf,VL,Qe,Qb,Qa,Qc,Qd],[VN,Yv,Qe,Qb,Qa,Qc,Qd],[Z1,Je,Qf,Qe,Qb,Qa,Qc,Qd],[QU,Qr,Qf,Qe,Qb,Qa,Qc],[QU,Qn,QS,Qb,Qa,Qc,Qd],[QU,Qn,Qo,Qb,Qa,Qc,Qd],[QU,JS,Qf,Qe,Qb,Qa,Qc,Qd],[QU,QS,Qg,Qb,Qa,Qc,Qd],[QU,Qo,Qg,Qb,Qa,Qc,Qd],[QU,Jg,Qe,Qb,Qa,Qc,Qd],[QU,Qf,VO,Qb,Qa,Qc,Qd],[QU,Qf,Kr,Qb,Qa,Qc,Qd],[QU,Qf,VP,Qb,Qa,Qc,Qd],[QU,Qf,Kh,Qb,Qa,Qc,Qd],[QU,Qf,Qe,QZ,Qa,Qc,Qd],[QU,Qf,Qe,Qb,Qa,Qc,JB],[QU,JJ,Qe,Qb,Qa,Qc,Qd],[VQ,Yw,Qe,Qb,Qa,Qc,Qd],[VQ,Qf,VR,Qe,Qb,Qa,Qc,Qd],[Z2,Qf,Qe,Qb,Qa,Qc,Qd],[Z3,Qf,Qe,Qb,Qa,Qc,Qd],[Z4,Qf,Qe,Qb,Qa,Qc,Qd],[Z5,Qf,Qe,Qb,Qa,Qc,Qd],[Z6,Qf,Qe,Qb,Qa,Qc,Qd],[Z7,Qn,Qf,Qb,Qa,Qc,Qd],[VS,VM,Qf,Qe,Qb,Qa,Qc,Qd],[VS,Qf,Yx,Qb,Qa,Qc,Qd],[Z8,Je,Qf,Qe,Qb,Qa,Qc,Qd],[QV,Qr,Qf,Qe,Qb,Qa,Qc],[QV,QR,Qo,Qb,Qa,Qc,Qd],[QV,QR,Qh,Qb,Qa,Qc,Qd],[QV,Qn,Qo,Qb,Qa,Qc,Qd],[QV,Qn,Qh,Qb,Qa,Qc,Qd],[QV,JT,Qf,Qe,Qb,Qa,Qc,Qd],[QV,VT,Qe,Qb,Qa,Qc,Qd],[QV,Kq,Qe,Qb,Qa,Qc,Qd],[QV,VU,Qe,Qb,Qa,Qc,Qd],[QV,Kg,Qe,Qb,Qa,Qc,Qd],[QV,Qf,Jh,Qb,Qa,Qc,Qd],[QV,Qf,Qe,QZ,Qa,Qc,Qd],[QV,Qf,Qe,Qb,Qa,Qc,JB],[QV,Qf,JK,Qb,Qa,Qc,Qd],[Z9,Qf,Qe,Qb,Qa,Qc,Qd],[VV,Yy,Qf,Qb,Qa,Qc,Qd],[VV,VW,Qf,Qe,Qb,Qa,Qc,Qd],[Xa,Qf,Qe,Qb,Qa,Qc,Qd],[Xb,Qf,Qe,Qb,Qa,Qc,Qd],[Xc,Qf,Qe,Qb,Qa,Qc,Qd],[Xd,Qf,Qe,Qb,Qa,Qc,Qd],[JW,Qf,Qe,Qq,Qb,Qa,Qc,Qd],[JW,Qf,Qe,Qb,Qa,Qc,Qd],[Xe,Qf,Qg,Qb,Qa,Qc,Qd],[Xf,Qh,Qe,Qb,Qa,Qc,Qd],[KY,Qh,Qe,Qb,Qa,Qc,Qd],[KY,Qf,Qg,Qb,Qa,Qc,Qd],[KY,Qf,Qe,Qb,Qc,QC,Qd],[KW,Qf,Qe,Qb,Qa,Qc,Qd],[Xg,Qf,Qe,Qb,Qa,Qc,Qd],[QL,Ql,Qs,Qf,Qe,Qb,Qa,Qc,Qd],[QL,Ql,Qt,Qf,Qe,Qb,Qa,Qc,Qd],[QL,Ql,Qi,Qf,Qe,Qb,Qa,Qc,Qd],[QL,Ql,Qf,Qe,Qk,Qb,Qa,Qc,Qd],[QL,Qs,Qf,Qe,Qb,Qa,Qc,Qd],[QL,Qn,Qf,Qe,Qb,Qa,Qc,Qd],[QL,Qn,Qf,Qb,Qa,Qc,Qd],[QL,Qt,Qf,Qe,Qb,Qa,Qc,Qd],[QL,Qo,Qf,Qe,Qb,Qa,Qc,Qd],[QL,Qo,Qe,Qb,Qa,Qc,Qd],[QL,Qi,Qf,Qe,Qb,Qa,Qc,Qd],[QL,Qh,Qf,Qe,Qb,Qa,Qc,Qd],[QL,Qh,Qe,Qb,Qa,Qc,Qd],[QL,Qf,Qg,Qe,Qb,Qa,Qc,Qd],[QL,Qf,Qg,Qb,Qa,Qc,Qd],[QL,Qf,Qe,Qk,Qb,Qa,Qc,Qd],[Qp,Ql,Qs,Qf,Qe,Qb,Qa,Qc,Qd],[Qp,Ql,Qt,Qf,Qe,Qb,Qa,Qc,Qd],[Qp,Ql,Qi,Qf,Qe,Qb,Qa,Qc,Qd],[Qp,Ql,Qf,Qe,Qk,Qb,Qa,Qc,Qd],[Qp,QA,Qf,Qe,Qa,Qc,Qd],[Qp,Qu,Qf,Qe,Qa,Qc,Qd],[Qp,Qs,Qo,Qe,Qb,Qa,Qc,Qd],[Qp,Qs,Qf,Qg,Qb,Qa,Qc,Qd],[Qp,Qs,Qf,Qe,Qj,Qa,Qc,Qd],[Qp,Qs,Qf,Qe,Qv,Qa,Qc,Qd],[Qp,Qs,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[Qp,Qs,Qf,Qe,Qb,Qa,QE,Qc,Qd],[Qp,Qs,Qf,Qe,Qb,Qa,Qc,Jy,Qd],[Qp,Qs,Qf,Qe,Qb,Qa,Qc,QC,Qd],[Qp,Q3,Qf,Qg,Qb,Qa,Qc,Qd],[Qp,Qn,Qt,Qf,Qb,Qa,Qc,Qd],[Qp,Qn,Qo,Qf,Qb,Qa,Qc,Qd],[Qp,Qn,Qo,Qe,Qb,Qa,Qc,Qd],[Qp,Qn,Qo,Qb,Qa,Qc,Qd],[Qp,Qn,Qi,Qf,Qb,Qa,Qc,Qd],[Qp,Qn,Jm,Qf,Qb,Qa,Qc,Qd],[Qp,Qn,Qh,Qf,Qb,Qa,Qc,Qd],[Qp,Qn,Qh,Qe,Qb,Qa,Qc,Qd],[Qp,Qn,Qh,Qb,Qa,Qc,Qd],[Qp,Qn,Qf,Jj,Qb,Qa,Qc,Qd],[Qp,Qn,Qf,Qg,Qb,Qa,Qc,Qd],[Qp,Qn,Qf,Qg,Qb,Qa,Qd],[Qp,Qn,Qf,Qe,Qj,Qa,Qc,Qd],[Qp,Qn,Qf,Qe,Qv,Qa,Qc,Qd],[Qp,Qn,Qf,Qj,Qa,Qc,Qd],[Qp,Qn,Qf,Qv,Qa,Qc,Qd],[Qp,Xh,Qf,Qb,Qa,Qc,Qd],[Qp,Vg,Qf,Qb,Qa,Qc,Qd],[Qp,Vh,Qf,Qb,Qa,Qc,Qd],[Qp,Qt,Qh,Qe,Qb,Qa,Qc,Qd],[Qp,Qt,Qf,Qe,Qj,Qa,Qc,Qd],[Qp,Qt,Qf,Qe,Qv,Qa,Qc,Qd],[Qp,Qt,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[Qp,Qt,Qf,Qe,Qb,Qa,QE,Qc,Qd],[Qp,Qt,Qf,Qe,Qb,Qa,Qc,Jy,Qd],[Qp,Qt,Qf,Qe,Qb,Qa,Qc,QC,Qd],[Qp,Q4,Qh,Qe,Qb,Qa,Qc,Qd],[Qp,Qo,Qi,Qe,Qb,Qa,Qc,Qd],[Qp,Qo,Jn,Qe,Qb,Qa,Qc,Qd],[Qp,Qo,Qh,Qe,Qb,Qa,Qc,Qd],[Qp,Qo,Qh,Qe,Qb,Qa,Qd],[Qp,Qo,Qf,Qg,Qb,Qa,Qc,Qd]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_8_0 : LevelN true c0_T 8 c0_d_8_0 := levelStep_fast (nl := 901) (nx := c0_x_7) (decHints c0_P 1838 [18145282440699232429,9230999076033572157,14717190801145978672,506589469226310845,17434575434529329415,5619019947491408717,17298573417395576732,161866550137128461,4408810669589185516,908895907882725904,17825005448998277663,15201287148061601859,6048984248756592387,2280279319847439517,1161969325934718885,4703217875425063647,18289927014547784370,18190847311597355490,2317982726041369901,1089358726447446001,17375170911770173210,8059456034716721207,3484518640770828272,3511749940760212447,2159990454202987487,9221387895492874401,4405638982150077366,1932570923663794399,2387384530983929844,1004816462028434603,17608815448849384284,12374539660368568167,16069930947416702875,1656637547278767889,2040376531195597151,886629744327701727,18430100856826348767,6980359456294129446,13914733481937676304,8391891733878338587,14199269843775803615,18307659894862465473,16981785712226332967,18038036150351690928,14479355656310877965,6320139017531093250,14186264394217508337,729336987007324951,16788242792852393901,221239356912844864,72342380501802050,1351396771437039090,17488607654525939760,131975618757592256,15003477193529689106,4787399306485632779,5616006654187290688,1118264350495277508,2517585254985327839,4629736152277470704,17303656877057392704,17439068072379175261,3886750120882998605,2324495258148752882,341152087585878088,13551211364348997380,1081357522839835378,1369448329563283522,3472483605466320912,4962808949452889936,5801350449266482953,105329773792657697,4787771564403835122,72340172838076784,265746346358025985,18396626139004076289,104312800351116784,4617349743286022657,10164642861928623890,13551050909516103937,16080805126745367026,2001479624137060833,17315513870609211871,9294027614813941926,434324720613978208,16018723815341024479,12718310577165305607,18150033396467979075,15835600640922070954,10583214079758875656,17568629145767325169,2357966447760912925,2021872269719781152,4548671332773569247,14925216275048035805,2160148865009593845,4764232090890309630,729766424129400058,16125971274649747119,11696444099542394145,396221517881437067,2160074293628469002,16077131440915636095,13309050719693288993,8045877559210586633,2157259544797493430,17323951088413934178,16713011072634437405,17428889844620329474,12979901193024077580,12828985898815032569,17775710888828968710,2440671762340101917,10018743815449391140,3350406201521696619,11020592921750544416,176236252589778928,914031685752370866,11177969597707913738,18053760958095815327,4588780591241093107,18047885991579986101,17586676367891759690,9006142887112476973,14959604191539884352,2446307418701565704,17375184915112103773,833066009282796589,11526945731113582095,17302878159211867635,13884618403525275527,279009808675356478,17419710894218937282,5849598515045227642,14074646371790158287,1085016062155332862,17659422679074471616,11676262854290497436,1359836358992698352,17434509239201505189,12777520327393980733,3313067325941312422,17439003523802931120,725803702081627437,15137688097786244594,14897973835162723315,16162842990798417603,12593136308100853839,9652018156448120607,5724442299905997903,414897160782761814,17352030027146916076,12623804715109207941,13849364837465937919,864602277444059856,13763211619069002242,1062918507256098850,3310200711096832735,6860318191470690241,203556282247208729,16225894134479782610,17412591751481312012,15132309934244606541,157062018546844418,17459875634117083660,54081399275139084,18009908255625601548,147495481688981696,6624808603791393010,16082955560671036095,14054868271855769585,2512764697841811968,1141647121007968771,15039206655961390848,17360351750160976946,14249501324526731565,17538696586183364288,15204366941593924352,484341676974251778,8786699872801386651,3310316179288622594,7877409209724959457,8786788052638031776,2512782290145251074,13860992260828749568,12708070756141763029,18072771779113898180,12461674930809729382,15042039251323390978,11505841777656265209,3310298698282119638,12653860831821990756,3394887367345910527,3310298698282111443,17347755312735226740,202766522789117997,1338293869850406386,2104009891367559307,205550258598386964,17384126503261629452,13889151265641846093,18010123192516072910,7268556429411323660,13848092819131299062,11523598744701110736,17046738109822726351,17419674815927549635,4332529034657519181,14637507626556189744,2085693551825382462,13979806148081054943,15145038348621366019,18338419641340141600,1125632302853779456,928354985967534908,14108036993820601328,68651249285644494,6856994522211851523,16070548550664192526,1063109045643037812,4072159]) c0_cfg c0_l_7 c0_n_7 rfl (by decide +kernel)
def c0_d_8_1 : List (List Nat) := [[Qp,Qo,Qf,Qe,Qj,Qa,Qc,Qd],[Qp,Qo,Qf,Qe,Qv,Qa,Qc,Qd],[Qp,Qo,Qg,Qe,Qb,Qa,Qc,Qd],[Qp,Qo,Qg,Qb,Qa,Qc,Qd],[Qp,Qo,Qe,Jk,Qb,Qa,Qc,Qd],[Qp,Qo,Qe,Qj,Qa,Qc,Qd],[Qp,Qo,Qe,Qv,Qa,Qc,Qd],[Qp,Xi,Qe,Qb,Qa,Qc,Qd],[Qp,Vi,Qe,Qb,Qa,Qc,Qd],[Qp,Vj,Qe,Qb,Qa,Qc,Qd],[Qp,QD,Qf,Qe,Qb,Qa,Qc,Qd],[Qp,Qi,Qf,Qe,Qj,Qa,Qc,Qd],[Qp,Qi,Qf,Qe,Qv,Qa,Qc,Qd],[Qp,Qi,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[Qp,Qi,Qf,Qe,Qb,Qa,QE,Qc,Qd],[Qp,Qi,Qf,Qe,Qb,Qa,Qc,Jy,Qd],[Qp,Qi,Qf,Qe,Qb,Qa,Qc,QC,Qd],[Qp,Qi,Qk,Qb,Qa,Qc,Qd],[Qp,Qh,Qf,Qg,Qe,Qb,Qa,Qc,Qd],[Qp,Qh,Qf,Qg,Qb,Qa,Qc,Qd],[Qp,Qh,Qf,Qe,Qj,Qa,Qc,Qd],[Qp,Qh,Qf,Qe,Qv,Qa,Qc,Qd],[Qp,Qh,Qg,Qe,Qb,Qa,Qc,Qd],[Qp,Qh,Qg,Qb,Qa,Qc,Qd],[Qp,Qh,Qe,QX,Qb,Qa,Qc,Qd],[Qp,Qh,Qe,Qk,Qb,Qa,Qc,Qd],[Qp,Qh,Qe,Qj,Qa,Qc,Qd],[Qp,Qh,Qe,Qv,Qa,Qc,Qd],[Qp,Xj,Qe,Qb,Qa,Qc,Qd],[Qp,Kq,Qe,Qb,Qa,Qc,Qd],[Qp,Vk,Qe,Qb,Qa,Qc,Qd],[Qp,Vl,Qe,Qb,Qa,Qc,Qd],[Qp,Kg,Qe,Qb,Qa,Qc,Qd],[Qp,Qf,QJ,Qe,Qb,Qa,Qc,Qd],[Qp,Qf,Qg,Qe,Qj,Qa,Qc,Qd],[Qp,Qf,Qg,Qe,Qv,Qa,Qc,Qd],[Qp,Qf,Qg,QW,Qb,Qa,Qc,Qd],[Qp,Qf,Qg,Qk,Qb,Qa,Qc,Qd],[Qp,Qf,Qg,Qj,Qa,Qc,Qd],[Qp,Qf,Qg,Qv,Qa,Qc,Qd],[Qp,Qf,Xk,Qb,Qa,Qc,Qd],[Qp,Qf,Kr,Qb,Qa,Qc,Qd],[Qp,Qf,Vm,Qb,Qa,Qc,Qd],[Qp,Qf,Vn,Qb,Qa,Qc,Qd],[Qp,Qf,Kh,Qb,Qa,Qc,Qd],[Qp,Qf,Qe,QK,Qb,Qa,Qc,Qd],[Qp,Qf,Qe,Qq,Qb,Qa,Qc,Qd],[Qp,Qf,Qe,Qk,Qj,Qa,Qc,Qd],[Qp,Qf,Qe,Qk,Qv,Qa,Qc,Qd],[Qp,Qf,Qe,Qk,Qb,Qm,Qa,Qc,Qd],[Qp,Qf,Qe,Qk,Qb,Qa,QE,Qc,Qd],[Qp,Qf,Qe,Qk,Qb,Qa,Qc,Jy,Qd],[Qp,Qf,Qe,Qk,Qb,Qa,Qc,QC,Qd],[Qp,Qf,Vo,Qb,Qa,Qc,Qd],[Qp,Qf,Vp,Qb,Qa,Qc,Qd],[Qp,Vq,Qe,Qb,Qa,Qc,Qd],[Qp,Vr,Qe,Qb,Qa,Qc,Qd],[Xl,Qf,Qe,Qb,Qa,Qc,Qd],[Xm,Qf,Qe,Qb,Qa,Qc,Qd],[QN,Qs,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[QN,Qs,Qf,Qe,Qb,Qa,Qc,Qd],[QN,Qn,Qf,Qe,Qb,Qa,Qc,Qd],[QN,Qn,Qf,Qb,Qa,Qc,Qd],[QN,Qt,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[QN,Qt,Qf,Qe,Qb,Qa,Qc,Qd],[QN,Qo,Qf,Qe,Qb,Qa,Qc,Qd],[QN,Qo,Qe,Qb,Qa,Qc,Qd],[QN,Qi,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[QN,Qi,Qf,Qe,Qb,Qa,Qc,Qd],[QN,Qh,Qf,Qe,Qb,Qa,Qc,Qd],[QN,Qh,Qe,Qb,Qa,Qc,Qd],[QN,Qf,Qg,Qe,Qb,Qa,Qc,Qd],[QN,Qf,Qg,Qb,Qa,Qc,Qd],[QN,Qf,Qe,Qk,Qb,Qm,Qa,Qc,Qd],[QN,Qf,Qe,Qk,Qb,Qa,Qc,Qd],[J9,Ql,Qs,Qf,Qe,Qb,Qa,Qc,Qd],[J9,Ql,Qt,Qf,Qe,Qb,Qa,Qc,Qd],[J9,Ql,Qi,Qf,Qe,Qb,Qa,Qc,Qd],[J9,Ql,Qf,Qe,Qk,Qb,Qa,Qc,Qd],[Ql,QG,Qs,Qf,Qe,Qb,Qa,Qc,Qd],[Ql,QG,Qt,Qf,Qe,Qb,Qa,Qc,Qd],[Ql,QG,Qi,Qf,Qe,Qb,Qa,Qc,Qd],[Ql,QG,Qf,Qe,Qk,Qb,Qa,Qc,Qd],[Ql,Ji,Qf,Qe,Qb,Qa,Qd],[Ql,QQ,Qf,Qe,Qb,Qc,Qd],[Ql,QA,Qf,Qe,Qb,Qc,Qd],[Ql,Qr,Qf,Qe,Qb,Qa,Qc],[Ql,Qs,Qo,Qe,Qb,Qa,Qc,Qd],[Ql,Qs,Qf,Qg,Qb,Qa,Qc,Qd],[Ql,Qs,Qf,Qe,Qj,Qb,Qa,Qc,Qd],[Ql,Qs,Qf,Qe,QP,Qb,Qa,Qc,Qd],[Ql,Qs,Qf,Qe,Qv,Qb,Qa,Qc,Qd],[Ql,Qs,Qf,Qe,Qw,Qb,Qa,Qc,Qd],[Ql,Qs,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[Ql,Qs,Qf,Qe,Qb,Qm,Qa,Qd],[Ql,Qs,Qf,Qe,Qb,QH,Qa,Qc,Qd],[Ql,Qs,Qf,Qe,Qb,Qa,Ka,Qc,Qd],[Ql,Q3,Qf,Qg,Qb,Qa,Qc,Qd],[Ql,Jq,Qf,Qg,Qb,Qc,Qd],[Ql,Jq,Qf,Qe,Qb,Qc,Qd],[Ql,Qn,Qt,Qf,Qb,Qa,Qc,Qd],[Ql,Qn,Qi,Qf,Qb,Qa,Qc,Qd],[Ql,Qn,Jm,Qf,Qb,Qa,Qc,Qd],[Ql,Qn,Qf,Jj,Qb,Qa,Qc,Qd],[Ql,Qn,Qf,Jh,Qb,Qc,Qd],[Ql,Qn,Qf,Qg,Qb,Qa,Qd],[Ql,Qn,Qf,Qe,Qb,Qm,Qa,Qd],[Ql,Qn,Qf,Qb,Qm,Qa,Qd],[Ql,Qn,Qf,Qb,Jc,Qc,Qd],[Ql,Qt,Qh,Qe,Qb,Qa,Qc,Qd],[Ql,Qt,Qf,Qe,Qj,Qb,Qa,Qc,Qd],[Ql,Qt,Qf,Qe,QP,Qb,Qa,Qc,Qd],[Ql,Qt,Qf,Qe,Qv,Qb,Qa,Qc,Qd],[Ql,Qt,Qf,Qe,Qw,Qb,Qa,Qc,Qd],[Ql,Qt,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[Ql,Qt,Qf,Qe,Qb,Qm,Qa,Qd],[Ql,Qt,Qf,Qe,Qb,QH,Qa,Qc,Qd],[Ql,Qt,Qf,Qe,Qb,Qa,Ka,Qc,Qd],[Ql,Q4,Qh,Qe,Qb,Qa,Qc,Qd],[Ql,Jr,Qh,Qe,Qb,Qc,Qd],[Ql,Jr,Qf,Qe,Qb,Qc,Qd],[Ql,Qo,Qi,Qe,Qb,Qa,Qc,Qd],[Ql,Qo,Jn,Qe,Qb,Qa,Qc,Qd],[Ql,Qo,Jg,Qe,Qb,Qc,Qd],[Ql,Qo,Qh,Qe,Qb,Qa,Qd],[Ql,Qo,Qf,Qe,Qb,Qm,Qa,Qd],[Ql,Qo,Qe,Jk,Qb,Qa,Qc,Qd],[Ql,Qo,Qe,Qb,Qm,Qa,Qd],[Ql,Qo,Qe,Qb,Jd,Qc,Qd],[Ql,QD,Qf,Qe,Qb,Qa,Qc,Qd],[Ql,Qi,Qf,Qe,Qj,Qb,Qa,Qc,Qd],[Ql,Qi,Qf,Qe,QP,Qb,Qa,Qc,Qd],[Ql,Qi,Qf,Qe,Qv,Qb,Qa,Qc,Qd],[Ql,Qi,Qf,Qe,Qw,Qb,Qa,Qc,Qd],[Ql,Qi,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[Ql,Qi,Qf,Qe,Qb,Qm,Qa,Qd],[Ql,Qi,Qf,Qe,Qb,QH,Qa,Qc,Qd],[Ql,Qi,Qf,Qe,Qb,Qa,Ka,Qc,Qd],[Ql,Qi,Qk,Qb,Qa,Qc,Qd],[Ql,Jg,Qf,Qe,Qb,Qc,Qd],[Ql,Qh,Qf,Qg,Qe,Qb,Qa,Qd],[Ql,Qh,Qf,Qg,Qb,Qa,Qd],[Ql,Qh,Qf,Qe,Qb,Qm,Qa,Qd],[Ql,Qh,Qg,Qe,Qb,Qa,Qd],[Ql,Qh,Qg,Qb,Qa,Qd],[Ql,Qh,Qe,QX,Qb,Qa,Qc,Qd],[Ql,Qh,Qe,Qk,Qb,Qa,Qc,Qd],[Ql,Qh,Qe,Qb,Qm,Qa,Qd],[Ql,Qh,Qe,Qb,Js,Qc,Qd],[Ql,Qf,QJ,Qe,Qb,Qa,Qc,Qd],[Ql,Qf,Jh,Qe,Qb,Qc,Qd],[Ql,Qf,Qg,Qe,Qb,Qm,Qa,Qd],[Ql,Qf,Qg,QW,Qb,Qa,Qc,Qd],[Ql,Qf,Qg,Qk,Qb,Qa,Qc,Qd],[Ql,Qf,Qg,Qb,Qm,Qa,Qd],[Ql,Qf,Qg,Qb,Jt,Qc,Qd],[Ql,Qf,Qe,QK,Qb,Qa,Qc,Qd],[Ql,Qf,Qe,Qq,Qb,Qa,Qc,Qd],[Ql,Qf,Qe,Qq,Qb,Qa,Qd],[Ql,Qf,Qe,Qk,Qj,Qb,Qa,Qc,Qd]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_8_1 : LevelN true c0_T 8 c0_d_8_1 := levelStep_fast (nl := 901) (nx := c0_x_7) (decHints c0_P 2357 [11686260950611692336,432953527770398603,10066158627737680523,17006415091245713327,13848828374575768066,1089922512731692814,18312444289344659200,17515393948006007085,161778582669881818,158434210379665090,874506551131943037,2534955600093127311,11322904706072519391,11322904679731808720,1269789892386820688,7719230043279758559,3665704504534445555,12828985895021653491,17777888776760254214,9177494865860862509,2349589372035095832,9452486531516067947,9214696863186476907,2322755633753883391,12765779711449707231,2724729853775311366,4373890184926682393,15140522311106256108,4332617860847914481,17714292049671544624,11592511164425976865,3310604992035947231,6646254423184301987,18042315065775021884,3665792855040909179,15200696518165343737,17039448872295584499,18010961297073253724,58212130061566687,10084353724197330690,16370016606249589596,13838684441946099615,4912854041628485298,432953527770686175,17672933540742412907,11457722698701516905,16139196009174278191,13838452039903215410,18113231548657811200,6628774042971132717,4818606144106840076,3595243666704140018,933140072768486453,865046129178478320,3312519727111209200,16078064026520652852,4099646852565890114,13853880855170923573,13840738066855874304,16122029334125874944,10314419584137692482,3312028094052863745,865754077179600692,15258261648893019074,270281973098888194,16072248735480136204,11830378989829682754,13784949964080950769,14326172313307890515,11178231087976155888,4818582179109866541,10046154211772870135,11552065089248926571,7749405257376592032,11574357892526170011,14045617559623052784,16074085490864873262,4481890784650803205,17319872138501877996,15289150568420732928,4818611643007484140,3836791863225863422,3228805781161765933,16068859987837580736,12753085024703413826,17304974951509667321,581773404281614336,17006384035381191391,15004871166977180370,202711662054933209,12672278054212027116,2728958370647453182,14107489288256118257,16082920367333494734,1526154916865094160,2159859326350676703,17550354428519322142,11328028770097922006,11318722331464097628,17924146798318928607,1215745412191311149,16101826609249056178,10050902469291735122,18083076491996054239,18037473105080918061,3665834102635864474,4608358871884232888,4177780444533797551,2347270383882798367,3665825819698470816,4585261727435326106,9437676663831997941,17375183333860397791,14714069128524583773,3312488643696119491,2523071718639139509,707237777066963036,17006649974739475747,2319109575051903698,17570861170809860831,7720278408939832093,17778640432456049162,17569175109978015021,11678711176009621539,16113988176811420555,2314889116024180562,16069233655992416800,7124448466761106274,3683365976469139935,700506828507922331,7124598611318343858,17425341705497458868,2846894118127280179,10044766529507670667,144864988619363039,11459866194186121730,7124448522327245306,224605853179966939,699944978334629787,7124596454976325298,17321652975347562172,2319880482826706243,7749298280087388336,11459603067310072543,18258401490506883114,2157259580532348461,3312879905363067459,7124424173812899623,17398214167837548579,17662872780153087277,4587115505350915629,17743993390775868927,7124566818814593875,2316327900329205678,4703235364828312287,12190665028711449311,3546200835733000980,14712680866683187935,17830559508958745104,9430327969977800098,12190665050148525151,11736130006632232885,2158672284887150694,9740719482968785283,2314885531555164895,18046732772109480671,16089160192677099309,3312259945917706626,2314964755070246792,16125189024055762976,17534470568771713410,1165061041461251901,351066019370730207,1499983114661977874,7850542771459791967,2242828452408595472,2592406611905803231,1550046521006759997,2734771093191544307,16080434470835270111,3394859055221838210,92885105392496117,17667363155626438898,11480502703852008009,4702113433498239300,1591142605367926593,11742239937968444127,16087493632272221681,16083901368437580946,16086905309345291796,7083585614255289746,13398525736018360817,16076202361028025359,17374934786450446226,5616972926886902061,16073394488825737619,15281925184900356242,5616185676719394772,3108650121885439731,3410052858805157136,16089667804615168766,10583258970793715090,8282137444904152568,13767878853516006416,14695625954923916076,9430278221000026800,1444598975120409098,15848202398514852884,16037218552302174943,15649429542835183441,3312084105008677599,3313859738470236123,2174993360760209753,7062210132739751471,1446803456770695920,16133294158060459027,2304506188542186852,3310463685752102683,4319478829229937401,12835171676603573471,2157717836244390402,18093824966147306447,12800038359388001695,17299470621567362095,18115858002462498791,4623825867308512671,950786505241989634,15577386164132114946,17399742870091546882,155987663138204205,117901912518307682,13902845155536536066,17627897175266505119,13902941769780359602,11736134136683441649,13902767021512863219,147355307589426945,152013036995805938,145755931806638815,17916128464519537375,18054695945491544109,17301720855548878082,16112241192843806432,3311925775334241154,2157403301563584330,5976649371781668819,3388431092178301407,17388770834295769589,13902947618488517056,2161640769446675649,18276415725000384510,17996862257819142989,18090172121556936493,16116744792786001677,16120903489704295330,4968026939245665954,12889082167240291279,4702111238791310834,12889044431677625553,2499782231789127159,4622946307588374571,18185302610824524130,7062403728969521965,17667410369985129248,16092190509173432137,8239883144334671026,18064746341573338527,12827834786231017305,2317987798673461266,5616554435092017670,11478318637239136349,10583222398054740485,3310879297675927663,206920533516813897,1214761195637366577,12334779948316668639,2387190384430021135,15903018527915718511,3310430164750622480,17726734154956672939,1161964901773795154,16091283072004158448,14822154604730331906,13695177220160598523,1302344232643400722,16092203897756975618,2314936532463320369,16083092183929913632,12889055704196781829,18018879216682185221,3796289436531161901,12889039147571742175,18018879216682185223,12889252784192487948,17301424601124384255,4516847478470819860,17354086534312826335,14934291223400468898,2028272636659511217,12889049313139617935,17315754724869341114,4746631476844506080,17454876785529587952,3310528553468157832,13415648106754793335,5614631877780123121,4336387016212267743,4746596292474567442,3310218152466397936,18347432543892926876,16071145783403072045,859764229314]) c0_cfg c0_l_7 c0_n_7 rfl (by decide +kernel)
def c0_d_8_2 : List (List Nat) := [[Ql,Qf,Qe,Qk,QP,Qb,Qa,Qc,Qd],[Ql,Qf,Qe,Qk,Qv,Qb,Qa,Qc,Qd],[Ql,Qf,Qe,Qk,Qw,Qb,Qa,Qc,Qd],[Ql,Qf,Qe,Qk,Qb,Qm,Qa,Qc,Qd],[Ql,Qf,Qe,Qk,Qb,Qm,Qa,Qd],[Ql,Qf,Qe,Qk,Qb,QH,Qa,Qc,Qd],[Ql,Qf,Qe,Qk,Qb,Qa,Ka,Qc,Qd],[Ql,Qf,Qe,Qb,Qm,Qa,Qd],[Ql,Qf,Qe,Qb,JA,Qa,Qd],[Ql,Qf,Qe,Qb,Qa,QE,Qd],[Ql,Qf,Qe,Qb,Qa,Ju,Qd],[Ql,Qf,Qe,Qb,Qa,Jv,Qd],[Ql,Qf,Qe,Qb,Qa,JL,Qd],[Ql,Qf,Qe,Qb,Qa,JM,Qd],[Ql,Qf,Qe,Qb,Jc,Qc,Qd],[Ql,Qf,Qe,Qb,Jd,Qc,Qd],[Ql,Qf,Qe,Qb,Js,Qc,Qd],[Ql,Qf,Qe,Qb,Jt,Qc,Qd],[Ql,Qf,Qe,Qb,QI,Qc,Qd],[Ql,Qf,Qe,Qb,Qx,Qc,Qd],[Je,Qs,Qf,Qe,Qb,Qa,Qc,Qd],[Je,Qt,Qf,Qe,Qb,Qa,Qc,Qd],[Je,Qi,Qf,Qe,Qb,Qa,Qc,Qd],[Je,Qf,Qe,Qk,Qb,Qa,Qc,Qd],[Je,Qf,Qe,Qb,Qm,Qa,Qd],[QG,Qs,Qf,Qg,Qb,Qa,Qc,Qd],[QG,Qs,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[QG,Q3,Qf,Qg,Qb,Qa,Qc,Qd],[QG,Qn,Qf,Jh,Qb,Qc,Qd],[QG,Qn,Qf,Qg,Qb,Qa,Qd],[QG,Qn,Qf,Qb,Jc,Qc,Qd],[QG,Qt,Qh,Qe,Qb,Qa,Qc,Qd],[QG,Qt,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[QG,Q4,Qh,Qe,Qb,Qa,Qc,Qd],[QG,Qo,Jg,Qe,Qb,Qc,Qd],[QG,Qo,Qh,Qe,Qb,Qa,Qd],[QG,Qo,Qe,Qb,Jd,Qc,Qd],[QG,Qi,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[QG,Qi,Qk,Qb,Qa,Qc,Qd],[QG,Jg,Qf,Qe,Qb,Qc,Qd],[QG,Qh,Qe,QX,Qb,Qa,Qc,Qd],[QG,Qh,Qe,Qk,Qb,Qa,Qc,Qd],[QG,Qf,QJ,Qe,Qb,Qa,Qc,Qd],[QG,Qf,Jh,Qe,Qb,Qc,Qd],[QG,Qf,Qg,QW,Qb,Qa,Qc,Qd],[QG,Qf,Qg,Qk,Qb,Qa,Qc,Qd],[QG,Qf,Qe,QK,Qb,Qa,Qc,Qd],[QG,Qf,Qe,Qq,Qb,Qa,Qc,Qd],[QG,Qf,Qe,Qk,Qb,Qm,Qa,Qc,Qd],[QG,Qf,Qe,Qb,Jc,Qc,Qd],[QG,Qf,Qe,Qb,Jd,Qc,Qd],[Ji,Qf,Qe,Qb,Qm,Qa,Qd],[Ji,Qf,Qe,Qb,Qa,Qd],[Kd,Qs,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[Kd,Qt,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[Kd,Qi,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[Kd,Qf,Qe,Qk,Qb,Qm,Qa,Qc,Qd],[Xn,Jf,Qf,Qe,Qb,Qa,Qc,Qd],[Yk,Qu,Qf,Qe,Qb,Qa,Qc,Qd],[Xo,Jf,Qf,Qe,Qb,Qa,Qc,Qd],[Yl,Qu,Qf,Qe,Qb,Qa,Qc,Qd],[Xp,Jf,Qf,Qe,Qb,Qa,Qc,Qd],[Xq,Qf,Qe,QZ,Qa,Qc,Qd],[KU,Qu,Qf,Qe,Qb,Qa,Qc,Qd],[Q7,Q8,Qf,Qe,Qb,Qa,Qc,Qd],[Q7,Qu,Qf,Qe,Qb,Qa,Qc,Qd],[Q7,Qr,Qf,Qe,Qb,Qa,Qc],[Q7,Qn,Qf,Qj,Qb,Qa,Qc,Qd],[Q7,Qo,Qe,Qj,Qb,Qa,Qc,Qd],[Q7,Qf,Qg,Qe,Qj,Qb,Qa,Qc,Qd],[Q7,Qf,Qg,Qj,Qb,Qa,Qc,Qd],[Q7,Qe,Qk,Qj,Qb,Qa,Qc,Qd],[Xr,Jf,Qf,Qe,Qb,Qa,Qc,Qd],[Xs,Qf,Qe,QZ,Qa,Qc,Qd],[KV,Qu,Qf,Qe,Qb,Qa,Qc,Qd],[Q8,Qu,Qf,Qe,Qb,Qa,Qc,Qd],[Q8,Qr,Qf,Qe,Qb,Qa,Qc],[Q8,Qn,Qf,Qj,Qb,Qa,Qc,Qd],[Q8,Qo,Qe,Qj,Qb,Qa,Qc,Qd],[Q8,Qh,Qf,Qe,Qj,Qb,Qa,Qc,Qd],[Q8,Qh,Qe,Qj,Qb,Qa,Qc,Qd],[Q8,Qf,Qk,Qj,Qb,Qa,Qc,Qd],[KX,Qf,Qe,Qb,Qa,Qc,Qd],[Xt,Qf,Qe,Qb,Qa,Qc,Qd],[QY,Qf,Qe,Qj,Qb,Qa,Qc,Qd],[QY,Qf,Qe,Qb,Qa,Qc,Qd],[Kw,Qf,Qe,Qb,Qa,Qc,Qd],[QQ,Qs,Qf,Qe,Qb,Qa,Qc,Qd],[QQ,Qn,Qf,Qe,Qb,Qa,Qc,Qd],[QQ,Qn,Qf,Qb,Qa,Qc,Qd],[QQ,Qt,Qf,Qe,Qb,Qa,Qc,Qd],[QQ,Qo,Qf,Qe,Qb,Qa,Qc,Qd],[QQ,Qo,Qe,Qb,Qa,Qc,Qd],[QQ,Qi,Qf,Qe,Qb,Qa,Qc,Qd],[QQ,Qh,Qf,Qe,Qb,Qa,Qc,Qd],[QQ,Qh,Qe,Qb,Qa,Qc,Qd],[QQ,Qf,Qg,Qe,Qb,Qa,Qc,Qd],[QQ,Qf,Qg,Qb,Qa,Qc,Qd],[QQ,Qf,Qe,Qk,Qb,Qa,Qc,Qd],[QQ,Qf,Qe,Qb,Qm,Qc,Qd],[Xu,Qf,Qe,Qb,Qa,Qc,Qd],[Xv,Qf,Qe,Qb,Qa,Qc,Qd],[Xw,Qf,Qe,Qb,Qa,Qc,Qd],[Xx,Qf,Qe,Qb,Qa,Qc,Qd],[QA,Qs,Qf,Qe,Qv,Qb,Qa,Qc,Qd],[QA,Qs,Qf,Qe,Qb,Qa,Qc,Qd],[QA,Qn,Qf,Qe,Qb,Qa,Qc,Qd],[QA,Qn,Qf,Qb,Qa,Qc,Qd],[QA,Qt,Qf,Qe,Qv,Qb,Qa,Qc,Qd],[QA,Qt,Qf,Qe,Qb,Qa,Qc,Qd],[QA,Qo,Qf,Qe,Qb,Qa,Qc,Qd],[QA,Qo,Qe,Qb,Qa,Qc,Qd],[QA,Qi,Qf,Qe,Qv,Qb,Qa,Qc,Qd],[QA,Qi,Qf,Qe,Qb,Qa,Qc,Qd],[QA,Qh,Qf,Qe,Qb,Qa,Qc,Qd],[QA,Qh,Qe,Qb,Qa,Qc,Qd],[QA,Qf,Qg,Qe,Qb,Qa,Qc,Qd],[QA,Qf,Qg,Qb,Qa,Qc,Qd],[QA,Qf,Qe,Qk,Qv,Qb,Qa,Qc,Qd],[QA,Qf,Qe,Qk,Qb,Qa,Qc,Qd],[QA,Qf,Qe,QZ,Qa,Qc,Qd],[QA,Qf,Qe,Qw,Qa,Qc,Qd],[QA,Qf,Qe,Qb,Qm,Qc,Qd],[Xy,Qf,Qe,Qb,Qa,Qc,Qd],[Xz,Qf,Qe,Qb,Qa,Qc,Qd],[XA,Qf,Qe,Qb,Qa,Qc,Qd],[XB,Qf,Qe,Qb,Qa,Qc,Qd],[Jf,Qs,Qf,Qe,Qb,Qa,Qc,Qd],[Jf,Qt,Qf,Qe,Qb,Qa,Qc,Qd],[Jf,Qi,Qf,Qe,Qb,Qa,Qc,Qd],[Jf,Qf,Qe,Qk,Qb,Qa,Qc,Qd],[Jf,Qf,Qe,Qb,Qm,Qa,Qd],[XC,Qf,Qe,Qb,Qa,Qc,Qd],[XD,Qf,Qe,Qb,Qa,Qc,Qd],[XE,Qf,Qe,Qb,Qa,Qc,Qd],[XF,Qf,Qe,Qb,Qa,Qc,Qd],[Qu,Qr,Qf,Qe,Qb,Qa,Qc],[Qu,Qs,Qf,Qe,Qj,Qb,Qa,Qc,Qd],[Qu,Qs,Qf,Qe,Qb,Qa,Qc,Qd],[Qu,Qn,Qf,Qe,Qb,Qa,Qc,Qd],[Qu,Qn,Qf,Qb,Qa,Qc,Qd],[Qu,Qt,Qf,Qe,Qj,Qb,Qa,Qc,Qd],[Qu,Qt,Qf,Qe,Qb,Qa,Qc,Qd],[Qu,Qo,Qf,Qe,Qb,Qa,Qc,Qd],[Qu,Qo,Qe,Qb,Qa,Qc,Qd],[Qu,Qi,Qf,Qe,Qj,Qb,Qa,Qc,Qd],[Qu,Qi,Qf,Qe,Qb,Qa,Qc,Qd],[Qu,Qh,Qf,Qe,Qb,Qa,Qc,Qd],[Qu,Qh,Qe,Qb,Qa,Qc,Qd],[Qu,Qf,Qg,Qe,Qb,Qa,Qc,Qd],[Qu,Qf,Qg,Qb,Qa,Qc,Qd],[Qu,Qf,Qe,Qk,Qj,Qb,Qa,Qc,Qd],[Qu,Qf,Qe,Qk,Qb,Qa,Qc,Qd],[Qu,Qf,Qe,Qw,Qa,Qc,Qd],[Qu,Qf,Qe,Qb,JQ,Qa,Qc,Qd],[Qu,Qf,Qe,Qb,JR,Qa,Qc,Qd],[Qu,Qf,Qe,Qb,Qm,Qa,Qd],[Qu,Qf,Qe,Qb,Qa,Qc,QT],[XG,Qf,Qe,Qb,Qa,Qc,Qd],[XH,Qf,Qe,Qb,Qa,Qc,Qd]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_8_2 : LevelN true c0_T 8 c0_d_8_2 := levelStep_fast (nl := 901) (nx := c0_x_7) (decHints c0_P 2298 [15721492627433925121,16132158809659474241,3313052792970610114,3311781164534997226,3865337127637296520,1041139724026094303,5201082316191759887,18316081607763497488,2175063312610664204,12889101975963230960,16353382726032679665,3111408058816143392,1196882156528275476,13254376568603480914,17626898684342616799,18213365490169962722,17299485030680098861,16071427313167727149,12686918333994433426,17364473681828581120,346989312544321728,18091086079557910605,74097192469671684,162656872205447195,15848610051728646879,16090510046610104073,1166771042613326482,3747860292345605619,2311212006416437983,1454993829995032049,17515344477959364084,1102587996922789165,11469874360619999034,4746514537468734973,2324212619574064147,7273705872654193375,12907634724444464372,17533493238657136183,1374464662790214514,1408832775863219203,4618246904421502740,2158980910985594703,2234966493420696420,3834032036600135700,3950465391012405041,2681111219189306079,12903741149811700004,1414402145281647389,3592519230443504095,3752688227821940994,3553817240879886641,2671506297928003842,12903741150348570913,17381564979426108183,2528686611256157213,3544686089321176848,3576700008235425265,1374463312911086593,17661445850283578188,10893628284436885920,7062344801945653267,16069726322518323283,3313192331341856466,17438502914778858189,16122092757972942125,2317982038536359378,90411616534806790,342295695379541490,16347878360303723231,296182435911442466,1083414698372697860,1083977132487728907,1351367630625058299,1223589236774547472,15012765668311240400,289359592048963070,76474302449132580,16347944548210510095,14675833773399863416,12374752810745248435,16112391602986495472,13339431133263556689,13487079852937719290,1147583442750398379,4124717313550168313,18150314672561123339,8133427857676275856,4151824044803551745,1091858113913483999,18366487559604678135,10480122409518366253,16347789583488924336,13189566031493544652,13459217209161090059,3404490398415699134,16347867342468527119,16072149904329144766,291239444213854962,13311167946334135007,13171128051936976810,12385707435121126898,92927552841244580,1130669665896370195,1818873780073725649,8011323267707626207,17082429428477133071,12721175346121672975,10381069763584528129,13688424932278510525,13677201117579304864,17563807627608006697,17938646269347602221,14666828379320874765,10317166732627152560,11470087778310226875,1854562440819161835,13454516255992969643,17641971573083468043,810611846354267059,17500707824810527409,16347973991677013691,4463837685780262394,18049204593184356864,3472900609774964525,279047521112884191,17363038122908073463,9286364622167681039,5854108528674733239,18030727217735262155,16127739854810231101,16126102237000627219,12467054004099921792,14109033625533683702,1006576368628088310,1432022901900631928,15206454704583294458,4463102553074421052,2584787176229429026,5616272675409395761,15416722290535170976,1742318165280570867,3474335655809721120,17307388352197180912,1235076150800380477,3473364942151308511,10537846387456353247,17307386359325033183,2314897641533801429,15416901224034665219,2315723555458924019,16086118800624389471,159928347728492369,17570213919629301234,16137028573254939933,2314897641533802531,11690779637756325920,5899469360966286832,8439179862255534599,17307386429050074079,5899436244525543997,2584791462270156279,1379191308965524023,17455386061268661727,17528922284300055519,549684365007737661,17664207712092431327,3396568655135478333,2157948733369949689,13974988635399909509,17881557847807090463,4402325671124672481,2297384629261629135,6142330320021787896,3737954671543843148,207047901282778614,6354009749990882811,6954105417896156930,17345315868238668272,9363198296226517821,2318317926442352112,16374524418447241312,2104008130399845872,13185219686993031634,6880640211273773151,2314955447973393712,18108856189031746383,4466286278400532353,17529100191153545155,440772386747270205,9366166737361351922,13039684396391533423,2901407836699767775,18108699232373710320,1748486302646375485,16446575355028816371,18117948268939714397,1583243267817070357,17438524876790035283,2297391392504017121,8026608597548154360,4890900336414506491,2157267664564927996,18311361239205413398,4467042013829361537,4890643246675648277,2235476473020280872,4890633509410258430,6926574030644447352,4466286471842619888,585195405939302213,2746615368534475743,16083829794332451039,2206483580524104499,2284725800477279199,5694835848552914728,6027222162890636794,18108961173673075187,17879085178242929981,7295253088106454948,17554931288699082783,182446333785769277,8448184744939749890,16069408775093105631,4465657540620713027,4466801030534913844,361207428101169045,3604290439991209743,161550424207294704,4036597169375872223,2584856461334934288,249191110120132081,17448034654519287604,2311465147082697293,17587899314663144945,4463349818162356285,3978331341857349426,18326236569102275551,4463167294691734432,6043730910649769925,3387994379987726395,17303375271886462729,17466048984049004656,14633952141864023613,10444010124298988731,16086233316559568377,4465328990671730787,1084043071902519056,1095042379061200123,16071393375903789305,17946581701989550467,17316253660251899453,17617930275795492807,17343627905485353136,7196471893649517968,16069141487029301500,12749831764063797091,17743602909863371743,17479560396039498731,84989015911954704,76304174021861149,6786345264226446839,15227184014407211835,16069141576290341118,521838182558123651,3313593477793648621,15302993205825625857,1220607504043477774,7439366664779528975,8349402194271002605,4467237062001231032,4519489627806228375,17947113431019839967,16129428716559263549,10446067309458027107,1095884351563100431,16069141576307118329,8349410896063023731,7196489380253372671,8349593710958203900,5406869642583988476,17077948514598586240,17295861018628428016,4463212226794090640,17946570771114494744,17902898158239696957,12689745667273205821,10448018047962714355,4464584417322332431,76291878416150536,17310431450310337503,4463250015799992080,13523454527025700632,17142738612107075531,17120419551033156319,18058010261279937503,837157104113416253,279136254123237357,2240047197528800762,16101458356770649509,1119212647315160574,4466308453245281275,17991708960899387592,12700158639388743741,7196708490284621575,6345245955114614262,1083506998765345472,8472360543841222353,18090690391166357365,698319286590981949,14356895156319720415,4788416527764194271,4466853807120691280,13505230121877102584,858375800777731]) c0_cfg c0_l_7 c0_n_7 rfl (by decide +kernel)
def c0_d_8_3 : List (List Nat) := [[Qr,Qs,Qf,Qe,Qj,Qb,Qa,Qc],[Qr,Qs,Qf,Qe,Qb,Qa,Qc],[Qr,QR,Qf,Qe,Qb,Qa,Qc],[Qr,Qn,Qf,Qe,Qj,Qb,Qa,Qc],[Qr,Qn,Qf,Qe,Qb,Qa,Qc],[Qr,Qn,Qf,Qj,Qb,Qa,Qc],[Qr,Qn,Qf,Qb,Qa,Qc],[Qr,Qt,Qf,Qe,Qj,Qb,Qa,Qc],[Qr,Qt,Qf,Qe,Qb,Qa,Qc],[Qr,QS,Qf,Qe,Qb,Qa,Qc],[Qr,Qo,Qf,Qe,Qj,Qb,Qa,Qc],[Qr,Qo,Qf,Qe,Qb,Qa,Qc],[Qr,Qo,Qe,Qj,Qb,Qa,Qc],[Qr,Qo,Qe,Qb,Qa,Qc],[Qr,Qi,Qf,Qe,Qj,Qb,Qa,Qc],[Qr,Qi,Qf,Qe,Qb,Qa,Qc],[Qr,Qy,Qf,Qe,Qb,Qa,Qc],[Qr,Qh,Qf,Qe,Qj,Qb,Qa,Qc],[Qr,Qh,Qf,Qe,Qb,Qa,Qc],[Qr,Qh,Qe,Qj,Qb,Qa,Qc],[Qr,Qh,Qe,Qb,Qa,Qc],[Qr,Qf,Qz,Qe,Qb,Qa,Qc],[Qr,Qf,Qg,Qe,Qj,Qb,Qa,Qc],[Qr,Qf,Qg,Qe,Qb,Qa,Qc],[Qr,Qf,Qg,Qj,Qb,Qa,Qc],[Qr,Qf,Qg,Qb,Qa,Qc],[Qr,Qf,Qe,Qk,Qj,Qb,Qa,Qc],[Qr,Qf,Qe,Qk,Qb,Qa,Qc],[Qr,Qf,Qe,Qb,JQ,Qa,Qc],[Qr,Qf,Qe,Qb,JR,Qa,Qc],[Qr,Qf,Qe,Qb,Qm,Qa,Qc],[Qr,Qf,Qe,Qb,Qa,Q2,Qc],[Qr,Qf,Qe,Qb,Qa,Q0,Qc],[Qr,Qf,Qe,Qb,Qa,Qc,Vs],[Qr,Qf,Qe,Qb,Qa,Qc,Vt],[Qr,Qf,Qe,Qb,Qa,Qc,Q5],[Qr,Qf,Qe,Qb,Qa,Qc,QC],[Kb,Qf,Qe,Qb,Qm,Qa,Qc],[XI,Qf,Qe,Qb,Qa,Qc,Qd],[K6,Qf,Qe,Qb,Qa,Qc,Qd],[XJ,Qf,Qe,Qb,Qa,Qc,Qd],[XK,Qf,Qe,Qb,Qa,Qc,Qd],[XL,Qf,Qe,Qb,Qa,Qc,Qd],[Qs,Qo,Qe,Qj,Qb,Qa,Qc,Qd],[Qs,Qo,Qe,Qv,Qb,Qa,Qc,Qd],[Qs,Qo,Qe,Qb,Qm,Qa,Qc,Qd],[Qs,Qf,Qg,Qj,Qb,Qa,Qc,Qd],[Qs,Qf,Qg,Qv,Qb,Qa,Qc,Qd],[Qs,Qf,Qg,Qw,Qb,Qa,Qc,Qd],[Qs,Qf,Qg,Qb,Qm,Qa,Qc,Qd],[Qs,Qf,Qg,Qb,QH,Qa,Qc,Qd],[Qs,Qf,Qe,QO,Qb,Qm,Qa,Qc,Qd],[Qs,Qf,Qe,QO,Qb,Qa,Qc,Qd],[Qs,Qf,Qe,Qj,Qw,Qa,Qc,Qd],[Qs,Qf,Qe,Qj,Qb,Qm,Qa,Qc,Qd],[Qs,Qf,Qe,Qj,Qb,Qa,Qc,Q5,Qd],[Qs,Qf,Qe,Qj,Qb,Qa,Qc,QC,Qd],[Qs,Qf,Qe,Qj,Qb,Qa,Qc,QT],[Qs,Qf,Qe,QP,Qb,Qa,Qc,Qd],[Qs,Qf,Qe,Qv,Qw,Qa,Qc,Qd],[Qs,Qf,Qe,Qv,Qb,Qm,Qa,Qc,Qd],[Qs,Qf,Qe,Qv,Qb,Qa,QI,Qc,Qd],[Qs,Qf,Qe,QZ,Qb,Qa,Qc,Qd],[Qs,Qf,Qe,QZ,Qa,Qc,Qd],[Qs,Qf,Qe,KB,Qb,Qa,Qc,Qd],[Qs,Qf,Qe,Qw,Qb,Qm,Qa,Qc,Qd],[Qs,Qf,Qe,Qb,Ki,Qm,Qa,Qc,Qd],[Qs,Qf,Qe,Qb,Qm,QH,Qa,Qc,Qd],[Qs,Qf,Qe,Qb,Qm,Qa,QC,Qd],[Qs,Qf,Qe,Qb,KC,Qa,Qc,Qd],[Qs,Qf,Qe,Qb,JA,Qa,Qc,Qd],[Qs,Qf,Qe,Qb,KD,Qa,Qc,Qd],[Qs,Qf,Qe,Qb,Qa,KE,Qc,Qd],[Qs,Qf,Qe,Qb,Qa,KF,Qc,Qd],[Qs,Qf,Qe,Qb,Qa,QE,Qc,Qd],[Qs,Qf,Qe,Qb,Qa,QI,Qc,Qd],[Qs,Qf,Qe,Qb,Qa,Qx,Qc,Qd],[Qs,Qf,Qe,Qb,Qa,Qc,JB],[Qs,Qe,Qj,Qb,JQ,Qa,Qc,Qd],[Q3,Qf,Qg,Qj,Qb,Qa,Qc,Qd],[Q3,Qf,Qg,Qv,Qb,Qa,Qc,Qd],[Q3,Qf,Qg,Qw,Qb,Qa,Qc,Qd],[Q3,Qf,Qg,Qb,Qm,Qa,Qc,Qd],[Q3,Qf,Qg,Qb,QH,Qa,Qc,Qd],[XM,Qf,Qe,Qb,Qa,Qc,Qd],[XN,Qf,Qe,Qb,Qa,Qc,Qd],[XO,Qf,Qe,Qb,Qa,Qc,Qd],[XP,Qf,Qg,Qb,Qa,Qc,Qd],[XQ,Qf,Qe,Qb,Qa,Qc,Qd],[JF,Qo,Qg,Qb,Qa,Qc,Qd],[JF,Qh,Qg,Qb,Qa,Qc,Qd],[Kl,Qn,Qf,Qb,Qa,Qc,Qd],[Kl,Qo,Qg,Qb,Qa,Qc,Qd],[Kl,Qo,Qe,Qb,Qa,Qc,Qd],[Kl,Qh,Qg,Qb,Qa,Qc,Qd],[Kl,Qh,Qe,Qb,Qa,Qc,Qd],[Kl,Qf,Qg,Qv,Qa,Qc,Qd],[XR,Qf,Qe,Qb,Qa,Qc,Qd],[XS,Qn,Qf,Qb,Qa,Qc,Qd],[Ks,Qn,Qf,Qb,Qa,Qc,Qd],[Ks,Qo,Qe,Qb,Qa,Qc,Qd],[Ks,Qh,Qf,Qe,Qb,Qa,Qc,Qd],[Ks,Qh,Qe,Qb,Qa,Qc,Qd],[XT,Qf,Qe,Qb,Qa,Qc,Qd],[XU,Qf,Qe,Qb,Qa,Qc,Qd],[QR,Qo,Qg,Qb,Qa,Qc,Qd],[QR,Qh,Qg,Qb,Qa,Qc,Qd],[QR,Qf,Qe,QZ,Qa,Qc,Qd],[QR,Qf,Qe,Qb,Qa,Qc,JB],[QR,Qf,Qb,Qa,Ju,Qc,Qd],[QR,Qf,Qb,Qa,Jt,Qc,Qd],[Yz,Qh,Qe,Qb,Qa,Qc,Qd],[XV,Qf,Qe,Qb,Qa,Qc,Qd],[XW,Qf,Qe,Qb,Qa,Qc,Qd],[Jq,Qn,Qf,Qb,Qa,Qc,Qd],[Jq,Qo,Qg,Qb,Qa,Qc,Qd],[Jq,Qo,Qe,Qb,Qa,Qc,Qd],[Jq,Qh,Qg,Qb,Qa,Qc,Qd],[Jq,Qh,Qe,Qb,Qa,Qc,Qd],[Jq,Qf,Qg,Qb,Qm,Qc,Qd],[Jq,Qf,Qe,Qb,Qm,Qc,Qd],[Jq,Qf,Qb,Qa,Jt,Qc,Qd],[Jq,Qf,Qb,Qa,Q0,Qc,Qd],[XX,Qf,Qe,Qb,Qa,Qc,Qd],[Qn,YA,Qf,Qb,Qa,Qc,Qd],[Qn,JS,Qf,Qb,Qa,Qc,Qd],[Qn,YB,Qf,Qb,Qa,Qc,Qd],[Qn,YC,Qf,Qb,Qa,Qc,Qd],[Qn,JX,Qf,Qb,Qa,Qc,Qd],[Qn,Qt,Qf,Qj,Qb,Qa,Qc,Qd],[Qn,Qt,Qf,Qv,Qb,Qa,Qc,Qd],[Qn,Qt,Qf,Qb,Qm,Qa,Qc,Qd],[Qn,JG,Qh,Qb,Qa,Qc,Qd],[Qn,Km,Qh,Qb,Qa,Qc,Qd],[Qn,Km,Qf,Qb,Qa,Qc,Qd],[Qn,KZ,Qf,Qb,Qa,Qc,Qd],[Qn,QS,Qh,Qb,Qa,Qc,Qd],[Qn,Jr,Qh,Qb,Qa,Qc,Qd],[Qn,Jr,Qf,Qb,Qa,Qc,Qd],[Qn,Qo,Q9,Qb,Qa,Qc,Qd],[Qn,Qo,JY,Qb,Qa,Qc,Qd],[Qn,Qo,Qy,Qb,Qa,Qc,Qd],[Qn,Qo,Jg,Qb,Qa,Qc,Qd],[Qn,Qo,Qh,Qb,Qa,Qd],[Qn,Qo,Qf,Qj,Qb,Qa,Qc,Qd],[Qn,Qo,Q1,Qb,Qa,Qc,Qd],[Qn,Qo,JZ,Qb,Qa,Qc,Qd],[Qn,Qo,Qz,Qb,Qa,Qc,Qd],[Qn,Qo,Jh,Qb,Qa,Qc,Qd],[Qn,Qo,Qg,Qb,Qa,Qd],[Qn,Qo,Qe,Qj,Qb,Qa,Qc,Qd],[Qn,Qo,Qj,Qb,Qa,Qc,Qd],[Qn,Qo,Qb,Qa,Jc,Qc,Qd],[Qn,Qo,Qb,Qa,Jd,Qc,Qd],[Qn,JT,Qf,Qb,Qa,Qc,Qd],[Qn,KG,Qf,Qb,Qa,Qc,Qd],[Qn,Vu,Qf,Qb,Qa,Qc,Qd],[Qn,Qi,Qf,Qj,Qb,Qa,Qc,Qd],[Qn,Qi,Qf,Qv,Qb,Qa,Qc,Qd],[Qn,Qi,Qf,Qb,Qm,Qa,Qc,Qd]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_8_3 : LevelN true c0_T 8 c0_d_8_3 := levelStep_fast (nl := 901) (nx := c0_x_7) (decHints c0_P 1855 [15230679107242423248,3967458876437241891,18128078379052209119,16082409451949327933,10655403734738206675,16111678242570190330,4463126755265815216,4103587414528557950,11808222521172049392,6938426301143265313,3721062922898501680,11808192160259255792,11808192083159301621,5895485956695932400,225217173876765139,2106517648084882399,2103572314049081811,11808188899896009475,9217247742657510363,2533605472270298614,217134870596284470,217047159881458399,4464109426821001458,16069694512655446059,17500710092523190195,12961143389834928377,12961178574206939842,15257409786410688310,7776377295583969851,16126051016752577491,4310997332970517091,17563254663593980861,9430281423637429053,3942377194926837547,3490567766841692093,508812466025914219,1962989103447917535,8138973139505720819,4465054263102352573,225304169469435772,16077888825652362739,6920411891768357059,16073245774560753328,14114029710043314371,6646740269616016890,17560624701162697695,14114035090926283581,3043854609299553778,4158549977040621347,3497394707365870955,855371528765629151,16069700921283513299,18146990528939541411,4463632626994863421,14687843530949517068,17510875772740570065,16122048858055203389,16099592347565552339,4196775124419870690,2083264420076567836,4464127018673238530,11808192077428416331,4464010633432153589,18029813521024154347,1432043066132254509,4465945813334491700,18103893856287448894,16082409645393036255,17646193154668560867,16112821681457913654,856773752355944147,17929919950223176451,16069703167741282829,4466044567254072243,3472328296258208458,13636322454097899568,16130836079271453663,16126050993089743027,8141843882636604387,853911374788312560,12961230251223733215,16878924690491325949,12339282710724806415,17988466544337612989,16086644524853452605,15139712925270287603,12832358022357133610,3472437145765618911,13488916518870396987,1503986430553108652,17572795004662606914,293225718738050843,6268715873658073347,1446292199342224351,4463402518167556132,16129692581845922751,3012640676198989186,13776436270193494816,18392131122066488507,4464492532588756465,5849606161048662921,17366615668794852575,3737929365143420733,5855548210828603703,5786548556824527327,2607865994014893023,1373337368144265537,9430288386507142111,1163357252395478526,1576013733865795892,7196650216066506518,7052473343646359319,729622543306032086,7052438467216086495,15659015071055429111,12844041640917927155,4041381445152002470,12253714064860428367,5617682942730826707,4686735242854195056,5734804098866082306,16077755278344576793,12997915309591204883,12700445153891995563,5749895671409916684,15077432995484000016,18219899290172531676,17383107109542940036,7052473971416204861,729622569075835868,7052438467216348639,2589886780007202301,12011187329691799631,3572267046879110098,6769476154544424159,4466450286351892417,4437439611885731235,17366470941214854943,10733161271304736547,17571162544911160340,17784451199577391933,17439367209224564996,2584803737625284957,6043572468777504240,2167884124786013146,1575982870010080756,2317981674189698079,3313192331423716880,1387970857288413117,1374444913783014596,4544171692938724063,4633944617989984066,18252933095483326723,8210750348167610915,1090537350080983536,16086285160126291856,16110768120218385743,16083021935045115396,17438620508261318497,2728913227227459777,4466479384607298755,17570458871325351919,4129639168129089613,2728903348120990303,6939472002121019188,16109461573494834399,93996352101285124,1374428099025640945,10590983821720752916,18137882244851560765,14636747507022937074,18067244541861956528,11978995777939459973,18272193833910269519,5618345834834026340,1503938583055307841,12915747526530911731,14191265935327696463,16097259318245913620,1504137341579426068,17730711401582186260,5706427904887419184,10583240518838595068,5698829519113250035,10588018254140471222,1963641732037873712,289456375086690527,4252636031964168324,289365349244339204,17585728629953005764,1178821626026737872,578718885052417474,1729664556730466562,13902647784022524432,2445491964129576146,5616731946177811010,17303994306396734557,17303094150940524365,2428605698686493005,12847150312942842916,11814388964928733763,17456588106148737668,1503965624409125539,16080318465114189307,3304539175839025940,1005430480854731327,1967248482295824939,226063040805913377,16981735800076389875,18082985197387325488,12627208677231498463,5619670859115402271,3534186352485957378,1085947382355727393,16077660313491922706,1184464639278052754,1320207878153766663,2743014188897414994,16079330973229012007,2656981002002783780,770172728121671474,1370046622150625027,17820164631328522544,3685316202330019410,3475565262003770079,1166491893172809856,13989551547623988995,17583183249106263820,7714090027029000835,161764187608658032,5930665386477555378,1733687892062387697,2656932799883252499,2167039824674919928,149778858892168467,3829430851827782687,204490356581087]) c0_cfg c0_l_7 c0_n_7 rfl (by decide +kernel)
def c0_d_8_4 : List (List Nat) := [[Qn,Jm,Qf,Qj,Qb,Qa,Qc,Qd],[Qn,Jm,Qf,Qv,Qb,Qa,Qc,Qd],[Qn,Jm,Qf,Qb,Qm,Qa,Qc,Qd],[Qn,Q9,Qf,Qw,Qa,Qc,Qd],[Qn,JY,Qf,Qb,Qa,Qc,Qd],[Qn,Vv,Qf,Qb,Qa,Qc,Qd],[Qn,Qy,Qb,Qa,Q2,Qc,Qd],[Qn,VX,Qf,Qb,Qa,Qc,Qd],[Qn,Jg,Qf,Qb,Qa,Qc,Qd],[Qn,Qh,Qf,Qj,Qb,Qa,Qc,Qd],[Qn,Qh,Qf,Qb,Qm,Qa,Qd],[Qn,Qh,Q1,Qb,Qa,Qc,Qd],[Qn,Qh,JZ,Qb,Qa,Qc,Qd],[Qn,Qh,Qz,Qb,Qa,Qc,Qd],[Qn,Qh,Jh,Qb,Qa,Qc,Qd],[Qn,Qh,Qg,Qb,Qa,Qd],[Qn,Qh,Qe,Qj,Qb,Qa,Qc,Qd],[Qn,Qh,Qe,Qb,Qm,Qa,Qd],[Qn,Qh,Qj,Qb,Qa,Qc,Qd],[Qn,Qh,Qb,Qm,Qa,Qd],[Qn,Qh,Qb,Qa,Jc,Qc,Qd],[Qn,Qh,Qb,Qa,Js,Qc,Qd],[Qn,Qh,Qb,Qa,Q2,Qc,Qd],[Qn,Qf,JJ,Qb,Qa,Qc,Qd],[Qn,Qf,Vw,Qb,Qa,Qc,Qd],[Qn,Qf,VY,Qb,Qa,Qc,Qd],[Qn,Qf,Jj,Qj,Qb,Qa,Qc,Qd],[Qn,Qf,Jj,Qv,Qb,Qa,Qc,Qd],[Qn,Qf,Jj,Qb,Qm,Qa,Qc,Qd],[Qn,Qf,XY,Qb,Qa,Qc,Qd],[Qn,Qf,Q1,Qw,Qa,Qc,Qd],[Qn,Qf,JZ,Qv,Qa,Qc,Qd],[Qn,Qf,JZ,Qw,Qa,Qc,Qd],[Qn,Qf,Jh,Qb,Qm,Qc,Qd],[Qn,Qf,Jh,Qb,QH,Qc,Qd],[Qn,Qf,Qg,Qj,Qb,Qa,Qc,Qd],[Qn,Qf,Qg,Qj,Qb,Qa,Qd],[Qn,Qf,Qg,Qv,Qb,Qa,Qd],[Qn,Qf,Qg,Qw,Qb,Qa,Qd],[Qn,Qf,Qg,Qb,Qm,Qa,Qd],[Qn,Qf,Qg,Qb,QH,Qa,Qd],[Qn,Qf,Qe,QO,Qb,Qa,Qc,Qd],[Qn,Qf,Qe,Qj,Qw,Qa,Qc,Qd],[Qn,Qf,Qe,Qj,Qb,Qa,Qc,QT],[Qn,Qf,Qe,QP,Qb,Qa,Qc,Qd],[Qn,Qf,Qe,Qb,Qa,QE,Qc,Qd],[Qn,Qf,Qe,Qb,Qa,QI,Qc,Qd],[Qn,Qf,Qe,Qb,Qa,Qx,Qc,Qd],[Qn,Qf,QO,Qb,Qa,Qc,Qd],[Qn,Qf,Qj,Qw,Qa,Qc,Qd],[Qn,Qf,Qj,Qb,Ke,Qa,Qc,Qd],[Qn,Qf,Qj,Qb,JQ,Qa,Qc,Qd],[Qn,Qf,Qj,Qb,Qa,Qc,QT],[Qn,Qf,QP,Qb,Qa,Qc,Qd],[Qn,Qf,XZ,Qb,Qa,Qc,Qd],[Qn,Qf,K0,Qb,Qa,Qc,Qd],[Qn,Qf,K1,Qb,Qa,Qc,Qd],[Qn,Qf,Vx,Qb,Qa,Qc,Qd],[Qn,Qf,Qb,Ke,Qa,Qc,Qd],[Qn,Qf,Qb,YD,Qa,Qc,Qd],[Qn,Qf,Qb,Qm,Jc,Qc,Qd],[Qn,Qf,Qb,QH,Jc,Qc,Qd],[Qn,Qf,Qb,Qa,QE,Qc,Qd],[Qn,Qf,Qb,Qa,Ju,Qc,Qd],[Qn,Qf,Qb,Qa,YE,Qc,Qd],[Qn,Qf,Qb,Qa,Vy,Qc,Qd],[Qn,Qf,Qb,Qa,Jv,Qc,Qd],[Qn,Qf,Qb,Qa,Jd,Qc,Qd],[Qn,Qf,Qb,Qa,VZ,Qc,Qd],[Qn,Qf,Qb,Qa,K2,Qc,Qd],[Qn,Qf,Qb,Qa,JL,Qc,Qd],[Qn,Qf,Qb,Qa,JL,Qd],[Qn,Qf,Qb,Qa,Js,Qc,Qd],[Qn,Qf,Qb,Qa,K3,Qc,Qd],[Qn,Qf,Qb,Qa,YF,Qc,Qd],[Qn,Qf,Qb,Qa,Jt,Qc,Qd],[Qn,Qf,Qb,Qa,QI,Qc,Qd],[Qn,Qf,Qb,Qa,Qx,Qc,Qd],[Vg,Qf,Qj,Qb,Qa,Qc,Qd],[Yn,Qf,Qj,Qb,Qa,Qc,Qd],[Vh,Qf,Qj,Qb,Qa,Qc,Qd],[Ko,Qf,Qb,Qa,Qc,Qd],[YA,Qf,Qe,Qb,Qa,Qc,Qd],[X0,Qf,Qe,Qb,Qa,Qc,Qd],[JS,Qo,Qe,Qb,Qa,Qc,Qd],[JS,Qh,Qe,Qb,Qa,Qc,Qd],[JS,Qf,Qe,Qb,Qm,Qa,Qd],[JS,Qf,Qb,Qa,Q0,Qc,Qd],[YB,Qf,Qe,Qb,Qa,Qc,Qd],[X1,Qf,Qe,Qb,Qa,Qc,Qd],[X2,Qf,Qe,Qb,Qa,Qc,Qd],[YC,Qf,Qe,Qb,Qa,Qc,Qd],[JX,Qo,Qe,Qb,Qa,Qc,Qd],[JX,Qh,Qf,Qe,Qb,Qa,Qc,Qd],[JX,Qh,Qe,Qb,Qa,Qc,Qd],[JX,Qf,Qe,Qw,Qa,Qc,Qd],[X3,Qf,Qe,Qb,Qa,Qc,Qd],[KH,Qo,Qe,Qb,Qa,Qc,Qd],[KH,Qh,Qe,Qb,Qa,Qc,Qd],[KH,Qf,Qe,Qw,Qa,Qc,Qd],[X4,Qf,Qe,Qb,Qa,Qc,Qd],[X5,Qf,Qe,Qb,Qa,Qc,Qd],[Qt,Qh,Qe,Qj,Qb,Qa,Qc,Qd],[Qt,Qh,Qe,Qv,Qb,Qa,Qc,Qd],[Qt,Qh,Qe,Qw,Qb,Qa,Qc,Qd],[Qt,Qh,Qe,Qb,Qm,Qa,Qc,Qd],[Qt,Qh,Qe,Qb,QH,Qa,Qc,Qd],[Qt,Qf,Qe,QO,Qb,Qm,Qa,Qc,Qd],[Qt,Qf,Qe,QO,Qb,Qa,Qc,Qd],[Qt,Qf,Qe,Qj,Qw,Qa,Qc,Qd],[Qt,Qf,Qe,Qj,Qb,Qm,Qa,Qc,Qd],[Qt,Qf,Qe,Qj,Qb,Qa,Qc,Q5,Qd],[Qt,Qf,Qe,Qj,Qb,Qa,Qc,QC,Qd],[Qt,Qf,Qe,Qj,Qb,Qa,Qc,QT],[Qt,Qf,Qe,QP,Qb,Qa,Qc,Qd],[Qt,Qf,Qe,Qv,Qw,Qa,Qc,Qd],[Qt,Qf,Qe,Qv,Qb,Qm,Qa,Qc,Qd],[Qt,Qf,Qe,Qv,Qb,Qa,QI,Qc,Qd],[Qt,Qf,Qe,QZ,Qb,Qa,Qc,Qd],[Qt,Qf,Qe,QZ,Qa,Qc,Qd],[Qt,Qf,Qe,KB,Qb,Qa,Qc,Qd],[Qt,Qf,Qe,Qw,Qb,Qm,Qa,Qc,Qd],[Qt,Qf,Qe,Qb,Ki,Qm,Qa,Qc,Qd],[Qt,Qf,Qe,Qb,Qm,QH,Qa,Qc,Qd],[Qt,Qf,Qe,Qb,Qm,Qa,QC,Qd],[Qt,Qf,Qe,Qb,KC,Qa,Qc,Qd],[Qt,Qf,Qe,Qb,JA,Qa,Qc,Qd],[Qt,Qf,Qe,Qb,KD,Qa,Qc,Qd],[Qt,Qf,Qe,Qb,Qa,KE,Qc,Qd],[Qt,Qf,Qe,Qb,Qa,KF,Qc,Qd],[Qt,Qf,Qe,Qb,Qa,QE,Qc,Qd],[Qt,Qf,Qe,Qb,Qa,QI,Qc,Qd],[Qt,Qf,Qe,Qb,Qa,Qx,Qc,Qd],[Qt,Qf,Qe,Qb,Qa,Qc,JB],[Qt,Qf,Qj,Qb,JR,Qa,Qc,Qd],[Q4,Qh,Qe,Qj,Qb,Qa,Qc,Qd],[Q4,Qh,Qe,Qv,Qb,Qa,Qc,Qd],[Q4,Qh,Qe,Qw,Qb,Qa,Qc,Qd],[Q4,Qh,Qe,Qb,Qm,Qa,Qc,Qd],[Q4,Qh,Qe,Qb,QH,Qa,Qc,Qd],[X6,Qf,Qe,Qb,Qa,Qc,Qd],[X7,Qf,Qe,Qb,Qa,Qc,Qd],[X8,Qf,Qe,Qb,Qa,Qc,Qd],[X9,Qh,Qe,Qb,Qa,Qc,Qd],[Ua,Qf,Qe,Qb,Qa,Qc,Qd],[JG,Qh,Qg,Qb,Qa,Qc,Qd],[Km,Qo,Qe,Qb,Qa,Qc,Qd],[Km,Qh,Qg,Qb,Qa,Qc,Qd],[Km,Qh,Qe,Qv,Qa,Qc,Qd],[Km,Qf,Qg,Qb,Qa,Qc,Qd],[Ub,Qf,Qe,Qb,Qa,Qc,Qd],[Uc,Qo,Qe,Qb,Qa,Qc,Qd],[KZ,Qo,Qe,Qb,Qa,Qc,Qd],[KZ,Qf,Qg,Qe,Qb,Qa,Qc,Qd],[KZ,Qf,Qg,Qb,Qa,Qc,Qd],[Ud,Qf,Qe,Qb,Qa,Qc,Qd],[Ue,Qf,Qe,Qb,Qa,Qc,Qd],[QS,Qh,Qg,Qb,Qa,Qc,Qd],[QS,Qf,Qe,QZ,Qa,Qc,Qd],[QS,Qf,Qe,Qb,Qa,Qc,JB]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_8_4 : LevelN true c0_T 8 c0_d_8_4 := levelStep_fast (nl := 901) (nx := c0_x_7) (decHints c0_P 1797 [2315882902202600241,2657107484835786987,18379998481757757209,17952719283028046208,3311240006380536397,4751651589906837762,17375163545389494305,8731900330103771725,217109578994127583,17312485632885072645,5617205092651684429,577316932576522978,4463175141224024757,6074775496732839690,2315119730570764815,13985664859062605318,3809809162689409320,12776141267958462064,12350487727860430047,13883202030349101840,11808163427970493192,14865801969422835953,2315123721128509967,3809775565283919392,4463291678432733969,14007124959963516714,433275691795869736,5616029585651991218,5616399978756698691,8283866697837703341,4572083757965574401,17876827010331840535,3895034257145668962,12821552370305118431,12826879232050903996,16075657002854773514,2540384382355299939,17428846230405177104,17379727609947176439,1085407178820554544,1324866672898585074,434339567990510303,491315607020700943,10660078450784666899,918505332620465426,13292513640531561649,16947694041761636106,4463292369922485056,16990687993463244534,17842996410664530859,4463292004429661029,16103172831767819066,4704026741416332596,3809771304335118371,17727362192205172220,12917482571006402405,3809889420161900343,638905112390070637,149770161667243473,4338337549569809873,3765536323972509168,7052473788971311995,5616159187045128966,7358301767891548754,3472394287038726576,5616042042858254352,923533500120762067,5616165185687440795,16124608461344998371,2656852960014627697,892239424737566630,10517910584592211995,5724723773755631391,5616096453244046845,13974745368522326563,17342221628582522943,3100449402320290381,13772046230612891120,3768934840792187451,2656986676102106271,10102945082603674377,16069128265696854128,5617190360020176180,4229912152429874159,12322696760256368688,16379012183357195088,16110306028256429061,17531933658119735844,13262169253345953544,868615307013850890,3544669129946488594,18252808928039473168,4962720684059894605,1789394563397186048,366253028594807067,3396847865648628741,17398513738897097730,3809995042043818829,3112362571777638663,12611227887235937027,13557206739492101889,2315741917849004802,909520751315535071,4463291560100562191,11808170769636182906,11114304214563884216,16097076677199398791,432149826543486788,5618250726556304050,17375170079251047812,10097397190411555475,2829631669288381138,1495560461802032624,226027855209900351,368723445375115304,630523946013761008,216788715371524575,16073491176624091395,1187597011319327408,12331174031196864735,486954651500718956,12372508285515645099,16077363447229457119,4225466411517948019,5617715929266496479,4962755798271869428,1374791914891857406,6061270333861264079,9384925843868958804,2396269126634233649,4486956461345273408,4746736818669773535,2395973487157060933,4465725709446602528,3743885329664565060,15740607852725788555,11208068925064159265,12042048957745258379,15870435523246757087,2437744320488611153,18394072183742595872,16075385503772154822,16083973709933442388,17595367970972108224,4463757582567196445,14605432600669663178,17421033713972666182,17612640322311215677,18348754619259938589,10025050002861968764,14335050934118206960,16083326096184122829,2159226467047227249,13039292049583643912,16085621009888623032,4554248758838030465,3006359730538148316,17515418001318609181,17644857234673468749,4890827066896757749,2091343489184506324,17582405197485052719,428352546504990515,17424531537549934913,17856561492816634941,17439416879985521091,2584791642994405197,6043576866823294449,5185014400100151771,17644823248092605937,144873976423854408,15195089264974033252,1455001338150773501,17379736160877035596,3743619475497265453,3585978095389230065,4610552555406180672,657289283893141539,70919460710381855,17461827473335357945,5616093412258537467,17734598440556617685,17768278892736575,5534728160315355199,17533884457354724345,6115639241434521515,3603815411924065275,4993915702234591792,13791515149978254271,10583394588013420347,13780609274531003389,12842349912171200315,5133527556233411262,810555247443948493,12379281228579221071,18324892873956240315,5618046296287946317,810075430869397830,17299473392597532239,17826618580648853988,16133285249781325720,92129265210824994,1883594837097664276,1450569134337031759,1086228505368461844,17390137581410602482,5698181715415973867,8084649931678633751,797157751499276336,9373592409018732017,1158744648630500368,4679536610419413008,17410368534173718464,11323186154539359757,2876760851160173008,506587065317000196,1083448929829318907,15339003247638163244,582956214261699]) c0_cfg c0_l_7 c0_n_7 rfl (by decide +kernel)
def c0_d_8_5 : List (List Nat) := [[QS,Qe,Qb,Qa,Jv,Qc,Qd],[QS,Qe,Qb,Qa,Js,Qc,Qd],[YG,Qf,Qg,Qb,Qa,Qc,Qd],[Uf,Qf,Qe,Qb,Qa,Qc,Qd],[Ug,Qf,Qe,Qb,Qa,Qc,Qd],[Jr,Qo,Qe,Qb,Qa,Qc,Qd],[Jr,Qh,Qg,Qb,Qa,Qc,Qd],[Jr,Qh,Qe,Qb,Qm,Qc,Qd],[Jr,Qf,Qg,Qb,Qa,Qc,Qd],[Jr,Qf,Qe,Qb,Qm,Qc,Qd],[Jr,Qe,Qb,Qa,Js,Qc,Qd],[Jr,Qe,Qb,Qa,Q2,Qc,Qd],[Uh,Qf,Qe,Qb,Qa,Qc,Qd],[Qo,YH,Qe,Qb,Qa,Qc,Qd],[Qo,JT,Qe,Qb,Qa,Qc,Qd],[Qo,YI,Qe,Qb,Qa,Qc,Qd],[Qo,YJ,Qe,Qb,Qa,Qc,Qd],[Qo,KG,Qe,Qb,Qa,Qc,Qd],[Qo,Qi,Qe,Qj,Qb,Qa,Qc,Qd],[Qo,Qi,Qe,Qv,Qb,Qa,Qc,Qd],[Qo,Qi,Qe,Qb,Qm,Qa,Qc,Qd],[Qo,Jn,Qe,Qj,Qb,Qa,Qc,Qd],[Qo,Jn,Qe,Qv,Qb,Qa,Qc,Qd],[Qo,Jn,Qe,Qb,Qm,Qa,Qc,Qd],[Qo,Ui,Qe,Qb,Qa,Qc,Qd],[Qo,Q9,Qg,Qb,Qa,Qc,Qd],[Qo,Q9,Qe,Qw,Qa,Qc,Qd],[Qo,JY,Qg,Qb,Qa,Qc,Qd],[Qo,JY,Qe,Qv,Qa,Qc,Qd],[Qo,JY,Qe,Qw,Qa,Qc,Qd],[Qo,Qy,Qg,Qb,Qa,Qc,Qd],[Qo,Jg,Qg,Qb,Qa,Qc,Qd],[Qo,Jg,Qe,Qb,Qm,Qc,Qd],[Qo,Jg,Qe,Qb,QH,Qc,Qd],[Qo,Qh,Qg,Qb,Qa,Qd],[Qo,Qh,Qe,Qj,Qb,Qa,Qc,Qd],[Qo,Qh,Qe,Qj,Qb,Qa,Qd],[Qo,Qh,Qe,Qv,Qb,Qa,Qd],[Qo,Qh,Qe,Qw,Qb,Qa,Qd],[Qo,Qh,Qe,Qb,Qm,Qa,Qd],[Qo,Qh,Qe,Qb,QH,Qa,Qd],[Qo,Qf,Qg,Qj,Qb,Qa,Qc,Qd],[Qo,Qf,Qg,Qb,Qm,Qa,Qd],[Qo,Qf,Qe,QO,Qb,Qa,Qc,Qd],[Qo,Qf,Qe,Qj,Qw,Qa,Qc,Qd],[Qo,Qf,Qe,Qj,Qb,Qa,Qc,QT],[Qo,Qf,Qe,QP,Qb,Qa,Qc,Qd],[Qo,Qf,Qe,Qb,Qa,QE,Qc,Qd],[Qo,Qf,Qe,Qb,Qa,QI,Qc,Qd],[Qo,Qf,Qe,Qb,Qa,Qx,Qc,Qd],[Qo,Q1,Qe,Qw,Qa,Qc,Qd],[Qo,JZ,Qe,Qb,Qa,Qc,Qd],[Qo,Vz,Qe,Qb,Qa,Qc,Qd],[Qo,Qz,Qb,Qa,Q0,Qc,Qd],[Qo,V0,Qe,Qb,Qa,Qc,Qd],[Qo,Jh,Qe,Qb,Qa,Qc,Qd],[Qo,Qg,Qe,Qj,Qb,Qa,Qc,Qd],[Qo,Qg,Qe,Qb,Qm,Qa,Qd],[Qo,Qg,Qj,Qb,Qa,Qc,Qd],[Qo,Qg,Qb,Qm,Qa,Qd],[Qo,Qg,Qb,Qa,Jd,Qc,Qd],[Qo,Qg,Qb,Qa,Jt,Qc,Qd],[Qo,Qg,Qb,Qa,Q0,Qc,Qd],[Qo,Qe,JK,Qb,Qa,Qc,Qd],[Qo,Qe,K4,Qb,Qa,Qc,Qd],[Qo,Qe,V1,Qb,Qa,Qc,Qd],[Qo,Qe,Jk,Qj,Qb,Qa,Qc,Qd],[Qo,Qe,Jk,Qv,Qb,Qa,Qc,Qd],[Qo,Qe,Jk,Qb,Qm,Qa,Qc,Qd],[Qo,Qe,QO,Qb,Qa,Qc,Qd],[Qo,Qe,Qj,Qw,Qa,Qc,Qd],[Qo,Qe,Qj,Qb,Kf,Qa,Qc,Qd],[Qo,Qe,Qj,Qb,JR,Qa,Qc,Qd],[Qo,Qe,Qj,Qb,Qa,Qc,QT],[Qo,Qe,QP,Qb,Qa,Qc,Qd],[Qo,Qe,K0,Qb,Qa,Qc,Qd],[Qo,Qe,Uj,Qb,Qa,Qc,Qd],[Qo,Qe,K1,Qb,Qa,Qc,Qd],[Qo,Qe,VA,Qb,Qa,Qc,Qd],[Qo,Qe,Qb,Kf,Qa,Qc,Qd],[Qo,Qe,Qb,YK,Qa,Qc,Qd],[Qo,Qe,Qb,Qm,Jd,Qc,Qd],[Qo,Qe,Qb,QH,Jd,Qc,Qd],[Qo,Qe,Qb,Qa,QE,Qc,Qd],[Qo,Qe,Qb,Qa,VB,Qc,Qd],[Qo,Qe,Qb,Qa,Ju,Qc,Qd],[Qo,Qe,Qb,Qa,Jc,Qc,Qd],[Qo,Qe,Qb,Qa,V2,Qc,Qd],[Qo,Qe,Qb,Qa,Jv,Qc,Qd],[Qo,Qe,Qb,Qa,YL,Qc,Qd],[Qo,Qe,Qb,Qa,K2,Qc,Qd],[Qo,Qe,Qb,Qa,YM,Qc,Qd],[Qo,Qe,Qb,Qa,Js,Qc,Qd],[Qo,Qe,Qb,Qa,K3,Qc,Qd],[Qo,Qe,Qb,Qa,JM,Qc,Qd],[Qo,Qe,Qb,Qa,JM,Qd],[Qo,Qe,Qb,Qa,Jt,Qc,Qd],[Qo,Qe,Qb,Qa,QI,Qc,Qd],[Qo,Qe,Qb,Qa,Qx,Qc,Qd],[Vi,Qe,Qj,Qb,Qa,Qc,Qd],[Yo,Qe,Qj,Qb,Qa,Qc,Qd],[Vj,Qe,Qj,Qb,Qa,Qc,Qd],[Kp,Qe,Qb,Qa,Qc,Qd],[YH,Qf,Qe,Qb,Qa,Qc,Qd],[Uk,Qf,Qe,Qb,Qa,Qc,Qd],[JT,Qf,Qg,Qb,Qa,Qc,Qd],[JT,Qf,Qe,Qb,Qm,Qa,Qd],[JT,Qe,Qb,Qa,Q2,Qc,Qd],[YI,Qf,Qe,Qb,Qa,Qc,Qd],[Ul,Qf,Qe,Qb,Qa,Qc,Qd],[Um,Qf,Qe,Qb,Qa,Qc,Qd],[YJ,Qf,Qe,Qb,Qa,Qc,Qd],[KG,Qf,Qg,Qe,Qb,Qa,Qc,Qd],[KG,Qf,Qg,Qb,Qa,Qc,Qd],[KG,Qf,Qe,Qw,Qa,Qc,Qd],[Un,Qf,Qe,Qb,Qa,Qc,Qd],[Vu,Qf,Qg,Qb,Qa,Qc,Qd],[Vu,Qf,Qe,Qw,Qa,Qc,Qd],[Uo,Qf,Qe,Qb,Qa,Qc,Qd],[QD,Qf,Qe,Qj,Qb,Qa,Qc,Qd],[QD,Qf,Qe,Qv,Qb,Qa,Qc,Qd],[QD,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[QD,Qk,Qb,Qa,Qc,Qd],[Up,Qf,Qe,Qb,Qa,Qc,Qd],[Qi,Qf,Qe,QO,Qb,Qm,Qa,Qc,Qd],[Qi,Qf,Qe,QO,Qb,Qa,Qc,Qd],[Qi,Qf,Qe,Qj,Qw,Qa,Qc,Qd],[Qi,Qf,Qe,Qj,Qb,Qm,Qa,Qc,Qd],[Qi,Qf,Qe,Qj,Qb,Qa,Qc,Q5,Qd],[Qi,Qf,Qe,Qj,Qb,Qa,Qc,QC,Qd],[Qi,Qf,Qe,Qj,Qb,Qa,Qc,QT],[Qi,Qf,Qe,QP,Qb,Qa,Qc,Qd],[Qi,Qf,Qe,Qv,Qw,Qa,Qc,Qd],[Qi,Qf,Qe,Qv,Qb,Qm,Qa,Qc,Qd],[Qi,Qf,Qe,Qv,Qb,Qa,QI,Qc,Qd],[Qi,Qf,Qe,QZ,Qb,Qa,Qc,Qd],[Qi,Qf,Qe,QZ,Qa,Qc,Qd],[Qi,Qf,Qe,KB,Qb,Qa,Qc,Qd],[Qi,Qf,Qe,Qw,Qb,Qm,Qa,Qc,Qd],[Qi,Qf,Qe,Qb,Ki,Qm,Qa,Qc,Qd],[Qi,Qf,Qe,Qb,Qm,QH,Qa,Qc,Qd],[Qi,Qf,Qe,Qb,Qm,Qa,QC,Qd],[Qi,Qf,Qe,Qb,KC,Qa,Qc,Qd],[Qi,Qf,Qe,Qb,JA,Qa,Qc,Qd],[Qi,Qf,Qe,Qb,KD,Qa,Qc,Qd],[Qi,Qf,Qe,Qb,Qa,KE,Qc,Qd],[Qi,Qf,Qe,Qb,Qa,KF,Qc,Qd],[Qi,Qf,Qe,Qb,Qa,QE,Qc,Qd],[Qi,Qf,Qe,Qb,Qa,QI,Qc,Qd],[Qi,Qf,Qe,Qb,Qa,Qx,Qc,Qd],[Qi,Qf,Qe,Qb,Qa,Qc,JB],[Qi,Qq,Qb,Qa,Qc,Qd],[Qi,Qk,Qj,Qb,Qa,Qc,Qd],[Qi,Qk,Qv,Qb,Qa,Qc,Qd],[Qi,Qk,Qw,Qb,Qa,Qc,Qd],[Qi,Qk,Qb,Qm,Qa,Qc,Qd],[Qi,Qk,Qb,QH,Qa,Qc,Qd],[Qi,Qk,Qb,Qa,JE,Qc,Qd],[Qi,Qk,Qb,Qa,Qc,QC,Qd],[Uq,Qf,Qe,Qb,Qa,Qc,Qd]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_8_5 : LevelN true c0_T 8 c0_d_8_5 := levelStep_fast (nl := 901) (nx := c0_x_7) (decHints c0_P 1915 [1083755484966870786,17298343808855236355,17444181891684049250,1343847236857700706,5616406813050233586,1855873312860533414,17400809592348288223,801652971693844045,12980546010947478256,3617011468428525759,160655947544145970,5618841827272755906,11686264671622263222,13136420808170872591,3910214913422681311,1449914696694702815,1373344741495804959,11736123767858619615,12951143025849544176,2512792757261697595,17567828829378334204,17374908335241806381,16127141717817161293,2430838914733258563,17997544104667321375,1846264074717040562,6954776195983581919,4635382969119432944,3476916415963873352,5206803018955112532,13565815004309223362,4982461368053826546,9972341201750063202,7936150788055004383,12395810557842664300,844291935413390259,8421487546343912671,4268832353228360901,10305082827795573868,17351357216007120370,2953903044929198909,18379161487953786079,288566007461470016,4467148236942308575,16086210697924834948,17394719114882055028,14055624763902835744,90432817599204297,3892141352132337412,3390001106873705435,16072133742020311823,3527642178598450292,220449186295904192,17735210727272231154,12693428508157501488,13503162802581806576,793339279345401336,217870932539017392,16069692890492371971,4669625118405432948,626071597632368845,17994848106328847583,12697932085359228957,850966993118224134,8421459380398162399,17307262814441638008,16086287359172014193,2265461747618488066,12390914420504846093,4604453365474308139,5615993065395142128,157959277010159783,11517760266208337667,5778176665562710796,16071170996224307760,8421473061045280372,5796186301220829999,12961085065721295035,18123856004680528117,7062505486586917424,12990437346502556512,17776797400068054795,179058238283756080,3107593096496514271,2487358095279803888,852551731428201695,4630315354482115807,294129826714373616,6503044020313579268,1008613761341346386,12352330641439740989,3511435672302629819,10898132103593013983,17582388575795540941,4890868485558593613,3526898032768638777,18027681657952408609,3039350950863267917,7268643007693497055,8463634801597811471,16069972694921953408,6771871083231450740,13490739065670102196,12695708595237683971,8421463933093688587,8668858294182350935,5616050436629886175,13506414064234399623,1005434136039982784,3761750644463977085,2234912985275449396,16077887455562845689,6018180228834265460,17442589993016758352,5210088673290227826,228329200426497072,3134940807117094689,5788678990462911496,17329922114131490015,16111713361162778701,3101419795246133876,12127615502597955619,14703320861462432927,918940278076423664,17351256336482546655,5616185213047057213,5620075478544342984,1118264378453525773,298403732129992183,12476233377928199940,17306635036411038146,18096865507402918221,5899507854534623282,558519454945788024,4999240927850726179,17585909220371072960,17540737503106127373,5616950946403783773,5616889094672198825,3687871734486004041,17586500529837513519,4682499923351031053,17840129529854677233,1374779720591466265,1292729844214506207,10727314961102666177,3311070750166555084,816456512366834086,12199681383417335285,5616863486477020659,12777298274254975433,17705021364190179861,4463567774756888322,17680471459261333343,10727300199033435677,13136426952688641716,15942563554803376027,13167521917016694101,6980558475981096631,15262025371541102394,16811371799894244853,1449892795786318047,17372059691408814594,16095023923369854781,12437620502233159237,18209143035099204539,12343789398133953053,18281200629144337324,170438582405680524,13607269709669795506,17570580578069503193,16092998099696052253,17323975738608557409,16099184828740229453,4558752652346375268,7716563091400685021,17412620381753207675,5616864238096997197,18353539710697156874,15943832547331227459,6871924918639930149,6707537498589033937,1251793922806452737,112907843863142237,17713043662936338721,5616305488382768189,17392212306246029100,17526969544281751873,16089758321113795149,4751638302268791843,12885606764155707425,1375221723309404678,17375170075046367967,3457970661373209677,4018582035958534933,4090639630041428273,148641050300117297,131714088379408146,3590489051407454226,1900765002408858369,4899845415701824735,17325895812650234370,16128787880453564749,16139772299299650756,16094261917442635556,18167510030332843938,13555566731231547307,13977287002403422706,16595197415700428127,5617634495970540223,3832949816940486458,3464097226602771202,1368747799803387724,18344533306595589107,3311452903881700114,17557548654899834778,14186078323885667090,17912187055173583167,5616336153706731853,18132863275398979498,4319455953816837947,17431831016973903071,16121248370623712077,16135214301994418084,5619571583626206789,13033312734316067514,16133932298085813750,16085966969504415603,8930885313673166515,18065309794691429599,1097985287610621734,17874709190515065076,18108400933433100877,18321732900937909471,3665664074778407997,5616235987392656152,6319978628338545131,15149544843056620767,13033271421526335281,6004417803442736637,5619309899853642908,18320479791745392618,16108054238606636589,14186307979414731058,18094106453066268435,16074242269870605535,6651237975247877828,6051234766057362143,16074970908052026131,2292071708000211634,17415221082187947797,17420818333248236365,2688568459235896397,525]) c0_cfg c0_l_7 c0_n_7 rfl (by decide +kernel)
def c0_d_8_6 : List (List Nat) := [[Ur,Qf,Qe,Qb,Qa,Qc,Qd],[Us,Qf,Qe,Qb,Qa,Qc,Qd],[Ut,Qf,Qe,Qb,Qa,Qc,Qd],[Q9,Qf,Qg,Qw,Qa,Qc,Qd],[Q9,Qf,Kr,Qb,Qa,Qc,Qd],[Q9,Qf,Kh,Qb,Qa,Qc,Qd],[Uu,Qf,Qe,Qb,Qa,Qc,Qd],[JY,Qh,Qe,Qb,Qa,Qc,Qd],[JY,Qf,Qg,Qb,Qa,Qc,Qd],[Uv,Qf,Qe,Qb,Qa,Qc,Qd],[Uw,Qf,Qe,Qb,Qa,Qc,Qd],[Ux,Qh,Qe,Qb,Qa,Qc,Qd],[Vv,Qh,Qe,Qb,Qa,Qc,Qd],[Vv,Qf,Qg,Qb,Qa,Qc,Qd],[Uy,Qf,Qe,Qb,Qa,Qc,Qd],[Uz,Qf,Qe,Qb,Qa,Qc,Qd],[VW,Qe,Qb,Qa,YN,Qc,Qd],[Qy,Qf,VO,Qb,Qa,Qc,Qd],[Qy,Qf,Kr,Qb,Qa,Qc,Qd],[Qy,Qf,VP,Qb,Qa,Qc,Qd],[Qy,Qf,Kh,Qb,Qa,Qc,Qd],[Qy,Qf,Qe,QZ,Qa,Qc,Qd],[Qy,Qf,Qe,Qb,Qa,Ju,Qc,Qd],[Qy,Qf,Qe,Qb,Qa,Qc,JB],[Qy,Qg,Qb,Qa,Q2,Qc,Qd],[Qy,Qe,Qb,Qa,Jd,Qc,Qd],[Qy,Qe,Qb,Qa,JL,Qc,Qd],[VX,Qf,Qg,Qb,Qa,Qc,Qd],[UA,Qf,Qe,Qb,Qa,Qc,Qd],[UB,Qf,Qe,Qb,Qa,Qc,Qd],[UC,Qf,Qe,Qb,Qa,Qc,Qd],[Jg,Qh,Qe,Qb,Qa,Qc,Qd],[Jg,Qf,Qg,Qb,Qa,Qc,Qd],[Jg,Qf,Qe,Qb,Qm,Qc,Qd],[Jg,Qf,Qe,Qb,QH,Qc,Qd],[Jg,Qe,Qb,Qa,Jd,Qc,Qd],[UD,Qf,Qe,Qb,Qa,Qc,Qd],[Qh,Qf,Qg,Qe,Qj,Qb,Qa,Qc,Qd],[Qh,Qf,Qg,Qj,Qb,Qa,Qc,Qd],[Qh,Qf,Qe,QO,Qb,Qa,Qc,Qd],[Qh,Qf,Qe,Qj,Qw,Qa,Qc,Qd],[Qh,Qf,Qe,Qj,Qb,Qa,Qc,QT],[Qh,Qf,Qe,QP,Qb,Qa,Qc,Qd],[Qh,Qf,Qe,K0,Qb,Qa,Qc,Qd],[Qh,Qf,Qe,Qb,Qa,QE,Qc,Qd],[Qh,Qf,Qe,Qb,Qa,Ju,Qd],[Qh,Qf,Qe,Qb,Qa,K3,Qc,Qd],[Qh,Qf,Qe,Qb,Qa,QI,Qc,Qd],[Qh,Qf,Qe,Qb,Qa,Qx,Qc,Qd],[Qh,YO,Qe,Qb,Qa,Qc,Qd],[Qh,YP,Qe,Qb,Qa,Qc,Qd],[Qh,JJ,Qe,Qb,Qa,Qc,Qd],[Qh,YQ,Qe,Qb,Qa,Qc,Qd],[Qh,YR,Qe,Qb,Qa,Qc,Qd],[Qh,Vw,Qe,Qb,Qa,Qc,Qd],[Qh,Q1,Qe,Qw,Qa,Qc,Qd],[Qh,JZ,Qe,Qb,Qa,Qc,Qd],[Qh,Vz,Qe,Qb,Qa,Qc,Qd],[Qh,Qz,Qb,Qa,Q0,Qc,Qd],[Qh,V0,Qe,Qb,Qa,Qc,Qd],[Qh,Jh,Qe,Qb,Qa,Qc,Qd],[Qh,Qg,Qe,Qj,Qb,Qa,Qc,Qd],[Qh,Qg,Qq,Qb,Qa,Qc,Qd],[Qh,Qg,QW,Qb,Qa,Qc,Qd],[Qh,Qg,QX,Qb,Qa,Qc,Qd],[Qh,Qg,Qk,Qb,Qa,Qc,Qd],[Qh,Qg,Qj,Qb,Qa,Qc,Qd],[Qh,Qg,Qb,Qa,Js,Qc,Qd],[Qh,Qg,Qb,Qa,Q2,Qc,Qd],[Qh,Qg,Qb,Qa,Jt,Qc,Qd],[Qh,Qg,Qb,Qa,Q0,Qc,Qd],[Qh,Qe,JK,Qb,Qa,Qc,Qd],[Qh,Qe,JK,Qb,Qa,Qd],[Qh,Qe,K4,Qb,Qa,Qc,Qd],[Qh,Qe,V1,Qb,Qa,Qc,Qd],[Qh,Qe,UE,Qb,Qa,Qc,Qd],[Qh,Qe,V3,Qb,Qa,Qc,Qd],[Qh,Qe,YS,Qb,Qa,Qc,Qd],[Qh,Qe,UF,Qb,Qa,Qc,Qd],[Qh,Qe,Ja,Qb,Qa,Qc,Qd],[Qh,Qe,YT,Qb,Qa,Qc,Qd],[Qh,Qe,Qq,Qb,Qa,Qc,Qd],[Qh,Qe,UG,Qb,Qa,Qc,Qd],[Qh,Qe,QX,Qj,Qb,Qa,Qc,Qd],[Qh,Qe,QX,Qv,Qb,Qa,Qc,Qd],[Qh,Qe,QX,Qw,Qb,Qa,Qc,Qd],[Qh,Qe,QX,Qb,Qm,Qa,Qc,Qd],[Qh,Qe,QX,Qb,QH,Qa,Qc,Qd],[Qh,Qe,Qk,Qj,Qb,Qa,Qc,Qd],[Qh,Qe,Qk,Qv,Qb,Qa,Qc,Qd],[Qh,Qe,Qk,Qw,Qb,Qa,Qc,Qd],[Qh,Qe,Qk,Qb,Qm,Qa,Qc,Qd],[Qh,Qe,Qk,Qb,QH,Qa,Qc,Qd],[Qh,Qe,QO,Qb,Qa,Qc,Qd],[Qh,Qe,Qj,Qw,Qa,Qc,Qd],[Qh,Qe,Qj,Qb,JP,Qa,Qc,Qd],[Qh,Qe,Qj,Qb,JQ,Qa,Qc,Qd],[Qh,Qe,Qj,Qb,JR,Qa,Qc,Qd],[Qh,Qe,Qj,Qb,Qa,Qc,QT],[Qh,Qe,QP,Qb,Qa,Qc,Qd],[Qh,Qe,K0,Qb,Qa,Qc,Qd],[Qh,Qe,UH,Qb,Qa,Qc,Qd],[Qh,Qe,Vx,Qb,Qa,Qc,Qd],[Qh,Qe,VA,Qb,Qa,Qc,Qd],[Qh,Qe,Qb,JP,Qa,Qc,Qd],[Qh,Qe,Qb,YU,Qa,Qc,Qd],[Qh,Qe,Qb,Qm,Js,Qc,Qd],[Qh,Qe,Qb,Qa,QE,Qc,Qd],[Qh,Qe,Qb,Qa,VB,Qc,Qd],[Qh,Qe,Qb,Qa,Ju,Qc,Qd],[Qh,Qe,Qb,Qa,Ju,Qd],[Qh,Qe,Qb,Qa,Jc,Qc,Qd],[Qh,Qe,Qb,Qa,V2,Qc,Qd],[Qh,Qe,Qb,Qa,Vy,Qc,Qd],[Qh,Qe,Qb,Qa,YV,Qc,Qd],[Qh,Qe,Qb,Qa,Jd,Qc,Qd],[Qh,Qe,Qb,Qa,JL,Qc,Qd],[Qh,Qe,Qb,Qa,YW,Qc,Qd],[Qh,Qe,Qb,Qa,K3,Qc,Qd],[Qh,Qe,Qb,Qa,JM,Qc,Qd],[Qh,Qe,Qb,Qa,Jt,Qc,Qd],[Qh,Qe,Qb,Qa,YX,Qc,Qd],[Qh,Qe,Qb,Qa,QI,Qc,Qd],[Qh,Qe,Qb,Qa,Qx,Qc,Qd],[VT,Qz,Qe,Qb,Qa,Qc,Qd],[Kq,Q1,Qe,Qb,Qa,Qc,Qd],[Kq,Qz,Qe,Qb,Qa,Qc,Qd],[Kq,Qe,Qj,Qb,Qa,Qc,Qd],[VU,Qz,Qe,Qb,Qa,Qc,Qd],[Vk,Qe,Qj,Qb,Qa,Qc,Qd],[Vl,Qe,Qj,Qb,Qa,Qc,Qd],[Yp,Qe,Qj,Qb,Qa,Qc,Qd],[Kg,Q1,Qe,Qb,Qa,Qc,Qd],[Kg,Qz,Qe,Qb,Qa,Qc,Qd],[Kg,Qe,Qj,Qb,Qa,Qc,Qd],[Qf,YO,Qe,Qb,Qa,Qc,Qd],[Qf,YP,Qe,Qb,Qa,Qc,Qd],[Qf,UI,Qe,Qb,Qa,Qc,Qd],[Qf,JJ,Qg,Qb,Qa,Qc,Qd],[Qf,JJ,Qg,Qb,Qa,Qd],[Qf,JJ,Qe,Qb,Qm,Qa,Qd],[Qf,YQ,Qe,Qb,Qa,Qc,Qd],[Qf,UJ,Qe,Qb,Qa,Qc,Qd],[Qf,UK,Qe,Qb,Qa,Qc,Qd],[Qf,YR,Qe,Qb,Qa,Qc,Qd],[Qf,Vw,Qg,Qb,Qa,Qc,Qd],[Qf,UL,Qe,Qb,Qa,Qc,Qd],[Qf,VY,Qg,Qb,Qa,Qc,Qd],[Qf,UM,Qe,Qb,Qa,Qc,Qd],[Qf,QJ,Qe,Qj,Qb,Qa,Qc,Qd],[Qf,QJ,Qe,Qv,Qb,Qa,Qc,Qd],[Qf,QJ,Qe,Qw,Qb,Qa,Qc,Qd],[Qf,QJ,Qe,Qb,Qm,Qa,Qc,Qd],[Qf,QJ,Qe,Qb,Qm,Qa,Qd],[Qf,QJ,Qe,Qb,QH,Qa,Qc,Qd],[Qf,UN,Qe,Qb,Qa,Qc,Qd],[Qf,UO,Qe,Qb,Qa,Qc,Qd],[Qf,JZ,Qg,Qb,Qa,Qc,Qd],[Qf,UP,Qe,Qb,Qa,Qc,Qd],[Qf,UQ,Qe,Qb,Qa,Qc,Qd]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_8_6 : LevelN true c0_T 8 c0_d_8_6 := levelStep_fast (nl := 901) (nx := c0_x_7) (decHints c0_P 1585 [12997550085432864850,6560089899878259523,9259471478939579428,12704196065407041664,6200876454062866496,270339329911496179,2322772205886489100,216403954652153864,4792463462156403213,4774451682195161730,2373424826187783938,1118264358044975234,17498822045876924935,2595430517458348365,4991435501261193800,4774011628379459611,5205919836238914783,5205884415039001154,511647560079684162,3430984232626580652,12359856823636308991,16137225138873056758,13479043959585944325,1094291111484060400,595729552042423032,14114006458390569131,16089962210655970993,5617366283470964577,531951744345825252,198264518005878923,5617874433458418539,16069697031039672158,13432880126338274932,16099114160768451833,9580572917785032420,12694522924785141936,16116164240651295654,5618210708401098081,964297308674055957,12329361026017259659,1732400051528404473,657247351929270768,2315506477563770655,441107063248979743,2157804222737753311,17298905714707724472,2234647617246824221,17780214255801852,194592528317414431,17487629587642588971,5616322102148461330,8421453264789495726,198380428394963083,110557116122464625,5616306816533271100,2157948751376552509,459612423189622789,2812228247088099591,8151533554689845035,16119505482505004833,18136120473588791508,4571277501711466675,9502320418756799243,104006636724416610,15339004213638037983,12889052762898701814,9297726408106186692,16370020054315388401,2880084878724640241,18411242549658349831,2157249970610238253,16113120741180253961,3421378855098511505,17362204544077745663,14705182904501421901,8952098263733386736,72480304596705025,8076354578423219224,15339051948662260740,8246820949762994805,8102104265114312512,195650502523908208,12826657626702423809,104041239216398706,18218431652736893407,8841374283711109149,5034931663663148048,17837877612680293404,16069193092349791565,7840008228141723923,15339127230909320384,16095817648369295133,4818718516421014723,8003477166143393266,16081877071980073000,3312519653414007042,4463999702982013236,17816766861345228112,17518479042247783328,1297616245925997901,15338998713108533266,3313438622201601853,16083889316174093243,18066967616719694305,17234707012009448541,1431981999850315640,15339014228382137845,18144796387803137740,7948276477700689485,18144858029217824245,2378253503079334957,16491986457116982513,16122025960242378489,16083763026583557442,9520030181393192451,3599007200013400591,2315115861105829087,5642431698191843617,12889244056750009843,2158165686379355580,15339096732049932990,17327069553119088125,7710937494552270669,5616059337311966431,5034952150385164647,4587878407784368844,4090358082124580539,3388596734255673516,17341966583091627273,15339097243364905139,8421458963874598399,17358244514493370455,8421464542211495501,4039149058499051640,8118865811676381312,16074048618382165768,1214597178095499232,16100914314687348994,10902636365054079460,506465077343608608,2375143986014138145,13945608460739248607,513698656656903672,3387143212458759391,2606179803747517113,12704600723558449711,3178893454112775956,378456485832864219,13974740613837832527,17487525140193535199,17574416918380586829,16078052215113287245,1348583046567820260,8118907251661344240,14011291918777761808,778212198387346186,507444149177073867,16203672098465434625,14700038401507332796,14419955461371215344,9668983351162962289,15339121871879986962,14423572462177039859,17443022812721454516,368717457424249490,1004375915801641600,10588913659789445174,12352717836175321857,3603454719283054047,7218701474827976399,17539336854347575471,2107107438878867277,5616539450603335855,12822294534963965743,15055817299968716975,3471709016417062385,1676147249424520159,4697625711101665043,18299496616267096977,5616852903675364157,12822236463938613615,1143091949234885104,17644829758993681906,3314001571956776725,16078114694166089691,5620319570320293860,2157628077155475247,5617082609802539289,4697625711149768591,3571158735927333122,986533594061804721,459103515698727455,1287860228515234075,3605249]) c0_cfg c0_l_7 c0_n_7 rfl (by decide +kernel)
def c0_d_8_7 : List (List Nat) := [[Qf,UR,Qg,Qb,Qa,Qc,Qd],[Qf,Vz,Qg,Qb,Qa,Qc,Qd],[Qf,US,Qe,Qb,Qa,Qc,Qd],[Qf,UT,Qe,Qb,Qa,Qc,Qd],[Qf,VR,Qb,Qa,YY,Qc,Qd],[Qf,Qz,Qe,QZ,Qa,Qc,Qd],[Qf,Qz,Qe,Qb,Qa,Jv,Qc,Qd],[Qf,Qz,Qe,Qb,Qa,Qc,JB],[Qf,Qz,Qb,Qa,Jc,Qc,Qd],[Qf,Qz,Qb,Qa,JM,Qc,Qd],[Qf,UU,Qe,Qb,Qa,Qc,Qd],[Qf,UV,Qe,Qb,Qa,Qc,Qd],[Qf,UW,Qe,Qb,Qa,Qc,Qd],[Qf,Jh,Qg,Qb,Qa,Qc,Qd],[Qf,Jh,Qe,Qb,Qm,Qc,Qd],[Qf,Jh,Qe,Qb,QH,Qc,Qd],[Qf,Jh,Qb,Qa,Jc,Qc,Qd],[Qf,UX,Qe,Qb,Qa,Qc,Qd],[Qf,Qg,Qe,QO,Qb,Qa,Qc,Qd],[Qf,Qg,Qe,Qj,Qw,Qa,Qc,Qd],[Qf,Qg,Qe,Qj,Qb,Qa,Qc,QT],[Qf,Qg,Qe,QP,Qb,Qa,Qc,Qd],[Qf,Qg,Qe,K1,Qb,Qa,Qc,Qd],[Qf,Qg,Qe,Qb,Qa,QE,Qc,Qd],[Qf,Qg,Qe,Qb,Qa,Jv,Qd],[Qf,Qg,Qe,Qb,Qa,K2,Qc,Qd],[Qf,Qg,Qe,Qb,Qa,QI,Qc,Qd],[Qf,Qg,Qe,Qb,Qa,Qx,Qc,Qd],[Qf,Qg,YZ,Qb,Qa,Qc,Qd],[Qf,Qg,Y0,Qb,Qa,Qc,Qd],[Qf,Qg,JK,Qb,Qa,Qc,Qd],[Qf,Qg,Y1,Qb,Qa,Qc,Qd],[Qf,Qg,Y2,Qb,Qa,Qc,Qd],[Qf,Qg,K4,Qb,Qa,Qc,Qd],[Qf,Qg,UY,Qb,Qa,Qc,Qd],[Qf,Qg,V3,Qb,Qa,Qc,Qd],[Qf,Qg,Y3,Qb,Qa,Qc,Qd],[Qf,Qg,UZ,Qb,Qa,Qc,Qd],[Qf,Qg,Ja,Qb,Qa,Qc,Qd],[Qf,Qg,Y4,Qb,Qa,Qc,Qd],[Qf,Qg,Qq,Qb,Qa,Qc,Qd],[Qf,Qg,U0,Qb,Qa,Qc,Qd],[Qf,Qg,QW,Qj,Qb,Qa,Qc,Qd],[Qf,Qg,QW,Qv,Qb,Qa,Qc,Qd],[Qf,Qg,QW,Qw,Qb,Qa,Qc,Qd],[Qf,Qg,QW,Qb,Qm,Qa,Qc,Qd],[Qf,Qg,QW,Qb,QH,Qa,Qc,Qd],[Qf,Qg,Qk,Qj,Qb,Qa,Qc,Qd],[Qf,Qg,Qk,Qv,Qb,Qa,Qc,Qd],[Qf,Qg,Qk,Qw,Qb,Qa,Qc,Qd],[Qf,Qg,Qk,Qb,Qm,Qa,Qc,Qd],[Qf,Qg,Qk,Qb,QH,Qa,Qc,Qd],[Qf,Qg,QO,Qb,Qa,Qc,Qd],[Qf,Qg,Qj,Qw,Qa,Qc,Qd],[Qf,Qg,Qj,Qb,JQ,Qa,Qc,Qd],[Qf,Qg,Qj,Qb,JO,Qa,Qc,Qd],[Qf,Qg,Qj,Qb,JR,Qa,Qc,Qd],[Qf,Qg,Qj,Qb,Qa,Qc,QT],[Qf,Qg,QP,Qb,Qa,Qc,Qd],[Qf,Qg,K1,Qb,Qa,Qc,Qd],[Qf,Qg,Vx,Qb,Qa,Qc,Qd],[Qf,Qg,U1,Qb,Qa,Qc,Qd],[Qf,Qg,VA,Qb,Qa,Qc,Qd],[Qf,Qg,Qb,JO,Qa,Qc,Qd],[Qf,Qg,Qb,Y5,Qa,Qc,Qd],[Qf,Qg,Qb,Qm,Jt,Qc,Qd],[Qf,Qg,Qb,Qa,QE,Qc,Qd],[Qf,Qg,Qb,Qa,VB,Qc,Qd],[Qf,Qg,Qb,Qa,Y6,Qc,Qd],[Qf,Qg,Qb,Qa,Jc,Qc,Qd],[Qf,Qg,Qb,Qa,Vy,Qc,Qd],[Qf,Qg,Qb,Qa,Jv,Qc,Qd],[Qf,Qg,Qb,Qa,Jv,Qd],[Qf,Qg,Qb,Qa,Jd,Qc,Qd],[Qf,Qg,Qb,Qa,VZ,Qc,Qd],[Qf,Qg,Qb,Qa,K2,Qc,Qd],[Qf,Qg,Qb,Qa,JL,Qc,Qd],[Qf,Qg,Qb,Qa,Js,Qc,Qd],[Qf,Qg,Qb,Qa,Y7,Qc,Qd],[Qf,Qg,Qb,Qa,JM,Qc,Qd],[Qf,Qg,Qb,Qa,Y8,Qc,Qd],[Qf,Qg,Qb,Qa,QI,Qc,Qd],[Qf,Qg,Qb,Qa,Qx,Qc,Qd],[Qf,Kr,Qj,Qb,Qa,Qc,Qd],[Qf,Vm,Qj,Qb,Qa,Qc,Qd],[Qf,Vn,Qj,Qb,Qa,Qc,Qd],[Qf,Yq,Qj,Qb,Qa,Qc,Qd],[Qf,Kh,Qj,Qb,Qa,Qc,Qd],[Qf,Qe,YZ,Qb,Qa,Qc,Qd],[Qf,Qe,Y0,Qb,Qa,Qc,Qd],[Qf,Qe,U2,Qb,Qa,Qc,Qd],[Qf,Qe,JK,Qb,Qm,Qa,Qd],[Qf,Qe,Y1,Qb,Qa,Qc,Qd],[Qf,Qe,U3,Qb,Qa,Qc,Qd],[Qf,Qe,U4,Qb,Qa,Qc,Qd],[Qf,Qe,Y2,Qb,Qa,Qc,Qd],[Qf,Qe,U5,Qb,Qa,Qc,Qd],[Qf,Qe,U6,Qb,Qa,Qc,Qd],[Qf,Qe,QK,Qj,Qb,Qa,Qc,Qd],[Qf,Qe,QK,Qv,Qb,Qa,Qc,Qd],[Qf,Qe,QK,Qw,Qb,Qa,Qc,Qd],[Qf,Qe,QK,Qb,Qm,Qa,Qc,Qd],[Qf,Qe,QK,Qb,Qm,Qa,Qd],[Qf,Qe,QK,Qb,QH,Qa,Qc,Qd],[Qf,Qe,JH,Qq,Qb,Qa,Qc,Qd],[Qf,Qe,U7,Qb,Qa,Qc,Qd],[Qf,Qe,YS,Qb,Qa,Qc,Qd],[Qf,Qe,U8,Qb,Qa,Qc,Qd],[Qf,Qe,Y3,Qb,Qa,Qc,Qd],[Qf,Qe,Jz,Qq,Qb,Qa,Qc,Qd],[Qf,Qe,Jz,Qb,Qa,Qc,Qd],[Qf,Qe,Ja,Qb,Qc,QC,Qd],[Qf,Qe,U9,Qb,Qa,Qc,Qd],[Qf,Qe,Ga,Qb,Qa,Qc,Qd],[Qf,Qe,V4,Qb,Qa,Qc,Qd],[Qf,Qe,YT,Qb,Qa,Qc,Qd],[Qf,Qe,Y4,Qb,Qa,Qc,Qd],[Qf,Qe,Qq,Qj,Qb,Qa,Qc,Qd],[Qf,Qe,Qq,Qv,Qb,Qa,Qc,Qd],[Qf,Qe,Qq,Qw,Qb,Qa,Qc,Qd],[Qf,Qe,Qq,Qb,Qm,Qa,Qc,Qd],[Qf,Qe,Qq,Qb,QH,Qa,Qc,Qd],[Qf,Qe,Qq,Qb,Qa,QC,Qd],[Qf,Qe,Yr,Qb,Qa,Qc,Qd],[Qf,Qe,Jp,Qb,Qa,Qc,Qd],[Qf,Qe,Ys,Qb,Qa,Qc,Qd],[Qf,Qe,JI,Qb,Qa,Qc,Qd],[Qf,Qe,Qk,QO,Qb,Qm,Qa,Qc,Qd],[Qf,Qe,Qk,QO,Qb,Qa,Qc,Qd],[Qf,Qe,Qk,Qj,Qw,Qa,Qc,Qd],[Qf,Qe,Qk,Qj,Qb,Qm,Qa,Qc,Qd],[Qf,Qe,Qk,Qj,Qb,Qa,Qc,Q5,Qd],[Qf,Qe,Qk,Qj,Qb,Qa,Qc,QC,Qd],[Qf,Qe,Qk,Qj,Qb,Qa,Qc,QT],[Qf,Qe,Qk,QP,Qb,Qa,Qc,Qd],[Qf,Qe,Qk,Qv,Qw,Qa,Qc,Qd],[Qf,Qe,Qk,Qv,Qb,Qm,Qa,Qc,Qd],[Qf,Qe,Qk,Qv,Qb,Qa,QI,Qc,Qd],[Qf,Qe,Qk,QZ,Qb,Qa,Qc,Qd],[Qf,Qe,Qk,QZ,Qa,Qc,Qd],[Qf,Qe,Qk,KB,Qb,Qa,Qc,Qd],[Qf,Qe,Qk,Qw,Qb,Qm,Qa,Qc,Qd],[Qf,Qe,Qk,Qb,Ki,Qm,Qa,Qc,Qd],[Qf,Qe,Qk,Qb,Qm,QH,Qa,Qc,Qd],[Qf,Qe,Qk,Qb,Qm,Qa,QC,Qd],[Qf,Qe,Qk,Qb,KC,Qa,Qc,Qd],[Qf,Qe,Qk,Qb,JA,Qa,Qc,Qd],[Qf,Qe,Qk,Qb,KD,Qa,Qc,Qd],[Qf,Qe,Qk,Qb,Qa,KE,Qc,Qd],[Qf,Qe,Qk,Qb,Qa,KF,Qc,Qd],[Qf,Qe,Qk,Qb,Qa,QE,Qc,Qd],[Qf,Qe,Qk,Qb,Qa,QI,Qc,Qd],[Qf,Qe,Qk,Qb,Qa,Qx,Qc,Qd],[Qf,Qe,Qk,Qb,Qa,Qc,JB],[Qf,Qe,Qj,Qb,VH,Qa,Qc,Qd],[Qf,Qe,Qj,Qb,Ve,Qa,Qc,Qd],[Qf,Qe,Qj,Qb,Ke,Qa,Qc,Qd],[Qf,Qe,Qj,Qb,VI,Qa,Qc,Qd],[Qf,Qe,Qj,Qb,Vf,Qa,Qc,Qd],[Qf,Qe,Qj,Qb,Kf,Qa,Qc,Qd]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_8_7 : LevelN true c0_T 8 c0_d_8_7 := levelStep_fast (nl := 901) (nx := c0_x_7) (decHints c0_P 2130 [1063415563736378400,3472553502569210578,2819571311433417218,17493192550165447175,5773679671087468592,16079896719166754288,4674617602091322692,5616310897892590893,4544714841181994999,1819190620373455385,16118486393452803762,752628059844612083,16071669704417843978,17993766633377655860,3514760716959596637,16070764652013864688,15014431295901446405,11585216038086706399,16379011993139743855,16167352800508293148,584892473311102175,17338867490112516256,8578787448035013453,10517909569868905280,3480718487725012767,1134634761966449159,8089836078919331151,2962791377560093455,3116538497213673719,12392814376592016192,12694247947440756191,5616083236157085170,1576185039156227860,3603497636143844849,13891899533121834480,8631222979646489601,4322713806735418372,152876242566401090,9259542121687417375,2883432651933970240,2630860864804628520,15572867053890145404,18267126962418942241,152018601861050763,16107056940705377025,13492420014254045140,10880419484825156528,16072433149100814850,9502335754233642050,16083150175467855671,5791062060017578963,16073392627106454799,3836489224725328901,6318886539551665939,2985610851445329940,18016051314789834512,15930099421903131453,6990167241429954801,1257312660519588623,17385438255272407775,5986146096629781533,15339127561271361203,14631278972212476857,2318456062186296287,16442062573776602591,17548344056304499919,6718793732184199261,15058917713184160975,12708578717839991041,17380609080429647327,91720242606301132,17366668445718142773,3737725310955398173,1088113204411626258,17405585868795748371,14919564816148574301,12318288644750466480,17583706177843310850,12042048917785817421,16112474019428781552,16071007585314927877,13478062116842556724,17785804566238792624,17508792162225718365,17311874286231335099,12734996239871081789,15266926768487648009,361718294700227000,12690267773914772484,506661644796976633,4646856431604604404,4647856035968446651,17586187612575171771,14132845321528688397,2904245625232770993,8164454403608932416,17438928278765040130,152888202932192333,5616272543196557855,13264931447756747437,9574379863409148034,325630909723689028,321941415796052447,3557263489177159716,17329907098346849404,4616215737831620979,14157940915762988255,1504079533878233009,13768715665511482040,2314895378096348667,2021165298441405663,16072433285795942064,15266935284525877715,13534406551047702218,15266935284525434894,16072433285795942076,9527679443178900947,15171825755322766340,2315398853039731754,2445491920963568159,153110352631045920,14680605293331316155,206314265635053499,6772797683384897330,17699531311355392369,11240368931559697725,1932571530558445023,5606761698614526198,16929917065825743873,1248306186767651807,4835229769124929299,4464234771211434305,15086481611532742963,15208553631476113713,6770058274432687880,16076748818521912177,17997245152893015185,5268637712892620848,17461264520708322015,16239401127705170269,6472481842241266399,17515413887377879003,1085537169746030941,16092027709157216287,3547415796116225829,16074845566306157233,158034398404117186,4621682246300119809,10165217825386716944,10321673456092953215,12101491821547306481,13897847372622578399,15202828894087524120,3110042886897573156,13999486897990681111,14759668017911430326,7840008239764680182,13258665458523299836,17407861577787399667,16122954814297424989,6623936471481949443,11699779149019673487,14428965324976569841,4463927314930097651,6771203680415608606,11600328018232532914,2120975587027710193,8642466918736720130,1680651725225481183,6489645616451477267,1370184114025140052,4463407938487255609,9393932563677000003,11600890968159351089,13551646876471720897,3311115898848394241,11880224177418465623,17515367156827922687,1390818373863014921,13897839404476121823,2160362086265368344,1967494672977944409,17379673687272135183,2159786148464896845,17453101243653103977,18141307553154296093,2120942601678830413,11598093810750394386,1274263134857699569,5971624800474750736,16230393619879878427,16734805929002922498,13033321343040306673,5642434948039712246,423121879937703819,4607532039441086891,4587566749743783983,8885025419606336934,423118163581727562,6769476012724646908,18032114801660785538,16096812800904517693,4722954391586291440,17412316948523249921,5618893588745152573,1858837744175563163,3701379048920519647,5383172913034781690,1431881674535496876,18209238428252237868,5619611210845385059,6321590900605930171,18236165249632634335,16076226220168184563,13033321357308280707,9101199461861301756,423121880038367115,4548985245895883182,4547160482531927039,17405115111973741557,17366498841353050957,17516842970753512973,3107742462877205341,12201341776945364896,5737633215856751839,4549076273851604906,11647704187489330431,2418930937372846671,1680933008512712993,11461712999850624223,4883273202663515134,16084078443162890497,4466504163181588549,5498320353660629331,15704336597345435969,13470583287644442099,81381917806403347,17429738759870546209,1162211430759264738,1162211605719867155,4583624268752818963,5616362504894550549,7201538520427788716,16073366930613620209,16128787878365952864,16128789827407707332,657289283779165957,70247732976941343,16128338020197990207,6900076899930058178,6890030174182329845,284294118602006005,6768979510230189040,12583044116566503427,6027222161741788639,1251432132395159027,17510878272537628153,11033251055607485277,11033245373368065523,16090512877001334259,2158146651424684433,2593033185509897113,16074424229541523713,2158882144335941779,17874429283580840617,12727292034762415917,10655236370305319182,7268714926571456433,3515911402081135377,12388148768686338064,2108197633133761419,13461412913398473695,3312127873599122184,2157295466089016319,16419847410314919976,12972267025961891513,16069972723639302331,2787]) c0_cfg c0_l_7 c0_n_7 rfl (by decide +kernel)
def c0_d_8_8 : List (List Nat) := [[Qf,Qe,Qj,Qb,JN,Qa,Qc,Qd],[Qf,Qe,Qj,Qb,VJ,Qa,Qc,Qd],[Qf,Qe,Qj,Qb,JP,Qa,Qc,Qd],[Qf,Qe,Qj,Qb,VK,Qa,Qc,Qd],[Qf,Qe,Qj,Qb,JO,Qa,Qc,Qd],[Qf,Qe,Qj,Qa,Qx,Qc,Qd],[Qf,Qe,Qj,Qx,Qc,Qd],[Qf,Qe,Gb,Qb,Qa,Qc,Qd],[Qf,Qe,Gc,Qb,Qa,Qc,Qd],[Qf,Qe,Kz,Qb,Qa,Qc,Qd],[Qf,Qe,Qv,Qa,Qx,Qc,Qd],[Qf,Qe,QZ,Gd,Qa,Qc,Qd],[Qf,Qe,QZ,Ge,Qa,Qc,Qd],[Qf,Qe,QZ,Qa,Q2,Qc,Qd],[Qf,Qe,QZ,Qa,Q0,Qc,Qd],[Qf,Qe,Qb,Gf,Qa,Qc,Qd],[Qf,Qe,Qb,Gg,Qa,Qc,Qd],[Qf,Qe,Qb,Gh,Qa,Qc,Qd],[Qf,Qe,Qb,Gi,Qa,Qc,Qd],[Qf,Qe,Qb,J6,Qa,Qc,Qd],[Qf,Qe,Qb,J7,Qa,Qc,Qd],[Qf,Qe,Qb,Ke,Qa,Qc,Qd],[Qf,Qe,Qb,Gj,Qa,Qc,Qd],[Qf,Qe,Qb,Gk,Qa,Qc,Qd],[Qf,Qe,Qb,YD,Qa,Qc,Qd],[Qf,Qe,Qb,Kf,Qa,Qc,Qd],[Qf,Qe,Qb,Gl,Qa,Qc,Qd],[Qf,Qe,Qb,Gm,Qa,Qc,Qd],[Qf,Qe,Qb,YK,Qa,Qc,Qd],[Qf,Qe,Qb,JP,Qa,Qc,Qd],[Qf,Qe,Qb,Gn,Qa,Qc,Qd],[Qf,Qe,Qb,Go,Qa,Qc,Qd],[Qf,Qe,Qb,YU,Qa,Qc,Qd],[Qf,Qe,Qb,JO,Qa,Qc,Qd],[Qf,Qe,Qb,Gp,Qa,Qc,Qd],[Qf,Qe,Qb,Gq,Qa,Qc,Qd],[Qf,Qe,Qb,Y5,Qa,Qc,Qd],[Qf,Qe,Qb,Qm,Jc,Qc,Qd],[Qf,Qe,Qb,Qm,Jd,Qc,Qd],[Qf,Qe,Qb,Qm,Js,Qc,Qd],[Qf,Qe,Qb,Qm,Jt,Qc,Qd],[Qf,Qe,Qb,Qm,QI,Qc,Qd],[Qf,Qe,Qb,Qm,Qx,Qc,Qd],[Qf,Qe,Qb,QH,Jc,Qc,Qd],[Qf,Qe,Qb,QH,Jd,Qc,Qd],[Qf,Qe,Qb,Qa,QE,QC,Qd],[Qf,Qe,Qb,Qa,Gr,Qc,Qd],[Qf,Qe,Qb,Qa,Gs,Qc,Qd],[Qf,Qe,Qb,Qa,J8,Qc,Qd],[Qf,Qe,Qb,Qa,KT,Qc,Qd],[Qf,Qe,Qb,Qa,Gt,Qc,Qd],[Qf,Qe,Qb,Qa,Gu,Qc,Qd],[Qf,Qe,Qb,Qa,Gv,Qc,Qd],[Qf,Qe,Qb,Qa,Y6,Qc,Qd],[Qf,Qe,Qb,Qa,Gw,Qc,Qd],[Qf,Qe,Qb,Qa,Ju,QC,Qd],[Qf,Qe,Qb,Qa,YE,Qc,Qd],[Qf,Qe,Qb,Qa,Gx,Qc,Qd],[Qf,Qe,Qb,Qa,Gy,Qc,Qd],[Qf,Qe,Qb,Qa,Gz,Qc,Qd],[Qf,Qe,Qb,Qa,GA,Qc,Qd],[Qf,Qe,Qb,Qa,GB,Qc,Qd],[Qf,Qe,Qb,Qa,YV,Qc,Qd],[Qf,Qe,Qb,Qa,GC,Qc,Qd],[Qf,Qe,Qb,Qa,Jv,QC,Qd],[Qf,Qe,Qb,Qa,YL,Qc,Qd],[Qf,Qe,Qb,Qa,GD,Qc,Qd],[Qf,Qe,Qb,Qa,GE,Qc,Qd],[Qf,Qe,Qb,Qa,GF,Qc,Qd],[Qf,Qe,Qb,Qa,GG,Qc,Qd],[Qf,Qe,Qb,Qa,GH,Qc,Qd],[Qf,Qe,Qb,Qa,GI,Qc,Qd],[Qf,Qe,Qb,Qa,GJ,Qc,Qd],[Qf,Qe,Qb,Qa,YM,Qc,Qd],[Qf,Qe,Qb,Qa,GK,Qc,Qd],[Qf,Qe,Qb,Qa,JL,QC,Qd],[Qf,Qe,Qb,Qa,GM,Qc,Qd],[Qf,Qe,Qb,Qa,GN,Qc,Qd],[Qf,Qe,Qb,Qa,GO,Qc,Qd],[Qf,Qe,Qb,Qa,YW,Qc,Qd],[Qf,Qe,Qb,Qa,GP,Qc,Qd],[Qf,Qe,Qb,Qa,Q2,Qc,JB],[Qf,Qe,Qb,Qa,GQ,Qc,Qd],[Qf,Qe,Qb,Qa,GR,Qc,Qd],[Qf,Qe,Qb,Qa,GS,Qc,Qd],[Qf,Qe,Qb,Qa,GT,Qc,Qd],[Qf,Qe,Qb,Qa,GU,Qc,Qd],[Qf,Qe,Qb,Qa,YF,Qc,Qd],[Qf,Qe,Qb,Qa,GV,Qc,Qd],[Qf,Qe,Qb,Qa,JM,QC,Qd],[Qf,Qe,Qb,Qa,GW,Qc,Qd],[Qf,Qe,Qb,Qa,GX,Qc,Qd],[Qf,Qe,Qb,Qa,GY,Qc,Qd],[Qf,Qe,Qb,Qa,Y8,Qc,Qd],[Qf,Qe,Qb,Qa,GZ,Qc,Qd],[Qf,Qe,Qb,Qa,Q0,Qc,JB],[Qf,Qe,Qb,Qa,G0,Qc,Qd],[Qf,Qe,Qb,Qa,G1,Qc,Qd],[Qf,Qe,Qb,Qa,G2,Qc,Qd],[Qf,Qe,Qb,Qa,G3,Qc,Qd],[Qf,Qe,Qb,Qa,G4,Qc,Qd],[Qf,Qe,Qb,Qa,Kc,Qc,Qd],[Qf,Qe,Qb,Qa,KA,Qc,Qd],[Qf,Qe,Qb,Qa,G5,Qc,Qd],[Qf,Qe,Qb,Qa,G6,Qc,Qd],[Qf,Qe,Qb,Qa,G7,Qc,Qd],[Qf,Qe,Qb,Qa,G8,Qc,Qd],[Qf,Vo,Qj,Qb,Qa,Qc,Qd],[Qf,Vp,Qj,Qb,Qa,Qc,Qd],[Vq,Qe,Qj,Qb,Qa,Qc,Qd],[Vr,Qe,Qj,Qb,Qa,Qc,Qd]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_8_8 : LevelN true c0_T 8 c0_d_8_8 := levelStep_fast (nl := 901) (nx := c0_x_7) (decHints c0_P 731 [17776810791962795824,3839668285253573921,7784109954704265323,1210320183793911488,385407344394509808,12730783746597053407,1194281609831607066,7825978089486040560,2157295462345895084,16419848715984978087,14534448174314942525,17311874284888967878,16092309237230726717,410392725088499204,16134512834746552799,186429753221051957,15514333251776630258,16073450364092450015,10787322732905099797,17707188223404905439,1058375615095032093,16139016436789063755,339833615796795189,13880408443615162379,3881832733682507260,409995056386166264,289357380471496993,1160525387101504527,12685237930198888480,351161327653543687,17484344853085375994,190644299747009373,1207210014470242562,5931945439059980747,1166763883005825810,7802434536826235908,5991242513462849780,12429387351404590164,3116756555666611986,1358716761963082418,17356662966037713452,12772805848853655219,12732321710981720866,4646380129704683442,6770040593270641666,5617120428596772913,5619144192946991288,3881903102606237632,4616361506400914940,16162853045524909552,6638344471792407775,17315775649644432880,5405639014055040223,2157289108535968176,16071339245335986400,10172227155480785941,2445491923883598320,16491918021929119787,3976452731891146510,3151398253153955605,3139838728689873584,5863111657105932976,298069163789726768,11242415204760224868,260130169186966997,5876086938524463795,1160171254808047696,13968791322799207408,1202743679322365362,3104810688503546736,3653278921325925040,4705984540903292992,2035698839197700160,290399141837124731,9548766537121379332,1950253265819073776,1504188385477320449,9965887640894262768,28392763086095839,2445500837024887298,12694401534733234219,14630717663450704690,12730333367529049280,1058464725151566860,13887782301237899468,49536780]) c0_cfg c0_l_7 c0_n_7 rfl (by decide +kernel)
def c0_d_8 : List (List Nat) := ((((((((c0_d_8_0 ++ c0_d_8_1) ++ c0_d_8_2) ++ c0_d_8_3) ++ c0_d_8_4) ++ c0_d_8_5) ++ c0_d_8_6) ++ c0_d_8_7) ++ c0_d_8_8)
theorem c0_l_8 : LevelN true c0_T 8 c0_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append c0_l_8_0 c0_l_8_1) c0_l_8_2) c0_l_8_3) c0_l_8_4) c0_l_8_5) c0_l_8_6) c0_l_8_7) c0_l_8_8)
def c0_x_8 := toC16 c0_d_8
set_option maxRecDepth 32768 in
theorem c0_n_8 : 1391 = c0_d_8.length := by decide +kernel
def c0_d_9_0 : List (List Nat) := [[Kj,QV,Qf,Qe,Qb,Qa,Qc,Qd],[Kj,Qp,Qf,Qe,Qb,Qa,Qc,Qd],[Kj,Qf,Q1,Qe,Qb,Qa,Qc,Qd],[Kj,Qf,Qz,Qe,Qb,Qa,Qc,Qd],[Kj,Qf,Qe,Qj,Qb,Qa,Qc,Qd],[Kk,QU,Qf,Qe,Qb,Qa,Qc,Qd],[Kk,Qp,Qf,Qe,Qb,Qa,Qc,Qd],[Kk,Q9,Qf,Qe,Qb,Qa,Qc,Qd],[Kk,Qy,Qf,Qe,Qb,Qa,Qc,Qd],[Kk,Qf,Qe,Qj,Qb,Qa,Qc,Qd],[JC,QU,Qf,Qe,Qb,Qa,Qc,Qd],[JC,QV,Qf,Qe,Qb,Qa,Qc,Qd],[JC,Qs,Qf,Qe,Qb,Qa,Qc,Qd],[JC,QR,Qf,Qe,Qb,Qa,Qc,Qd],[JC,Qt,Qf,Qe,Qb,Qa,Qc,Qd],[JC,QS,Qf,Qe,Qb,Qa,Qc,Qd],[JC,Qi,Qf,Qe,Qb,Qa,Qc,Qd],[JC,Qy,Qf,Qe,Qb,Qa,Qc,Qd],[JC,Qf,Qz,Qe,Qb,Qa,Qc,Qd],[JC,Qf,Qe,Qk,Qb,Qa,Qc,Qd],[JC,Qf,Qe,Qb,Qa,Q2,Qc,Qd],[JC,Qf,Qe,Qb,Qa,Q0,Qc,Qd],[QF,QU,Qf,Qe,Qb,Qa,Qc,Qd],[QF,QV,Qf,Qe,Qb,Qa,Qc,Qd],[QF,Qp,Qf,Qe,Qb,Qa,Qc,Qd],[QF,Ql,Qf,Qe,Qb,Qa,Qd],[QF,Qs,Qf,Qe,Qb,Qa,Qc,Qd],[QF,JF,Qf,Qe,Qb,Qa,Qc,Qd],[QF,QR,Qf,Qe,Qb,Qa,Qc,Qd],[QF,Qt,Qf,Qe,Qb,Qa,Qc,Qd],[QF,JG,Qf,Qe,Qb,Qa,Qc,Qd],[QF,QS,Qf,Qe,Qb,Qa,Qc,Qd],[QF,Qi,Qf,Qe,Qb,Qa,Qc,Qd],[QF,Q9,Qf,Qe,Qb,Qa,Qc,Qd],[QF,Qy,Qf,Qe,Qb,Qa,Qc,Qd],[QF,Qf,Q1,Qe,Qb,Qa,Qc,Qd],[QF,Qf,Qz,Qe,Qb,Qa,Qc,Qd],[QF,Qf,Qe,Qk,Qb,Qa,Qc,Qd],[QF,Qf,Qe,Qj,Qb,Qa,Qc,Qd],[QF,Qf,Qe,Qb,Qa,Q2,Qc,Qd],[QF,Qf,Qe,Qb,Qa,Q0,Qc,Qd],[JD,QU,Qf,Qe,Qb,Qa,Qc,Qd],[JD,QV,Qf,Qe,Qb,Qa,Qc,Qd],[JD,Qs,Qf,Qe,Qb,Qa,Qc,Qd],[JD,QR,Qf,Qe,Qb,Qa,Qc,Qd],[JD,Qt,Qf,Qe,Qb,Qa,Qc,Qd],[JD,QS,Qf,Qe,Qb,Qa,Qc,Qd],[JD,Qi,Qf,Qe,Qb,Qa,Qc,Qd],[JD,Qy,Qf,Qe,Qb,Qa,Qc,Qd],[JD,Qf,Qz,Qe,Qb,Qa,Qc,Qd],[JD,Qf,Qe,Qk,Qb,Qa,Qc,Qd],[JD,Qf,Qe,Qb,Qa,Q2,Qc,Qd],[JD,Qf,Qe,Qb,Qa,Q0,Qc,Qd],[Yt,Ql,Qf,Qe,Qb,Qa,Qc,Qd],[Yu,Ql,Qf,Qe,Qb,Qa,Qc,Qd],[VN,Ql,Qf,Qe,Qb,Qa,Qc,Qd],[QU,QV,Qf,Qe,Qb,Qa,Qc,Qd],[QU,Qp,Qf,Qe,Qb,Qa,Qc,Qd],[QU,Ql,Qf,Qe,Qb,Qa,Qc,Qd],[QU,QG,Qf,Qe,Qb,Qa,Qc,Qd],[QU,Qn,Qf,Qb,Qa,Qc,Qd],[QU,QS,Qe,Qb,Qa,Qc,Qd],[QU,Qo,Qe,Qb,Qa,Qc,Qd],[QU,Qf,Q1,Qe,Qb,Qa,Qc,Qd],[QU,Qf,Qz,Qe,Qb,Qa,Qc,Qd],[QU,Qf,Qg,Qe,Qb,Qa,Qc,Qd],[QU,Qf,Qg,Qb,Qa,Qc,Qd],[QU,Qf,J0,Qe,Qb,Qa,Qc,Qd],[QU,Qf,Qe,Qj,Qb,Qa,Qc,Qd],[QU,Qf,Qe,Qv,Qb,Qa,Qc,Qd],[QU,Qf,Qe,Qw,Qb,Qa,Qc,Qd],[QU,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[QU,Qf,Qe,Qb,QH,Qa,Qc,Qd],[QU,Qf,Qe,Qb,Qa,JE,Qc,Qd],[QU,Qf,Qe,Qb,Qa,Qc,QC,Qd],[VQ,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[VS,Ql,Qf,Qe,Qb,Qa,Qc,Qd],[QV,Qp,Qf,Qe,Qb,Qa,Qc,Qd],[QV,Ql,Qf,Qe,Qb,Qa,Qc,Qd],[QV,QG,Qf,Qe,Qb,Qa,Qc,Qd],[QV,QR,Qf,Qb,Qa,Qc,Qd],[QV,Qn,Qf,Qb,Qa,Qc,Qd],[QV,Qo,Qe,Qb,Qa,Qc,Qd],[QV,Q9,Qf,Qe,Qb,Qa,Qc,Qd],[QV,Qy,Qf,Qe,Qb,Qa,Qc,Qd],[QV,Qh,Qf,Qe,Qb,Qa,Qc,Qd],[QV,Qh,Qe,Qb,Qa,Qc,Qd],[QV,J1,Qf,Qe,Qb,Qa,Qc,Qd],[QV,Qf,Qe,Qj,Qb,Qa,Qc,Qd],[QV,Qf,Qe,Qv,Qb,Qa,Qc,Qd],[QV,Qf,Qe,Qw,Qb,Qa,Qc,Qd],[QV,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[QV,Qf,Qe,Qb,QH,Qa,Qc,Qd],[QV,Qf,Qe,Qb,Qa,JE,Qc,Qd],[QV,Qf,Qe,Qb,Qa,Qc,QC,Qd],[VV,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[KY,Qf,Qe,Qb,Qa,Qc,Qd],[QL,Ql,Qf,Qe,Qb,Qa,Qc,Qd],[QL,Qf,Qe,Qb,Qa,Qc,Qd],[Qp,Ql,Qf,Qe,Qb,Qa,Qc,Qd],[Qp,Qs,Qf,Qe,Qb,Qa,Qc,Qd],[Qp,QR,Qf,Qe,Qb,Qa,Qc,Qd],[Qp,Qn,Qf,Qe,Qb,Qa,Qc,Qd],[Qp,Qn,Qf,Qb,Qa,Qc,Qd],[Qp,Qt,Qf,Qe,Qb,Qa,Qc,Qd],[Qp,QS,Qf,Qe,Qb,Qa,Qc,Qd],[Qp,Qo,Qf,Qe,Qb,Qa,Qc,Qd],[Qp,Qo,Qe,Qb,Qa,Qc,Qd],[Qp,Qi,Qf,Qe,Qb,Qa,Qc,Qd],[Qp,Qy,Qf,Qe,Qb,Qa,Qc,Qd],[Qp,Y9,Qf,Qe,Qb,Qa,Qc,Qd],[Qp,Qh,Qf,Qe,Qb,Qa,Qc,Qd],[Qp,Qh,Qe,Qb,Qa,Qc,Qd],[Qp,Qf,Za,Qe,Qb,Qa,Qc,Qd],[Qp,Qf,Qz,Qe,Qb,Qa,Qc,Qd],[Qp,Qf,Zb,Qe,Qb,Qa,Qc,Qd],[Qp,Qf,Qg,Qe,Qb,Qa,Qc,Qd],[Qp,Qf,Qg,Qb,Qa,Qc,Qd],[Qp,Qf,Qe,Zc,Qb,Qa,Qc,Qd],[Qp,Qf,Qe,Qk,Qb,Qa,Qc,Qd],[Qp,Qf,Qe,Qj,Qa,Qc,Qd],[Qp,Qf,Qe,Qv,Qa,Qc,Qd],[Qp,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[Qp,Qf,Qe,Qb,Qa,QE,Qc,Qd],[Qp,Qf,Qe,Qb,Qa,Q2,Qc,Qd],[Qp,Qf,Qe,Qb,Qa,Q0,Qc,Qd],[Qp,Qf,Qe,Qb,Qa,Qc,Jy,Qd],[Qp,Qf,Qe,Qb,Qa,Qc,Vs,Qd],[Qp,Qf,Qe,Qb,Qa,Qc,Vt,Qd],[Qp,Qf,Qe,Qb,Qa,Qc,QC,Qd],[QN,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[QN,Qf,Qe,Qb,Qa,Qc,Qd],[J9,Ql,Qf,Qe,Qb,Qa,Qc,Qd],[Ql,QG,Qf,Qe,Qb,Qa,Qc,Qd],[Ql,Qs,Qf,Qe,Qb,Qa,Qc,Qd],[Ql,JF,Qf,Qe,Qb,Qa,Qc,Qd],[Ql,QR,Qf,Qe,Qb,Qa,Qc,Qd],[Ql,Qn,Qf,Qe,Qb,Qa,Qc,Qd],[Ql,Qn,Qf,Qb,Qa,Qc,Qd],[Ql,KI,Qf,Qe,Qb,Qa,Qc,Qd],[Ql,Qt,Qf,Qe,Qb,Qa,Qc,Qd],[Ql,JG,Qf,Qe,Qb,Qa,Qc,Qd],[Ql,QS,Qf,Qe,Qb,Qa,Qc,Qd],[Ql,Qo,Qf,Qe,Qb,Qa,Qc,Qd],[Ql,Qo,Qe,Qb,Qa,Qc,Qd],[Ql,KJ,Qf,Qe,Qb,Qa,Qc,Qd],[Ql,Qi,Qf,Qe,Qb,Qa,Qc,Qd],[Ql,Q9,Qf,Qe,Qb,Qa,Qc,Qd],[Ql,Qy,Qf,Qe,Qb,Qa,Qc,Qd],[Ql,VM,Qf,Qe,Qb,Qa,Qc,Qd],[Ql,Qh,Qf,Qe,Qb,Qa,Qc,Qd],[Ql,Qh,Qe,Qb,Qa,Qc,Qd],[Ql,J1,Qf,Qe,Qb,Qa,Qc,Qd],[Ql,Qf,Yv,Qe,Qb,Qa,Qc,Qd],[Ql,Qf,Q1,Qe,Qb,Qa,Qc,Qd],[Ql,Qf,Qz,Qe,Qb,Qa,Qc,Qd],[Ql,Qf,VL,Qe,Qb,Qa,Qc,Qd],[Ql,Qf,Qg,Qe,Qb,Qa,Qc,Qd],[Ql,Qf,Qg,Qb,Qa,Qc,Qd],[Ql,Qf,J0,Qe,Qb,Qa,Qc,Qd]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_9_0 : LevelN true c0_T 9 c0_d_9_0 := levelStep_fast (nl := 1391) (nx := c0_x_8) (decHints c0_P 4067 [9491209188655728557,4223382815174784,6633173094258418399,1005590104041820895,15853728470132625488,74374782415986567,4858812770549039327,14631564559589291911,922805677750302687,578442899520345823,5442462296126779596,515644715210669191,648787326704553735,15601277507983302557,3255751307760107458,8649547876933567184,8659093908011644088,8249617375901951455,16117265103005156482,12886732638207785734,918992739416060062,1004917665759950687,16714112502475306180,3450089300286259264,1005346234490687927,16114715795381031124,17585989475506003008,4463898320302969265,17433981651013017375,4880283108239385588,2604243545599375173,1202783317462579999,14186078444315533115,3671581668849503738,3449280063754810097,2389182763755703798,12809378612630990625,17425568198513921524,214613535968063746,4624933137320845569,4674600037896890431,10799428824289200972,10662842623005565997,12813882203936353777,2670056313539792371,16114145213337694385,7922203343619825472,2400974095240323051,2670055488343896321,2670062004191170737,1006348912363142640,17362517793483896052,1005638275706413693,11461484919846630565,289356473373298161,16085585671989944068,1006575265963248464,11313357828120047617,6631412871622468319,9436047131501699807,144684392056221840,7232578624574517762,77651785686037215,10319701056854032898,194224469162616831,1896261334172102754,1275016833347411787,11285525855421275935,4725670736355730929,18073472692021031233,17362799329665122196,17817721989735886925,1004461608978924813,17418303963803267169,1967036057913670563,1503961831695330034,2243969220497109574,4256096287427600251,17349236938025685215,6916488826587978829,17429457340482011456,6980412233405718504,6980357380951564035,362830245106092816,17739409976842060123,2634368377974490637,7129935217679721695,5827573211179685873,5827441427052710682,2836688828869127963,1157811068751401372,15632380539915145744,17552180336939439857,5827459225397188109,17334498995428345674,13276377575400157709,5827459225397199860,6769481971318867786,17456416008483954681,7922256929742189187,1006597256043880304,18109219546611113830,13271828117366804610,10661068425304863106,10316428291121828063,2393345545078234917,1180188481668716863,1007134075784322827,13177274259383120325,4354401748091891188,10304635010456421215,8003019292127911708,495303635331148803,8565823428221717257,1067081567472485117,18073472374936989531,8001981813960478952,436269184183110850,15483101255308742833,1160547575614504439,8714495293550195792,9074846878894222832,2519622163892536466,860714501143835867,3387320411689518084,74225494871511479,1951707193926102785,1518645339475623411,5018123948535725891,2268441077379871831,16121846474220810587,16093102078267955140,2533297927743534836,17544719809002549029,8887769307277150045,4832537610689688309,13032155076454459455,2604254407223102900,3954014873272639256,2675463306365080571,7922212240446786325,11464958349513978714,13983108811533079088,17318380196021867795,122819043727335805,1946685622558150991,16105221844747751344,16275812261484885779,16073294628451451913,13474683203830544659,347011027898056944,18425655301660078333,4282937912678419914,17325471492876024693,10445521887470329333,937804803613115568,17321122363992944854,58687807745118525,1004437981989044447,577883196909215712,5946123090648854747,8435090130250179319,16089966232892471164,5453381895011217493,9728534412242406155,813756276289244543,8313065144974248837,13052660908389501771,16106192478403256560,9730694840672875632,17325476100259260127,7923827919488905461,9729588150334334211,8075086555782438784,8194233240037912056,17610341484810694879,4648971617236952173,17852347265372851704,16070937900457092205,16075438305876673894,8059182469727056502,6270264159039971206,12739278515723352072,1004443938314424078,15055675340017365216,1083468627155289103,17355600854082127620,16071378329552006509,17329975452408610304,8177957330501615861,421938721194291356,15781747820600512635,3387837235302625839,5404935266371100418,11243195737519935236,17829480171280650381,18234247715871993901,3310167801707183600,7998691846507154848,10445803377015981519,6630090494125215424,18234247716190121936,18247186017192636512,13077133976391700496,17802148857317408183,12803821909770438405,1503950741247184371,9235518393139966903,12948324276871677943,9574401054220597073,6450525875286946737,17814863013127458587,84997192610744333,17894267928493219712,10125797880177227890,10799482373169691128,9585639163331381124,17808651700218131122,8648489045208344589,8651817268928346232,6771223672405935288,9286272579676804955,9297544545257457427,17924532906748543345,14306949642012342285,10120425047555268088,10094836638913787692,9491064040467201151,16935663166116249616,9151332993027043456,15483108403088257279,940978578102276347,17851379276385728437,8133220611436640013,13548992578609774655,9254920495236504000,8924862673804004816,8863373996024934480,3386989502710806319,517746891258584839,7497912942142026043,1169543757125387184,5458694735873461232,16069891337266106427,386112671975498530,17323645405251980123,17438502914927398680,144680350270865725,2512958211847414002,13351937193865784830,10457252023873649552,3310866607084221151,3312326483647791651,9452477285810757427,17334692375896339167,2314885534053306336,1089906432223207174,16132788855674702094,14428831978649156402,2950934465036285379,16097041482264298207,14924749103923410163,17839566522822048771,4818636493155051533,3759941773140293057,17889106222510260959,12479260365532880711,14252153788959512818,16074011361337877955,1945769496884087956,1111245860526731868,11338990803725115136,6642000606785191004,11830391359340806159,17510367944127810669,17605379479615423533,16099586846378448173,4247002535526336338,5971611968657846364,9821770249202229000,3831989084671243535,4984906469194285791,174796025226416863,4818723999198452722,5971612049685348605,3671236164195593481,7124451815761793759,4378870024064015634,3243386881242381615,15568376026398261970,17500234847402892573,5971743616432841773,16088532849825033727,9162781452472892466,15144802670662040016,11353950554480562873,17023255514878511577,68454352874037117,15405076001437343216,70320099543208665,15078860369238553536,4233805250023463,13776676384418169469,5407524490293671896,5944924719605042674,3665665539033629264,69260244759347444,15448155851541042703,67796617006096423,15433268999648978896,16068860874436920031,15358330291332046690,6725895078108019797,16074984892210164447,15259271907193518194,17564104670991614706,4370195815283509037,3266849104817479516,3311679403154359007,18271006029132259175,17468287524344681261,15259818150610025544,14105850811677555746,7922152536660956101,271535714318487585,3310399910834610376,68335428796682083,2322973594660650028,17546832546980904093,17564104655902659885,17347916067304546201,702293318794463021,17811171164452487183,273223196535103664,5201092183380226700,17493658665718086640,5056964600511867904,17329193830773177564,3310289620946501632,4263003903155992,4364084993476297439,17017737132861149753,2509563658165365490,2967092801636254253,3370665672957504925,15649326487661519575,14424466393777847074,13927064089043086832,3259530383399321841,17438777939452723935,14280350096244590381,17498105244817555696,16094745499145322496,16068860157834949714,587650311112346754,10011629987207937064,17956659857836735533,15114096965717979136,2319293622180654578,17970170758105494239,16077901230068717101,17294086921473881170,10536454533544675629,11324628736089113133,14514527389210757468,10583357067220481311,15200506833853684253,9430429554812765123,14005159075267868099,16094558885232204805,10583267795337998992,3665656312910917114,11158217820531928894,3311063680014447327,17618890876228076261,3310711559652615725,10976080677502640072,17991201631704578477,3313121964090849536,18407019956342546244,2956382238110865453,5971519316234002208,2331724610880744951,17830559100956581920,145854569348315437,7102900718098420226,7218704776793291017,653577337318761183,472608643926241437,7564083372092936349,544683774002859056,17943959791861775363,10457086932166451320,17817049199703323359,708897885709674029,415055602194150111,16071385745630843615,16068860591013167632,16069635658335508726,3521704213858338194,17788937119983215364,16071615901358866489,3521692232996733554,7921832783960474117,18356574421943384447,9430260282449429549,14672449218184939994,144694972628786949,4264343298158285314,10520974540710191839,1987135319991451935,16134759162779865593,2317844038678344882,3313421030545924831,3111408668132780490,17947400361920144095,342357154975576081,2314885539202795084,10028944292847357430,2314956221917278943,342357517050191904,12889057208467505228,12334789501091786235,12839187290517504525,5637931426340205199,1394759060302015729,14992570351869412063,6934964683347725568,2085400620782202637,17316125260306898765,3310232680999662381,17938128629741711724,5616074064217621215,347546893933723425,17491434512688664827,18096819768353307213,1955919366946345170,122244918320319997,17755245751149917887,12847939940537683245,14989069319814377490,194224121843609967,275528151305232481,12714310401096209119,3665656477284500689,15706012664620191217,194232224912170829,15194972325597860575,348705647627514371,1130488310680498299,8090487690169961741,4549530609514446331,15194895230942653948,17381276485899070972,18087797507163946285,13831362713201881008,15195139980113588735,16124004675490742231,15195079110531349554,2149026044541943579,1133414931063764607,3152784703089992927,6187712770332446203,15154044487822454967,12752801111525751599,17524314296531234736,9092194258218162445,17312596712933248507,17393137000007373117,18087214774327393837,16070602874290056694,12731833711528208354,17596371920163776527,11398037001143884045,194303693286465531,16347897197459333855,13159005671682912774,5619124610100419343,59990249391722448,17668430381935743189,3310662900273831891,1403766259580067599,62276325933839071,16347815061275856909,17500792417445671131,3311500312601030868,2225587263977111502,17500939713290042687,17506299991170166256,16275896207078701869,15059198023931527391,5198473441944924848,957895436308631762,947057940827406256,18107602813309669965,16069196470783619597,17747382045061805618,12830189147017547565,12890110419019886610,12861486675269717359,3107604886581895682,16071080836613726016,15325990728481204466,17851997079123168256,16081781279329138957,194233324593667853,16347892799413088991,3312946042143683078,15349675827829534895,436022126245127168,15202793410338271227,7922110105941396783,15046802400576921554,9718523289582763279,15203322346858024919,15059257773440257327,15203322346864516596,12897549824459805743,10439206694607993603,13821832989555220236,3183467709589163295,17500819870295534368,17459070229000433625,15429379807830203437,13862365384399839076,9542550355991595047,14487509573206791088,16140127274434719216,17735222752181088771,16069602180505501485,275528185441887491,15349692299854742495,27299842133916431]) c0_cfg c0_l_8 c0_n_8 rfl (by decide +kernel)
def c0_d_9_1 : List (List Nat) := [[Ql,Qf,Qe,Yx,Qb,Qa,Qc,Qd],[Ql,Qf,Qe,Qk,Qb,Qa,Qc,Qd],[Ql,Qf,Qe,Qj,Qb,Qa,Qc,Qd],[Ql,Qf,Qe,QP,Qb,Qa,Qc,Qd],[Ql,Qf,Qe,Qv,Qb,Qa,Qc,Qd],[Ql,Qf,Qe,Qw,Qb,Qa,Qc,Qd],[Ql,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[Ql,Qf,Qe,Qb,Qm,Qa,Qd],[Ql,Qf,Qe,Qb,QH,Qa,Qc,Qd],[Ql,Qf,Qe,Qb,Qa,Ka,Qc,Qd],[Ql,Qf,Qe,Qb,Qa,Q2,Qc,Qd],[Ql,Qf,Qe,Qb,Qa,Q0,Qc,Qd],[Ql,Qf,Qe,Qb,Qa,Qc,Qd],[Je,Qf,Qe,Qb,Qa,Qc,Qd],[G9,Qf,Qe,Qb,Qa,Qc,Qd],[Ha,Qf,Qe,Qb,Qa,Qc,Qd],[QG,Qs,Qf,Qe,Qb,Qa,Qc,Qd],[QG,QR,Qf,Qe,Qb,Qa,Qc,Qd],[QG,Qn,Qf,Qe,Qb,Qa,Qc,Qd],[QG,Qn,Qf,Qb,Qa,Qc,Qd],[QG,Qt,Qf,Qe,Qb,Qa,Qc,Qd],[QG,QS,Qf,Qe,Qb,Qa,Qc,Qd],[QG,Qo,Qf,Qe,Qb,Qa,Qc,Qd],[QG,Qo,Qe,Qb,Qa,Qc,Qd],[QG,Qi,Qf,Qe,Qb,Qa,Qc,Qd],[QG,Qy,Qf,Qe,Qb,Qa,Qc,Qd],[QG,Qh,Qf,Qe,Qb,Qa,Qc,Qd],[QG,Qh,Qe,Qb,Qa,Qc,Qd],[QG,Qf,Qz,Qe,Qb,Qa,Qc,Qd],[QG,Qf,Qg,Qe,Qb,Qa,Qc,Qd],[QG,Qf,Qg,Qb,Qa,Qc,Qd],[QG,Qf,Qe,Qk,Qb,Qa,Qc,Qd],[QG,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[QG,Qf,Qe,Qb,Qa,Q2,Qc,Qd],[QG,Qf,Qe,Qb,Qa,Q0,Qc,Qd],[Kd,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[Hb,Qf,Qe,Qv,Qb,Qa,Qc,Qd],[Q7,Qf,Qe,Qj,Qb,Qa,Qc,Qd],[Hc,Qf,Qe,Qv,Qb,Qa,Qc,Qd],[Q8,Qf,Qe,Qj,Qb,Qa,Qc,Qd],[QQ,Qf,Qe,Qb,Qa,Qc,Qd],[QA,Qf,Qe,Qv,Qb,Qa,Qc,Qd],[QA,Qf,Qe,Qb,Qa,Qc,Qd],[Jf,Qf,Qe,Qb,Qa,Qc,Qd],[Qu,Qf,Qe,Qj,Qb,Qa,Qc,Qd],[Qu,Qf,Qe,Qb,Qa,Qc,Qd],[Qr,Qf,Qe,Qj,Qb,Qa,Qc],[Qr,Qf,Qe,Qb,Qa,Qc],[Qs,Qo,Qe,Qb,Qa,Qc,Qd],[Qs,Qf,Qg,Qb,Qa,Qc,Qd],[Qs,Qf,Qe,Qj,Qb,Qa,Qc,Qd],[Qs,Qf,Qe,Qv,Qb,Qa,Qc,Qd],[Qs,Qf,Qe,Qw,Qb,Qa,Qc,Qd],[Qs,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[Qs,Qf,Qe,Qb,QH,Qa,Qc,Qd],[Qs,Qf,Qe,Qb,Qa,JE,Qc,Qd],[Qs,Qf,Qe,Qb,Qa,Qc,QC,Qd],[Q3,Qf,Qg,Qb,Qa,Qc,Qd],[JF,Qo,Qe,Qb,Qa,Qc,Qd],[JF,Qh,Qe,Qb,Qa,Qc,Qd],[JF,Qf,Qg,Qb,Qa,Qc,Qd],[JF,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[JF,Qf,Qe,Qb,Qa,Qc,QC,Qd],[Kl,Qf,Qg,Qb,Qa,Qc,Qd],[Kl,Qf,Qe,Qb,Qa,Qc,Qd],[Ks,Qf,Qe,Qb,Qa,Qc,Qd],[Yy,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[QR,Qo,Qe,Qb,Qa,Qc,Qd],[QR,Qh,Qe,Qb,Qa,Qc,Qd],[QR,Qf,Qg,Qb,Qa,Qc,Qd],[QR,Qf,Qe,Qj,Qb,Qa,Qc,Qd],[QR,Qf,Qe,Qv,Qb,Qa,Qc,Qd],[QR,Qf,Qe,Qw,Qb,Qa,Qc,Qd],[QR,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[QR,Qf,Qe,Qb,QH,Qa,Qc,Qd],[QR,Qf,Qe,Qb,Qa,JE,Qc,Qd],[QR,Qf,Qe,Qb,Qa,Qc,QC,Qd],[Yz,Qf,Qe,Qb,Qa,Qc,Qd],[Jq,Qf,Qg,Qb,Qa,Qc,Qd],[Jq,Qf,Qe,Qb,Qa,Qc,Qd],[Qn,Qt,Qf,Qb,Qa,Qc,Qd],[Qn,JG,Qf,Qb,Qa,Qc,Qd],[Qn,QS,Qf,Qb,Qa,Qc,Qd],[Qn,Qo,Qf,Qb,Qa,Qc,Qd],[Qn,Qo,Qe,Qb,Qa,Qc,Qd],[Qn,Qo,Qb,Qa,Qc,Qd],[Qn,KJ,Qf,Qb,Qa,Qc,Qd],[Qn,Qi,Qf,Qb,Qa,Qc,Qd],[Qn,Jm,Qf,Qb,Qa,Qc,Qd],[Qn,Q9,Qf,Qb,Qa,Qc,Qd],[Qn,Qy,Qf,Qb,Qa,Qc,Qd],[Qn,Qh,Qf,Qb,Qa,Qc,Qd],[Qn,Qh,Qe,Qb,Qa,Qc,Qd],[Qn,Qh,Qb,Qa,Qc,Qd],[Qn,J1,Qf,Qb,Qa,Qc,Qd],[Qn,Qf,Jj,Qb,Qa,Qc,Qd],[Qn,Qf,Q1,Qb,Qa,Qc,Qd],[Qn,Qf,JZ,Qb,Qa,Qc,Qd],[Qn,Qf,Qz,Qb,Qa,Qc,Qd],[Qn,Qf,Jh,Qb,Qa,Qc,Qd],[Qn,Qf,Qg,Qb,Qa,Qc,Qd],[Qn,Qf,Qg,Qb,Qa,Qd],[Qn,Qf,J0,Qb,Qa,Qc,Qd],[Qn,Qf,Qe,Qj,Qb,Qa,Qc,Qd],[Qn,Qf,Qe,Qv,Qb,Qa,Qc,Qd],[Qn,Qf,Qe,Qw,Qb,Qa,Qc,Qd],[Qn,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[Qn,Qf,Qe,Qb,QH,Qa,Qc,Qd],[Qn,Qf,Hd,Qb,Qa,Qc,Qd],[Qn,Qf,Qj,Qb,Qa,Qc,Qd],[Qn,Qf,Qv,Qb,Qa,Qc,Qd],[Qn,Qf,Qw,Qb,Qa,Qc,Qd],[Qn,Qf,Qb,Qm,Qa,Qc,Qd],[Qn,Qf,Qb,QH,Qa,Qc,Qd],[Qn,Qf,Qb,Qa,Jc,Qc,Qd],[Qn,Qf,Qb,Qa,Q2,Qc,Qd],[Qn,Qf,Qb,Qa,Qc,Qd],[He,Qf,Qe,Qb,Qa,Qc,Qd],[Vg,Qf,Qb,Qa,Qc,Qd],[Vh,Qf,Qb,Qa,Qc,Qd],[KI,Qo,Qe,Qb,Qa,Qc,Qd],[KI,Qh,Qe,Qb,Qa,Qc,Qd],[KI,Qf,Qg,Qb,Qa,Qc,Qd],[KI,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[Hf,Qf,Qg,Qb,Qa,Qc,Qd],[JS,Qf,Qe,Qb,Qa,Qc,Qd],[JX,Qf,Qe,Qb,Qa,Qc,Qd],[KH,Qf,Qe,Qb,Qa,Qc,Qd],[Qt,Qh,Qe,Qb,Qa,Qc,Qd],[Qt,Qf,Qe,Qj,Qb,Qa,Qc,Qd],[Qt,Qf,Qe,Qv,Qb,Qa,Qc,Qd],[Qt,Qf,Qe,Qw,Qb,Qa,Qc,Qd],[Qt,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[Qt,Qf,Qe,Qb,QH,Qa,Qc,Qd],[Qt,Qf,Qe,Qb,Qa,JE,Qc,Qd],[Qt,Qf,Qe,Qb,Qa,Qc,QC,Qd],[Q4,Qh,Qe,Qb,Qa,Qc,Qd],[JG,Qh,Qe,Qb,Qa,Qc,Qd],[JG,Qf,Qg,Qb,Qa,Qc,Qd],[JG,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[JG,Qf,Qe,Qb,Qa,Qc,QC,Qd],[Km,Qh,Qe,Qb,Qa,Qc,Qd],[Km,Qf,Qe,Qb,Qa,Qc,Qd],[KZ,Qf,Qe,Qb,Qa,Qc,Qd],[Yw,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[QS,Qh,Qe,Qb,Qa,Qc,Qd],[QS,Qf,Qg,Qb,Qa,Qc,Qd],[QS,Qf,Qe,Qj,Qb,Qa,Qc,Qd],[QS,Qf,Qe,Qv,Qb,Qa,Qc,Qd],[QS,Qf,Qe,Qw,Qb,Qa,Qc,Qd],[QS,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[QS,Qf,Qe,Qb,QH,Qa,Qc,Qd],[QS,Qf,Qe,Qb,Qa,JE,Qc,Qd],[QS,Qf,Qe,Qb,Qa,Qc,QC,Qd],[YG,Qf,Qe,Qb,Qa,Qc,Qd],[Jr,Qh,Qe,Qb,Qa,Qc,Qd],[Jr,Qf,Qe,Qb,Qa,Qc,Qd],[Qo,Qi,Qe,Qb,Qa,Qc,Qd],[Qo,Jn,Qe,Qb,Qa,Qc,Qd],[Qo,Q9,Qe,Qb,Qa,Qc,Qd]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_9_1 : LevelN true c0_T 9 c0_d_9_1 := levelStep_fast (nl := 1391) (nx := c0_x_8) (decHints c0_P 4223 [3448353097777942384,12704086259459104980,16121037286123122175,11546655772828892706,16158349231144351455,12898658914013470652,15921033903166321887,1131242863073443316,1132233359955845115,3311904464725588495,13852498779758125027,17428998714824811505,2315073606880845622,4466694378107117600,15058785007546064784,2315077833410497792,3310393086404665376,15194947428123140062,2315128405580648377,17334602326036389920,16094789724440358445,12889233130323454674,16070410133332566063,17728707527907475158,16122954835218618637,15132324527594141378,16946479234654731524,16073116130232770592,16077899953911692547,3312365502104205554,16086925974328778910,7062209373398496466,16071374562853334512,194224468978773458,441388085836538370,17997193283850400479,1139495371626245421,17751234732345131522,16117307675600961325,1139495371626188754,1130597141027270907,17315513532549148683,121682179003932989,1130417817329356059,12731789481620066381,4465003469977145567,17735225978760531217,2158932029094363872,17343623977430420287,12731146129091837997,1314470703123883441,6584828840319521759,5429971425246798338,7257147180190337112,10393029714860059432,13137047561306083551,5809889262855741539,5931257467992483315,2584887756859595311,6861712178461007667,5832814980381521202,12922251563810573813,3737747667509327409,3973264921192716213,5833208410879882806,2584788357398722357,159635754193248040,8187789747702533989,10110004002844418271,4464250165030507088,12334780633564019602,6201216044768121683,807658315192882655,1386530738121147235,7162361945969927131,6201258359492317027,16302450341128310659,5774690310793870834,13089164718838800630,8887776305545819453,6980335390799624117,4464047297972658010,5970457350097465842,17378315306709408588,805101089420243309,14389385306835785004,4463968692202507698,15149535571323071634,6769691083829297171,3198339424277236715,156696066177359835,7117411594948304738,15815325206098290220,17848262653677566755,1953501331882535021,16103706215392069148,12809943933454776115,4464850778088813063,14394005908277828722,17848264622270082545,14276447949358588733,2045134662688442289,3866742647051837238,3737709780508532529,7580648133868338675,3737772327630671349,13856455879721934618,16137028517513677828,2317704400031578675,15794321051021795104,11591989484991885535,16103466762247540211,17627334154180166448,5477714479519118093,3737746064200163078,3030344214727900671,1094110624570470918,14896443819981705876,7924858343404926454,12405949216616794508,2317739585836041183,4890815759350973407,11365752712149819293,1094109907369346015,17479192692698108148,10370572694095342032,7925966921725441783,4465751917036747100,13426320746203972260,18352990489848135163,6142339356716266813,50277846643243387,12842860626577764939,11591990828970220291,16102125643371044615,2316085918177295459,17682222398364476383,16115636426222822973,410781801091300195,144779203676300255,8349402692401955330,7439368738962947578,2643625252139631106,12698782813577588811,16105709418944889585,4465734705953830816,8349452973352673207,8349611303035372279,3428586715844394493,16138435952780451880,16105709323706823795,16089177770726129458,4464386693872353202,17559564793884487764,16070600422958576701,4464672341065464566,9502481130771963832,16097472692293607466,914489138591042947,10655264096897982214,12987805885072489971,10395116447129248735,4463112576848617360,17343472382264740756,12701344965932565821,4465825484756541681,10655315773794541513,10655474103458390264,1124996743396146686,16071726388131864622,16132158625970779539,8028297387719913538,14114152855434305426,14114159958940073460,16121547400740617718,16111262488585960883,882127194136901571,11503284001669563359,10786846647187798363,4464689970757367216,14114188039755653050,16126051007634298873,6574676561952112307,18069532400109990879,14114030809759604727,16134776747681660403,6556893472396013747,9275176114011984079,6718796152256999179,4463936754890845683,4290187974590394749,14446205694404953016,16113027155689683847,15267093823348404802,3183466306711703386,16126172222518514655,3220297973708326086,15753837548473725131,12415174294140402371,18383567501321950175,2179177980654072877,15224768131669890001,17557861431888461299,4818836189398149693,3332084160830193139,12253717600939987423,17881559092114886131,1091013519852304704,11742027550693630708,7871716071138660157,17095087842180069391,4463787819901903839,3314402146945064743,7943775676814979396,16093671624453926385,16094228248943734944,17572828952682937990,4465745500139044342,3310636374421659645,4579488082912736108,11243738026482450450,679480073545083330,9024643869362362927,15267164520096980877,16098730351012029438,4546071422206603491,10316885983080889842,4554228924359241936,16419852605379722737,5788732471696834045,16095215904842461010,18308222312582692051,5850843990298058301,3544668300971224913,1887004882003651828,16076427563624288024,16419869441911485155,8971467249591382522,9957314223765490767,11474593196169263996,5700136419980082255,14933369357739179516,5926171908561972721,1007159110193247621,5617533925822690805,15411158899266187312,5827461508828040691,12700236676135744207,7412708499823278979,12952298999598312957,4901288001108984263,13547306730114974943,10227514158707431872,15068810168823737840,7922101184782861320,13842642160145691832,17367251261652976775,18175301513414436461,16089112691433306908,16076720489339156484,835576749055001860,18201418840143794617,5618527367153760585,9876333854589041008,9718652089991803065,1504185018229100986,15009918913730181120,10204078969431087353,2618964096155853234,1005758551350104645,16094245869332592122,17808100300535724325,17827371840871795469,8270759504054787421,4288467263737855861,17560010894910110588,7922880950212211309,8680735715849108356,5616467112534217951,12667407659374951297,12874448498399575730,1137789966844893996,1084925448555859759,2886573320476733336,2964125977961488165,2943597944795505957,5009936990567192205,1005192022909068418,5958508121108413329,1007187088934810194,2604246251863686955,12617751646324623071,17620016170836276513,14161501249473319245,16073432772706693559,4556272531415180208,2601998329236086570,15081991192244144171,5616764225820352283,17415618224057409298,17417992276404224589,2861389105445455117,17304201169805714523,13929057661725958477,17661848639584226802,12822230942600350477,18033221303059568471,6183192857603588685,16079625262234294104,2656937771102327648,4962779532535288510,17969105562316764543,16093244791727465293,17825903595469274692,17813107989584761677,13779384144747165349,16127775049234904424,3809911514012184645,1360037944272555515,3310994884088094560,17709083881675642564,6860353796818543693,3768938270037553375,1463099459447043295,5833945836609253599,8094752029747872991,1968554052257520443,17542732165151912373,10686464776380343341,6390853576716274929,11839388881289434967,5616863142890188275,17822991630004515268,17822447922438993997,6002725927236494413,1006409873984118637,16102690239730808731,16070336569952130116,5618147136641640244,16102131519771172611,16070618074253851312,3841000062698611252,17817733222335426783,18011547666386234125,1005803410529086557,6115721715630602155,1526151486321806841,6115794895471201782,5617824155217223542,16104631335566309269,16110306011852439380,16096519138776579156,17750471004170648916,6294819377975424592,3311067451695953751,17394676317196443445,1275564131255393581,6146834080628176155,16084973244628284639,5833599049005922852,7871004874071400301,535213078097616699,16069894830660341233,10542350236918871908,5617911847019572507,16085480434475261846,3109484257501884982,17419137068089340280,17416472012592499469,2670383165148699539,3954058690599247675,5616399345788482935,12745035547831230341,1819202546053734189,16079274628823327967,4466555840143162212,4280094991473720162,7437378084148815583,8176417502823937307,17419700017829334518,16093980458129234789,5971603769910062100,1679269154015993700,6877475681776947935,7349422551314433926,16097542954338833119,5833945299569042036,14751202712913072565,7899268526516337850,5619560828692537547,2315882902134775668,14628903195851939755,7911447360771502512,13899883050640067330,919707250154770188,920519166097986527,4104712905801180127,17874770394251293919,1121798526453944128,9293253556030206472,12688346743768360159,17762460979866796273,17903179847328396877,8443676276252991339,3823365760201615062,5887142662518808665,526347555607732077,16099632424011910643,14473382649846916212,15985757433564440793,15961722391015907080,2365038485515329302,5617713804685350699,10167730280455807157,3985105228175674626,15194969691088875629,13051570204147789300,13346099897366868053,17748726930255967831,1105165674715752269,5619566893897944917,9574590470538190662,7268563674793828100,5617973083184188925,2316773287931016663,18029281246780282079,17324649773924095053,364625809594165069,1151300759177819359,5618331654705331701,12992310313629053111,7062372427267944557,2798150599631135967,16098484081110484512,16099635359481983282,4276253553710688594,8421557604610602255,3261977568960925936,3908552270401304144,7282152194865755862,12876570123731001229,16069436260661649155,104954343683204740,16096430571270468274,7901369768010970196,15707886311841607152,383073950745186547,8421569008702555359,7282150183208833266,16114844785143932175,8434131560800582198,16077381038484320624,15253417955579331140,17785523517516692230,3429576844391708749,9589587497062505223,9574371766051360245,5616152422179171667,7882835876042724889,7164649797353584214,16097191333996901974,4281606988947650708,5617773617753415542,1105287559702962089,7306351686251208182,7333513512531183365,14391317492383836044,6991587850545510321,3030351738415351323,635572973378000816,7471972823158234118,555661412727397403,13196918115345632022,4561461684714676659,6563914754186483241,16075583337194990363,17412287370292494228,13533843590575452749,5616018606588473472,10931850545648240202,9262301309659217955,3096828234423510239,15109770816600515807,16275798488059797254,17366640577324674555,13173511439515634253,8849374740877276881,2255031412769208139,12461659040831196027,16117522266027021023,3310492407200436916,16964094691193970557,12748339219181061855,13898092429815376686,16936716546048704981,3436895221968852191,5617876455563537907,9889332571250217371,17535906398134464979,5971547648897784637,12343795609419599358,17535906388770684559,15057553425626782733,18234842958913286905,2139769538884792753,1088549492812218127,16099046993967599101,4463686117732777908,3311042039477690215,16955487125400383989,16093390149482524145,16094492131734401440,17027533476490768678,13033320830658175967,15194885404061552119,13548010744444171579,14320369021926685808,122146013193596411,5619880683829497276,17527846257328185298,16108054231090436653,14186114465368240226,15937672638949965587,1370288292809203707,18289927109037442271,6581787904251485261,16087541720940881157,18380279906668360884,6076541090023955533,17379726523959737119,1954395172440904828,1621541163261430551,3904048923304390971,13169896483826978289,14379000510222485279,8703074003369570808,5617223348996134111,18324887213804155181,17714028486348328269,5437164941593260605,891145334721022860,3185749131218084063,17901964380124994571,17941356724995865933,17885498342220171117,17941357691681100141,13897273765056068941,14490014092787965707,13897828259329721019,12754723481987714552,10091933796305473008,17717052417164151831,17495856455073377020,15338991895555356173,2657085632004758988,13364726086283165135,13392756885577785233,17397433730098838976,10426075649283194189,13938070651282201495,4489515993984720651,574511653044151519,17441084364256446457,2841502835309263453,5443809014137008661,5407531629847167199,14174569496415876655,9739915228317872306,17879911603397517191,17899693579693505549,9351833431025074541,3221976462035647871,2792955561065615339,4268834458963176459,16082090184459484943,17362100355595302118,1005813918097125931,15835309746330702540,17465694637971922216,3609401732959592813,1008543392285528287,7130644227453298124,1323144456211054815,1004497474367123986,17681964859581890956,13092190950984986989,16075811594282421744,817788104999827924,3399333015286117553,18324571791391665174,5616257974333287201,17343893087911277107,1006855445508349773,12782042991280493276,17644834350903024404,16075342868943621621,16086662096897307380,13108867974361219810,5617543113803631440,17518427365601833935,9855201163256917837,9634035611222393055,423169237549272565,13064430082433348368,9586827376710693044,6980508288979164939,16087007222417110997,289883480396788485]) c0_cfg c0_l_8 c0_n_8 rfl (by decide +kernel)
def c0_d_9_2 : List (List Nat) := [[Qo,JY,Qe,Qb,Qa,Qc,Qd],[Qo,Qy,Qe,Qb,Qa,Qc,Qd],[Qo,Jg,Qe,Qb,Qa,Qc,Qd],[Qo,Qh,Qe,Qb,Qa,Qc,Qd],[Qo,Qh,Qe,Qb,Qa,Qd],[Qo,J1,Qe,Qb,Qa,Qc,Qd],[Qo,Qf,Qg,Qb,Qa,Qc,Qd],[Qo,Qf,Qe,Qj,Qb,Qa,Qc,Qd],[Qo,Qf,Qe,Qv,Qb,Qa,Qc,Qd],[Qo,Qf,Qe,Qw,Qb,Qa,Qc,Qd],[Qo,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[Qo,Qf,Qe,Qb,QH,Qa,Qc,Qd],[Qo,Hg,Qe,Qb,Qa,Qc,Qd],[Qo,Q1,Qe,Qb,Qa,Qc,Qd],[Qo,Qz,Qe,Qb,Qa,Qc,Qd],[Qo,Qg,Qe,Qb,Qa,Qc,Qd],[Qo,Qg,Qb,Qa,Qc,Qd],[Qo,J0,Qe,Qb,Qa,Qc,Qd],[Qo,Qe,Jk,Qb,Qa,Qc,Qd],[Qo,Qe,Qj,Qb,Qa,Qc,Qd],[Qo,Qe,Qv,Qb,Qa,Qc,Qd],[Qo,Qe,Qw,Qb,Qa,Qc,Qd],[Qo,Qe,Qb,Qm,Qa,Qc,Qd],[Qo,Qe,Qb,QH,Qa,Qc,Qd],[Qo,Qe,Qb,Qa,Jd,Qc,Qd],[Qo,Qe,Qb,Qa,Q0,Qc,Qd],[Qo,Qe,Qb,Qa,Qc,Qd],[Hh,Qf,Qe,Qb,Qa,Qc,Qd],[Vi,Qe,Qb,Qa,Qc,Qd],[Vj,Qe,Qb,Qa,Qc,Qd],[KJ,Qh,Qe,Qb,Qa,Qc,Qd],[KJ,Qf,Qg,Qb,Qa,Qc,Qd],[KJ,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[Hi,Qh,Qe,Qb,Qa,Qc,Qd],[JT,Qf,Qe,Qb,Qa,Qc,Qd],[KG,Qf,Qe,Qb,Qa,Qc,Qd],[Vu,Qf,Qe,Qb,Qa,Qc,Qd],[Hj,Qf,Qe,Qb,Qa,Qc,Qd],[Zd,Qf,Qe,Qb,Qa,Qc,Qd],[QD,Qf,Qe,Qb,Qa,Qc,Qd],[Qi,Qf,Qe,Qj,Qb,Qa,Qc,Qd],[Qi,Qf,Qe,Qv,Qb,Qa,Qc,Qd],[Qi,Qf,Qe,Qw,Qb,Qa,Qc,Qd],[Qi,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[Qi,Qf,Qe,Qb,QH,Qa,Qc,Qd],[Qi,Qf,Qe,Qb,Qa,JE,Qc,Qd],[Qi,Qf,Qe,Qb,Qa,Qc,QC,Qd],[Qi,Qk,Qb,Qa,Qc,Qd],[Q9,Qf,Qz,Qe,Qb,Qa,Qc,Qd],[Q9,Qf,Qg,Qe,Qb,Qa,Qc,Qd],[Q9,Qf,Qg,Qb,Qa,Qc,Qd],[Q9,Qf,Qe,Qw,Qa,Qc,Qd],[Q9,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[Q9,Qf,Qe,Qb,Qa,Qc,QC,Qd],[JY,Qf,Qe,Qb,Qa,Qc,Qd],[Vv,Qf,Qe,Qb,Qa,Qc,Qd],[VW,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[Qy,Qf,Q1,Qe,Qb,Qa,Qc,Qd],[Qy,Qf,Qz,Qe,Qb,Qa,Qc,Qd],[Qy,Qf,Qg,Qe,Qb,Qa,Qc,Qd],[Qy,Qf,Qg,Qb,Qa,Qc,Qd],[Qy,Qf,J0,Qe,Qb,Qa,Qc,Qd],[Qy,Qf,Qe,Qj,Qb,Qa,Qc,Qd],[Qy,Qf,Qe,Qv,Qb,Qa,Qc,Qd],[Qy,Qf,Qe,Qw,Qb,Qa,Qc,Qd],[Qy,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[Qy,Qf,Qe,Qb,QH,Qa,Qc,Qd],[Qy,Qf,Qe,Qb,Qa,JE,Qc,Qd],[Qy,Qf,Qe,Qb,Qa,Qc,QC,Qd],[Qy,Qe,Qb,Qa,Q2,Qc,Qd],[VX,Qf,Qe,Qb,Qa,Qc,Qd],[Jg,Qf,Qe,Qb,Qa,Qc,Qd],[Qh,Qf,Q1,Qe,Qb,Qa,Qc,Qd],[Qh,Qf,Qz,Qe,Qb,Qa,Qc,Qd],[Qh,Qf,Qg,Qe,Qb,Qa,Qc,Qd],[Qh,Qf,Qg,Qb,Qa,Qc,Qd],[Qh,Qf,J0,Qe,Qb,Qa,Qc,Qd],[Qh,Qf,Qe,Qj,Qb,Qa,Qc,Qd],[Qh,Qf,Qe,Qv,Qb,Qa,Qc,Qd],[Qh,Qf,Qe,Qw,Qb,Qa,Qc,Qd],[Qh,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[Qh,Qf,Qe,Qb,QH,Qa,Qc,Qd],[Qh,Q1,Qe,Qb,Qa,Qc,Qd],[Qh,Qz,Qe,Qb,Qa,Qc,Qd],[Qh,Qg,Qe,Qb,Qa,Qc,Qd],[Qh,Qg,Qb,Qa,Qc,Qd],[Qh,J0,Qe,Qb,Qa,Qc,Qd],[Qh,Qe,QX,Qb,Qa,Qc,Qd],[Qh,Qe,Qk,Qb,Qa,Qc,Qd],[Qh,Qe,Qj,Qb,Qa,Qc,Qd],[Qh,Qe,Qv,Qb,Qa,Qc,Qd],[Qh,Qe,Qw,Qb,Qa,Qc,Qd],[Qh,Qe,Qb,Qm,Qa,Qc,Qd],[Qh,Qe,Qb,QH,Qa,Qc,Qd],[Qh,Qe,Qb,Qa,Js,Qc,Qd],[Qh,Qe,Qb,Qa,Q2,Qc,Qd],[Qh,Qe,Qb,Qa,Q0,Qc,Qd],[Qh,Qe,Qb,Qa,Qc,Qd],[VT,Qe,Qb,Qa,Qc,Qd],[Hk,Qf,Qe,Qb,Qa,Qc,Qd],[Kq,Qe,Qb,Qa,Qc,Qd],[VU,Qe,Qb,Qa,Qc,Qd],[Vk,Qe,Qb,Qa,Qc,Qd],[Vl,Qe,Qb,Qa,Qc,Qd],[Kg,Qe,Qb,Qa,Qc,Qd],[J1,Qf,Qz,Qe,Qb,Qa,Qc,Qd],[J1,Qf,Qg,Qe,Qb,Qa,Qc,Qd],[J1,Qf,Qg,Qb,Qa,Qc,Qd],[J1,Qf,Qe,Qb,Qm,Qa,Qc,Qd],[Qf,JJ,Qe,Qb,Qa,Qc,Qd],[Qf,Vw,Qe,Qb,Qa,Qc,Qd],[Qf,VY,Qe,Qb,Qa,Qc,Qd],[Qf,Ze,Qe,Qb,Qa,Qc,Qd],[Qf,KK,Qe,Qb,Qa,Qc,Qd],[Qf,QJ,Qe,Qb,Qa,Qc,Qd],[Qf,Q1,Qe,Qw,Qa,Qc,Qd],[Qf,Q1,Qe,Qb,Qm,Qa,Qc,Qd],[Qf,Q1,Qe,Qb,Qa,Qc,QC,Qd],[Qf,JZ,Qe,Qb,Qa,Qc,Qd],[Qf,Vz,Qe,Qb,Qa,Qc,Qd],[Qf,VR,Qe,Qb,Qm,Qa,Qc,Qd],[Qf,Qz,Qe,Qj,Qb,Qa,Qc,Qd],[Qf,Qz,Qe,Qv,Qb,Qa,Qc,Qd],[Qf,Qz,Qe,Qw,Qb,Qa,Qc,Qd],[Qf,Qz,Qe,Qb,Qm,Qa,Qc,Qd],[Qf,Qz,Qe,Qb,QH,Qa,Qc,Qd],[Qf,Qz,Qe,Qb,Qa,JE,Qc,Qd],[Qf,Qz,Qe,Qb,Qa,Qc,QC,Qd],[Qf,Qz,Qb,Qa,Q0,Qc,Qd],[Qf,V0,Qe,Qb,Qa,Qc,Qd],[Qf,Jh,Qe,Qb,Qa,Qc,Qd],[Qf,Qg,Qe,Qj,Qb,Qa,Qc,Qd],[Qf,Qg,Qe,Qv,Qb,Qa,Qc,Qd],[Qf,Qg,Qe,Qw,Qb,Qa,Qc,Qd],[Qf,Qg,Qe,Qb,Qm,Qa,Qc,Qd],[Qf,Qg,Qe,Qb,QH,Qa,Qc,Qd],[Qf,Qg,QW,Qb,Qa,Qc,Qd],[Qf,Qg,Qk,Qb,Qa,Qc,Qd],[Qf,Qg,Qj,Qb,Qa,Qc,Qd],[Qf,Qg,Qv,Qb,Qa,Qc,Qd],[Qf,Qg,Qw,Qb,Qa,Qc,Qd],[Qf,Qg,Qb,Qm,Qa,Qc,Qd],[Qf,Qg,Qb,QH,Qa,Qc,Qd],[Qf,Qg,Qb,Qa,Q2,Qc,Qd],[Qf,Qg,Qb,Qa,Jt,Qc,Qd],[Qf,Qg,Qb,Qa,Q0,Qc,Qd],[Qf,Qg,Qb,Qa,Qc,Qd],[Qf,VO,Qb,Qa,Qc,Qd],[Qf,Hl,Qe,Qb,Qa,Qc,Qd],[Qf,Kr,Qb,Qa,Qc,Qd],[Qf,VP,Qb,Qa,Qc,Qd],[Qf,Vm,Qb,Qa,Qc,Qd],[Qf,Vn,Qb,Qa,Qc,Qd],[Qf,Kh,Qb,Qa,Qc,Qd],[Qf,J0,Qe,Qb,Qm,Qa,Qc,Qd],[Qf,Qe,JK,Qb,Qa,Qc,Qd],[Qf,Qe,K4,Qb,Qa,Qc,Qd],[Qf,Qe,V1,Qb,Qa,Qc,Qd],[Qf,Qe,V5,Qb,Qa,Qc,Qd],[Qf,Qe,KL,Qb,Qa,Qc,Qd]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_9_2 : LevelN true c0_T 9 c0_d_9_2 := levelStep_fast (nl := 1391) (nx := c0_x_8) (decHints c0_P 4334 [6348208455392999376,17910627005544914696,9660034350255419213,15435207359172184189,813751879474372087,830082078839529291,813795069955985631,6985282649144211519,3809904950801541928,16130308359371836199,15050784067568372133,2900048937281183521,12863986038845535455,2897186271450662274,18088109073994745311,16570072084031193661,11952517530642669387,5616198050755447657,6883468691280093133,17761077487527819390,7611054770167452493,16073731860064044511,6374984221189256930,98510331537393119,13628982509720036854,17872067075906794852,17543454767231548685,4399439617561373277,10089716171243806200,10821573558064471542,7848486396573605366,488597946749273823,14768675008096422594,16446572721679973878,18232224321470557195,2315900482805096541,9053165382068985787,16072437867905442527,16072439360388086163,11974499481465861299,18379050437279356383,2373671090520030672,4467306807134610447,17305029560159481965,7206095038044829424,3687878641734213104,15471604112352113631,6428342384032953703,17858192221295336224,3913652125401497693,6771116230670226911,15977801418264794721,13590944531125285564,7623369172055977456,13981376526095961585,7764253864185563947,4617338069526320607,15354423713229398799,9092193736340987655,6582863935584068319,15837574335024258821,6770687209830179059,6201270128062194977,9623568294851532303,9682984846514144735,3809913163229144287,16107344157543888859,17911933225674966480,18380843221061593421,16105946350860030797,17901268519612184324,17880943294103960845,2729167415383830861,2729019071117725170,6771250404204273539,16108256424295260002,16101034939151938512,16087524169605934356,7517174042771452880,8675638660345192696,3424289899791906904,6772959600538148698,6404926940651663826,3882102114224562028,179335148004924913,14703634883059670514,5802980338488958848,17592712858090734205,7124427159747101773,10655249327215019999,16072439094100123898,3312353218501080755,15158552360692080630,423194376325301727,9390709942877823014,16137063701839773008,6987743699584023365,16083875813164709846,2330337789150018101,17730534663623106038,14149736150247588189,9034280086503056351,423305783280034038,12847402347886488353,17771307426576724000,2677395511113159005,16070292485894436384,17728381050251894565,6770615831091977773,17492928664454515508,9463768302950461533,6986878483216879653,17717119556321140555,6365917273958440845,6768967749355068920,16070163423579635043,4466504165260917557,1081057574708961250,18380843020353335382,578665837333873245,7256822123401076213,16092968301060708477,13044202115660905479,17929076219764423524,9627866938880698157,16113050431841592709,13023762294038553458,17422182032624454509,14440928981179909997,11592226995800491649,171343552825842434,15793238978988264882,13126976970088472758,1956562527870471664,7098798608418398098,818292009874797746,8264716160666523103,17457163763107973551,1947555191243883869,17320958884889801871,13784938715490781533,13068876940426880143,14221792094217101168,17329036658527948976,16140371087138456925,827830642709339269,4962937506074112893,16176359562693965782,13045723459364750815,7281077861790067537,6220123873377541621,17329276964930712891,5815385028648330719,16088878715879945499,13703874456965026405,3431379718287309509,7340844366001016496,18211090560647499249,5620137144915601501,7340688546651451252,18128078209901026807,1005928198645729597,214400229971981277,17971015656286810847,1005373838603564637,3246885272487326685,2598299972536975605,17586317254833927183,6771178811504517042,5619665361788211000,17327000840853377412,16115917914898425693,17394922595348986739,3310698084654505730,17849308314749572078,16094509900137593602,15800982602263687712,3564104322513844149,18331303626476848095,11264439444141328221,5952721438585929693,7340615808934592668,9646584628033812931,17961727358156011973,11736173883795924573,8587794280409083389,17385968190099514847,17352917879081529667,6769245882489722717,8493541704420482935,6320093268695727606,15809989801735075195,6768949681448105909,4014250111225688423,1374574656154709883,18432971660049567507,5413273461721223602,18115130351841447409,212643208498438028,17344400864415538673,2908746491629356637,17547677500961775839,6769157489738243895,17650415312514178904,17835907104288106589,3135271105785202441,8680291218592854712,11915947674814676027,5134261647329480644,7924022952804730108,6769004857989128023,9006216039567949029,16139853507204416991,16110256436262145413,16130587490630106197,16129745368026297349,17704530703800450372,17337747854849749517,3142533278512980349,6980576056288750492,4949734098477637381,17979944027096581599,13351932479974355325,10799421383664819700,9625512469839760882,16090188693304330489,8745419076128446101,10704938183856283472,4561568402301422880,3011384086024705503,9743940182636543751,4283680255819036715,8246797305486261109,8194233240050560504,9548902128956858591,2626873102093009586,2165659407111085948,6769618290132012530,11952408396440763445,2626869803561803250,18352954771168045143,14173580269927230471,12961119075708708650,17456230397226467578,1092440116931038829,17499716179599237812,575813006271422061,13991420097173597618,7114733489393314009,516159895125712370,1005112917305449256,15793576289704551762,4601311199163692210,2607036594157129208,12897449821079544868,12732996327157653316,12863782327104658932,382233134141244674,6751541574157470469,15791130956032488888,6115706178565069643,16110085642918779649,2900218164408820176,16111896728136167947,12276237013542406565,6858414497386878175,10871556542209762783,14467615371420354676,5618440506793529469,15667451846599754106,10120917059977815943,17887750100872604455,13242055640552566861,9734274539070797763,8703148855635003211,5210223968178900591,6770727215247587400,8011330647492554746,17430891819076870012,3408652582917045581,10263559019161319366,16492160248787490015,5210224466098874471,8277588561648117576,8144527402877509485,9596133997273707704,14330362667532528644,14322021643956678140,814574176737955018,12455913179022288351,423285992053582880,14607589484808113358,12325048157810401325,15917741920202478815,3231682312040832496,14678320856488959472,6772977195419385330,14776100336577867819,17361943978384879869,12833937273051365622,17735246791255802100,134053840375641664,3312878970749186148,8277576957025312611,17495842099813604463,2367728863021870701,12881056755418529203,7305416654399393204,134002710977451487,14305189413391379556,15692278801606860285,14172999736533834184,5616571437286017993,13033239604349025343,11262141217923410723,9417590964239320608,4993918183254529044,15923089945029991920,1575009922309087072,6619044047480761467,13033257196600893659,987077444324602564,94983245067674978,15411190572148730980,14378894169396002999,7353807153565560312,15865167797578686348,3106461187497582476,1347272007700832140,5618455905735284759,18416590571095770881,5617332199157959827,16108262875150729845,1663832051453250245,16109461598114909288,17863238501337526790,4705681987041247309,16642988512044250742,6771384084718453471,15946681610373201036,6770615917442621308,16108391039666982080,16110868964993531845,17500813891715136709,516942039558781130,7571922272612697729,6770976271188266028,17930483222728531884,11597551256396059181,16080153014578273783,9724957550418271957,2188182014515013087,13573276755349877727,3312914156772316639,17843528661963497314,16564019724641316445,16122030483012570899,16099909058883950053,17425799000060773171,14543494300494175837,9070352990830796845,6043685452182719680,17853921627080165578,14755285491710413917,14735318319872093680,14325490750839143920,15918885420913647372,16087122363219739359,18285934846730436309,10092291746940775757,16070567701303050866,15509825092525619173,15811511948798707244,17716928100912059871,6770634470894780595,2044056749971287041,10826078489131377154,14279909218044476870,804777455109692921,6768950587060870640,2310731395486315087,17735218388565789739,14404164231565915469,16131662925080547085,14255264042053385714,16096430406378675698,7062256146223120917,17650978078654121516,8638149303331671885,14258140835467761409,17356026743407070717,3311541964162260138,3171854049820925935,5431145371792049983,9749040095873076721,17716879892338886111,4607004229382292656,16101899512103224503,14348290223423485125,3202427742019685389,8703079683059642703,17825368227221040582,16130587120827217435,9634534096232118807,16100489571377808960,7923655800090753504,6968889612263546768,15881120412026200028,16203863970629247158,7923585880970243578,6968924796669190080,17324775805934241503,14847787527538348767,8246674034006852319,13940079125969205365,7924013536527532161,14865811134452865845,15015501712499047558,363037860059667720,12735535291916363420,10558000713710972404,12781887479005176031,9595807802708399280,17690510343976443781,17634265872379024973,7921914242148076637,17966466283063346833,5617408303081785351,15874023529969123110,9077311671206697035,10216795830539227073,15867956038082623568,15339209194794077040,8266763632768841575,17827247989317302091,8122003451438001485,1720227107565713227,8193656681829912062,7925071863762327263,17343169917419712770,17429457306250060397,13349581839289810733,13933558654307412797,5618703290358357883,412190276914461658,15968651300080155483,179564392375037995,17369769270158684381,6980412356519583853,7497914989188275974,17367970976653444016,16111297526033755229,17561462860667547943,17966912322796089965,6770321763213838122,12271738789742328801,10569828133381791547,3471695332626930626,11880252060198448594,14009622973000911056,18209618908479499962,2860607352568189528,13623178805693625311,15059165100228160290,13237536222904211705,16636059194716488253,4261970381072365501,589366552364037042,17465678287066029351,13237537066943449677,16073080952610521661,12749936432197556768,16110492636220701475,1302192237736882416,17443467059983746783,5776753944549222413,1972319211485945335,5616476458382465851,8873132739101044762,16094842458107238219,16103627584708259877,3109550100423359892,4256567912281610071,16085611963613780063,6563252163514202960,9470492169010175803,13057025568974832607,16110904182811047630,14679470057490680019,13509776334785552431,17036553000702846431,16990710217112807135,12748348206442524876,7268751578986627011,14424449944459300349,17959775651266162940,14114013805561114652,18195351718428799424,17586309222695490413,1446954269811335120,17964797409588478716,1097520478388429008,7498319712837450509,4930874479641322719,18430450304563032799,13670594735667337261,14159821714769669623,16636046864764042305,8877166335771133886,2340742037038119708,17674059099136718422,8054357452994815549,6259965669619389980,149770161610374652,3111375077197942625,17788952278222483677,3111378819237147202,15429575569612976349,1138345137247936360,16073415197120901855,6259858189665677571,14271948210788187645,8888834021215291313,12810405241152455456,2045129513022874119,7924182250751635910,7923977941547547844,8017935625587820069,17973608100726844921,16075412913232635245,9346715111763341827,13820780757271692767,13125017595038494195,18216943317209821635,7925437156298848301,278972861367776693,7925973827645173235,9252328208315178821,16077903205882680287,6769778715818586293,7412668173137267778,16077903175769591481,16072432748426296676,16072448042683318418,17351352757830926499,3314583096797178941,6155854506809024265,14413702998105191391,351276626556100655,16532134747807555626,14948537411397449439,17849731669135719521,8943165673020810605,7922331061026414364,17735311656912427942,13131929675961730893,15428329323776311238,14029290030778117629,1576086157521586183,7921861616584515060,17489287081098353559,16532133790029845069,279048338092716284,4465414548383350260,14276447960597798111,17735310693238271473,6771193246012680013,9684673275749588778,14444159420315713788,9243707564339262449,16139878469419960260,17520373857527117605,10011779557225421133,5782053915860250876,8870969420814055135,13241998546911052224,1982250088774104963,13287552949006116063,12776597166308921283,14446698897654395331,6770513014297835143,13140203775301908665,17849372879963387063,12950019068640854653,17897038831012485989,7923550749133359453,13958406964643946455,18186017877727469055,17356845948375621814,7923550713773895158,17417206662870130679,18344814436413339741,10308160683696568026,15132901360200084383,7913476406706310653,6770976577467807088,13341315036494552861,7922042005130341875,11817402721401541252,17463593053430329954,6410158780908001389,11699776803800315143,7921896997903589179,17966460991663638152,6770969074478706776,4322395698879132749,2873165093061540860,12753232699185912826,8067037315261283200,16105919049942191608,6842058027684170480,9656]) c0_cfg c0_l_8 c0_n_8 rfl (by decide +kernel)
def c0_d_9_3 : List (List Nat) := [[Qf,Qe,QK,Qb,Qa,Qc,Qd],[Qf,Qe,V3,Qb,Qa,Qc,Qd],[Qf,Qe,Ja,Qb,Qa,Qc,Qd],[Qf,Qe,Qq,Qb,Qa,Qc,Qd],[Qf,Qe,Qk,Qj,Qb,Qa,Qc,Qd],[Qf,Qe,Qk,Qv,Qb,Qa,Qc,Qd],[Qf,Qe,Qk,Qw,Qb,Qa,Qc,Qd],[Qf,Qe,Qk,Qb,Qm,Qa,Qc,Qd],[Qf,Qe,Qk,Qb,QH,Qa,Qc,Qd],[Qf,Qe,Qk,Qb,Qa,JE,Qc,Qd],[Qf,Qe,Qk,Qb,Qa,Qc,QC,Qd],[Qf,Qe,QO,Qb,Qm,Qa,Qc,Qd],[Qf,Qe,QO,Qb,Qa,Qc,Qd],[Qf,Qe,Qj,Qw,Qa,Qc,Qd],[Qf,Qe,Qj,Qb,JQ,Qa,Qc,Qd],[Qf,Qe,Qj,Qb,JR,Qa,Qc,Qd],[Qf,Qe,Qj,Qb,Qm,Qa,Qc,Qd],[Qf,Qe,Qj,Qb,Qa,Q2,Qc,Qd],[Qf,Qe,Qj,Qb,Qa,Q0,Qc,Qd],[Qf,Qe,Qj,Qb,Qa,Qc,Vs,Qd],[Qf,Qe,Qj,Qb,Qa,Qc,Vt,Qd],[Qf,Qe,Qj,Qb,Qa,Qc,Q5,Qd],[Qf,Qe,Qj,Qb,Qa,Qc,QC,Qd],[Qf,Qe,Qj,Qb,Qa,Qc,QT],[Qf,Qe,QP,Qb,Qa,Qc,Qd],[Qf,Qe,K0,Qb,Qa,Qc,Qd],[Qf,Qe,K1,Qb,Qa,Qc,Qd],[Qf,Qe,Vx,Qb,Qa,Qc,Qd],[Qf,Qe,VA,Qb,Qa,Qc,Qd],[Qf,Qe,Qv,Qw,Qa,Qc,Qd],[Qf,Qe,Qv,Qb,Hm,Qa,Qc,Qd],[Qf,Qe,Qv,Qb,Hn,Qa,Qc,Qd],[Qf,Qe,Qv,Qb,Qm,Qa,Qc,Qd],[Qf,Qe,Qv,Qb,Qa,Q2,Qc,Qd],[Qf,Qe,Qv,Qb,Qa,Q0,Qc,Qd],[Qf,Qe,Qv,Qb,Qa,QI,Qc,Qd],[Qf,Qe,QZ,Qb,Qa,Qc,Qd],[Qf,Qe,QZ,Qa,Qc,Qd],[Qf,Qe,Ho,Qb,Qa,Qc,Qd],[Qf,Qe,Hp,Qb,Qa,Qc,Qd],[Qf,Qe,Hq,Qb,Qa,Qc,Qd],[Qf,Qe,Hr,Qb,Qa,Qc,Qd],[Qf,Qe,KB,Qb,Qa,Qc,Qd],[Qf,Qe,Qw,Qb,Qm,Qa,Qc,Qd],[Qf,Qe,Qw,Qb,Qa,Q2,Qc,Qd],[Qf,Qe,Qw,Qb,Qa,Q0,Qc,Qd],[Qf,Qe,Qb,Ki,Qm,Qa,Qc,Qd],[Qf,Qe,Qb,Qm,QH,Qa,Qc,Qd],[Qf,Qe,Qb,Qm,Qa,YN,Qc,Qd],[Qf,Qe,Qb,Qm,Qa,Q2,Qc,Qd],[Qf,Qe,Qb,Qm,Qa,YY,Qc,Qd],[Qf,Qe,Qb,Qm,Qa,Q0,Qc,Qd],[Qf,Qe,Qb,Qm,Qa,Qc,Qd],[Qf,Qe,Qb,Qm,Qa,QC,Qd],[Qf,Qe,Qb,KC,Qa,Qc,Qd],[Qf,Qe,Qb,JA,Qa,Qc,Qd],[Qf,Qe,Qb,KD,Qa,Qc,Qd],[Qf,Qe,Qb,Hs,Qa,Qc,Qd],[Qf,Qe,Qb,Ht,Qa,Qc,Qd],[Qf,Qe,Qb,Hu,Qa,Qc,Qd],[Qf,Qe,Qb,Hv,Qa,Qc,Qd],[Qf,Qe,Qb,QH,Qa,Q2,Qc,Qd],[Qf,Qe,Qb,QH,Qa,Q0,Qc,Qd],[Qf,Qe,Qb,Qa,Hw,Qc,Qd],[Qf,Qe,Qb,Qa,Hx,Qc,Qd],[Qf,Qe,Qb,Qa,KE,Qc,Qd],[Qf,Qe,Qb,Qa,KF,Qc,Qd],[Qf,Qe,Qb,Qa,QE,Qc,Qd],[Qf,Qe,Qb,Qa,Hy,Qc,Qd],[Qf,Qe,Qb,Qa,VB,Qc,Qd],[Qf,Qe,Qb,Qa,Ju,Qc,Qd],[Qf,Qe,Qb,Qa,Jc,Qc,Qd],[Qf,Qe,Qb,Qa,V2,Qc,Qd],[Qf,Qe,Qb,Qa,Hz,Qc,Qd],[Qf,Qe,Qb,Qa,Vy,Qc,Qd],[Qf,Qe,Qb,Qa,Jv,Qc,Qd],[Qf,Qe,Qb,Qa,Jd,Qc,Qd],[Qf,Qe,Qb,Qa,VZ,Qc,Qd],[Qf,Qe,Qb,Qa,HA,Qc,Qd],[Qf,Qe,Qb,Qa,K2,Qc,Qd],[Qf,Qe,Qb,Qa,JL,Qc,Qd],[Qf,Qe,Qb,Qa,Js,Qc,Qd],[Qf,Qe,Qb,Qa,Y7,Qc,Qd],[Qf,Qe,Qb,Qa,Q2,JE,Qc,Qd],[Qf,Qe,Qb,Qa,Q2,Qc,QC,Qd],[Qf,Qe,Qb,Qa,K3,Qc,Qd],[Qf,Qe,Qb,Qa,JM,Qc,Qd],[Qf,Qe,Qb,Qa,Jt,Qc,Qd],[Qf,Qe,Qb,Qa,YX,Qc,Qd],[Qf,Qe,Qb,Qa,Q0,JE,Qc,Qd],[Qf,Qe,Qb,Qa,Q0,Qc,QC,Qd],[Qf,Qe,Qb,Qa,QI,Qc,Qd],[Qf,Qe,Qb,Qa,Qx,Qc,Qd],[Qf,Qe,Qb,Qa,Qc,JB],[Qf,Vo,Qb,Qa,Qc,Qd],[Qf,HB,Qb,Qa,Qc,Qd],[Qf,Vp,Qb,Qa,Qc,Qd],[Qf,HC,Qb,Qa,Qc,Qd],[Vq,Qe,Qb,Qa,Qc,Qd],[HD,Qe,Qb,Qa,Qc,Qd],[Vr,Qe,Qb,Qa,Qc,Qd],[HE,Qe,Qb,Qa,Qc,Qd]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_9_3 : LevelN true c0_T 9 c0_d_9_3 := levelStep_fast (nl := 1391) (nx := c0_x_8) (decHints c0_P 2640 [10218530906285586050,6344249428700290953,8731914321403966904,17719533670758188767,12101464041764347868,13273197827102999519,16113112966390177268,17569632407399562535,13390854580427946321,13343304639010139635,2107106705154694947,13163908933323793755,845935620862636980,1956090506758184779,15490457945511485243,9075185829526560657,15266976434726559714,18417153308471530416,15488172060941934550,17377823047424255711,16104940398608075373,9646652868916016038,16564076749348796098,6259945326933572786,2302814947008039833,12752344751941561525,2291205485506721212,17411437800282578853,18045354377348061757,14114083586171670005,12024534511657112053,10393733865514102268,4680347280974220787,4494028444020897807,4463771990388242447,580726923218915285,1106619927674877967,4282354415322657786,17330941682995283679,1914838334649342013,16074111089392874783,807417427392543491,18110908493510630901,5906853901569996301,6980392618961470757,7196519580313980411,7925111449355940636,3835945239323270939,16564165042211707333,17490947346369738965,14032268857175738733,11596976172371524619,17672030852141735868,16125822313493904173,13177343329990212498,16158349231144648471,1379295492130136059,18303719396049860319,3928791828460968813,6259811838160925963,5933812326111514109,4463932904529387344,17536739730748006162,18113722962475579485,13296278747898647968,16857003030615952880,7922140639021948705,12655388348502380362,16077498731479883537,17436718870983472822,16131117582766794333,15027702895304508852,11808236178856812589,16071377982135857254,5620162342595458917,13105228801331476843,17464384404305370609,18173958675521835961,17989432944587957613,1294144573272029570,15267126243290898185,6769476066336263679,3881928460052324139,7925551251187137424,13749409732827078645,15483371593092292501,16099503308155083520,11161572907152087283,18136561722103380917,10352822768704161389,7799664271597474198,848611234865452687,4230446668946540908,13717395682492205996,16126028845038296880,11808320126664282726,544820722455673173,7340596685351346123,10037944005981531641,2318738687714246844,7655539237009015071,486547166618443526,17721887797657956460,12396918473932795984,364632195136685760,13506433185408009183,10727306853892427440,4463292124840905880,13866003449448213436,494464448591687788,14114013817379687609,2179176687875808764,495126305010463967,1058373736402454221,17337051926250948319,13140924116460227808,1924408330495633119,16070743524782030912,12792157045768867653,4463292497372962572,18045356796407664620,11365213795647742943,6772540686594863618,2317519365608955761,17687007061457385183,8808471103287191373,16129182403280363355,5448428520394846390,16564040821356269753,13347424879746571773,17611009629493527185,17991201698019764045,13338265583257450976,16094561013117553556,5616473978017681125,1818884056807337752,10644666041574137711,7412648382017222939,7614906067919435525,6770230338385427961,7380828389118294287,10852225296888029008,547001577676702687,4288374577068105589,16111234975792654047,7925884402829688451,11365356262530473755,4465708268789522946,6585870473772774968,15056423239343010038,17456219492180984050,7340622968576250608,16955479630681959935,80818687953611552,17619171630723895801,103847709054636049,4463332183096888591,1085102545325798504,9817267199462084360,17862365993422058975,3099235391382944589,8493518369998778121,886638359249382897,10817691947444704441,17969928315818064187,8493621975870051970,2039560963368906226,17968791058672086521,17971865959886477023,16137081306673540461,17970792838269368534,13351925731815192962,17381607122657608336,10811851397863446333,2557474384236362043,7257151680534311903,17525722311624852409,10905300759418959421,4464254564068713735,17543173566949619430,13343125535952169837,10500489522161716116,11479516362956562946,13708385205587762678,15132668421311022303,16069583300588526856,16070600422025195575,11350160706360964342,5787213905707073823,10346320712842218992,5787146471813996294,10917815135486472272,17308193137237100431,16126895454089598813,15927210990845543620,3030348751218696706,16014230413826809328,2317595397484561631,444182863564099725,849656264920277983,49694686370103484,15019646302419988668,11242399762503208205,15027916493420301248,13549572611792444168,1359815304302756272,11294073566590982607,15985770767595995836,16073696672134602792,4466083051387875603,7062210129311358958,15221592821751360288,17903461158828782559,6592229715998653293,7062289769439101106,160759252489712219,18209987984528661346,50882893175525181,14246609813256581195,2315893377376911796,8493543972253951414,11262924272858525178,2644188045981196575,2427505077621224992,3107513846837936699,10403797275746437131,819690445285229023,7422620138495717894,6931072781857709968,7280165905558046283,6935576381501857680,7185018720921266983,6940079981146005392,361710741977629957,194224378245865221,6925965608038199730,2317981735259856784,2159764211080300555,18119634309301112944,1129363312432114541,7255874064408584238,12833855618026581519,18117414459171278691,12826915553024406495,2316458017139215104,17751891972819496987,16091148097956075357,12703247938467527876,17320666006084864800,1295067455376298333,16085487534871785986,16102424689203081542,1292549662770788484,10380677379675614704,12504529929374269919,9609422169920438448,17822802778737569648,7922885308063969117,6948481237803560918,134828371776068592,9273053130464288649,10330685755646238193,17804100538042544719,17945020284003915853,4253096801748422685,4701178602153629487,13897951610873950235,17717008604656502608,16078815988044652313,54289009231131190,18439670931246550521,1996007186473386301,1562843286845912879,17717007791391049563,8864689043083222810,10408298913971832799,13215620133371448023,645699155029329749,17654241241682221867,7352090128189208653,5616182890866471008,163782201455271854,8193173857771323871,17399339557949043120,16109596104210720621,17631698781969385985,13048018425823149090,6770234442816379648,1006800111329992506,7924180652302304637,563195766618584119,17363310624607374841,847589285788881213,15800228749787329071,16105925263300778827,16130492806188713078,15388889764754843911,17344880596969589514,512050273289454685,17799763803281159963,1260427402529732685,12726527957751760390,17631802504377949684,6363733264938102621,670461391826450520,16109569509882434783,16071595818830138113,12706255761496208663,16122409460304907029,1952030577873847877,2976307018682800903,12717617760971054992,4560916335067324160,1562876569763712503,1720181936723195147,1545846969379915108,16070277339935607568,13897954452678374679,17873388390209205000,8385130760232733533,16069326771204256179,8888907325341986583,6293587470938142473,16106101475390811639,13364114356249540933,865218415540695985,15930623521756028409,6558286778358463984,13006475159500249861,5034778565049102464,5618263485324325306,4543561394408099929,4301287232848724400,6078460598991647055,2873103440428599007,5858983063958078818,9074782874561172596,17301406240554962738,16095651701878417245,337782251413896644,4642641350419491595,5734431726514560496,12876266577107005487,8421462433385967091,16071646096814329336,16125700658786333686,7926183469997751809,169989230556340012,13105276044440174770,5034937925445381626,12833855618026579388,8421463532898643443,7926272531810045433,17315617044548411149,17302255535858339693,17706886052137041392,602918308644909085,13818415294272751327,12942453897846261,9075095057067533535,821263036101668754,16069157884476220342,15437043702921916306,4279956166544324454,733507373395836406,13140205972584094582,17442968518910155620,15445192217650928173,6365929409517865831,3039352581634883062,28629463203538102]) c0_cfg c0_l_8 c0_n_8 rfl (by decide +kernel)
def c0_d_9 : List (List Nat) := (((c0_d_9_0 ++ c0_d_9_1) ++ c0_d_9_2) ++ c0_d_9_3)
theorem c0_l_9 : LevelN true c0_T 9 c0_d_9 := (LevelN_append (LevelN_append (LevelN_append c0_l_9_0 c0_l_9_1) c0_l_9_2) c0_l_9_3)
def c0_x_9 := toC16 c0_d_9
set_option maxRecDepth 32768 in
theorem c0_n_9 : 582 = c0_d_9.length := by decide +kernel
def c0_d_10 : List (List Nat) := [[Kj,Qf,Qe,Qb,Qa,Qc,Qd],[Kk,Qf,Qe,Qb,Qa,Qc,Qd],[JC,Qf,Qe,Qb,Qa,Qc,Qd],[QF,Qf,Qe,Qb,Qa,Qc,Qd],[JD,Qf,Qe,Qb,Qa,Qc,Qd],[QU,Qf,Qe,Qb,Qa,Qc,Qd],[QV,Qf,Qe,Qb,Qa,Qc,Qd],[Qp,Qf,Qe,Qb,Qa,Qc,Qd],[Ql,Qf,Qe,Qb,Qa,Qc,Qd],[QG,Qf,Qe,Qb,Qa,Qc,Qd],[Qs,Qf,Qe,Qb,Qa,Qc,Qd],[JF,Qf,Qe,Qb,Qa,Qc,Qd],[QR,Qf,Qe,Qb,Qa,Qc,Qd],[Qn,Qf,Qe,Qb,Qa,Qc,Qd],[Qn,Qf,Qb,Qa,Qc,Qd],[KI,Qf,Qe,Qb,Qa,Qc,Qd],[Qt,Qf,Qe,Qb,Qa,Qc,Qd],[JG,Qf,Qe,Qb,Qa,Qc,Qd],[QS,Qf,Qe,Qb,Qa,Qc,Qd],[Qo,Qf,Qe,Qb,Qa,Qc,Qd],[Qo,Qe,Qb,Qa,Qc,Qd],[KJ,Qf,Qe,Qb,Qa,Qc,Qd],[Qi,Qf,Qe,Qb,Qa,Qc,Qd],[Q9,Qf,Qe,Qb,Qa,Qc,Qd],[Qy,Qf,Qe,Qb,Qa,Qc,Qd],[Qh,Qf,Qe,Qb,Qa,Qc,Qd],[Qh,Qe,Qb,Qa,Qc,Qd],[J1,Qf,Qe,Qb,Qa,Qc,Qd],[Qf,Q1,Qe,Qb,Qa,Qc,Qd],[Qf,Qz,Qe,Qb,Qa,Qc,Qd],[Qf,Qg,Qe,Qb,Qa,Qc,Qd],[Qf,Qg,Qb,Qa,Qc,Qd],[Qf,J0,Qe,Qb,Qa,Qc,Qd],[Qf,Qe,Qk,Qb,Qa,Qc,Qd],[Qf,Qe,Qj,Qb,Qa,Qc,Qd],[Qf,Qe,Qv,Qb,Qa,Qc,Qd],[Qf,Qe,Qw,Qb,Qa,Qc,Qd],[Qf,Qe,Qb,Qm,Qa,Qc,Qd],[Qf,Qe,Qb,QH,Qa,Qc,Qd],[Qf,Qe,Qb,Qa,Q2,Qc,Qd],[Qf,Qe,Qb,Qa,Q0,Qc,Qd],[Qf,Qe,Qb,Qa,JE,Qc,Qd],[Qf,Qe,Qb,Qa,Qc,Vs,Qd],[Qf,Qe,Qb,Qa,Qc,Vt,Qd],[Qf,Qe,Qb,Qa,Qc,QC,Qd]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_10 : LevelN true c0_T 10 c0_d_10 := levelStep_fast (nl := 582) (nx := c0_x_9) (decHints c0_P 1995 [9245313596221492141,5768531343480658699,16420016755303505675,9184247974848760676,2663035713376098290,8349404447986545846,17417953994986090928,13132001711233109309,14482889795281307121,7241665115377852854,8026504201071025995,6963654757663956795,2158037721572832941,2160270345846296493,10353042924865089469,12496035647644972542,16590681270540694710,17959776655699211190,16139843329006201558,16275851058492866259,16275929848482766330,10949780849128604411,16275871595831615967,11465634672452443637,9179147340625776480,14284838261595436218,15653933646753952694,7419133095538057051,17705886402626777567,6588061738975788952,13161195415543738847,13789752794812189541,4463267390348344816,8642607455630581599,18015207197586946959,18198975922944794486,6861788048955244522,1360079375838490111,17847633379187494384,5403757563268472727,800315939183522239,1962228299396509467,12803752290833789366,18307941242355052981,17401629881759096694,17417672718324580653,9655558318696087307,75989032751014623,2170156193323810671,17298571781501096671,12911240385576476666,17417965691871738187,2004996783917958189,3313561769464749997,13683025645523080836,3311890510865567221,13811734312659377940,3687870863549672951,17961164155850928863,16094549150174207780,8371624577782878736,17522941219614292063,1382031962079380191,18073581782586941275,16275881459550467117,17704231636651093490,3310340352012656909,861645412574907190,11473947191915451103,3313280292493864433,7116777947163135938,18362265396367618783,16094518363884872749,16084880670944263250,16514127343952919890,3312488644366070495,3312770120272764678,7124612344468135845,16093100832955818228,11093019952065410418,16088315766941641375,16211941469973248354,16132165333715591903,8277342534247608162,13781823169075248993,12805338708433024181,16077355845294989813,3313086780540842626,17631513573677260775,17750988459471796013,7506926296650156077,3313368257175257823,3313649729694523256,13781823458262342615,17434472895917826549,11808418697920634635,6560379040616614761,3311195291017493259,3314124721024253881,16136945433639481305,16112743324035448722,1886439190215127202,13462297997017856351,16085563348107542003,8465315237066569635,13016211439246040949,11736289825499888339,1526146199215287799,6584559479165083483,17560290565197351739,6502621400994093117,6292284549451288799,15721491761009129303,3095046042353188667,3111410576105796239,11487325799239854837,8277427767354928624,12949172441642118651,17572773333197837232,13093008906681597425,8463791448467119347,4317595199779037045,13820471881261302495,6976884218937695474,15194982375597727547,15194983943278390626,13579161953658658660,3312066310394621427,14977897024620280764,17785523535869857013,5489320266505731117,3313720100627796703,18099401422165692252,3312071876662849679,7625402780094750483,3311362745547546477,12732719255577092029,4281660865339323827,17822810100603982815,3311186838526770733,17677437116073597774,12051053929805073313,4463549603835540447,12949174603566079943,3313157147196272116,18222372384482209726,17162641139742990118,18315563058177635039,9159742143070678517,17572846782097603403,16111414313184869876,4552563881611214096,17691633770053523629,8011329735645575981,6581365834884446383,17632875993805568843,8592292727873016893,16102608053945176287,3312494662330059762,18298934299702166991,17703631640849473352,4463071488260833069,279088134432612144,13654668045861445457,4464395254773363636,5407439133468778244,16090077505044985014,279024704583236242,13177600666587085051,9621234187905285616,16130537022259715973,7067237719901458707,7211353157976448893,12718973837672796895,4465275066711621108,16122954776179592096,16099071106156985603,17627897621345334803,16123218663265239357,16098701668924652962,3313263803573862066,16092256436114153262,16104149973691362835,16073978165380210723,4464669995274908034,13646996810694385535,17895150269407032496,11690770347465282109,212144970905497078,3737863712177118987,802219013233904480,4463270863163820891,17307090641964964720,16117571571813409581,3737797741228545075,7151149216204463608,821615784201039349,18010984574382443323,2368860684679565885,12506564269343552947,16119295612682908639,1005907741338106931,18317230207816882482,6617245787340403517,818302792835997919,3310339785810971451,16123517719995435935,16137591468825031968,4890751411987282691,7223199049239834100,1006347668075445647,16103729323063506770,1007192094900353347,18321733674299588434,2368827699559063466,835696198826864117,17500719716692069179,6968394651204009464,12550954247309187851,16111132834925579228,16158349231144004594,9061897619650769078,17605661595272434655,7295257188731606333,16110270860028534646,16130883774293239891,16119858543902812755,14047535474343457922,4465428840159587837,2585031267976470352,16130984835331383140,3313070288890885538,6043801279382347522,17321933976008580975,11758333217770257965,15881209474118345695,8520231477011964895,17704125895980450527,2584797235323588413,4464684628955603445,6286449433384843063,3311948091790233462,15109772139462008614,17461545624610815482,8888822800502998333,10245126150222986075,15400095070597018038,18263186850928521658,7124618741846894397,13020387798337172916,16106437573642137777,4464003875584472131,12930924701293903829,4303802910062353287,13411965423339025947,18213365756726457777,9502528340935784509,16093885627382098164,3314334726239417987,16098167409994882902,800315941331007619,3737909822752022299,16118433597787967435,17947934710466212947,11736129923558295357,7040174820407922170,13160326509855726363,14932651734805855729,16090849043396906229,7963454732943478147,6959152124513214460,17417533978591492511,18213469434635299133,17983963358649709279,16092837000094138413,16114229043043200851,11736376349298652531,6699301119400473017,16099856256460518607,7319440054948971667,7463555282628763644,12806129437019863711,17903002544161993140,16106567980532621303,3310714033432296211,16076544437784786555,10821576278368694482,16090115988001962527,15826738952455565923,4465920325057377210,16085663859296417498,18031833752578162339,12961168365493025423,13127429834433838577,4268842362304902111,18348754649294369247,13309226564762918875,4466115871726120436,18298933676088745860,9213025578278417725,17074761455289581043,12795534938413593017,14645129310997658513,4466871400244847327,17425235129385869129,15150917969604476205,17768665623387430810,17421013617722187705,15906583239385337761,12339290905979923962,17707136547128656863,16083266819947715564,836793081833324451,13334006405837407199,14410326797734247124,7233871189850911455,1987877308495696863,13338264814355071967,3313738789594987219,10655490596127563570,10834408557056810853,351241454648287126,5273138550865538549,18074691526584546907,13718773064569683005,17344452069829270373,12733282214127788011,7871722893138410997,17965949625591403231,13768593888387683901,16129428715908477877,3111415181955954051,4408450542137738207,10583283537295299295,16103533017533733730,6626534437871810499,4464531641195674143,3737968097069555483,802834760129778174,16072028953023009759,18146093288832416498,7196652414999715719,8349394699279392614,16073908318688656886,13606464206948661154,17563091725962063347,16091974986752813117,16097997979201172402,3311451807102661842,17374723801278046046,16117043849433433133,15266941012958639170,1670255412988944229,3311935238165656287,17326156995206994904,16116181817570039597,3310324805504202291,4890727824682081278,16073415212685737468,16091711072326515539,4464669999569940771,12889128608146382712,18275440797205216756,16094569543403027757,2244813476490770290,9900002645994943930,17886972925850441359,12961321442058017085,6646737688711883003,4464315627322204077,4466396410390574445,6333150997819781103,13021788053222163167,9177759756013735413,5420939046225940350,4265539921523391991,18209143705090819039,12496431183007244152,9024636819697615839,4633638678057154805,16093863816788311215,17704694672547626114,18279920692910306061,16076212344570475325,18299215813602029810,4464675040490938139,7328165189826961288,13135704572048029243,9621169906225659380,3311899628591782757,4818643853679779598,17718251008902291305,7310878569682929453,4464110329900514059,4467239736614041186,4464936597878530027,17974674727368043837,16080715948492817213,8011340031010402802,4465230997633254367,16097187178867635760,9956895070101567267,3310584707442901983,16096907009561048683,17765573870065938914,8277613082703646013,6]) c0_cfg c0_l_9 c0_n_9 rfl (by decide +kernel)
def c0_x_10 := toC16 c0_d_10
set_option maxRecDepth 32768 in
theorem c0_n_10 : 45 = c0_d_10.length := by decide +kernel
def c0_d_11 : List (List Nat) := [[Qf,Qe,Qb,Qa,Qc,Qd]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c0_l_11 : LevelN true c0_T 11 c0_d_11 := levelStep_fast (nl := 45) (nx := c0_x_10) (decHints c0_P 53 [2161604392870576045,16275935514650075053,7708614350844417778,16275805620296742271,17762105713621967349,16107952477495406519,17469241893938657761,18075952859683204637,11673015634064289605,15632697607495737261,9169080284851861647,3]) c0_cfg c0_l_10 c0_n_10 rfl (by decide +kernel)
def c0_x_11 := toC16 c0_d_11
set_option maxRecDepth 32768 in
theorem c0_n_11 : 1 = c0_d_11.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem c0_L : LowN true c0_R c0_T 12 := lowSearch c0_B c0_l_11 (by decide +kernel)

def T_raw : Nat := 16142589982646075647
def wit : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [8, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [12]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [11, 5]⟩, ⟨.or, [7, 15]⟩, ⟨.not, [16]⟩, ⟨.or, [10, 17]⟩, ⟨.and, [18, 14]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := c0_T) (V := 14) (p0 := 0) (p1 := 8) (p2 := 25) (p3 := 27) (by decide +kernel) (by decide +kernel) c0_B (by change LowN true c0_R c0_T 12; exact c0_L) h hlt

end PEqualNP.Outside.V_meta_127882__k14

theorem PEqualNP.Outside.V_meta_127882__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16142589982646075647 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16142589982646075647 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127882__k14.upper, PEqualNP.Outside.V_meta_127882__k14.lower⟩
