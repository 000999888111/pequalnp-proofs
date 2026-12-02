import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127852__k13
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
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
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
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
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
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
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
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := by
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
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)

def hintWord (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, w => Nat.mod w base :: hintWord base n (Nat.div w base)

def hintWords (base width : Nat) (words : List Nat) : List Nat :=
  words.flatMap (hintWord base width)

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


def w0 : Nat := 0xf00ff00

def w1 : Nat := 0x88888888

def w2 : Nat := 0xaaaaaaaa

def w3 : Nat := 0xcccccccc

def w4 : Nat := 0xff00ff00

def w5 : Nat := 0xfff0ff00

def w6 : Nat := 0xffff0000

def w7 : Nat := 0xa0a00000a0a0

def w8 : Nat := 0xaaaa0000aaaa

def w9 : Nat := 0xc0c00000c0c0

def w10 : Nat := 0xcccc0000cccc

def w11 : Nat := 0xf0f00000f0f0

def w12 : Nat := 0xaa00aa00aa00aa

def w13 : Nat := 0xcc00cc00cc00cc

def w14 : Nat := 0xfc00fc00fc00fc

def w15 : Nat := 0x202020202020202

def w16 : Nat := 0x808080808080808

def w17 : Nat := 0xa0a0a0a0a0a0a0a

def w18 : Nat := 0xc0c0c0c0c0c0c0c

def w19 : Nat := 0xc0ccccc0c0ccccc

def w20 : Nat := 0xe0e0e0e0e0e0e0e

def w21 : Nat := 0xf000f000f000f00

def w22 : Nat := 0x2020202020202020

def w23 : Nat := 0x2222222222222222

def w24 : Nat := 0x2a2a2a2a2a2a2a2a

def w25 : Nat := 0x3030303030303030

def w26 : Nat := 0x3232323232323232

def w27 : Nat := 0x3300330033003300

def w28 : Nat := 0x3333000033330000

def w29 : Nat := 0x3c3c3c3c3c3c3c3c

def w30 : Nat := 0x4040404040404040

def w31 : Nat := 0x4444444444444444

def w32 : Nat := 0x4c4c4c4c4c4c4c4c

def w33 : Nat := 0x4c4c4c4c4c4ccccc

def w34 : Nat := 0x5050505050505050

def w35 : Nat := 0x50f050f050f050f0

def w36 : Nat := 0x5555000055550000

def w37 : Nat := 0x5555444455554444

def w38 : Nat := 0x5c5c4c4c5c5c4c4c

def w39 : Nat := 0x5f5f4c4c5f5f4c4c

def w40 : Nat := 0x5f5f5f5f50500000

def w41 : Nat := 0x6666666666666666

def w42 : Nat := 0x7070707070707070

def w43 : Nat := 0x7f7f7f7f70700000

def w44 : Nat := 0x7f7f7f7f7f707f00

def w45 : Nat := 0x8080808080808080

def w46 : Nat := 0x808080808c8ccccc

def w47 : Nat := 0x808080808f80ff80

def w48 : Nat := 0x8888888888888888

def w49 : Nat := 0x8888cccc8888cccc

def w50 : Nat := 0x8a8a8a8a8a8a8a8a

def w51 : Nat := 0x8c8c8c8c8c8c8c8c

def w52 : Nat := 0x9898989898989898

def w53 : Nat := 0xa0a00000a0a00000

def w54 : Nat := 0xa0a02020a0a02020

def w55 : Nat := 0xa0a08080a0a08080

def w56 : Nat := 0xa0a08080afa0ff80

def w57 : Nat := 0xa0a0a0a0a0a00000

def w58 : Nat := 0xa0a0a0a0a0a0a0a0

def w59 : Nat := 0xa0a0b0b0a0a0b0b0

def w60 : Nat := 0xa8a88888a8a88888

def w61 : Nat := 0xa8a8a8a8a8a8a8a8

def w62 : Nat := 0xaa00aa00aa00aa00

def w63 : Nat := 0xaa88aa88aa88aa88

def w64 : Nat := 0xaaa0aaa0aaa0aaa0

def w65 : Nat := 0xaaaa0000aaaa0000

def w66 : Nat := 0xaaaa8888aaaa8888

def w67 : Nat := 0xaaaaaaaa88888888

def w68 : Nat := 0xaaaaaaaaaaaaaaaa

def w69 : Nat := 0xaeaeaeaeaeaeaeae

def w70 : Nat := 0xb0b0b0b0b0b0b0b0

def w71 : Nat := 0xb3b3b3b3b0b00000

def w72 : Nat := 0xc0c08080c0c08080

def w73 : Nat := 0xc0c0c0c0c0c0c0c0

def w74 : Nat := 0xc8c8c8c8c8c8c8c8

def w75 : Nat := 0xcc00cc00cc00cc00

def w76 : Nat := 0xcccc0000cccc0000

def w77 : Nat := 0xcccc4c4ccccc4c4c

def w78 : Nat := 0xcccc8080cccc8080

def w79 : Nat := 0xcccc8888cccc8888

def w80 : Nat := 0xcccccccc88888888

def w81 : Nat := 0xccccccccc0c00000

def w82 : Nat := 0xcccccccccccc0000

def w83 : Nat := 0xcccccccccccccccc

def w84 : Nat := 0xcceecceecceeccee

def w85 : Nat := 0xcf00cf00cf00cf00

def w86 : Nat := 0xcfcccfcccfcccfcc

def w87 : Nat := 0xd0d0d0d0d0d0d0d0

def w88 : Nat := 0xdcdcdcdcdcdcdcdc

def w89 : Nat := 0xe0e0e0e0e0e0e0e0

def w90 : Nat := 0xeaeaeaeaeaeaeaea

def w91 : Nat := 0xececcccce0e00000

def w92 : Nat := 0xecececececececec

def w93 : Nat := 0xeeeeeeeeeeeeeeee

def w94 : Nat := 0xf000f000f000f000

def w95 : Nat := 0xf0f00000f0f00000

def w96 : Nat := 0xf0f03030f0f03030

def w97 : Nat := 0xf0f08080f0f08080

def w98 : Nat := 0xf0f0a0a0f0f0a0a0

def w99 : Nat := 0xf0f0c0c0f0f0c0c0

def w100 : Nat := 0xf0f0f0f0f0f0f0f0

def w101 : Nat := 0xf2f2f2f2f2f2f2f2

def w102 : Nat := 0xfafafafafafafafa

def w103 : Nat := 0xfc00fc00fc00fc00

def w104 : Nat := 0xfcfc4c4cfcfc4c4c

def w105 : Nat := 0xfcfcccccfcfccccc

def w106 : Nat := 0xfcfcfcfcfcfcfcfc

def w107 : Nat := 0xfefefefefefefefe

def w108 : Nat := 0xff00ff00ff00ff00

def w109 : Nat := 0xff80ff80ff80ff80

def w110 : Nat := 0xffccffccffc0ff00

def w111 : Nat := 0xffccffccffccffcc

def w112 : Nat := 0xfff0ff00fff0ff00

def w113 : Nat := 0xfff0fff0fff0fff0

def w114 : Nat := 0xffff0000ffff0000

def w115 : Nat := 0xffffa0a0ffffa0a0

def w116 : Nat := 0xffffaaaaffffaaaa

def w117 : Nat := 0xffffccccffffcccc

def w118 : Nat := 0xffffffff00000000

def w119 : Nat := 0xffffffff88888888

def w120 : Nat := 0xffffffffaaaaaaaa

def w121 : Nat := 0xffffffffcccc0000

def w122 : Nat := 0xffffffffcccccccc

def w123 : Nat := 0xfffffffff0f00000

def w124 : Nat := 0xffffffffff00ff00

def w125 : Nat := 0xfffffffffff0ff00

def w126 : Nat := 0xffffffffffff0000

def n15_T : Nat := 0xacacacacacacacac
def n15_R : List Nat := [0,1,2]
def n15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := []
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by simp [n15_Z]
def n15_C : List (Nat × List (Nat × Nat × Nat)) := []
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [4,8,32,0x80]
def n15_QM : List Nat := [1,2,16,64]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 0 0 15 4 4 16 0x1111 0xffff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_d2_0 : List (List Nat) := [[w68,w83,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l2_0 : LevelN true n15_T 2 n15_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n15_cfg (LevelN_nil true n15_T 1) rfl rfl (by decide +kernel)
def n15_d2 : List (List Nat) := n15_d2_0
theorem n15_l2 : LevelN true n15_T 2 n15_d2 := n15_l2_0
def n15_x2 := toC16 n15_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len2 : 1 = n15_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 3 :=
  lowSearch n15_B n15_l2 (by decide +kernel)

def n16_T : Nat := 0xaaacaaacaaacaaac
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s0 : SliceProp true n16_R n16_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n16_B n15_B n15_L (by decide +kernel)
def n16_Z : List SliceD := [(0xf0f,3,[0,1,3],false)]
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n16_s0
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [4,8,32,0x80,0x200,0x800,0x2000,0x8000]
def n16_QM : List Nat := [1,2,16,64,0x100,0x400,0x1000,0x4000]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_d3_0 : List (List Nat) := [[w68,w83,w100,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l3_0 : LevelN true n16_T 3 n16_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n16_cfg (LevelN_nil true n16_T 2) rfl rfl (by decide +kernel)
def n16_d3 : List (List Nat) := n16_d3_0
theorem n16_l3 : LevelN true n16_T 3 n16_d3 := n16_l3_0
def n16_x3 := toC16 n16_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len3 : 1 = n16_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 4 :=
  lowSearch n16_B n16_l3 (by decide +kernel)

def n17_T : Nat := 0xacccacccacccaccc
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s0 : SliceProp true n17_R n17_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n17_B n15_B n15_L (by decide +kernel)
def n17_Z : List SliceD := [(0xf0f0,3,[0,1,3],false)]
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n17_s0
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[],[2,3,6,7,10,11,13,15],[0,1,4,5,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [4,8,64,0x80,0x400,0x800,0x2000,0x8000]
def n17_QM : List Nat := [1,2,16,32,0x100,0x200,0x1000,0x4000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_d3_0 : List (List Nat) := [[w68,w83,w100,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l3_0 : LevelN true n17_T 3 n17_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n17_cfg (LevelN_nil true n17_T 2) rfl rfl (by decide +kernel)
def n17_d3 : List (List Nat) := n17_d3_0
theorem n17_l3 : LevelN true n17_T 3 n17_d3 := n17_l3_0
def n17_x3 := toC16 n17_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len3 : 1 = n17_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 4 :=
  lowSearch n17_B n17_l3 (by decide +kernel)

def n18_T : Nat := 0xaaaaacccaaaaaccc
def n18_R : List Nat := [0,1,2,3,4]
def n18_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s0 : SliceProp true n18_R n18_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n18_B n16_B n16_L (by decide +kernel)
def n18_Z : List SliceD := [(0xf0f0f0f0,4,[0,1,3,4],false)]
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n18_s0
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[],[2,3,6,7,10,11,13,15,17,19,21,23,25,27,29,31],[0,1,4,5,8,9,12,14,16,18,20,22,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [4,8,64,0x80,0x400,0x800,0x2000,0x8000,0x20000,0x80000,0x200000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def n18_QM : List Nat := [1,2,16,32,0x100,0x200,0x1000,0x4000,0x10000,0x40000,0x100000,0x400000,0x1000000,0x4000000,0x10000000,0x40000000]
def n18_C16 := toC16 n18_t.cuts
def n18_K16 := toC16 (n18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 1 1 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n18_PM n18_QM n18_C16 n18_K16 := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_d4_0 : List (List Nat) := [[w68,w83,w100,w108,w114]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l4_0 : LevelN true n18_T 4 n18_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n18_cfg (LevelN_nil true n18_T 3) rfl rfl (by decide +kernel)
def n18_d4 : List (List Nat) := n18_d4_0
theorem n18_l4 : LevelN true n18_T 4 n18_d4 := n18_l4_0
def n18_x4 := toC16 n18_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len4 : 1 = n18_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 5 :=
  lowSearch n18_B n18_l4 (by decide +kernel)

def n20_T : Nat := 0x2828282828282828
def n20_R : List Nat := [0,1,2]
def n20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
def n20_Z : List SliceD := []
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by simp [n20_Z]
def n20_C : List (Nat × List (Nat × Nat × Nat)) := []
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [8,32]
def n20_QM : List Nat := [1,2,4,16,64,0x80]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 0 0 63 2 6 64 65 0xfff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_d1_0 : List (List Nat) := [[w48,w58],[w17,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l1_0 : LevelN true n20_T 1 n20_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n20_cfg (LevelN_nil true n20_T 0) rfl rfl (by decide +kernel)
def n20_d1 : List (List Nat) := n20_d1_0
theorem n20_l1 : LevelN true n20_T 1 n20_d1 := n20_l1_0
def n20_x1 := toC16 n20_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len1 : 2 = n20_d1.length := by decide +kernel
def n20_d2_0 : List (List Nat) := [[w48,w68,w100],[w17,w68,w83]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l2_0 : LevelN true n20_T 2 n20_d2_0 :=
  levelStep_fast (nl := 2) (nx := n20_x1) (hintWords 2 64 [2]) n20_cfg n20_l1 n20_len1 rfl (by decide +kernel)
def n20_d2 : List (List Nat) := n20_d2_0
theorem n20_l2 : LevelN true n20_T 2 n20_d2 := n20_l2_0
def n20_x2 := toC16 n20_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len2 : 2 = n20_d2.length := by decide +kernel
def n20_d3_0 : List (List Nat) := [[w68,w83,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l3_0 : LevelN true n20_T 3 n20_d3_0 :=
  levelStep_fast (nl := 2) (nx := n20_x2) (hintWords 4 32 [0x6c]) n20_cfg n20_l2 n20_len2 rfl (by decide +kernel)
def n20_d3 : List (List Nat) := n20_d3_0
theorem n20_l3 : LevelN true n20_T 3 n20_d3 := n20_l3_0
def n20_x3 := toC16 n20_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len3 : 1 = n20_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 4 :=
  lowSearch n20_B n20_l3 (by decide +kernel)

def n21_T : Nat := 0x2c2c2c2c2c2c2c2c
def n21_R : List Nat := [0,1,2]
def n21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
def n21_Z : List SliceD := []
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by simp [n21_Z]
def n21_C : List (Nat × List (Nat × Nat × Nat)) := []
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [4,8,32]
def n21_QM : List Nat := [1,2,16,64,0x80]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 0 0 31 3 5 32 0x421 0x7fff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_d1_0 : List (List Nat) := [[w83,w89],[w88,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l1_0 : LevelN true n21_T 1 n21_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n21_cfg (LevelN_nil true n21_T 0) rfl rfl (by decide +kernel)
def n21_d1 : List (List Nat) := n21_d1_0
theorem n21_l1 : LevelN true n21_T 1 n21_d1 := n21_l1_0
def n21_x1 := toC16 n21_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len1 : 2 = n21_d1.length := by decide +kernel
def n21_d2_0 : List (List Nat) := [[w83,w93,w100],[w23,w83,w100],[w58,w83,w100],[w34,w83,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l2_0 : LevelN true n21_T 2 n21_d2_0 :=
  levelStep_fast (nl := 2) (nx := n21_x1) (hintWords 2 64 [2]) n21_cfg n21_l1 n21_len1 rfl (by decide +kernel)
def n21_d2 : List (List Nat) := n21_d2_0
theorem n21_l2 : LevelN true n21_T 2 n21_d2 := n21_l2_0
def n21_x2 := toC16 n21_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len2 : 4 = n21_d2.length := by decide +kernel
def n21_d3_0 : List (List Nat) := [[w68,w83,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l3_0 : LevelN true n21_T 3 n21_d3_0 :=
  levelStep_fast (nl := 4) (nx := n21_x2) (hintWords 4 32 [0xe4]) n21_cfg n21_l2 n21_len2 rfl (by decide +kernel)
def n21_d3 : List (List Nat) := n21_d3_0
theorem n21_l3 : LevelN true n21_T 3 n21_d3 := n21_l3_0
def n21_x3 := toC16 n21_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len3 : 1 = n21_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 4 :=
  lowSearch n21_B n21_l3 (by decide +kernel)

def n22_T : Nat := 0x1a1a1a1a1a1a1a1a
def n22_R : List Nat := [0,1,2]
def n22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
def n22_Z : List SliceD := []
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by simp [n22_Z]
def n22_C : List (Nat × List (Nat × Nat × Nat)) := []
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [2,8,16]
def n22_QM : List Nat := [1,4,32,64,0x80]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 0 0 31 3 5 32 0x421 0x7fff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_d1_0 : List (List Nat) := [[w68,w70],[w90,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l1_0 : LevelN true n22_T 1 n22_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n22_cfg (LevelN_nil true n22_T 0) rfl rfl (by decide +kernel)
def n22_d1 : List (List Nat) := n22_d1_0
theorem n22_l1 : LevelN true n22_T 1 n22_d1 := n22_l1_0
def n22_x1 := toC16 n22_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len1 : 2 = n22_d1.length := by decide +kernel
def n22_d2_0 : List (List Nat) := [[w68,w93,w100],[w31,w68,w100],[w68,w73,w100],[w25,w68,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l2_0 : LevelN true n22_T 2 n22_d2_0 :=
  levelStep_fast (nl := 2) (nx := n22_x1) (hintWords 2 64 [2]) n22_cfg n22_l1 n22_len1 rfl (by decide +kernel)
def n22_d2 : List (List Nat) := n22_d2_0
theorem n22_l2 : LevelN true n22_T 2 n22_d2 := n22_l2_0
def n22_x2 := toC16 n22_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len2 : 4 = n22_d2.length := by decide +kernel
def n22_d3_0 : List (List Nat) := [[w68,w83,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l3_0 : LevelN true n22_T 3 n22_d3_0 :=
  levelStep_fast (nl := 4) (nx := n22_x2) (hintWords 4 32 [0xe4]) n22_cfg n22_l2 n22_len2 rfl (by decide +kernel)
def n22_d3 : List (List Nat) := n22_d3_0
theorem n22_l3 : LevelN true n22_T 3 n22_d3 := n22_l3_0
def n22_x3 := toC16 n22_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len3 : 1 = n22_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 4 :=
  lowSearch n22_B n22_l3 (by decide +kernel)

def n25_T : Nat := 0x9898989898989898
def n25_R : List Nat := [0,1,2]
def n25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := []
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by simp [n25_Z]
def n25_C : List (Nat × List (Nat × Nat × Nat)) := []
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [8,16,0x80]
def n25_QM : List Nat := [1,2,4,32,64]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 0 0 31 3 5 32 0x421 0x7fff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_d1_0 : List (List Nat) := [[w26,w68]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l1_0 : LevelN true n25_T 1 n25_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n25_cfg (LevelN_nil true n25_T 0) rfl rfl (by decide +kernel)
def n25_d1 : List (List Nat) := n25_d1_0
theorem n25_l1 : LevelN true n25_T 1 n25_d1 := n25_l1_0
def n25_x1 := toC16 n25_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len1 : 1 = n25_d1.length := by decide +kernel
def n25_d2_0 : List (List Nat) := [[w68,w83,w102],[w25,w68,w83]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l2_0 : LevelN true n25_T 2 n25_d2_0 :=
  levelStep_fast (nl := 1) (nx := n25_x1) (hintWords 2 64 [0]) n25_cfg n25_l1 n25_len1 rfl (by decide +kernel)
def n25_d2 : List (List Nat) := n25_d2_0
theorem n25_l2 : LevelN true n25_T 2 n25_d2 := n25_l2_0
def n25_x2 := toC16 n25_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len2 : 2 = n25_d2.length := by decide +kernel
def n25_d3_0 : List (List Nat) := [[w68,w83,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l3_0 : LevelN true n25_T 3 n25_d3_0 :=
  levelStep_fast (nl := 2) (nx := n25_x2) (hintWords 4 32 [0x6c]) n25_cfg n25_l2 n25_len2 rfl (by decide +kernel)
def n25_d3 : List (List Nat) := n25_d3_0
theorem n25_l3 : LevelN true n25_T 3 n25_d3 := n25_l3_0
def n25_x3 := toC16 n25_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len3 : 1 = n25_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 4 :=
  lowSearch n25_B n25_l3 (by decide +kernel)

def n26_T : Nat := 0x98b098b098b098b0
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s0 : SliceProp true n26_R n26_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n26_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s1 : SliceProp true n26_R n26_T (0xf0f0,4,[3,1,0],true) :=
  mkSlice (w := 4) n26_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s2 : SliceProp true n26_R n26_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n26_B n25_B n25_L (by decide +kernel)
def n26_Z : List SliceD := [(0xaaaa,3,[1,2,3],false),(0xf0f0,4,[3,1,0],true),(0xff00,4,[0,1,2],false)]
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n26_s0
  · exact n26_s1
  · exact n26_s2
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(0,0,2)])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[[]],[4,5,7,11,12,15],[0,1,2,3,6,8,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [16,32,0x80,0x800,0x1000,0x8000]
def n26_QM : List Nat := [1,2,4,8,64,0x100,0x200,0x400,0x2000,0x4000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_d3_0 : List (List Nat) := [[w48,w62,w83,w100],[w35,w62,w68,w83]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l3_0 : LevelN true n26_T 3 n26_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n26_cfg (LevelN_nil true n26_T 2) rfl rfl (by decide +kernel)
def n26_d3 : List (List Nat) := n26_d3_0
theorem n26_l3 : LevelN true n26_T 3 n26_d3 := n26_l3_0
def n26_x3 := toC16 n26_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len3 : 2 = n26_d3.length := by decide +kernel
def n26_d4_0 : List (List Nat) := [[w48,w68,w83,w100,w108],[w23,w68,w83,w100,w108],[w62,w68,w83,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4_0 : LevelN true n26_T 4 n26_d4_0 :=
  levelStep_fast (nl := 2) (nx := n26_x3) (hintWords 8 21 [0x625614]) n26_cfg n26_l3 n26_len3 rfl (by decide +kernel)
def n26_d4 : List (List Nat) := n26_d4_0
theorem n26_l4 : LevelN true n26_T 4 n26_d4 := n26_l4_0
def n26_x4 := toC16 n26_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len4 : 3 = n26_d4.length := by decide +kernel
def n26_d5_0 : List (List Nat) := [[w68,w83,w100,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5_0 : LevelN true n26_T 5 n26_d5_0 :=
  levelStep_fast (nl := 3) (nx := n26_x4) (hintWords 8 21 [0x2489242432041144,0x2492]) n26_cfg n26_l4 n26_len4 rfl (by decide +kernel)
def n26_d5 : List (List Nat) := n26_d5_0
theorem n26_l5 : LevelN true n26_T 5 n26_d5 := n26_l5_0
def n26_x5 := toC16 n26_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len5 : 1 = n26_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 6 :=
  lowSearch n26_B n26_l5 (by decide +kernel)

def n27_T : Nat := 0x3e3e3e3e3e3e3e3e
def n27_R : List Nat := [0,1,2]
def n27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
def n27_Z : List SliceD := []
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by simp [n27_Z]
def n27_C : List (Nat × List (Nat × Nat × Nat)) := []
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [2,4,8,16,32]
def n27_QM : List Nat := [1,64,0x80]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 0 0 7 5 3 8 0x1249 0x7fff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_d1_0 : List (List Nat) := [[w83,w101]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l1_0 : LevelN true n27_T 1 n27_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n27_cfg (LevelN_nil true n27_T 0) rfl rfl (by decide +kernel)
def n27_d1 : List (List Nat) := n27_d1_0
theorem n27_l1 : LevelN true n27_T 1 n27_d1 := n27_l1_0
def n27_x1 := toC16 n27_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len1 : 1 = n27_d1.length := by decide +kernel
def n27_d2_0 : List (List Nat) := [[w83,w93,w100],[w17,w83,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l2_0 : LevelN true n27_T 2 n27_d2_0 :=
  levelStep_fast (nl := 1) (nx := n27_x1) (hintWords 2 64 [1]) n27_cfg n27_l1 n27_len1 rfl (by decide +kernel)
def n27_d2 : List (List Nat) := n27_d2_0
theorem n27_l2 : LevelN true n27_T 2 n27_d2 := n27_l2_0
def n27_x2 := toC16 n27_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len2 : 2 = n27_d2.length := by decide +kernel
def n27_d3_0 : List (List Nat) := [[w68,w83,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l3_0 : LevelN true n27_T 3 n27_d3_0 :=
  levelStep_fast (nl := 2) (nx := n27_x2) (hintWords 4 32 [0x6c]) n27_cfg n27_l2 n27_len2 rfl (by decide +kernel)
def n27_d3 : List (List Nat) := n27_d3_0
theorem n27_l3 : LevelN true n27_T 3 n27_d3 := n27_l3_0
def n27_x3 := toC16 n27_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len3 : 1 = n27_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 4 :=
  lowSearch n27_B n27_l3 (by decide +kernel)

def n28_T : Nat := 0xaec0aec0aec0aec
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s0 : SliceProp true n28_R n28_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n28_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s1 : SliceProp true n28_R n28_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n28_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s2 : SliceProp true n28_R n28_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n28_B n15_B n15_L (by decide +kernel)
def n28_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xf0f,3,[0,1,3],false)]
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n28_s0
  · exact n28_s1
  · exact n28_s2
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(1,[])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[[]],[2,3,5,6,7,9,11],[0,1,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [4,8,32,64,0x80,0x200,0x800]
def n28_QM : List Nat := [1,2,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_d3_0 : List (List Nat) := [[w64,w83,w100,w108],[w68,w86,w100,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l3_0 : LevelN true n28_T 3 n28_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n28_cfg (LevelN_nil true n28_T 2) rfl rfl (by decide +kernel)
def n28_d3 : List (List Nat) := n28_d3_0
theorem n28_l3 : LevelN true n28_T 3 n28_d3 := n28_l3_0
def n28_x3 := toC16 n28_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len3 : 2 = n28_d3.length := by decide +kernel
def n28_d4_0 : List (List Nat) := [[w68,w100,w108,w111],[w68,w83,w100,w108,w113],[w21,w68,w83,w100,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l4_0 : LevelN true n28_T 4 n28_d4_0 :=
  levelStep_fast (nl := 2) (nx := n28_x3) (hintWords 8 21 [0x98d8d2]) n28_cfg n28_l3 n28_len3 rfl (by decide +kernel)
def n28_d4 : List (List Nat) := n28_d4_0
theorem n28_l4 : LevelN true n28_T 4 n28_d4 := n28_l4_0
def n28_x4 := toC16 n28_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len4 : 3 = n28_d4.length := by decide +kernel
def n28_d5_0 : List (List Nat) := [[w68,w83,w100,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l5_0 : LevelN true n28_T 5 n28_d5_0 :=
  levelStep_fast (nl := 3) (nx := n28_x4) (hintWords 8 21 [0x5904809241248249,0x1c6124]) n28_cfg n28_l4 n28_len4 rfl (by decide +kernel)
def n28_d5 : List (List Nat) := n28_d5_0
theorem n28_l5 : LevelN true n28_T 5 n28_d5 := n28_l5_0
def n28_x5 := toC16 n28_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len5 : 1 = n28_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 6 :=
  lowSearch n28_B n28_l5 (by decide +kernel)

def n29_T : Nat := 0x2e2e2e2e2e2e2e2e
def n29_R : List Nat := [0,1,2]
def n29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
def n29_Z : List SliceD := []
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by simp [n29_Z]
def n29_C : List (Nat × List (Nat × Nat × Nat)) := []
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [2,4,8,32]
def n29_QM : List Nat := [1,16,64,0x80]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 0 0 15 4 4 16 0x1111 0xffff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_d2_0 : List (List Nat) := [[w68,w83,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l2_0 : LevelN true n29_T 2 n29_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n29_cfg (LevelN_nil true n29_T 1) rfl rfl (by decide +kernel)
def n29_d2 : List (List Nat) := n29_d2_0
theorem n29_l2 : LevelN true n29_T 2 n29_d2 := n29_l2_0
def n29_x2 := toC16 n29_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len2 : 1 = n29_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 3 :=
  lowSearch n29_B n29_l2 (by decide +kernel)

def n31_T : Nat := 0xef20ef20ef20ef2
def n31_R : List Nat := [0,1,2,3]
def n31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s0 : SliceProp true n31_R n31_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n31_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s1 : SliceProp true n31_R n31_T (0xaaaa,4,[2,3,1],true) :=
  mkSlice (w := 1) n31_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s2 : SliceProp true n31_R n31_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n31_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s3 : SliceProp true n31_R n31_T (0xf0f,3,[3,0,1],false) :=
  mkSlice (w := 0) n31_B n15_B n15_L (by decide +kernel)
def n31_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,3,1],true),(0x3333,3,[0,2,3],false),(0xf0f,3,[3,0,1],false)]
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n31_s0
  · exact n31_s1
  · exact n31_s2
  · exact n31_s3
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(0,[]),(1,[(1,0,2)]),(0,[(1,0,1)]),(0,[(1,0,1),(0,2,3)]),(1,[(1,0,2),(3,1,3)]),(1,[(1,1,2)]),(0,[(3,0,2)])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[[]],[1,4,5,6,7,9,10,11],[0,2,3,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [2,16,32,64,0x80,0x200,0x400,0x800]
def n31_QM : List Nat := [1,4,8,0x100,0x1000,0x2000,0x4000,0x8000]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_d3_0 : List (List Nat) := [[w68,w83,w100,w103],[w14,w68,w83,w100],[w68,w100,w103,w106],[w14,w68,w100,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l3_0 : LevelN true n31_T 3 n31_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0xfbe]) n31_cfg (LevelN_nil true n31_T 2) rfl rfl (by decide +kernel)
def n31_d3 : List (List Nat) := n31_d3_0
theorem n31_l3 : LevelN true n31_T 3 n31_d3 := n31_l3_0
def n31_x3 := toC16 n31_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len3 : 4 = n31_d3.length := by decide +kernel
def n31_d4_0 : List (List Nat) := [[w68,w83,w100,w106,w108],[w68,w100,w106,w108],[w18,w68,w100,w108],[w68,w83,w100,w108,w111],[w27,w68,w83,w100,w108],[w68,w83,w100,w108,w113],[w21,w68,w83,w100,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l4_0 : LevelN true n31_T 4 n31_d4_0 :=
  levelStep_fast (nl := 4) (nx := n31_x3) (hintWords 16 16 [0xdc005411ba03254,0x9811100]) n31_cfg n31_l3 n31_len3 rfl (by decide +kernel)
def n31_d4 : List (List Nat) := n31_d4_0
theorem n31_l4 : LevelN true n31_T 4 n31_d4 := n31_l4_0
def n31_x4 := toC16 n31_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len4 : 7 = n31_d4.length := by decide +kernel
def n31_d5_0 : List (List Nat) := [[w68,w83,w100,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l5_0 : LevelN true n31_T 5 n31_d5_0 :=
  levelStep_fast (nl := 7) (nx := n31_x4) (hintWords 32 12 [0x8c421040310840,0x6802c02d4010842,0x201785c0]) n31_cfg n31_l4 n31_len4 rfl (by decide +kernel)
def n31_d5 : List (List Nat) := n31_d5_0
theorem n31_l5 : LevelN true n31_T 5 n31_d5 := n31_l5_0
def n31_x5 := toC16 n31_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len5 : 1 = n31_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 6 :=
  lowSearch n31_B n31_l5 (by decide +kernel)

def n32_T : Nat := 0x2eea2eea2eea2eea
def n32_R : List Nat := [0,1,2,3]
def n32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s0 : SliceProp true n32_R n32_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n32_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s1 : SliceProp true n32_R n32_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n32_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s2 : SliceProp true n32_R n32_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n32_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s3 : SliceProp true n32_R n32_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n32_B n29_B n29_L (by decide +kernel)
def n32_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f0,3,[0,1,3],false),(0xff00,3,[0,1,2],false)]
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n32_s0
  · exact n32_s1
  · exact n32_s2
  · exact n32_s3
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(0,[])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[[]],[1,3,5,6,7,9,10,11,13],[0,2,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [2,8,32,64,0x80,0x200,0x400,0x800,0x2000]
def n32_QM : List Nat := [1,4,16,0x100,0x1000,0x4000,0x8000]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_d4_0 : List (List Nat) := [[w68,w83,w94,w100,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l4_0 : LevelN true n32_T 4 n32_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [1]) n32_cfg (LevelN_nil true n32_T 3) rfl rfl (by decide +kernel)
def n32_d4 : List (List Nat) := n32_d4_0
theorem n32_l4 : LevelN true n32_T 4 n32_d4 := n32_l4_0
def n32_x4 := toC16 n32_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len4 : 1 = n32_d4.length := by decide +kernel
def n32_d5_0 : List (List Nat) := [[w68,w83,w100,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l5_0 : LevelN true n32_T 5 n32_d5_0 :=
  levelStep_fast (nl := 1) (nx := n32_x4) (hintWords 8 21 [0x200024069364b000,0x51802]) n32_cfg n32_l4 n32_len4 rfl (by decide +kernel)
def n32_d5 : List (List Nat) := n32_d5_0
theorem n32_l5 : LevelN true n32_T 5 n32_d5 := n32_l5_0
def n32_x5 := toC16 n32_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len5 : 1 = n32_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 6 :=
  lowSearch n32_B n32_l5 (by decide +kernel)

def n34_T : Nat := 0x3ee03ee03ee03ee
def n34_R : List Nat := [0,1,2,3]
def n34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s0 : SliceProp true n34_R n34_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n34_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s1 : SliceProp true n34_R n34_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n34_B n27_B n27_L (by decide +kernel)
def n34_Z : List SliceD := [(0x3333,3,[0,3,2],false),(0xf0f,4,[0,1,3],false)]
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n34_s0
  · exact n34_s1
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,0,2)]),(1,[(2,0,2)]),(1,[])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [2,4,8,32,64,0x80,0x100,0x200]
def n34_QM : List Nat := [1,16,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_d4_0 : List (List Nat) := [[w68,w83,w100,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l4_0 : LevelN true n34_T 4 n34_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xf090]) n34_cfg (LevelN_nil true n34_T 3) rfl rfl (by decide +kernel)
def n34_d4 : List (List Nat) := n34_d4_0
theorem n34_l4 : LevelN true n34_T 4 n34_d4 := n34_l4_0
def n34_x4 := toC16 n34_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len4 : 1 = n34_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 5 :=
  lowSearch n34_B n34_l4 (by decide +kernel)

def n35_T : Nat := 0x3ce03ce03ce03ce
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s0 : SliceProp true n35_R n35_T (0xaaaa,3,[3,2,1],true) :=
  mkSlice (w := 1) n35_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s1 : SliceProp true n35_R n35_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n35_B n27_B n27_L (by decide +kernel)
def n35_Z : List SliceD := [(0xaaaa,3,[3,2,1],true),(0xf0f,4,[0,1,3],false)]
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n35_s0
  · exact n35_s1
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,0,1)]),(1,[]),(1,[(2,0,2)])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [2,4,8,64,0x80,0x100,0x200]
def n35_QM : List Nat := [1,16,32,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n35_C16 := toC16 n35_t.cuts
def n35_K16 := toC16 (n35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n35_PM n35_QM n35_C16 n35_K16 := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_d4_0 : List (List Nat) := [[w68,w83,w100,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l4_0 : LevelN true n35_T 4 n35_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xac84]) n35_cfg (LevelN_nil true n35_T 3) rfl rfl (by decide +kernel)
def n35_d4 : List (List Nat) := n35_d4_0
theorem n35_l4 : LevelN true n35_T 4 n35_d4 := n35_l4_0
def n35_x4 := toC16 n35_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len4 : 1 = n35_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 5 :=
  lowSearch n35_B n35_l4 (by decide +kernel)

def n37_T : Nat := 0x88b888b888b888b8
def n37_R : List Nat := [0,1,2,3]
def n37_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s0 : SliceProp true n37_R n37_T (0xf0f0,3,[3,1,0],true) :=
  mkSlice (w := 4) n37_B n29_B n29_L (by decide +kernel)
def n37_Z : List SliceD := [(0xf0f0,3,[3,1,0],true)]
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n37_s0
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [8,16,32,0x80,0x800,0x8000]
def n37_QM : List Nat := [1,2,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_d3_0 : List (List Nat) := [[w68,w83,w100,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l3_0 : LevelN true n37_T 3 n37_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n37_cfg (LevelN_nil true n37_T 2) rfl rfl (by decide +kernel)
def n37_d3 : List (List Nat) := n37_d3_0
theorem n37_l3 : LevelN true n37_T 3 n37_d3 := n37_l3_0
def n37_x3 := toC16 n37_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len3 : 1 = n37_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 4 :=
  lowSearch n37_B n37_l3 (by decide +kernel)

def n38_T : Nat := 0x2aea2aea2aea2aea
def n38_R : List Nat := [0,1,2,3]
def n38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s0 : SliceProp true n38_R n38_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n38_B n29_B n29_L (by decide +kernel)
def n38_Z : List SliceD := [(0xcccc,3,[0,2,3],false)]
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n38_s0
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[],[1,3,5,6,7,9,11,13],[0,2,4,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [2,8,32,64,0x80,0x200,0x800,0x2000]
def n38_QM : List Nat := [1,4,16,0x100,0x400,0x1000,0x4000,0x8000]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_d3_0 : List (List Nat) := [[w68,w83,w100,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l3_0 : LevelN true n38_T 3 n38_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n38_cfg (LevelN_nil true n38_T 2) rfl rfl (by decide +kernel)
def n38_d3 : List (List Nat) := n38_d3_0
theorem n38_l3 : LevelN true n38_T 3 n38_d3 := n38_l3_0
def n38_x3 := toC16 n38_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len3 : 1 = n38_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 4 :=
  lowSearch n38_B n38_l3 (by decide +kernel)

def n39_T : Nat := 0x8080bf808080bf80
def n39_R : List Nat := [0,1,2,3,4]
def n39_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,8,24)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s0 : SliceProp true n39_R n39_T (0xcccccccc,4,[0,2,3,4],false) :=
  mkSlice (w := 2) n39_B n37_B n37_L (by decide +kernel)
def n39_Z : List SliceD := [(0xcccccccc,4,[0,2,3,4],false)]
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by
  simp only [n39_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n39_s0
def n39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(2,2,3)])]
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[],[7,8,9,10,11,12,13,15,23,31],[0,1,2,3,4,5,6,14,16,17,18,19,20,21,22,24,25,26,27,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x8000,0x800000,0x80000000]
def n39_QM : List Nat := [1,2,4,8,16,32,64,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000]
def n39_C16 := toC16 n39_t.cuts
def n39_K16 := toC16 (n39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 2 2 4194303 10 22 4194304 0x40000100000400001000004000010000040000100000400001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n39_PM n39_QM n39_C16 n39_K16 := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_d4_0 : List (List Nat) := [[w68,w83,w100,w108,w114]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l4_0 : LevelN true n39_T 4 n39_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [2]) n39_cfg (LevelN_nil true n39_T 3) rfl rfl (by decide +kernel)
def n39_d4 : List (List Nat) := n39_d4_0
theorem n39_l4 : LevelN true n39_T 4 n39_d4 := n39_l4_0
def n39_x4 := toC16 n39_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len4 : 1 = n39_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 5 :=
  lowSearch n39_B n39_l4 (by decide +kernel)

def n40_T : Nat := 0x6a6a6a6a6a6a6a6a
def n40_R : List Nat := [0,1,2]
def n40_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
def n40_Z : List SliceD := []
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by simp [n40_Z]
def n40_C : List (Nat × List (Nat × Nat × Nat)) := []
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [2,8,32,64]
def n40_QM : List Nat := [1,4,16,0x80]
def n40_C16 := toC16 n40_t.cuts
def n40_K16 := toC16 (n40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 0 0 15 4 4 16 0x1111 0xffff n40_PM n40_QM n40_C16 n40_K16 := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_d1_0 : List (List Nat) := [[w68,w73]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l1_0 : LevelN true n40_T 1 n40_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n40_cfg (LevelN_nil true n40_T 0) rfl rfl (by decide +kernel)
def n40_d1 : List (List Nat) := n40_d1_0
theorem n40_l1 : LevelN true n40_T 1 n40_d1 := n40_l1_0
def n40_x1 := toC16 n40_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len1 : 1 = n40_d1.length := by decide +kernel
def n40_d2_0 : List (List Nat) := [[w68,w73,w83],[w68,w73],[w18,w68,w83]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l2_0 : LevelN true n40_T 2 n40_d2_0 :=
  levelStep_fast (nl := 1) (nx := n40_x1) (hintWords 2 64 [0]) n40_cfg n40_l1 n40_len1 rfl (by decide +kernel)
def n40_d2 : List (List Nat) := n40_d2_0
theorem n40_l2 : LevelN true n40_T 2 n40_d2 := n40_l2_0
def n40_x2 := toC16 n40_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len2 : 3 = n40_d2.length := by decide +kernel
def n40_d3_0 : List (List Nat) := [[w68,w83,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l3_0 : LevelN true n40_T 3 n40_d3_0 :=
  levelStep_fast (nl := 3) (nx := n40_x2) (hintWords 8 21 [0x5458]) n40_cfg n40_l2 n40_len2 rfl (by decide +kernel)
def n40_d3 : List (List Nat) := n40_d3_0
theorem n40_l3 : LevelN true n40_T 3 n40_d3 := n40_l3_0
def n40_x3 := toC16 n40_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len3 : 1 = n40_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 4 :=
  lowSearch n40_B n40_l3 (by decide +kernel)

def n41_T : Nat := 0x1e1e1e1e1e1e1e1e
def n41_R : List Nat := [0,1,2]
def n41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
def n41_Z : List SliceD := []
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by simp [n41_Z]
def n41_C : List (Nat × List (Nat × Nat × Nat)) := []
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [2,4,8,16]
def n41_QM : List Nat := [1,32,64,0x80]
def n41_C16 := toC16 n41_t.cuts
def n41_K16 := toC16 (n41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 0 0 15 4 4 16 0x1111 0xffff n41_PM n41_QM n41_C16 n41_K16 := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_d1_0 : List (List Nat) := [[w93,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l1_0 : LevelN true n41_T 1 n41_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n41_cfg (LevelN_nil true n41_T 0) rfl rfl (by decide +kernel)
def n41_d1 : List (List Nat) := n41_d1_0
theorem n41_l1 : LevelN true n41_T 1 n41_d1 := n41_l1_0
def n41_x1 := toC16 n41_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len1 : 1 = n41_d1.length := by decide +kernel
def n41_d2_0 : List (List Nat) := [[w68,w93,w100],[w93,w100],[w23,w83,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l2_0 : LevelN true n41_T 2 n41_d2_0 :=
  levelStep_fast (nl := 1) (nx := n41_x1) (hintWords 2 64 [0]) n41_cfg n41_l1 n41_len1 rfl (by decide +kernel)
def n41_d2 : List (List Nat) := n41_d2_0
theorem n41_l2 : LevelN true n41_T 2 n41_d2 := n41_l2_0
def n41_x2 := toC16 n41_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len2 : 3 = n41_d2.length := by decide +kernel
def n41_d3_0 : List (List Nat) := [[w68,w83,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l3_0 : LevelN true n41_T 3 n41_d3_0 :=
  levelStep_fast (nl := 3) (nx := n41_x2) (hintWords 8 21 [0x5458]) n41_cfg n41_l2 n41_len2 rfl (by decide +kernel)
def n41_d3 : List (List Nat) := n41_d3_0
theorem n41_l3 : LevelN true n41_T 3 n41_d3 := n41_l3_0
def n41_x3 := toC16 n41_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len3 : 1 = n41_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 4 :=
  lowSearch n41_B n41_l3 (by decide +kernel)

def n42_T : Nat := 0x1aea1aea1aea1aea
def n42_R : List Nat := [0,1,2,3]
def n42_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s0 : SliceProp true n42_R n42_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n42_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s1 : SliceProp true n42_R n42_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n42_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s2 : SliceProp true n42_R n42_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n42_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s3 : SliceProp true n42_R n42_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n42_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s4 : SliceProp true n42_R n42_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n42_B n22_B n22_L (by decide +kernel)
def n42_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0x3333,4,[0,2,3],false),(0xcccc,3,[0,2,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by
  simp only [n42_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n42_s0
  · exact n42_s1
  · exact n42_s2
  · exact n42_s3
  · exact n42_s4
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(4,[]),(1,[]),(0,[]),(3,[])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[],[1,3,5,6,7,9,11,12],[0,2,4,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [2,8,32,64,0x80,0x200,0x800,0x1000]
def n42_QM : List Nat := [1,4,16,0x100,0x400,0x2000,0x4000,0x8000]
def n42_C16 := toC16 n42_t.cuts
def n42_K16 := toC16 (n42_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 5 5 255 8 8 256 0x101010101010101 0xffffffffffffffff n42_PM n42_QM n42_C16 n42_K16 := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_d5_0 : List (List Nat) := [[w68,w83,w100,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l5_0 : LevelN true n42_T 5 n42_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x18209092649120c2,0x124c208]) n42_cfg (LevelN_nil true n42_T 4) rfl rfl (by decide +kernel)
def n42_d5 : List (List Nat) := n42_d5_0
theorem n42_l5 : LevelN true n42_T 5 n42_d5 := n42_l5_0
def n42_x5 := toC16 n42_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len5 : 1 = n42_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 6 :=
  lowSearch n42_B n42_l5 (by decide +kernel)

def n44_T : Nat := 0x3eee3eee3eee3eee
def n44_R : List Nat := [0,1,2,3]
def n44_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n44_B n27_B n27_L (by decide +kernel)
def n44_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n44_s0
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n44_QM : List Nat := [1,16,0x100,0x4000,0x8000]
def n44_C16 := toC16 n44_t.cuts
def n44_K16 := toC16 (n44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n44_PM n44_QM n44_C16 n44_K16 := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_d4_0 : List (List Nat) := [[w68,w83,w100,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4_0 : LevelN true n44_T 4 n44_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [9]) n44_cfg (LevelN_nil true n44_T 3) rfl rfl (by decide +kernel)
def n44_d4 : List (List Nat) := n44_d4_0
theorem n44_l4 : LevelN true n44_T 4 n44_d4 := n44_l4_0
def n44_x4 := toC16 n44_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len4 : 1 = n44_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 5 :=
  lowSearch n44_B n44_l4 (by decide +kernel)

def n45_T : Nat := 0xefe0efe0efe0efe
def n45_R : List Nat := [0,1,2,3]
def n45_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s0 : SliceProp true n45_R n45_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n45_B n29_B n29_L (by decide +kernel)
def n45_Z : List SliceD := [(0x5555,3,[1,2,3],false)]
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by
  simp only [n45_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n45_s0
def n45_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800]
def n45_QM : List Nat := [1,0x100,0x1000,0x2000,0x4000,0x8000]
def n45_C16 := toC16 n45_t.cuts
def n45_K16 := toC16 (n45_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n45_PM n45_QM n45_C16 n45_K16 := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_d3_0 : List (List Nat) := [[w68,w83,w100,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l3_0 : LevelN true n45_T 3 n45_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n45_cfg (LevelN_nil true n45_T 2) rfl rfl (by decide +kernel)
def n45_d3 : List (List Nat) := n45_d3_0
theorem n45_l3 : LevelN true n45_T 3 n45_d3 := n45_l3_0
def n45_x3 := toC16 n45_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len3 : 1 = n45_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 4 :=
  lowSearch n45_B n45_l3 (by decide +kernel)

def n46_T : Nat := 0x3fe03fe03fe03fe
def n46_R : List Nat := [0,1,2,3]
def n46_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s0 : SliceProp true n46_R n46_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n46_B n27_B n27_L (by decide +kernel)
def n46_Z : List SliceD := [(0x3333,4,[0,2,3],false)]
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by
  simp only [n46_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n46_s0
def n46_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[],[1,2,3,4,5,6,7,8,9],[0,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [2,4,8,16,32,64,0x80,0x100,0x200]
def n46_QM : List Nat := [1,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n46_C16 := toC16 n46_t.cuts
def n46_K16 := toC16 (n46_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n46_PM n46_QM n46_C16 n46_K16 := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_d4_0 : List (List Nat) := [[w68,w83,w100,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l4_0 : LevelN true n46_T 4 n46_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440]) n46_cfg (LevelN_nil true n46_T 3) rfl rfl (by decide +kernel)
def n46_d4 : List (List Nat) := n46_d4_0
theorem n46_l4 : LevelN true n46_T 4 n46_d4 := n46_l4_0
def n46_x4 := toC16 n46_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len4 : 1 = n46_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_L : LowN true n46_R n46_T 5 :=
  lowSearch n46_B n46_l4 (by decide +kernel)

def n47_T : Nat := 0x3eefeee03eefeee
def n47_R : List Nat := [0,1,2,3,4]
def n47_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,8,24)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s0 : SliceProp true n47_R n47_T (0x33333333,6,[0,3,2,4],false) :=
  mkSlice (w := 0) n47_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s1 : SliceProp true n47_R n47_T (0xf0f0f0f,5,[0,1,3,4],false) :=
  mkSlice (w := 0) n47_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s2 : SliceProp true n47_R n47_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n47_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s3 : SliceProp true n47_R n47_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n47_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s4 : SliceProp true n47_R n47_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n47_B n34_B n34_L (by decide +kernel)
def n47_Z : List SliceD := [(0x33333333,6,[0,3,2,4],false),(0xf0f0f0f,5,[0,1,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by
  simp only [n47_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n47_s0
  · exact n47_s1
  · exact n47_s2
  · exact n47_s3
  · exact n47_s4
def n47_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(3,[]),(4,[])]
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[],[],[1,2,3,5,6,7,9,10,11,12,13,14,15,17,18,19,21,22,23,24,25],[0,4,8,16,20,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t :=
  mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x1000000,0x2000000]
def n47_QM : List Nat := [1,16,0x100,0x10000,0x100000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n47_C16 := toC16 n47_t.cuts
def n47_K16 := toC16 (n47_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 5 5 2047 21 11 2048 0x10020040080100200400801002004008010020040080100200400801 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n47_PM n47_QM n47_C16 n47_K16 := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_d6_0 : List (List Nat) := [[w68,w83,w100,w108,w114]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l6_0 : LevelN true n47_T 6 n47_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x206491b6c8052492,0x20b0413248db648,0x1b6db]) n47_cfg (LevelN_nil true n47_T 5) rfl rfl (by decide +kernel)
def n47_d6 : List (List Nat) := n47_d6_0
theorem n47_l6 : LevelN true n47_T 6 n47_d6 := n47_l6_0
def n47_x6 := toC16 n47_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len6 : 1 = n47_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_L : LowN true n47_R n47_T 7 :=
  lowSearch n47_B n47_l6 (by decide +kernel)

def n48_T : Nat := 0x6868686868686868
def n48_R : List Nat := [0,1,2]
def n48_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
def n48_Z : List SliceD := []
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by simp [n48_Z]
def n48_C : List (Nat × List (Nat × Nat × Nat)) := []
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[3,5,6],[0,1,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [8,32,64]
def n48_QM : List Nat := [1,2,4,16,0x80]
def n48_C16 := toC16 n48_t.cuts
def n48_K16 := toC16 (n48_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 0 0 31 3 5 32 0x421 0x7fff n48_PM n48_QM n48_C16 n48_K16 := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_d1_0 : List (List Nat) := [[w48,w89],[w20,w41],[w52,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l1_0 : LevelN true n48_T 1 n48_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n48_cfg (LevelN_nil true n48_T 0) rfl rfl (by decide +kernel)
def n48_d1 : List (List Nat) := n48_d1_0
theorem n48_l1 : LevelN true n48_T 1 n48_d1 := n48_l1_0
def n48_x1 := toC16 n48_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len1 : 3 = n48_d1.length := by decide +kernel
def n48_d2_0 : List (List Nat) := [[w68,w83,w100],[w48,w93,w100],[w61,w83,w100],[w20,w68,w83],[w48,w90,w100],[w29,w68,w83],[w48,w68,w89],[w29,w68,w73],[w29,w68,w106],[w48,w89,w93],[w48,w89,w100],[w48,w89]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l2_0 : LevelN true n48_T 2 n48_d2_0 :=
  levelStep_fast (nl := 3) (nx := n48_x1) (hintWords 16 16 [0xa090]) n48_cfg n48_l1 n48_len1 rfl (by decide +kernel)
def n48_d2_1 : List (List Nat) := [[w20,w48,w93],[w15,w68,w73],[w48,w58,w73],[w17,w68,w74],[w17,w69,w83]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l2_1 : LevelN true n48_T 2 n48_d2_1 :=
  levelStep_fast (nl := 3) (nx := n48_x1) (hintWords 16 16 [0x53039b910]) n48_cfg n48_l1 n48_len1 rfl (by decide +kernel)
def n48_d2 : List (List Nat) := (n48_d2_0 ++ n48_d2_1)
theorem n48_l2 : LevelN true n48_T 2 n48_d2 := (LevelN_append n48_l2_0 n48_l2_1)
def n48_x2 := toC16 n48_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len2 : 17 = n48_d2.length := by decide +kernel
def n48_d3_0 : List (List Nat) := [[w48,w68,w83,w100],[w68,w83,w93,w100],[w17,w68,w83,w100],[w17,w58,w83,w100],[w45,w68,w83,w100],[w68,w83,w90,w100],[w16,w68,w83,w100],[w24,w68,w83,w100],[w48,w68,w93,w100],[w48,w93,w100],[w48,w58,w83,w100],[w17,w68,w73,w83]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l3_0 : LevelN true n48_T 3 n48_d3_0 :=
  levelStep_fast (nl := 17) (nx := n48_x2) (hintWords 128 9 [0x242a109000718081,0xc16284cc961ad46,0x68e4d64151]) n48_cfg n48_l2 n48_len2 rfl (by decide +kernel)
def n48_d3_1 : List (List Nat) := [[w17,w68,w83,w102],[w61,w83,w100,w106],[w61,w68,w83,w100],[w61,w83,w100],[w68,w83,w100,w107],[w20,w68,w83,w93],[w20,w68,w83,w100],[w20,w68,w83],[w15,w68,w83,w100],[w68,w69,w83,w100],[w50,w68,w83,w100],[w17,w34,w68,w83]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l3_1 : LevelN true n48_T 3 n48_d3_1 :=
  levelStep_fast (nl := 17) (nx := n48_x2) (hintWords 128 9 [0x397ac723c6c3c012,0xc8c0ca36c8c5f4a,0x270640682]) n48_cfg n48_l2 n48_len2 rfl (by decide +kernel)
def n48_d3_2 : List (List Nat) := [[w17,w18,w68,w83]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l3_2 : LevelN true n48_T 3 n48_d3_2 :=
  levelStep_fast (nl := 17) (nx := n48_x2) (hintWords 64 10 [0x10c83]) n48_cfg n48_l2 n48_len2 rfl (by decide +kernel)
def n48_d3 : List (List Nat) := (n48_d3_0 ++ (n48_d3_1 ++ n48_d3_2))
theorem n48_l3 : LevelN true n48_T 3 n48_d3 := (LevelN_append n48_l3_0 (LevelN_append n48_l3_1 n48_l3_2))
def n48_x3 := toC16 n48_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len3 : 25 = n48_d3.length := by decide +kernel
def n48_d4_0 : List (List Nat) := [[w48,w68,w83,w100],[w68,w83,w93,w100],[w17,w68,w83,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l4_0 : LevelN true n48_T 4 n48_d4_0 :=
  levelStep_fast (nl := 25) (nx := n48_x3) (hintWords 256 8 [0x6b0669044d4e1b1c,0x3c6f0a4e1c093a08,0x574d5725093a0888,0x121110737271251b,0x6114470619037813,0x180b7b170c031a0c]) n48_cfg n48_l3 n48_len3 rfl (by decide +kernel)
def n48_d4 : List (List Nat) := n48_d4_0
theorem n48_l4 : LevelN true n48_T 4 n48_d4 := n48_l4_0
def n48_x4 := toC16 n48_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len4 : 3 = n48_d4.length := by decide +kernel
def n48_d5_0 : List (List Nat) := [[w68,w83,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l5_0 : LevelN true n48_T 5 n48_d5_0 :=
  levelStep_fast (nl := 3) (nx := n48_x4) (hintWords 32 12 [0x8a1497088359420]) n48_cfg n48_l4 n48_len4 rfl (by decide +kernel)
def n48_d5 : List (List Nat) := n48_d5_0
theorem n48_l5 : LevelN true n48_T 5 n48_d5 := n48_l5_0
def n48_x5 := toC16 n48_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len5 : 1 = n48_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 6 :=
  lowSearch n48_B n48_l5 (by decide +kernel)

def n49_T : Nat := 0x1ae01ae01ae01ae0
def n49_R : List Nat := [0,1,2,3]
def n49_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s0 : SliceProp true n49_R n49_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n49_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s1 : SliceProp true n49_R n49_T (0x3333,6,[0,2,3],false) :=
  mkSlice (w := 0) n49_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s2 : SliceProp true n49_R n49_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n49_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s3 : SliceProp true n49_R n49_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n49_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s4 : SliceProp true n49_R n49_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n49_B n22_B n22_L (by decide +kernel)
def n49_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0x3333,6,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by
  simp only [n49_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n49_s0
  · exact n49_s1
  · exact n49_s2
  · exact n49_s3
  · exact n49_s4
def n49_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(3,[]),(4,[]),(1,[]),(1,[(3,0,1)]),(1,[(3,0,2)]),(1,[(0,1,2)])]
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[],[5,6,7,9,11,12],[0,1,2,3,4,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [32,64,0x80,0x200,0x800,0x1000]
def n49_QM : List Nat := [1,2,4,8,16,0x100,0x400,0x2000,0x4000,0x8000]
def n49_C16 := toC16 n49_t.cuts
def n49_K16 := toC16 (n49_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 8 8 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n49_PM n49_QM n49_C16 n49_K16 := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_d6_0 : List (List Nat) := [[w68,w83,w100,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l6_0 : LevelN true n49_T 6 n49_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x481293366a464101,0x9be1b]) n49_cfg (LevelN_nil true n49_T 5) rfl rfl (by decide +kernel)
def n49_d6 : List (List Nat) := n49_d6_0
theorem n49_l6 : LevelN true n49_T 6 n49_d6 := n49_l6_0
def n49_x6 := toC16 n49_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len6 : 1 = n49_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_L : LowN true n49_R n49_T 7 :=
  lowSearch n49_B n49_l6 (by decide +kernel)

def n50_T : Nat := 0x8282828282828282
def n50_R : List Nat := [0,1,2]
def n50_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
def n50_Z : List SliceD := []
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by simp [n50_Z]
def n50_C : List (Nat × List (Nat × Nat × Nat)) := []
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[],[[],[1]],[1,7],[0,2,3,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t :=
  mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [2,0x80]
def n50_QM : List Nat := [1,4,8,16,32,64]
def n50_C16 := toC16 n50_t.cuts
def n50_K16 := toC16 (n50_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 0 0 63 2 6 64 65 0xfff n50_PM n50_QM n50_C16 n50_K16 := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_d1_0 : List (List Nat) := [[w17,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l1_0 : LevelN true n50_T 1 n50_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n50_cfg (LevelN_nil true n50_T 0) rfl rfl (by decide +kernel)
def n50_d1 : List (List Nat) := n50_d1_0
theorem n50_l1 : LevelN true n50_T 1 n50_d1 := n50_l1_0
def n50_x1 := toC16 n50_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len1 : 1 = n50_d1.length := by decide +kernel
def n50_d2_0 : List (List Nat) := [[w48,w68,w100],[w17,w68,w83]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l2_0 : LevelN true n50_T 2 n50_d2_0 :=
  levelStep_fast (nl := 1) (nx := n50_x1) (hintWords 2 64 [0]) n50_cfg n50_l1 n50_len1 rfl (by decide +kernel)
def n50_d2 : List (List Nat) := n50_d2_0
theorem n50_l2 : LevelN true n50_T 2 n50_d2 := n50_l2_0
def n50_x2 := toC16 n50_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len2 : 2 = n50_d2.length := by decide +kernel
def n50_d3_0 : List (List Nat) := [[w68,w83,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l3_0 : LevelN true n50_T 3 n50_d3_0 :=
  levelStep_fast (nl := 2) (nx := n50_x2) (hintWords 4 32 [0x6c]) n50_cfg n50_l2 n50_len2 rfl (by decide +kernel)
def n50_d3 : List (List Nat) := n50_d3_0
theorem n50_l3 : LevelN true n50_T 3 n50_d3 := n50_l3_0
def n50_x3 := toC16 n50_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len3 : 1 = n50_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_L : LowN true n50_R n50_T 4 :=
  lowSearch n50_B n50_l3 (by decide +kernel)

def n51_T : Nat := 0x99b099b099b099b0
def n51_R : List Nat := [0,1,2,3]
def n51_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s0 : SliceProp true n51_R n51_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n51_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s1 : SliceProp true n51_R n51_T (0x3333,3,[2,3,0],false) :=
  mkSlice (w := 0) n51_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s2 : SliceProp true n51_R n51_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n51_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s3 : SliceProp true n51_R n51_T (0xf0f0,4,[3,1,0],true) :=
  mkSlice (w := 4) n51_B n21_B n21_L (by decide +kernel)
def n51_Z : List SliceD := [(0xaaaa,3,[1,2,3],false),(0x3333,3,[2,3,0],false),(0xf0f,4,[3,0,1],false),(0xf0f0,4,[3,1,0],true)]
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by
  simp only [n51_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n51_s0
  · exact n51_s1
  · exact n51_s2
  · exact n51_s3
def n51_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(1,[]),(0,[]),(2,[]),(3,[(0,0,2)]),(3,[(3,0,2),(1,1,3)]),(3,[(3,0,2)]),(3,[(1,0,1),(0,2,3)]),(3,[(1,0,1)]),(3,[(2,0,1)])]
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[],[[]],[4,5,7,8,11,12,15],[0,1,2,3,6,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t :=
  mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [16,32,0x80,0x100,0x800,0x1000,0x8000]
def n51_QM : List Nat := [1,2,4,8,64,0x200,0x400,0x2000,0x4000]
def n51_C16 := toC16 n51_t.cuts
def n51_K16 := toC16 (n51_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 10 10 511 7 9 512 0x40201008040201 0x7fffffffffffffff n51_PM n51_QM n51_C16 n51_K16 := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_d3_0 : List (List Nat) := [[w68,w84,w100,w108],[w63,w83,w100,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l3_0 : LevelN true n51_T 3 n51_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [61]) n51_cfg (LevelN_nil true n51_T 2) rfl rfl (by decide +kernel)
def n51_d3 : List (List Nat) := n51_d3_0
theorem n51_l3 : LevelN true n51_T 3 n51_d3 := n51_l3_0
def n51_x3 := toC16 n51_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len3 : 2 = n51_d3.length := by decide +kernel
def n51_d4_0 : List (List Nat) := [[w23,w68,w83,w100,w108],[w62,w68,w83,w100,w108],[w12,w68,w83,w100,w108],[w68,w83,w100,w108,w111],[w27,w68,w83,w100,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4_0 : LevelN true n51_T 4 n51_d4_0 :=
  levelStep_fast (nl := 2) (nx := n51_x3) (hintWords 16 16 [0x93082b61a4302]) n51_cfg n51_l3 n51_len3 rfl (by decide +kernel)
def n51_d4 : List (List Nat) := n51_d4_0
theorem n51_l4 : LevelN true n51_T 4 n51_d4 := n51_l4_0
def n51_x4 := toC16 n51_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len4 : 5 = n51_d4.length := by decide +kernel
def n51_d5_0 : List (List Nat) := [[w68,w83,w100,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_0 : LevelN true n51_T 5 n51_d5_0 :=
  levelStep_fast (nl := 5) (nx := n51_x4) (hintWords 16 16 [0x1012c2b20202a21,0x30000e1d1]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5 : List (List Nat) := n51_d5_0
theorem n51_l5 : LevelN true n51_T 5 n51_d5 := n51_l5_0
def n51_x5 := toC16 n51_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len5 : 1 = n51_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_L : LowN true n51_R n51_T 6 :=
  lowSearch n51_B n51_l5 (by decide +kernel)

def n52_T : Nat := 0x3cea3cea3cea3cea
def n52_R : List Nat := [0,1,2,3]
def n52_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_B : baseOK n52_T n52_R n52_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s0 : SliceProp true n52_R n52_T (0x5555,6,[1,2,3],false) :=
  mkSlice (w := 0) n52_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s1 : SliceProp true n52_R n52_T (0xaaaa,4,[3,1,2],true) :=
  mkSlice (w := 1) n52_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s2 : SliceProp true n52_R n52_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n52_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s3 : SliceProp true n52_R n52_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n52_B n27_B n27_L (by decide +kernel)
def n52_Z : List SliceD := [(0x5555,6,[1,2,3],false),(0xaaaa,4,[3,1,2],true),(0xcccc,4,[0,2,3],false),(0xf0f0,4,[0,1,3],false)]
theorem n52_Z_ok : ∀ s ∈ n52_Z, SliceProp true n52_R n52_T s := by
  simp only [n52_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n52_s0
  · exact n52_s1
  · exact n52_s2
  · exact n52_s3
def n52_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(0,[]),(0,[(0,0,1)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n52_t : Tabs := (n52_C.map (mkCut true n52_Z),[],[],[1,3,5,6,7,10,11,12,13],[0,2,4,8,9,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_tp : TabsP true n52_R n52_T n52_t :=
  mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
def n52_PM : List Nat := [2,8,32,64,0x80,0x400,0x800,0x1000,0x2000]
def n52_QM : List Nat := [1,4,16,0x100,0x200,0x4000,0x8000]
def n52_C16 := toC16 n52_t.cuts
def n52_K16 := toC16 (n52_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 9 9 127 9 7 128 0x102040810204081 0x7fffffffffffffff n52_PM n52_QM n52_C16 n52_K16 := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_d6_0 : List (List Nat) := [[w68,w83,w100,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l6_0 : LevelN true n52_T 6 n52_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x423332321132003,0x1817060501]) n52_cfg (LevelN_nil true n52_T 5) rfl rfl (by decide +kernel)
def n52_d6 : List (List Nat) := n52_d6_0
theorem n52_l6 : LevelN true n52_T 6 n52_d6 := n52_l6_0
def n52_x6 := toC16 n52_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len6 : 1 = n52_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_L : LowN true n52_R n52_T 7 :=
  lowSearch n52_B n52_l6 (by decide +kernel)

def n54_T : Nat := 0x2888288828882888
def n54_R : List Nat := [0,1,2,3]
def n54_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s0 : SliceProp true n54_R n54_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n54_B n40_B n40_L (by decide +kernel)
def n54_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by
  simp only [n54_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n54_s0
def n54_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(0,[]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[],[3,7,11,13],[0,1,2,4,5,6,8,9,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [8,0x80,0x800,0x2000]
def n54_QM : List Nat := [1,2,4,16,32,64,0x100,0x200,0x400,0x1000,0x4000,0x8000]
def n54_C16 := toC16 n54_t.cuts
def n54_K16 := toC16 (n54_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 4 4 4095 4 12 4096 0x1001001001 0xffffffffffff n54_PM n54_QM n54_C16 n54_K16 := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_d4_0 : List (List Nat) := [[w68,w83,w100,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_0 : LevelN true n54_T 4 n54_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x380555]) n54_cfg (LevelN_nil true n54_T 3) rfl rfl (by decide +kernel)
def n54_d4 : List (List Nat) := n54_d4_0
theorem n54_l4 : LevelN true n54_T 4 n54_d4 := n54_l4_0
def n54_x4 := toC16 n54_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len4 : 1 = n54_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_L : LowN true n54_R n54_T 5 :=
  lowSearch n54_B n54_l4 (by decide +kernel)

def n55_T : Nat := 0x2ce02ce02ce02ce0
def n55_R : List Nat := [0,1,2,3]
def n55_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_B : baseOK n55_T n55_R n55_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s0 : SliceProp true n55_R n55_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n55_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s1 : SliceProp true n55_R n55_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n55_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s2 : SliceProp true n55_R n55_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n55_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s3 : SliceProp true n55_R n55_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n55_B n21_B n21_L (by decide +kernel)
def n55_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,1,3],false),(0xf0f0,3,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n55_Z_ok : ∀ s ∈ n55_Z, SliceProp true n55_R n55_T s := by
  simp only [n55_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n55_s0
  · exact n55_s1
  · exact n55_s2
  · exact n55_s3
def n55_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(0,[]),(0,[(0,0,1)]),(1,[(0,1,2)]),(0,[(0,0,1),(0,0,2)]),(0,[(0,0,2)])]
def n55_t : Tabs := (n55_C.map (mkCut true n55_Z),[],[[]],[5,6,7,10,11,13],[0,1,2,3,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_tp : TabsP true n55_R n55_T n55_t :=
  mkTabsP (cutsGood n55_Z_ok (by decide +kernel)) (by decide +kernel)
def n55_PM : List Nat := [32,64,0x80,0x400,0x800,0x2000]
def n55_QM : List Nat := [1,2,4,8,16,0x100,0x200,0x1000,0x4000,0x8000]
def n55_C16 := toC16 n55_t.cuts
def n55_K16 := toC16 (n55_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_cfg : DagCfg true n55_R n55_T n55_E n55_t 8 8 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n55_PM n55_QM n55_C16 n55_K16 := mkDagCfg n55_B n55_tp (by decide +kernel)
def n55_d3_0 : List (List Nat) := [[w68,w73,w75,w100],[w68,w83,w85,w100],[w25,w68,w75,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l3_0 : LevelN true n55_T 3 n55_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x175]) n55_cfg (LevelN_nil true n55_T 2) rfl rfl (by decide +kernel)
def n55_d3 : List (List Nat) := n55_d3_0
theorem n55_l3 : LevelN true n55_T 3 n55_d3 := n55_l3_0
def n55_x3 := toC16 n55_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len3 : 3 = n55_d3.length := by decide +kernel
def n55_d4_0 : List (List Nat) := [[w68,w73,w83,w100,w108],[w25,w68,w83,w100,w108],[w68,w75,w83,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l4_0 : LevelN true n55_T 4 n55_d4_0 :=
  levelStep_fast (nl := 3) (nx := n55_x3) (hintWords 16 16 [0x5755575a91238432,0xa81157]) n55_cfg n55_l3 n55_len3 rfl (by decide +kernel)
def n55_d4 : List (List Nat) := n55_d4_0
theorem n55_l4 : LevelN true n55_T 4 n55_d4 := n55_l4_0
def n55_x4 := toC16 n55_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len4 : 3 = n55_d4.length := by decide +kernel
def n55_d5_0 : List (List Nat) := [[w68,w83,w100,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l5_0 : LevelN true n55_T 5 n55_d5_0 :=
  levelStep_fast (nl := 3) (nx := n55_x4) (hintWords 16 16 [0x1111220032232222,0x1011111a19008]) n55_cfg n55_l4 n55_len4 rfl (by decide +kernel)
def n55_d5 : List (List Nat) := n55_d5_0
theorem n55_l5 : LevelN true n55_T 5 n55_d5 := n55_l5_0
def n55_x5 := toC16 n55_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len5 : 1 = n55_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_L : LowN true n55_R n55_T 6 :=
  lowSearch n55_B n55_l5 (by decide +kernel)

def n56_T : Nat := 0x2880288028802880
def n56_R : List Nat := [0,1,2,3]
def n56_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_B : baseOK n56_T n56_R n56_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s0 : SliceProp true n56_R n56_T (0xaaaa,6,[1,2,3],false) :=
  mkSlice (w := 1) n56_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s1 : SliceProp true n56_R n56_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n56_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s2 : SliceProp true n56_R n56_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n56_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s3 : SliceProp true n56_R n56_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n56_B n20_B n20_L (by decide +kernel)
def n56_Z : List SliceD := [(0xaaaa,6,[1,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n56_Z_ok : ∀ s ∈ n56_Z, SliceProp true n56_R n56_T s := by
  simp only [n56_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n56_s0
  · exact n56_s1
  · exact n56_s2
  · exact n56_s3
def n56_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(3,[]),(0,[(0,0,1)]),(0,[(0,0,2)]),(0,[(0,1,2)])]
def n56_t : Tabs := (n56_C.map (mkCut true n56_Z),[],[],[7,11,13],[0,1,2,3,4,5,6,8,9,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_tp : TabsP true n56_R n56_T n56_t :=
  mkTabsP (cutsGood n56_Z_ok (by decide +kernel)) (by decide +kernel)
def n56_PM : List Nat := [0x80,0x800,0x2000]
def n56_QM : List Nat := [1,2,4,8,16,32,64,0x100,0x200,0x400,0x1000,0x4000,0x8000]
def n56_C16 := toC16 n56_t.cuts
def n56_K16 := toC16 (n56_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_cfg : DagCfg true n56_R n56_T n56_E n56_t 7 7 8191 3 13 8192 0x4002001 0x7fffffffff n56_PM n56_QM n56_C16 n56_K16 := mkDagCfg n56_B n56_tp (by decide +kernel)
def n56_d6_0 : List (List Nat) := [[w68,w83,w100,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l6_0 : LevelN true n56_T 6 n56_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x21096c9252249009,0x26b0628]) n56_cfg (LevelN_nil true n56_T 5) rfl rfl (by decide +kernel)
def n56_d6 : List (List Nat) := n56_d6_0
theorem n56_l6 : LevelN true n56_T 6 n56_d6 := n56_l6_0
def n56_x6 := toC16 n56_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len6 : 1 = n56_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_L : LowN true n56_R n56_T 7 :=
  lowSearch n56_B n56_l6 (by decide +kernel)

def n57_T : Nat := 0x2ccc2ccc2ccc2ccc
def n57_R : List Nat := [0,1,2,3]
def n57_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_B : baseOK n57_T n57_R n57_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s0 : SliceProp true n57_R n57_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n57_B n21_B n21_L (by decide +kernel)
def n57_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n57_Z_ok : ∀ s ∈ n57_Z, SliceProp true n57_R n57_T s := by
  simp only [n57_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n57_s0
def n57_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n57_t : Tabs := (n57_C.map (mkCut true n57_Z),[],[],[2,3,6,7,10,11,13],[0,1,4,5,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_tp : TabsP true n57_R n57_T n57_t :=
  mkTabsP (cutsGood n57_Z_ok (by decide +kernel)) (by decide +kernel)
def n57_PM : List Nat := [4,8,64,0x80,0x400,0x800,0x2000]
def n57_QM : List Nat := [1,2,16,32,0x100,0x200,0x1000,0x4000,0x8000]
def n57_C16 := toC16 n57_t.cuts
def n57_K16 := toC16 (n57_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_cfg : DagCfg true n57_R n57_T n57_E n57_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n57_PM n57_QM n57_C16 n57_K16 := mkDagCfg n57_B n57_tp (by decide +kernel)
def n57_d4_0 : List (List Nat) := [[w68,w83,w100,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l4_0 : LevelN true n57_T 4 n57_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23011]) n57_cfg (LevelN_nil true n57_T 3) rfl rfl (by decide +kernel)
def n57_d4 : List (List Nat) := n57_d4_0
theorem n57_l4 : LevelN true n57_T 4 n57_d4 := n57_l4_0
def n57_x4 := toC16 n57_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_len4 : 1 = n57_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_L : LowN true n57_R n57_T 5 :=
  lowSearch n57_B n57_l4 (by decide +kernel)

def n59_T : Nat := 0x8008800880088008
def n59_R : List Nat := [0,1,2,3]
def n59_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_B : baseOK n59_T n59_R n59_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s0 : SliceProp true n59_R n59_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n59_B n50_B n50_L (by decide +kernel)
def n59_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n59_Z_ok : ∀ s ∈ n59_Z, SliceProp true n59_R n59_T s := by
  simp only [n59_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n59_s0
def n59_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(2,0,2)])]
def n59_t : Tabs := (n59_C.map (mkCut true n59_Z),[],[],[3,15],[0,1,2,4,5,6,7,8,9,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_tp : TabsP true n59_R n59_T n59_t :=
  mkTabsP (cutsGood n59_Z_ok (by decide +kernel)) (by decide +kernel)
def n59_PM : List Nat := [8,0x8000]
def n59_QM : List Nat := [1,2,4,16,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def n59_C16 := toC16 n59_t.cuts
def n59_K16 := toC16 (n59_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_cfg : DagCfg true n59_R n59_T n59_E n59_t 5 5 16383 2 14 16384 0x4001 0xfffffff n59_PM n59_QM n59_C16 n59_K16 := mkDagCfg n59_B n59_tp (by decide +kernel)
def n59_d4_0 : List (List Nat) := [[w68,w83,w100,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_l4_0 : LevelN true n59_T 4 n59_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4688000000]) n59_cfg (LevelN_nil true n59_T 3) rfl rfl (by decide +kernel)
def n59_d4 : List (List Nat) := n59_d4_0
theorem n59_l4 : LevelN true n59_T 4 n59_d4 := n59_l4_0
def n59_x4 := toC16 n59_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_len4 : 1 = n59_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_L : LowN true n59_R n59_T 5 :=
  lowSearch n59_B n59_l4 (by decide +kernel)

def n61_T : Nat := 0x8782878287828782
def n61_R : List Nat := [0,1,2,3]
def n61_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_B : baseOK n61_T n61_R n61_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s0 : SliceProp true n61_R n61_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n61_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s1 : SliceProp true n61_R n61_T (0xf0f,3,[3,0,1],false) :=
  mkSlice (w := 0) n61_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s2 : SliceProp true n61_R n61_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n61_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s3 : SliceProp true n61_R n61_T (0xff00,4,[2,0,1],true) :=
  mkSlice (w := 8) n61_B n40_B n40_L (by decide +kernel)
def n61_Z : List SliceD := [(0xcccc,4,[0,2,3],false),(0xf0f,3,[3,0,1],false),(0xff,4,[0,1,2],false),(0xff00,4,[2,0,1],true)]
theorem n61_Z_ok : ∀ s ∈ n61_Z, SliceProp true n61_R n61_T s := by
  simp only [n61_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n61_s0
  · exact n61_s1
  · exact n61_s2
  · exact n61_s3
def n61_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(3,[(0,1,2)]),(2,[(0,0,1)]),(2,[(2,0,2),(0,0,1)]),(3,[]),(2,[]),(2,[(2,0,2)])]
def n61_t : Tabs := (n61_C.map (mkCut true n61_Z),[],[[]],[1,7,8,9,10,15],[0,2,3,4,5,6,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_tp : TabsP true n61_R n61_T n61_t :=
  mkTabsP (cutsGood n61_Z_ok (by decide +kernel)) (by decide +kernel)
def n61_PM : List Nat := [2,0x80,0x100,0x200,0x400,0x8000]
def n61_QM : List Nat := [1,4,8,16,32,64,0x800,0x1000,0x2000,0x4000]
def n61_C16 := toC16 n61_t.cuts
def n61_K16 := toC16 (n61_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_cfg : DagCfg true n61_R n61_T n61_E n61_t 8 8 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n61_PM n61_QM n61_C16 n61_K16 := mkDagCfg n61_B n61_tp (by decide +kernel)
def n61_d3_0 : List (List Nat) := [[w48,w100,w102,w108],[w17,w48,w100,w108],[w68,w74,w100,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l3_0 : LevelN true n61_T 3 n61_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x112]) n61_cfg (LevelN_nil true n61_T 2) rfl rfl (by decide +kernel)
def n61_d3 : List (List Nat) := n61_d3_0
theorem n61_l3 : LevelN true n61_T 3 n61_d3 := n61_l3_0
def n61_x3 := toC16 n61_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len3 : 3 = n61_d3.length := by decide +kernel
def n61_d4_0 : List (List Nat) := [[w48,w68,w100,w108],[w68,w83,w100,w102,w108],[w17,w68,w83,w100,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l4_0 : LevelN true n61_T 4 n61_d4_0 :=
  levelStep_fast (nl := 3) (nx := n61_x3) (hintWords 16 16 [0xa83232222983200,0x796565]) n61_cfg n61_l3 n61_len3 rfl (by decide +kernel)
def n61_d4 : List (List Nat) := n61_d4_0
theorem n61_l4 : LevelN true n61_T 4 n61_d4 := n61_l4_0
def n61_x4 := toC16 n61_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len4 : 3 = n61_d4.length := by decide +kernel
def n61_d5_0 : List (List Nat) := [[w68,w83,w100,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l5_0 : LevelN true n61_T 5 n61_d5_0 :=
  levelStep_fast (nl := 3) (nx := n61_x4) (hintWords 16 16 [0x6555551a91000080,0x65155100001001]) n61_cfg n61_l4 n61_len4 rfl (by decide +kernel)
def n61_d5 : List (List Nat) := n61_d5_0
theorem n61_l5 : LevelN true n61_T 5 n61_d5 := n61_l5_0
def n61_x5 := toC16 n61_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len5 : 1 = n61_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_L : LowN true n61_R n61_T 6 :=
  lowSearch n61_B n61_l5 (by decide +kernel)

def n62_T : Nat := 0x87828f0087828f00
def n62_R : List Nat := [0,1,2,3,4]
def n62_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,8,12),(3,0,8),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_B : baseOK n62_T n62_R n62_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s0 : SliceProp true n62_R n62_T (0xaaaaaaaa,6,[1,2,3,4],false) :=
  mkSlice (w := 1) n62_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s1 : SliceProp true n62_R n62_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n62_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s2 : SliceProp true n62_R n62_T (0xff00ff,5,[0,4,1,2],false) :=
  mkSlice (w := 0) n62_B n59_B n59_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s3 : SliceProp true n62_R n62_T (0xff00ff00,5,[4,2,0,1],true) :=
  mkSlice (w := 8) n62_B n57_B n57_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s4 : SliceProp true n62_R n62_T (0xffff0000,6,[0,1,2,3],false) :=
  mkSlice (w := 16) n62_B n61_B n61_L (by decide +kernel)
def n62_Z : List SliceD := [(0xaaaaaaaa,6,[1,2,3,4],false),(0xcccccccc,6,[0,2,3,4],false),(0xff00ff,5,[0,4,1,2],false),(0xff00ff00,5,[4,2,0,1],true),(0xffff0000,6,[0,1,2,3],false)]
theorem n62_Z_ok : ∀ s ∈ n62_Z, SliceProp true n62_R n62_T s := by
  simp only [n62_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n62_s0
  · exact n62_s1
  · exact n62_s2
  · exact n62_s3
  · exact n62_s4
def n62_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(1,[]),(2,[]),(4,[])]
def n62_t : Tabs := (n62_C.map (mkCut true n62_Z),[],[],[8,9,10,11,15,17,23,24,25,26,31],[0,1,2,3,4,5,6,7,12,13,14,16,18,19,20,21,22,27,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_tp : TabsP true n62_R n62_T n62_t :=
  mkTabsP (cutsGood n62_Z_ok (by decide +kernel)) (by decide +kernel)
def n62_PM : List Nat := [0x100,0x200,0x400,0x800,0x8000,0x20000,0x800000,0x1000000,0x2000000,0x4000000,0x80000000]
def n62_QM : List Nat := [1,2,4,8,16,32,64,0x80,0x1000,0x2000,0x4000,0x10000,0x40000,0x80000,0x100000,0x200000,0x400000,0x8000000,0x10000000,0x20000000,0x40000000]
def n62_C16 := toC16 n62_t.cuts
def n62_K16 := toC16 (n62_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_cfg : DagCfg true n62_R n62_T n62_E n62_t 5 5 2097151 11 21 2097152 0x40000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n62_PM n62_QM n62_C16 n62_K16 := mkDagCfg n62_B n62_tp (by decide +kernel)
def n62_d7_0 : List (List Nat) := [[w68,w83,w100,w108,w114]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l7_0 : LevelN true n62_T 7 n62_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x2000001200000000,0x17248c96924c9692,11]) n62_cfg (LevelN_nil true n62_T 6) rfl rfl (by decide +kernel)
def n62_d7 : List (List Nat) := n62_d7_0
theorem n62_l7 : LevelN true n62_T 7 n62_d7 := n62_l7_0
def n62_x7 := toC16 n62_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len7 : 1 = n62_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_L : LowN true n62_R n62_T 8 :=
  lowSearch n62_B n62_l7 (by decide +kernel)

def n65_T : Nat := 0x2ee22ee22ee22ee2
def n65_R : List Nat := [0,1,2,3]
def n65_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_B : baseOK n65_T n65_R n65_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s0 : SliceProp true n65_R n65_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n65_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s1 : SliceProp true n65_R n65_T (0xaaaa,4,[1,2,3],true) :=
  mkSlice (w := 1) n65_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s2 : SliceProp true n65_R n65_T (0xf0f,3,[3,0,1],false) :=
  mkSlice (w := 0) n65_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s3 : SliceProp true n65_R n65_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n65_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s4 : SliceProp true n65_R n65_T (0xff,3,[2,0,1],false) :=
  mkSlice (w := 0) n65_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s5 : SliceProp true n65_R n65_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n65_B n29_B n29_L (by decide +kernel)
def n65_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],true),(0xf0f,3,[3,0,1],false),(0xf0f0,3,[0,1,3],false),(0xff,3,[2,0,1],false),(0xff00,3,[0,1,2],false)]
theorem n65_Z_ok : ∀ s ∈ n65_Z, SliceProp true n65_R n65_T s := by
  simp only [n65_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n65_s0
  · exact n65_s1
  · exact n65_s2
  · exact n65_s3
  · exact n65_s4
  · exact n65_s5
def n65_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[]),(1,[(0,0,1)]),(0,[(0,0,1)]),(0,[(0,0,1),(0,0,2)]),(1,[(2,0,2),(0,0,1)]),(1,[(2,0,2)]),(0,[(2,0,2)]),(0,[(2,0,2),(2,0,1)])]
def n65_t : Tabs := (n65_C.map (mkCut true n65_Z),[],[[],[2]],[1,5,6,7,9,10,11,13],[0,2,3,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_tp : TabsP true n65_R n65_T n65_t :=
  mkTabsP (cutsGood n65_Z_ok (by decide +kernel)) (by decide +kernel)
def n65_PM : List Nat := [2,32,64,0x80,0x200,0x400,0x800,0x2000]
def n65_QM : List Nat := [1,4,8,16,0x100,0x1000,0x4000,0x8000]
def n65_C16 := toC16 n65_t.cuts
def n65_K16 := toC16 (n65_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_cfg : DagCfg true n65_R n65_T n65_E n65_t 13 13 255 8 8 256 0x101010101010101 0xffffffffffffffff n65_PM n65_QM n65_C16 n65_K16 := mkDagCfg n65_B n65_tp (by decide +kernel)
def n65_d3_0 : List (List Nat) := [[w68,w73,w75,w83],[w13,w68,w73,w83],[w13,w18,w68,w83]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l3_0 : LevelN true n65_T 3 n65_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0xc98]) n65_cfg (LevelN_nil true n65_T 2) rfl rfl (by decide +kernel)
def n65_d3 : List (List Nat) := n65_d3_0
theorem n65_l3 : LevelN true n65_T 3 n65_d3 := n65_l3_0
def n65_x3 := toC16 n65_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_len3 : 3 = n65_d3.length := by decide +kernel
def n65_d4_0 : List (List Nat) := [[w68,w73,w83,w108],[w13,w68,w83,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l4_0 : LevelN true n65_T 4 n65_d4_0 :=
  levelStep_fast (nl := 3) (nx := n65_x3) (hintWords 16 16 [0xfeba3344ed217611]) n65_cfg n65_l3 n65_len3 rfl (by decide +kernel)
def n65_d4 : List (List Nat) := n65_d4_0
theorem n65_l4 : LevelN true n65_T 4 n65_d4 := n65_l4_0
def n65_x4 := toC16 n65_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_len4 : 2 = n65_d4.length := by decide +kernel
def n65_d5_0 : List (List Nat) := [[w68,w83,w100,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_0 : LevelN true n65_T 5 n65_d5_0 :=
  levelStep_fast (nl := 2) (nx := n65_x4) (hintWords 32 12 [0x20c221040500000,0x211e30c04268464,0x411046e]) n65_cfg n65_l4 n65_len4 rfl (by decide +kernel)
def n65_d5 : List (List Nat) := n65_d5_0
theorem n65_l5 : LevelN true n65_T 5 n65_d5 := n65_l5_0
def n65_x5 := toC16 n65_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_len5 : 1 = n65_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_L : LowN true n65_R n65_T 6 :=
  lowSearch n65_B n65_l5 (by decide +kernel)

def n81_T : Nat := 0x2ac02ac02ac02ac0
def n81_R : List Nat := [0,1,2,3]
def n81_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_B : baseOK n81_T n81_R n81_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_s0 : SliceProp true n81_R n81_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n81_B n21_B n21_L (by decide +kernel)
def n81_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n81_Z_ok : ∀ s ∈ n81_Z, SliceProp true n81_R n81_T s := by
  simp only [n81_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n81_s0
def n81_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n81_t : Tabs := (n81_C.map (mkCut true n81_Z),[],[],[6,7,9,11,13],[0,1,2,3,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_tp : TabsP true n81_R n81_T n81_t :=
  mkTabsP (cutsGood n81_Z_ok (by decide +kernel)) (by decide +kernel)
def n81_PM : List Nat := [64,0x80,0x200,0x800,0x2000]
def n81_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def n81_C16 := toC16 n81_t.cuts
def n81_K16 := toC16 (n81_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_cfg : DagCfg true n81_R n81_T n81_E n81_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n81_PM n81_QM n81_C16 n81_K16 := mkDagCfg n81_B n81_tp (by decide +kernel)
def n81_d4_0 : List (List Nat) := [[w68,w83,w100,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_l4_0 : LevelN true n81_T 4 n81_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [9]) n81_cfg (LevelN_nil true n81_T 3) rfl rfl (by decide +kernel)
def n81_d4 : List (List Nat) := n81_d4_0
theorem n81_l4 : LevelN true n81_T 4 n81_d4 := n81_l4_0
def n81_x4 := toC16 n81_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_len4 : 1 = n81_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n81_L : LowN true n81_R n81_T 5 :=
  lowSearch n81_B n81_l4 (by decide +kernel)

def n82_T : Nat := 0x8780878087808780
def n82_R : List Nat := [0,1,2,3]
def n82_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_B : baseOK n82_T n82_R n82_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_s0 : SliceProp true n82_R n82_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n82_B n25_B n25_L (by decide +kernel)
def n82_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n82_Z_ok : ∀ s ∈ n82_Z, SliceProp true n82_R n82_T s := by
  simp only [n82_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n82_s0
def n82_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n82_t : Tabs := (n82_C.map (mkCut true n82_Z),[],[],[7,8,9,10,15],[0,1,2,3,4,5,6,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_tp : TabsP true n82_R n82_T n82_t :=
  mkTabsP (cutsGood n82_Z_ok (by decide +kernel)) (by decide +kernel)
def n82_PM : List Nat := [0x80,0x100,0x200,0x400,0x8000]
def n82_QM : List Nat := [1,2,4,8,16,32,64,0x800,0x1000,0x2000,0x4000]
def n82_C16 := toC16 n82_t.cuts
def n82_K16 := toC16 (n82_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_cfg : DagCfg true n82_R n82_T n82_E n82_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n82_PM n82_QM n82_C16 n82_K16 := mkDagCfg n82_B n82_tp (by decide +kernel)
def n82_d4_0 : List (List Nat) := [[w68,w83,w100,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_l4_0 : LevelN true n82_T 4 n82_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x2400]) n82_cfg (LevelN_nil true n82_T 3) rfl rfl (by decide +kernel)
def n82_d4 : List (List Nat) := n82_d4_0
theorem n82_l4 : LevelN true n82_T 4 n82_d4 := n82_l4_0
def n82_x4 := toC16 n82_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_len4 : 1 = n82_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_L : LowN true n82_R n82_T 5 :=
  lowSearch n82_B n82_l4 (by decide +kernel)

def n84_T : Nat := 0xeeef2220eeef222
def n84_R : List Nat := [0,1,2,3,4]
def n84_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,8,12),(3,4,12),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_B : baseOK n84_T n84_R n84_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s0 : SliceProp true n84_R n84_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n84_B n81_B n81_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s1 : SliceProp true n84_R n84_T (0xaaaaaaaa,5,[2,3,4,1],true) :=
  mkSlice (w := 1) n84_B n82_B n82_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s2 : SliceProp true n84_R n84_T (0x33333333,4,[0,2,3,4],false) :=
  mkSlice (w := 0) n84_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s3 : SliceProp true n84_R n84_T (0x44444444,4,[4,2,3],false) :=
  mkSlice (w := 2) n84_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s4 : SliceProp true n84_R n84_T (0xf000f,3,[4,0,1],false) :=
  mkSlice (w := 0) n84_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_s5 : SliceProp true n84_R n84_T (0xf0f0f0f0,6,[0,1,3,4],false) :=
  mkSlice (w := 4) n84_B n31_B n31_L (by decide +kernel)
def n84_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,5,[2,3,4,1],true),(0x33333333,4,[0,2,3,4],false),(0x44444444,4,[4,2,3],false),(0xf000f,3,[4,0,1],false),(0xf0f0f0f0,6,[0,1,3,4],false)]
theorem n84_Z_ok : ∀ s ∈ n84_Z, SliceProp true n84_R n84_T s := by
  simp only [n84_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n84_s0
  · exact n84_s1
  · exact n84_s2
  · exact n84_s3
  · exact n84_s4
  · exact n84_s5
def n84_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(4,[]),(0,[]),(1,[]),(3,[]),(5,[]),(5,[(1,2,3)]),(5,[(3,2,3)])]
def n84_t : Tabs := (n84_C.map (mkCut true n84_Z),[],[],[1,5,9,12,13,14,15,17,18,19,21,22,23,25,26,27],[0,2,3,4,6,7,8,10,11,16,20,24,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_tp : TabsP true n84_R n84_T n84_t :=
  mkTabsP (cutsGood n84_Z_ok (by decide +kernel)) (by decide +kernel)
def n84_PM : List Nat := [2,32,0x200,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000]
def n84_QM : List Nat := [1,4,8,16,64,0x80,0x100,0x400,0x800,0x10000,0x100000,0x1000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n84_C16 := toC16 n84_t.cuts
def n84_K16 := toC16 (n84_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_cfg : DagCfg true n84_R n84_T n84_E n84_t 8 8 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n84_PM n84_QM n84_C16 n84_K16 := mkDagCfg n84_B n84_tp (by decide +kernel)
def n84_d6_0 : List (List Nat) := [[w68,w83,w100,w108,w114]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_l6_0 : LevelN true n84_T 6 n84_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x81248a44a4424d0,0x1a69a4db4c101101,0x738d]) n84_cfg (LevelN_nil true n84_T 5) rfl rfl (by decide +kernel)
def n84_d6 : List (List Nat) := n84_d6_0
theorem n84_l6 : LevelN true n84_T 6 n84_d6 := n84_l6_0
def n84_x6 := toC16 n84_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_len6 : 1 = n84_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n84_L : LowN true n84_R n84_T 7 :=
  lowSearch n84_B n84_l6 (by decide +kernel)

def n85_T : Nat := 0xaca0aca0aca0aca
def n85_R : List Nat := [0,1,2,3]
def n85_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_B : baseOK n85_T n85_R n85_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_s0 : SliceProp true n85_R n85_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n85_B n29_B n29_L (by decide +kernel)
def n85_Z : List SliceD := [(0xcccc,3,[0,2,3],false)]
theorem n85_Z_ok : ∀ s ∈ n85_Z, SliceProp true n85_R n85_T s := by
  simp only [n85_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n85_s0
def n85_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n85_t : Tabs := (n85_C.map (mkCut true n85_Z),[],[],[1,3,6,7,9,11],[0,2,4,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_tp : TabsP true n85_R n85_T n85_t :=
  mkTabsP (cutsGood n85_Z_ok (by decide +kernel)) (by decide +kernel)
def n85_PM : List Nat := [2,8,64,0x80,0x200,0x800]
def n85_QM : List Nat := [1,4,16,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n85_C16 := toC16 n85_t.cuts
def n85_K16 := toC16 (n85_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_cfg : DagCfg true n85_R n85_T n85_E n85_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n85_PM n85_QM n85_C16 n85_K16 := mkDagCfg n85_B n85_tp (by decide +kernel)
def n85_d3_0 : List (List Nat) := [[w68,w83,w100,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_l3_0 : LevelN true n85_T 3 n85_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n85_cfg (LevelN_nil true n85_T 2) rfl rfl (by decide +kernel)
def n85_d3 : List (List Nat) := n85_d3_0
theorem n85_l3 : LevelN true n85_T 3 n85_d3 := n85_l3_0
def n85_x3 := toC16 n85_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_len3 : 1 = n85_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n85_L : LowN true n85_R n85_T 4 :=
  lowSearch n85_B n85_l3 (by decide +kernel)

def n104_T : Nat := 0x88f088f088f088f0
def n104_R : List Nat := [0,1,2,3]
def n104_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_B : baseOK n104_T n104_R n104_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s0 : SliceProp true n104_R n104_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n104_B n15_B n15_L (by decide +kernel)
def n104_Z : List SliceD := [(0xaaaa,3,[1,2,3],false)]
theorem n104_Z_ok : ∀ s ∈ n104_Z, SliceProp true n104_R n104_T s := by
  simp only [n104_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n104_s0
def n104_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n104_t : Tabs := (n104_C.map (mkCut true n104_Z),[],[],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_tp : TabsP true n104_R n104_T n104_t :=
  mkTabsP (cutsGood n104_Z_ok (by decide +kernel)) (by decide +kernel)
def n104_PM : List Nat := [16,32,64,0x80,0x800,0x8000]
def n104_QM : List Nat := [1,2,4,8,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n104_C16 := toC16 n104_t.cuts
def n104_K16 := toC16 (n104_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_cfg : DagCfg true n104_R n104_T n104_E n104_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n104_PM n104_QM n104_C16 n104_K16 := mkDagCfg n104_B n104_tp (by decide +kernel)
def n104_d3_0 : List (List Nat) := [[w68,w83,w100,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l3_0 : LevelN true n104_T 3 n104_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n104_cfg (LevelN_nil true n104_T 2) rfl rfl (by decide +kernel)
def n104_d3 : List (List Nat) := n104_d3_0
theorem n104_l3 : LevelN true n104_T 3 n104_d3 := n104_l3_0
def n104_x3 := toC16 n104_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_len3 : 1 = n104_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_L : LowN true n104_R n104_T 4 :=
  lowSearch n104_B n104_l3 (by decide +kernel)

def n118_T : Nat := 0x8a008a008a008a0
def n118_R : List Nat := [0,1,2,3]
def n118_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_B : baseOK n118_T n118_R n118_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_s0 : SliceProp true n118_R n118_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n118_B n21_B n21_L (by decide +kernel)
def n118_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n118_Z_ok : ∀ s ∈ n118_Z, SliceProp true n118_R n118_T s := by
  simp only [n118_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n118_s0
def n118_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n118_t : Tabs := (n118_C.map (mkCut true n118_Z),[],[],[5,7,11],[0,1,2,3,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_tp : TabsP true n118_R n118_T n118_t :=
  mkTabsP (cutsGood n118_Z_ok (by decide +kernel)) (by decide +kernel)
def n118_PM : List Nat := [32,0x80,0x800]
def n118_QM : List Nat := [1,2,4,8,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n118_C16 := toC16 n118_t.cuts
def n118_K16 := toC16 (n118_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_cfg : DagCfg true n118_R n118_T n118_E n118_t 5 5 8191 3 13 8192 0x4002001 0x7fffffffff n118_PM n118_QM n118_C16 n118_K16 := mkDagCfg n118_B n118_tp (by decide +kernel)
def n118_d4_0 : List (List Nat) := [[w68,w83,w100,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_l4_0 : LevelN true n118_T 4 n118_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n118_cfg (LevelN_nil true n118_T 3) rfl rfl (by decide +kernel)
def n118_d4 : List (List Nat) := n118_d4_0
theorem n118_l4 : LevelN true n118_T 4 n118_d4 := n118_l4_0
def n118_x4 := toC16 n118_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_len4 : 1 = n118_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n118_L : LowN true n118_R n118_T 5 :=
  lowSearch n118_B n118_l4 (by decide +kernel)

def n119_T : Nat := 0x828a828a828a828a
def n119_R : List Nat := [0,1,2,3]
def n119_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_B : baseOK n119_T n119_R n119_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_s0 : SliceProp true n119_R n119_T (0xaaaa,4,[3,2,1],true) :=
  mkSlice (w := 1) n119_B n21_B n21_L (by decide +kernel)
def n119_Z : List SliceD := [(0xaaaa,4,[3,2,1],true)]
theorem n119_Z_ok : ∀ s ∈ n119_Z, SliceProp true n119_R n119_T s := by
  simp only [n119_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n119_s0
def n119_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(3,0,2)]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n119_t : Tabs := (n119_C.map (mkCut true n119_Z),[],[],[1,3,7,9,15],[0,2,4,5,6,8,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_tp : TabsP true n119_R n119_T n119_t :=
  mkTabsP (cutsGood n119_Z_ok (by decide +kernel)) (by decide +kernel)
def n119_PM : List Nat := [2,8,0x80,0x200,0x8000]
def n119_QM : List Nat := [1,4,16,32,64,0x100,0x400,0x800,0x1000,0x2000,0x4000]
def n119_C16 := toC16 n119_t.cuts
def n119_K16 := toC16 (n119_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_cfg : DagCfg true n119_R n119_T n119_E n119_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n119_PM n119_QM n119_C16 n119_K16 := mkDagCfg n119_B n119_tp (by decide +kernel)
def n119_d4_0 : List (List Nat) := [[w68,w83,w100,w108]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l4_0 : LevelN true n119_T 4 n119_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n119_cfg (LevelN_nil true n119_T 3) rfl rfl (by decide +kernel)
def n119_d4 : List (List Nat) := n119_d4_0
theorem n119_l4 : LevelN true n119_T 4 n119_d4 := n119_l4_0
def n119_x4 := toC16 n119_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_len4 : 1 = n119_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_L : LowN true n119_R n119_T 5 :=
  lowSearch n119_B n119_l4 (by decide +kernel)

def n120_T : Nat := 0xacafa0a0acafa0a
def n120_R : List Nat := [0,1,2,3,4]
def n120_E : List (Nat × Nat × Nat) := [(0,0,1),(1,20,22),(2,1,5),(3,4,12),(4,6,22)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_B : baseOK n120_T n120_R n120_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s0 : SliceProp true n120_R n120_T (0x55555555,5,[2,1,3,4],false) :=
  mkSlice (w := 0) n120_B n118_B n118_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s1 : SliceProp true n120_R n120_T (0xaaaaaaaa,5,[2,4,3,1],true) :=
  mkSlice (w := 1) n120_B n119_B n119_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s2 : SliceProp true n120_R n120_T (0x33333333,4,[0,3,2,4],false) :=
  mkSlice (w := 0) n120_B n85_B n85_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s3 : SliceProp true n120_R n120_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n120_B n65_B n65_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s4 : SliceProp true n120_R n120_T (0x50505050,4,[1,3,4],false) :=
  mkSlice (w := 4) n120_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s5 : SliceProp true n120_R n120_T (0xff00ff,4,[1,4,0,2],false) :=
  mkSlice (w := 0) n120_B n104_B n104_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s6 : SliceProp true n120_R n120_T (0x33003300,3,[0,2,4],false) :=
  mkSlice (w := 8) n120_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s7 : SliceProp true n120_R n120_T (0x3333,3,[3,0,2],false) :=
  mkSlice (w := 0) n120_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_s8 : SliceProp true n120_R n120_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n120_B n85_B n85_L (by decide +kernel)
def n120_Z : List SliceD := [(0x55555555,5,[2,1,3,4],false),(0xaaaaaaaa,5,[2,4,3,1],true),(0x33333333,4,[0,3,2,4],false),(0xcccccccc,6,[0,2,3,4],false),(0x50505050,4,[1,3,4],false),(0xff00ff,4,[1,4,0,2],false),(0x33003300,3,[0,2,4],false),(0x3333,3,[3,0,2],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n120_Z_ok : ∀ s ∈ n120_Z, SliceProp true n120_R n120_T s := by
  simp only [n120_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n120_s0
  · exact n120_s1
  · exact n120_s2
  · exact n120_s3
  · exact n120_s4
  · exact n120_s5
  · exact n120_s6
  · exact n120_s7
  · exact n120_s8
def n120_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(5,[]),(8,[]),(6,[]),(7,[]),(1,[]),(4,[]),(3,[])]
def n120_t : Tabs := (n120_C.map (mkCut true n120_Z),[],[],[1,3,9,11,12,13,14,15,17,19,22,23,25,27],[0,2,4,5,6,7,8,10,16,18,20,21,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_tp : TabsP true n120_R n120_T n120_t :=
  mkTabsP (cutsGood n120_Z_ok (by decide +kernel)) (by decide +kernel)
def n120_PM : List Nat := [2,8,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x400000,0x800000,0x2000000,0x8000000]
def n120_QM : List Nat := [1,4,16,32,64,0x80,0x100,0x400,0x10000,0x40000,0x100000,0x200000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n120_C16 := toC16 n120_t.cuts
def n120_K16 := toC16 (n120_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_cfg : DagCfg true n120_R n120_T n120_E n120_t 9 9 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n120_PM n120_QM n120_C16 n120_K16 := mkDagCfg n120_B n120_tp (by decide +kernel)
def n120_d6_0 : List (List Nat) := [[w68,w83,w100,w108,w114]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_l6_0 : LevelN true n120_T 6 n120_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x3524420006001001,0x8128184177177153,0x5733752744728513,0x4232]) n120_cfg (LevelN_nil true n120_T 5) rfl rfl (by decide +kernel)
def n120_d6 : List (List Nat) := n120_d6_0
theorem n120_l6 : LevelN true n120_T 6 n120_d6 := n120_l6_0
def n120_x6 := toC16 n120_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_len6 : 1 = n120_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n120_L : LowN true n120_R n120_T 7 :=
  lowSearch n120_B n120_l6 (by decide +kernel)

def n128_T : Nat := 0x6c6c4c4c6f60ff80
def n128_R : List Nat := [0,1,2,3,4,5]
def n128_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,5,21),(5,2,34)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_B : baseOK n128_T n128_R n128_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s0 : SliceProp true n128_R n128_T (0x5555555555555555,5,[1,3,2,4,5],false) :=
  mkSlice (w := 0) n128_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s1 : SliceProp true n128_R n128_T (0x3333333333333333,5,[0,2,4,3,5],false) :=
  mkSlice (w := 0) n128_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s2 : SliceProp true n128_R n128_T (0xcccccccccccccccc,7,[3,5,4,2,0],false) :=
  mkSlice (w := 2) n128_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s3 : SliceProp true n128_R n128_T (0x50500000505,3,[1,3,5],false) :=
  mkSlice (w := 0) n128_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s4 : SliceProp true n128_R n128_T (0xff00ff00ff00ff00,8,[2,0,1,5,4],true) :=
  mkSlice (w := 8) n128_B n62_B n62_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s5 : SliceProp true n128_R n128_T (0xff00ff00000000,5,[4,1,0,2],false) :=
  mkSlice (w := 32) n128_B n57_B n57_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s6 : SliceProp true n128_R n128_T (0x8888888888888888,5,[3,5,4,2],false) :=
  mkSlice (w := 3) n128_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s7 : SliceProp true n128_R n128_T (0xa0a00000a0a,3,[1,3,5],false) :=
  mkSlice (w := 1) n128_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s8 : SliceProp true n128_R n128_T (0x5050505050505050,4,[1,3,4,5],false) :=
  mkSlice (w := 4) n128_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s9 : SliceProp true n128_R n128_T (0xa0a0a0a0a0a0a0a0,5,[3,4,5,1],false) :=
  mkSlice (w := 5) n128_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s10 : SliceProp true n128_R n128_T (0xaa00aa00aa00aa00,6,[2,1,5,4],true) :=
  mkSlice (w := 9) n128_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s11 : SliceProp true n128_R n128_T (0xaaaa5555aaaa5555,7,[3,5,0,2,1],false) :=
  mkEqSlice (src := 0) (dst := 4) n128_B n84_B n84_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s12 : SliceProp true n128_R n128_T (0xaaaa0000aaaa,6,[1,3,2,5],false) :=
  mkSlice (w := 1) n128_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s13 : SliceProp true n128_R n128_T (0x5555000055550000,4,[1,3,2,5],false) :=
  mkSlice (w := 16) n128_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s14 : SliceProp true n128_R n128_T (0xaaaa0000aaaa0000,6,[3,5,2,1],false) :=
  mkSlice (w := 17) n128_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s15 : SliceProp true n128_R n128_T (0x55555555,4,[1,3,2,4],false) :=
  mkSlice (w := 0) n128_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s16 : SliceProp true n128_R n128_T (0xaaaaaaaa,6,[3,2,1,4],false) :=
  mkSlice (w := 1) n128_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s17 : SliceProp true n128_R n128_T (0xaa00aa00000000,4,[4,1,2],false) :=
  mkSlice (w := 33) n128_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s18 : SliceProp true n128_R n128_T (0x3030303030303030,4,[0,4,3,5],false) :=
  mkSlice (w := 4) n128_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s19 : SliceProp true n128_R n128_T (0xc0c0c0c0c0c0c0c0,5,[3,4,5,0],false) :=
  mkSlice (w := 6) n128_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s20 : SliceProp true n128_R n128_T (0xcc00cc00cc00cc,6,[5,4,2,0],false) :=
  mkSlice (w := 2) n128_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s21 : SliceProp true n128_R n128_T (0x3300330033003300,4,[5,2,4,0],true) :=
  mkSlice (w := 8) n128_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s22 : SliceProp true n128_R n128_T (0xcccc0000cccc,5,[3,5,0,2],false) :=
  mkSlice (w := 2) n128_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s23 : SliceProp true n128_R n128_T (0x3333000033330000,4,[0,2,3,5],false) :=
  mkSlice (w := 16) n128_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s24 : SliceProp true n128_R n128_T (0xcccc0000cccc0000,4,[3,5,2,0],false) :=
  mkSlice (w := 18) n128_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s25 : SliceProp true n128_R n128_T (0x33333333,4,[0,3,2,4],false) :=
  mkSlice (w := 0) n128_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s26 : SliceProp true n128_R n128_T (0xcccccccc,6,[3,2,0,4],false) :=
  mkSlice (w := 2) n128_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s27 : SliceProp true n128_R n128_T (0xf000f000f000f0,7,[4,5,1,0],false) :=
  mkSlice (w := 4) n128_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s28 : SliceProp true n128_R n128_T (0xf000f000f000f000,6,[0,1,5,4],true) :=
  mkSlice (w := 12) n128_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s29 : SliceProp true n128_R n128_T (0xf0f00000f0f0,6,[1,3,0,5],false) :=
  mkSlice (w := 4) n128_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s30 : SliceProp true n128_R n128_T (0x505000005050000,3,[1,3,5],false) :=
  mkSlice (w := 16) n128_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s31 : SliceProp true n128_R n128_T (0xf0f0f0f00f0f0f0f,7,[3,4,2,1,0],false) :=
  mkEqSlice (src := 2) (dst := 5) n128_B n120_B n120_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s32 : SliceProp true n128_R n128_T (0xf0f0f0f0,7,[3,0,1,4],false) :=
  mkSlice (w := 4) n128_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s33 : SliceProp true n128_R n128_T (0xf000f000000000,4,[4,1,0],false) :=
  mkSlice (w := 36) n128_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s34 : SliceProp true n128_R n128_T (0xff000000ff,5,[1,5,0,2],false) :=
  mkSlice (w := 0) n128_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s35 : SliceProp true n128_R n128_T (0xff000000ff0000,6,[5,2,1,0],false) :=
  mkSlice (w := 16) n128_B n55_B n55_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s36 : SliceProp true n128_R n128_T (0xff000000ff000000,6,[2,0,1,5],true) :=
  mkSlice (w := 24) n128_B n61_B n61_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s37 : SliceProp true n128_R n128_T (0xff00ff,7,[2,0,1,4],false) :=
  mkSlice (w := 0) n128_B n56_B n56_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s38 : SliceProp true n128_R n128_T (0xff00ff0000000000,5,[4,1,0,2],false) :=
  mkSlice (w := 40) n128_B n57_B n57_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s39 : SliceProp true n128_R n128_T (0xffff0000,6,[3,2,0,1],false) :=
  mkSlice (w := 16) n128_B n65_B n65_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_s40 : SliceProp true n128_R n128_T (0xff000000000000,4,[1,0,2],false) :=
  mkSlice (w := 48) n128_B n40_B n40_L (by decide +kernel)
def n128_Z : List SliceD := [(0x5555555555555555,5,[1,3,2,4,5],false),(0x3333333333333333,5,[0,2,4,3,5],false),(0xcccccccccccccccc,7,[3,5,4,2,0],false),(0x50500000505,3,[1,3,5],false),(0xff00ff00ff00ff00,8,[2,0,1,5,4],true),(0xff00ff00000000,5,[4,1,0,2],false),(0x8888888888888888,5,[3,5,4,2],false),(0xa0a00000a0a,3,[1,3,5],false),(0x5050505050505050,4,[1,3,4,5],false),(0xa0a0a0a0a0a0a0a0,5,[3,4,5,1],false),(0xaa00aa00aa00aa00,6,[2,1,5,4],true),(0xaaaa5555aaaa5555,7,[3,5,0,2,1],false),(0xaaaa0000aaaa,6,[1,3,2,5],false),(0x5555000055550000,4,[1,3,2,5],false),(0xaaaa0000aaaa0000,6,[3,5,2,1],false),(0x55555555,4,[1,3,2,4],false),(0xaaaaaaaa,6,[3,2,1,4],false),(0xaa00aa00000000,4,[4,1,2],false),(0x3030303030303030,4,[0,4,3,5],false),(0xc0c0c0c0c0c0c0c0,5,[3,4,5,0],false),(0xcc00cc00cc00cc,6,[5,4,2,0],false),(0x3300330033003300,4,[5,2,4,0],true),(0xcccc0000cccc,5,[3,5,0,2],false),(0x3333000033330000,4,[0,2,3,5],false),(0xcccc0000cccc0000,4,[3,5,2,0],false),(0x33333333,4,[0,3,2,4],false),(0xcccccccc,6,[3,2,0,4],false),(0xf000f000f000f0,7,[4,5,1,0],false),(0xf000f000f000f000,6,[0,1,5,4],true),(0xf0f00000f0f0,6,[1,3,0,5],false),(0x505000005050000,3,[1,3,5],false),(0xf0f0f0f00f0f0f0f,7,[3,4,2,1,0],false),(0xf0f0f0f0,7,[3,0,1,4],false),(0xf000f000000000,4,[4,1,0],false),(0xff000000ff,5,[1,5,0,2],false),(0xff000000ff0000,6,[5,2,1,0],false),(0xff000000ff000000,6,[2,0,1,5],true),(0xff00ff,7,[2,0,1,4],false),(0xff00ff0000000000,5,[4,1,0,2],false),(0xffff0000,6,[3,2,0,1],false),(0xff000000000000,4,[1,0,2],false)]
theorem n128_Z_ok : ∀ s ∈ n128_Z, SliceProp true n128_R n128_T s := by
  simp only [n128_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n128_s0
  · exact n128_s1
  · exact n128_s2
  · exact n128_s3
  · exact n128_s4
  · exact n128_s5
  · exact n128_s6
  · exact n128_s7
  · exact n128_s8
  · exact n128_s9
  · exact n128_s10
  · exact n128_s11
  · exact n128_s12
  · exact n128_s13
  · exact n128_s14
  · exact n128_s15
  · exact n128_s16
  · exact n128_s17
  · exact n128_s18
  · exact n128_s19
  · exact n128_s20
  · exact n128_s21
  · exact n128_s22
  · exact n128_s23
  · exact n128_s24
  · exact n128_s25
  · exact n128_s26
  · exact n128_s27
  · exact n128_s28
  · exact n128_s29
  · exact n128_s30
  · exact n128_s31
  · exact n128_s32
  · exact n128_s33
  · exact n128_s34
  · exact n128_s35
  · exact n128_s36
  · exact n128_s37
  · exact n128_s38
  · exact n128_s39
  · exact n128_s40
def n128_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(8,[]),(15,[]),(24,[]),(1,[]),(19,[]),(6,[]),(21,[]),(7,[]),(13,[]),(18,[]),(23,[]),(3,[]),(5,[]),(37,[(0,0,1)]),(37,[(2,0,1)]),(38,[]),(22,[]),(37,[(2,1,3)]),(37,[]),(37,[(0,0,3)]),(37,[(2,0,3)]),(34,[]),(32,[(0,1,2)]),(11,[]),(25,[]),(37,[(0,1,2)]),(2,[]),(10,[]),(32,[]),(12,[]),(14,[]),(9,[]),(4,[(0,1,2)]),(0,[(0,2,3)]),(1,[(0,1,2)]),(21,[(0,1,2)]),(15,[(0,2,3)]),(4,[]),(27,[(0,2,3)]),(40,[]),(29,[(0,0,2)]),(12,[(0,0,2)]),(11,[(0,2,3)]),(22,[(0,2,3)]),(6,[(0,2,3)]),(25,[(0,2,3)]),(37,[(0,0,1),(0,2,4)]),(5,[(0,2,3)]),(30,[]),(37,[(0,1,2),(2,0,4)]),(26,[]),(16,[]),(37,[(2,1,2)]),(37,[(3,1,2)]),(4,[(0,0,1)]),(37,[(0,1,2),(0,0,1)]),(34,[(0,2,3)]),(4,[(0,0,1),(0,0,4)]),(37,[(0,0,1),(0,0,3)]),(28,[(0,0,1)]),(4,[(2,0,1)]),(37,[(2,0,1),(0,1,2)]),(37,[(0,1,2),(0,1,3)]),(37,[(1,2,3),(0,1,4)]),(22,[(1,0,1)]),(32,[(0,1,3),(0,1,2)]),(6,[(1,0,1)]),(32,[(0,1,2),(0,1,3)]),(34,[(0,0,2)]),(22,[(2,0,1)]),(6,[(2,0,1)]),(23,[(2,2,3)]),(37,[(3,1,3),(0,1,2)]),(4,[(0,0,4)]),(4,[(0,1,2),(0,0,4)]),(37,[(0,1,2),(0,0,3)]),(29,[]),(4,[(0,1,2),(2,0,4)]),(37,[(0,1,2),(2,0,3)]),(6,[(3,2,3)]),(4,[(2,0,4)]),(37,[(2,0,3),(0,1,2)]),(2,[(1,0,1)]),(17,[]),(12,[(1,1,3)]),(2,[(2,0,1)]),(37,[(1,1,2),(0,0,1)]),(32,[(1,1,2)]),(4,[(0,0,1),(1,1,2)]),(37,[(0,0,1),(1,1,2)]),(37,[(1,1,2)]),(4,[(1,1,2)]),(37,[(1,1,2),(0,0,4)]),(32,[(2,1,2)]),(37,[(2,1,2),(2,0,4)]),(37,[(2,1,2),(0,0,1)]),(37,[(2,1,2),(2,0,1)]),(4,[(2,1,2)]),(37,[(2,1,2),(0,0,3)]),(4,[(2,1,2),(2,0,4)]),(37,[(2,1,2),(2,0,3)]),(37,[(2,0,3),(2,1,2)]),(4,[(3,1,2),(2,0,5)]),(32,[(3,1,2)]),(37,[(3,1,2),(2,0,4)]),(4,[(3,1,2)]),(37,[(0,0,1),(3,1,2)]),(37,[(3,1,2),(0,0,1)]),(4,[(3,1,2),(0,0,1)]),(4,[(2,0,1),(0,0,1)]),(37,[(2,0,1),(0,0,1)]),(37,[(0,0,1),(3,2,4)]),(37,[(0,0,1),(2,2,4)]),(29,[(2,0,2)]),(12,[(2,0,2)]),(4,[(0,0,1),(2,0,1)]),(37,[(0,0,1),(2,0,1)]),(37,[(1,1,3),(0,0,1)]),(37,[(0,0,1),(1,1,3)]),(4,[(0,0,1),(1,1,4)]),(32,[(1,1,3),(0,2,4)]),(32,[(1,1,3)]),(28,[(1,0,3)]),(32,[(2,1,3)]),(32,[(0,1,3)]),(37,[(2,1,3),(0,0,1)]),(4,[(2,1,4),(0,0,1)]),(37,[(0,0,3),(0,0,1)]),(4,[(0,0,4),(0,0,1)]),(4,[(0,0,1),(0,2,5)]),(13,[(1,2,3)]),(38,[(0,2,3)]),(40,[(0,1,2)]),(19,[(1,1,2)]),(0,[(0,2,3),(1,4,5)]),(8,[(1,2,3)]),(17,[(1,0,1),(0,2,3)]),(22,[(2,0,1),(0,2,3)]),(22,[(0,2,3),(1,0,1)]),(27,[(0,2,3),(1,0,1)]),(32,[(0,1,2),(1,3,4)]),(6,[(0,2,3),(1,1,4)]),(38,[(0,2,3),(0,0,3)]),(5,[(0,2,3),(0,0,3)]),(19,[(1,0,1)]),(34,[(0,0,3),(0,2,4)]),(32,[(0,1,2),(1,0,3)]),(28,[(1,2,3)]),(32,[(0,1,2),(2,0,3)]),(37,[(0,0,1),(1,2,4)]),(4,[(0,0,1),(1,2,5)]),(9,[(1,1,2)]),(27,[(2,2,3),(1,0,1)]),(28,[(3,0,1)]),(27,[(2,2,3)]),(28,[(3,0,1),(1,3,4)]),(34,[(0,2,3),(2,0,4)]),(32,[(3,1,2),(1,3,4)]),(9,[(1,0,1)]),(32,[(3,1,2),(1,0,3)]),(32,[(3,1,2),(2,0,3)]),(4,[(0,0,1),(2,2,5)]),(37,[(0,0,1),(1,3,4)]),(4,[(0,0,1),(1,4,5)]),(28,[(2,0,3),(2,1,4)]),(32,[(2,1,3),(2,2,4)]),(4,[(0,0,1),(3,4,5)]),(37,[(0,0,1),(3,3,4)]),(28,[(2,0,3)]),(11,[(0,2,3),(1,1,5)]),(38,[(0,2,3),(3,0,4)]),(5,[(0,2,3),(3,0,4)]),(4,[(1,2,4),(0,0,1)]),(37,[(1,2,3),(0,0,1)]),(28,[(1,1,3),(0,0,4)]),(32,[(3,1,3)]),(36,[(0,0,1)]),(27,[(1,0,2),(0,3,4)]),(32,[(1,2,3),(0,1,4)]),(36,[(1,0,3),(0,0,1)]),(32,[(1,2,3),(3,1,4)]),(32,[(1,2,3)]),(28,[(1,1,3)]),(38,[(1,0,1),(0,2,3)]),(5,[(1,0,1),(0,2,3)]),(5,[(0,2,3),(1,0,1)]),(37,[(0,0,1),(1,2,3)]),(32,[(2,2,3)]),(32,[(0,2,3)]),(28,[(2,1,3)]),(4,[(2,2,4),(0,0,1)]),(37,[(2,2,3),(0,0,1)]),(12,[(3,2,3)]),(27,[(1,0,1),(0,2,4)]),(22,[(1,0,1),(0,2,3)]),(27,[(1,0,1)]),(28,[(1,1,3),(1,2,3)]),(33,[(1,0,1)]),(33,[(2,0,1)]),(19,[(1,1,2),(2,0,4)]),(34,[(0,2,3),(0,0,1)]),(34,[(0,0,1),(0,2,3)]),(19,[(1,1,2),(1,0,4)]),(27,[(1,0,2),(1,0,1)]),(32,[(1,0,3)]),(27,[]),(33,[]),(5,[(0,0,3),(0,2,3)]),(9,[(3,1,2)]),(32,[(0,2,3),(1,0,4)]),(22,[(0,2,3),(2,0,1)]),(37,[(2,0,1),(2,2,4)]),(22,[(3,2,3)]),(4,[(2,0,1),(1,2,5)]),(37,[(2,0,1),(1,2,4)]),(4,[(2,0,1),(2,2,5)]),(37,[(0,1,3)]),(4,[(0,1,4)]),(34,[(2,0,1)]),(1,[(2,3,4)]),(18,[(2,2,3)]),(5,[(0,0,2)]),(14,[(1,0,1)]),(37,[(3,1,3)]),(14,[(2,0,1)]),(12,[(2,1,3)]),(37,[(1,1,3)]),(4,[(1,1,4)]),(4,[(1,1,4),(0,0,5)]),(37,[(1,1,3),(0,0,4)]),(37,[(1,1,3),(0,2,4)]),(10,[(0,0,1)]),(16,[(0,1,2)]),(4,[(2,1,4)]),(37,[(2,1,3),(0,0,2)]),(37,[(2,1,3),(2,0,2)]),(36,[]),(39,[]),(4,[(3,1,4)]),(4,[(0,0,2)]),(37,[(0,0,2)]),(4,[(0,0,2),(0,0,4)]),(37,[(0,0,2),(0,0,3)]),(28,[(2,0,1)]),(37,[(0,0,2),(2,1,4)]),(34,[(0,0,3)]),(5,[(1,0,1),(0,3,4)]),(37,[(0,0,3),(0,0,2)]),(4,[(0,0,4),(0,0,2)]),(12,[(0,0,3),(0,0,2)]),(12,[(0,0,2),(0,0,3)]),(38,[(1,0,1),(0,3,4)]),(34,[(0,0,3),(0,0,1)]),(12,[(1,1,3),(0,0,2)]),(12,[(0,0,2),(1,1,3)]),(37,[(2,0,2),(2,1,4)]),(37,[(2,0,2)]),(4,[(2,0,2)]),(4,[(0,2,4)]),(37,[(0,2,3)]),(2,[(1,1,2)]),(24,[(1,0,1)]),(2,[(1,1,2),(1,0,1)]),(10,[(0,1,3)]),(37,[(2,2,3)]),(37,[(3,2,3)]),(37,[(1,2,3)]),(4,[(1,2,4)]),(4,[(1,2,4),(0,1,5)]),(14,[(1,1,2)]),(5,[(1,0,1),(0,2,4)]),(4,[(1,2,4),(3,1,5)]),(37,[(1,2,3),(3,1,4)]),(5,[(1,0,1)]),(37,[(0,0,3),(1,2,3)]),(37,[(1,2,3),(0,0,4)]),(4,[(1,2,4),(0,0,5)]),(35,[(0,1,3)]),(26,[(0,1,2)]),(37,[(2,2,3),(2,0,4)]),(4,[(2,2,4)]),(4,[(2,2,4),(0,0,4)]),(37,[(2,2,3),(0,0,3)]),(4,[(3,2,4)]),(32,[(3,2,3)]),(31,[]),(4,[(0,0,4),(2,0,4)]),(37,[(0,0,3),(2,0,3)]),(4,[(2,0,4),(0,0,4)]),(37,[(2,0,3),(0,0,3)]),(33,[(1,0,1),(0,2,3)]),(34,[(0,0,2),(0,0,1)]),(20,[(0,1,2),(1,0,4)]),(4,[(0,0,4),(1,2,5)]),(37,[(0,0,3),(1,2,4)]),(12,[(0,0,3)]),(34,[(0,0,1)]),(4,[(0,0,4),(2,2,5)]),(37,[(0,0,3),(2,2,4)]),(10,[(0,0,3)]),(4,[(0,0,4),(1,3,5)]),(5,[(0,0,3)]),(38,[(0,0,3)]),(37,[(0,0,3),(0,2,4)]),(17,[(0,0,2)])]
def n128_t : Tabs := (n128_C.map (mkCut true n128_Z),[],[[]],[7,8,9,10,11,12,13,14,15,21,22,24,25,26,27,29,30,34,35,38,42,43,46,50,51,53,54,58,59,61,62],[0,1,2,3,4,5,6,16,17,18,19,20,23,28,31,32,33,36,37,39,40,41,44,45,47,48,49,52,55,56,57,60,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_tp : TabsP true n128_R n128_T n128_t :=
  mkTabsP (cutsGood n128_Z_ok (by decide +kernel)) (by decide +kernel)
def n128_PM : List Nat := [0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x20000000,0x40000000,0x400000000,0x800000000,0x4000000000,0x40000000000,0x80000000000,0x400000000000,0x4000000000000,0x8000000000000,0x20000000000000,0x40000000000000,0x400000000000000,0x800000000000000,0x2000000000000000,0x4000000000000000]
def n128_QM : List Nat := [1,2,4,8,16,32,64,0x10000,0x20000,0x40000,0x80000,0x100000,0x800000,0x10000000,0x80000000,0x100000000,0x200000000,0x1000000000,0x2000000000,0x8000000000,0x10000000000,0x20000000000,0x100000000000,0x200000000000,0x800000000000,0x1000000000000,0x2000000000000,0x10000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x1000000000000000,0x8000000000000000]
def n128_C16 := toC16 n128_t.cuts
def n128_K16 := toC16 (n128_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_cfg : DagCfg true n128_R n128_T n128_E n128_t 306 306 8589934591 31 33 8589934592 0x40000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001000000008000000040000000200000001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n128_PM n128_QM n128_C16 n128_K16 := mkDagCfg n128_B n128_tp (by decide +kernel)
def n128_d1_0 : List (List Nat) := [[w47,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_l1_0 : LevelN true n128_T 1 n128_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n128_cfg (LevelN_nil true n128_T 0) rfl rfl (by decide +kernel)
def n128_d1 : List (List Nat) := n128_d1_0
theorem n128_l1 : LevelN true n128_T 1 n128_d1 := n128_l1_0
def n128_x1 := toC16 n128_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_len1 : 1 = n128_d1.length := by decide +kernel
def n128_d2_0 : List (List Nat) := [[w47,w53,w81],[w56,w60,w81]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_l2_0 : LevelN true n128_T 2 n128_d2_0 :=
  levelStep_fast (nl := 1) (nx := n128_x1) (hintWords 512 7 [0x26489]) n128_cfg n128_l1 n128_len1 rfl (by decide +kernel)
def n128_d2 : List (List Nat) := n128_d2_0
theorem n128_l2 : LevelN true n128_T 2 n128_d2 := n128_l2_0
def n128_x2 := toC16 n128_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_len2 : 2 = n128_d2.length := by decide +kernel
def n128_d3_0 : List (List Nat) := [[w47,w58,w81,w114],[w47,w58,w81,w95],[w0,w55,w60,w81],[w56,w60,w83,w123]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_l3_0 : LevelN true n128_T 3 n128_d3_0 :=
  levelStep_fast (nl := 2) (nx := n128_x2) (hintWords 512 7 [0x99cce6532]) n128_cfg n128_l2 n128_len2 rfl (by decide +kernel)
def n128_d3 : List (List Nat) := n128_d3_0
theorem n128_l3 : LevelN true n128_T 3 n128_d3 := n128_l3_0
def n128_x3 := toC16 n128_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_len3 : 4 = n128_d3.length := by decide +kernel
def n128_d4_0 : List (List Nat) := [[w0,w45,w58,w81,w114],[w44,w58,w83,w114,w123],[w0,w45,w58,w81,w95],[w44,w58,w83,w95,w123],[w58,w71,w83,w114,w125],[w5,w58,w83,w104,w118],[w57,w83,w104,w108,w123],[w58,w83,w104,w123,w125],[w0,w58,w83,w104,w123],[w58,w71,w83,w95,w125],[w58,w81,w105,w110,w123],[w0,w58,w81,w105]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_l4_0 : LevelN true n128_T 4 n128_d4_0 :=
  levelStep_fast (nl := 4) (nx := n128_x3) (hintWords 512 7 [0xed148599a290b32,0x32196c9653299085,0x31d90c842b210ac9,0xc8]) n128_cfg n128_l3 n128_len3 rfl (by decide +kernel)
def n128_d4_1 : List (List Nat) := [[w55,w60,w81,w108,w123],[w55,w60,w83,w123,w125],[w0,w55,w60,w83,w123],[w60,w81,w100,w110,w123]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_l4_1 : LevelN true n128_T 4 n128_d4_1 :=
  levelStep_fast (nl := 4) (nx := n128_x3) (hintWords 512 7 [0x190859a4d6688e]) n128_cfg n128_l3 n128_len3 rfl (by decide +kernel)
def n128_d4 : List (List Nat) := (n128_d4_0 ++ n128_d4_1)
theorem n128_l4 : LevelN true n128_T 4 n128_d4 := (LevelN_append n128_l4_0 n128_l4_1)
def n128_x4 := toC16 n128_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_len4 : 16 = n128_d4.length := by decide +kernel
def n128_d5_0 : List (List Nat) := [[w43,w58,w83,w108,w114,w123],[w40,w45,w83,w108,w114,w123],[w45,w58,w81,w108,w114,w123],[w45,w58,w83,w114,w123,w125],[w58,w83,w97,w108,w123],[w43,w58,w83,w95,w108,w123],[w40,w45,w83,w95,w108,w123],[w45,w58,w81,w95,w108,w123],[w45,w58,w83,w95,w123,w125],[w58,w71,w83,w108,w114,w123],[w32,w57,w83,w108,w114,w123],[w32,w58,w83,w114,w123,w125]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_l5_0 : LevelN true n128_T 5 n128_d5_0 :=
  levelStep_fast (nl := 16) (nx := n128_x4) (hintWords 512 7 [0xc10888418306084,0xc11685990b10a84,0x310e860621d1733,0x305885062390a0c,0x94188542894180c,0x215208f42a1d208f,0x4d5208b42cd0588f,0x4d9060c182112a8b,0x22e6c3045a145883]) n128_cfg n128_l4 n128_len4 rfl (by decide +kernel)
def n128_d5_1 : List (List Nat) := [[w58,w83,w104,w112,w118],[w58,w83,w104,w108,w123],[w58,w71,w83,w95,w108,w123],[w32,w57,w83,w95,w108,w123],[w32,w58,w83,w95,w123,w125],[w55,w58,w83,w108,w123],[w55,w83,w108,w123],[w33,w58,w83,w108,w114,w123],[w46,w58,w83,w108,w114,w123],[w57,w58,w83,w105,w108,w123],[w40,w58,w83,w105,w108,w123],[w58,w81,w105,w108,w123]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_l5_1 : LevelN true n128_T 5 n128_d5_1 :=
  levelStep_fast (nl := 16) (nx := n128_x4) (hintWords 512 7 [0x27120394ea74582c,0x262702c438b10f37,0x327539128ec188e,0x4e459389da411e25,0x21d0ea145ced208b,0x21d608743a1d0e8e,0x2490e8543a190e8e,0x2150c8542a1d5487,0x2150e8643a390e85,0x21d548742a490eb4,0x2150c8e432390c85,0x2151292432390c8e,0x20c180c41a250a92,0x2390e3962a1d0e0c,0x2150c85428e58a85,0x2398d3c4331d0c86,0x27ac664b19928e]) n128_cfg n128_l4 n128_len4 rfl (by decide +kernel)
def n128_d5_2 : List (List Nat) := [[w58,w83,w105,w123,w125],[w33,w58,w83,w95,w108,w123],[w46,w58,w83,w95,w108,w123],[w58,w81,w83,w95,w110,w123],[w68,w73,w81,w95,w110,w123],[w55,w60,w83,w108,w123],[w60,w81,w100,w108,w123],[w60,w83,w100,w123,w125],[w68,w81,w100,w105,w110,w123]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_l5_2 : LevelN true n128_T 5 n128_d5_2 :=
  levelStep_fast (nl := 16) (nx := n128_x4) (hintWords 512 7 [0x32d96cb65a159685,0xed963b65b1596c6,0x2d8180c5b0e590cb,0x3f1a73c4832da40c,0x21d0e8e43a1d0e46,0x21d1c870421d1c87,0x23a7c8e43a390e8e,0x2190c85434fa813f,0x4911c8e91d051c8e,0x215973f92c8e4923,0x48d972365b2d96cb,0x321f9419e11590cb]) n128_cfg n128_l4 n128_len4 rfl (by decide +kernel)
def n128_d5 : List (List Nat) := (n128_d5_0 ++ (n128_d5_1 ++ n128_d5_2))
theorem n128_l5 : LevelN true n128_T 5 n128_d5 := (LevelN_append n128_l5_0 (LevelN_append n128_l5_1 n128_l5_2))
def n128_x5 := toC16 n128_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_len5 : 33 = n128_d5.length := by decide +kernel
def n128_d6_0 : List (List Nat) := [[w45,w68,w83,w95,w109,w118],[w42,w58,w83,w109,w114,w118],[w45,w58,w83,w95,w109,w118],[w45,w58,w83,w108,w114,w123],[w58,w83,w95,w97,w108,w118],[w45,w58,w83,w95,w112,w118],[w45,w58,w83,w95,w108,w123],[w32,w58,w83,w108,w114,w123],[w58,w83,w95,w104,w108,w118],[w32,w58,w83,w95,w112,w118],[w32,w58,w83,w95,w108,w123],[w58,w78,w83,w95,w108,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_l6_0 : LevelN true n128_T 6 n128_d6_0 :=
  levelStep_fast (nl := 33) (nx := n128_x5) (hintWords 512 7 [0x88440c118884422,0x304422118944424,0x4a25128301824,0x2008041200,0x881422110880402,0x88723c11030440c,0x88440a110944425,0x944a0c060301822,0x20d062c41a0d0625,0x20c603041a0d0884,0xb1068341a150683,0x20d0c839920c6083,0x20d06871620d0e83,0x2326a2c9a0310733,0x88182206089060c,0x28180c110300a0c,0x88440c050b4140a,0x30193646830180c,0x240180c1d23c180c,0x2351a25062404a39,0x30180c16030180c,0x30183a47830180c,0x30760c478307239,0x248180c060301891,0x31269306030780c,0x4d8180c060b0180c,0x23c180c16030180c,0x2401839480301894,0x21c180c430326e0c,0x21a700c0621c580c,0x944a0c060b2720c,0xc1068343219193a,0x2150698060c10884,0xc06098160305883,0xb0588641a19073b,0x2190c989e0b1302c,0x140402c340b1333d,0xb00a22168b0442c,0x30442d050281405,0xb0593e4e0b0140a,0x23d202c164fd3c2c,0x2784a9048095208f,0x27c180c06245229e,0xe4580c160b27c2c,0xed1e8f1d8e51e8f,0x274582c48831220c,0x281402c16268589d,0xb1300c060310c86,0x23d202c060b0593f,0x32809048261208f,0x260582c162181886,0xb0588643262822c,0x8818224cd08d02c,0x30140904828180a,0x95200a478281801,0xb0140a060941490,0xf27906030180c]) n128_cfg n128_l5 n128_len5 rfl (by decide +kernel)
def n128_d6_1 : List (List Nat) := [[w58,w77,w83,w95,w108,w118],[w7,w58,w83,w108,w123],[w55,w58,w83,w95,w108,w118],[w55,w83,w95,w108,w118],[w39,w83,w95,w108,w118],[w58,w83,w108,w117,w123],[w57,w58,w83,w108,w114,w123],[w40,w58,w83,w108,w114,w123],[w58,w81,w83,w108,w114,w123],[w58,w83,w114,w123,w125],[w58,w72,w83,w95,w108,w118],[w38,w83,w95,w108,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_l6_1 : LevelN true n128_T 6 n128_d6_1 :=
  levelStep_fast (nl := 33) (nx := n128_x5) (hintWords 512 7 [0xb04422050885a22,0x30142c05088442c,0x292025480291e0a,0x28580a160285825,0x21d4ca6160b0582c,0x2190e861621c582c,0xed0eac43aad0eaa,0x21c58871daa90eac,0x2a90eac43aad0e98,0x2ac58ac42a610eac,0x2b1582c562b10aac,0x884422562155885,0x30440c11028442d,0x24044221d23c4422,0xb44425110944439,0x881822060880a22,0x9444251124844af,0x944b4312830180c,0x880a22168884a25,0x8962af11030440c,0x304a22128896492,0xb40a2d028300a2d,0xb0580c128145a25,0x2cc582c128b0580c,0x2cc4a2c128b01944,0xb4120512acd24b3,0x253a09188246209,0xc41220048801220,0xb40a2d028c40a2d,0xb05831168145a05,0xc4582c188b05831,0x2d53ab55aa74582c,0x2e1068641a3906b5,0x20e8886a1a0d7283,0x20d72834320d0c83,0x2191cba432397485,0x2191cba5d2150c86,0x21574ba4320d06ba,0x2e9063b432e90aba,0x20d0c8341a0d0c83,0x20d06841820d0745,0x21d062c41a1c6030,0x4f1063041a0c7683,0x2a9068741a1d0630,0xc0188341a0c6083,0x21930301820c1830,0xc10830420c28c86,0xed0698060c06030,0x4cd0683160313083,0x21530984c0c06098,0x3050a30418c10685,0x20c6083418c06030,0x214582c9a2610698,0xc10830420c06030,0xed06bd060c06030,0xc06086430310c83,0xc10c2c428b10c30,0xc06030182186030,0x4f586c39a8c060c2,0xc1868542a14aac3,0xc06030180c06030,0xc0aa8b45a15168b,0xc06030180c06030,0xc06030180c06030,0xc06030180c06030,0x28180a110304430,0x88180a05028180c,0x28143a47828140c,0x304a0a480947290,0x30180c060b0140a,0xb40a2d16814f279,0x27440204e8b0582c,0x145a05100804020,0xb40a2d028b40a2d,0xb0582c160b05a05,0xb0582c160b0582c,0x16ab54ead56a9d]) n128_cfg n128_l5 n128_len5 rfl (by decide +kernel)
def n128_d6_2 : List (List Nat) := [[w58,w83,w105,w108,w123],[w57,w58,w83,w95,w108,w123],[w40,w58,w83,w95,w108,w123],[w58,w81,w83,w95,w108,w123],[w58,w83,w95,w123,w125],[w68,w83,w99,w108,w123],[w68,w73,w81,w95,w108,w123],[w68,w73,w83,w95,w123,w125],[w66,w83,w100,w108,w123],[w55,w60,w83,w95,w108,w118],[w60,w83,w100,w108,w123],[w68,w81,w100,w105,w108,w123]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_l6_2 : LevelN true n128_T 6 n128_d6_2 :=
  levelStep_fast (nl := 33) (nx := n128_x5) (hintWords 512 7 [0x21a8686432391c86,0xe50c86432391d44,0x5218cc6a38e58ac5,0x2390c8e432190c8e,0x2190c8e4323a9286,0x2191c3b432390c8e,0x330734a628e50c8e,0x52c18860603018c5,0xec1887060b01887,0x30189447830180c,0x21e820c4c0307290,0x30188f550310e0c,0x30180ca38301890,0x261a0d067b3c4a25,0xec7698065310c86,0x23d309016031303b,0x301839482611e94,0x2150a984c2613138,0x521200c480311e8f,0x33d9eb068b3d82c1,0xb059394c031300c,0xec58bd062412085,0x23e9a90430310c2c,0x2190c394833d1e94,0x23c5886165245886,0xb0582c432412086,0x4e984cf64b3d92bd,0x214aa5561d0986c3,0x2519ed06833d8685,0x22e948b45a51a0d0,0x25116904833caa8b,0xec763b1da2d2090,0x307239480ec763b,0x5110c2a060201808,0x20188606218180c,0x30100c04030100c,0x3dd0c8e7b8310c8e,0x310c8e7bbdc5086,0x21818f7063dc1886,0x3e9ee287b8a1eef7,0x450c86433ec22fa,0x457a86432182228,0x450c8667d390c11,0x33dfacf7e8b85c11,0x1059aff20bf9fcc2,0x10596cb208a082cb,0x104829420b3d9641,0x221ec4679bcc82f3,0x5110d0e44239108e,0x2391086442191088,0x311c8887a221e88,0x43d0c8e878311088,0x310c8e87c3c5086,0x2201888062201888,0x8a1e28878a21f0f,0x884422060b44422,0x881822040885a22,0x94442d110b4440c,0x53c4a0c060304a22,0x2211c88128944a25,0x22111444353d108e,0x239108e442191086,0x2210c0c472211c88,0x2390c8e430310c88,0x310c8e4323aa086,0x2201888062201888,0x4a2472522d464645,0x5410d284321a9286,0x5490cc7060310c86,0x2185086432391cc6,0x24ac694b1a5286]) n128_cfg n128_l5 n128_len5 rfl (by decide +kernel)
def n128_d6_3 : List (List Nat) := [[w68,w83,w100,w105,w123,w125],[w68,w81,w83,w95,w100,w110,w123]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_l6_3 : LevelN true n128_T 6 n128_d6_3 :=
  levelStep_fast (nl := 33) (nx := n128_x5) (hintWords 512 7 [0x32caacb65d299655,0x32d96cb65b2d9751,0x32d96c565b1996cb,0x51961465b2c50cb,0x4b996d2a685990cb,0x11a9d52]) n128_cfg n128_l5 n128_len5 rfl (by decide +kernel)
def n128_d6 : List (List Nat) := ((n128_d6_0 ++ n128_d6_1) ++ (n128_d6_2 ++ n128_d6_3))
theorem n128_l6 : LevelN true n128_T 6 n128_d6 := (LevelN_append (LevelN_append n128_l6_0 n128_l6_1) (LevelN_append n128_l6_2 n128_l6_3))
def n128_x6 := toC16 n128_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_len6 : 38 = n128_d6.length := by decide +kernel
def n128_d7_0 : List (List Nat) := [[w45,w48,w68,w83,w95,w108,w118],[w45,w68,w83,w100,w109,w114,w118],[w45,w68,w83,w95,w108,w118],[w42,w58,w83,w108,w114,w118],[w48,w58,w83,w95,w108,w118],[w48,w65,w83,w100,w114,w118,w124],[w4,w48,w65,w83,w100,w114,w118],[w48,w68,w73,w83,w95,w108,w118],[w58,w68,w83,w87,w108,w114,w118],[w58,w83,w87,w108,w114,w118],[w68,w83,w87,w95,w108,w118],[w23,w58,w83,w95,w108,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_l7_0 : LevelN true n128_T 7 n128_d7_0 :=
  levelStep_fast (nl := 38) (nx := n128_x6) (hintWords 512 7 [0x880a22110144422,0x884422110304023,0x881822118880a22,0x94442411090440c,0x884422118884a22,0x944a2506030480c,0x200020000000,0x1200048001a07,0x40000020080002,0x40332048041200,0x804605028880402,0x305622150304420,0x884e24114c84822,0x880a08110944425,0x30440c160884605,0x94440811090442c,0x8c18231688c4a22,0x94462e118904624,0x94542a120a8480c,0x904a17128305417,0x1402001285c2e17,0x41401050000c01,0x40c0c00830020c,0x306001010b00209,0x280006030000230,0x240020000800020,0x280400010001200,0x301209050181406,0x24120c010280c02,0x82e170b85c040c,0x882e22048301202,0x801405110144420,0x78441e060b04420,0x88742d1c888580c,0x5c4a3b110e45a3a,0x805a221d8942e22,0x30440c110801422,0x884a22100884022,0xb4140c050b41425,0x304a0a168945a0a,0x5c4a1e0f0303c3c,0x5c2e250b894181e,0x88002010942e17,0x1040442011040402,0x80402218080402,0x804442090c0444,0x80445011148a02,0x88c02010088002,0x11c0402011180442,0x88e02220080402,0x304602011108c48,0x1446221185c4622,0x30460c1188c4623,0x8c5c231208c4823,0x300a231108c442e,0x8c460c0608c4623,0x905c2311830460c,0x2e120b8180c,0x340200000000600,0x1000048000000,0x40000008000008,0x240008000200006,0x240400010001200,0x180002010080201,0x140200100140005,0x800020000180200,0x400048001200,0x180a0c008041802,0x81809048300c05,0x41801060080a06,0x80a0104804580c,0x241801180306001,0x178bc5e2f0081809,0x140209060240402,0x142e01028200208,0x300205008140201,0x41001040041801,0x40205060200208,0x141805168301805,0xb40a2d028b40a2d,0x30021106014020c,0x41801060041801,0x30221106044220c,0x178bc11088302211,0x880a222f178bc5e,0x144405110744005,0x300a22028145a17,0x14442c06014442c,0x887205028887405,0xec4a05111784a05,0x800a22028b40a22,0x80440c110304405,0x304a22128884022,0xb40a2d028300a2d,0xb0580c128145a25,0x30582c128b0580c,0x178bc5e2f0945825,37]) n128_cfg n128_l6 n128_len6 rfl (by decide +kernel)
def n128_d7_1 : List (List Nat) := [[w68,w70,w73,w83,w108,w114,w118],[w34,w45,w58,w83,w108,w114,w118],[w45,w58,w68,w83,w95,w108,w118],[w22,w58,w68,w83,w95,w108,w118],[w32,w68,w83,w95,w108,w118],[w58,w79,w83,w100,w108,w114,w118],[w58,w83,w98,w108,w114,w118],[w42,w45,w58,w83,w108,w114,w118],[w45,w58,w83,w100,w109,w114,w118],[w45,w58,w83,w95,w108,w114,w118],[w45,w58,w83,w95,w108,w118],[w58,w83,w92,w95,w108,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_l7_1 : LevelN true n128_T 7 n128_d7_1 :=
  levelStep_fast (nl := 38) (nx := n128_x6) (hintWords 512 7 [0x10080402030140a,0x101a040502c1604,0x281604020101404,0x6416040201c0804,0x219038640804,0x80201048000205,0x1b80000030000000,0x24006f37800006e,0x400010001200,0x80409000000006,0x804405110884422,0xe84422060881822,0x94443b1c888443a,0x885a22110884a22,0x30440c110804622,0x884a22100884822,0x30440a110204425,0x881022040881822,0x94180c060944425,0x884417110884a25,0x30440c110b44417,0x884a221c8887422,0xb44422110884425,0x88102204088440c,0x20440811030440c,0x30180c128884a22,0x145a05118944a25,0x80461d100804023,0xb04023398804617,0x8c5c231208c4823,0x805a0516880462e,0xb4402d160b04605,0xb45c2d12090402c,0x8c5a231688c5c20,0xb8462e118904624,0xb8e673121cc482c,0x905c68170b0e668,0x1800121a0d068,0x30180a06028180a,0x281401008281209,0x300009050c01406,0x281209010286002,0x28140a0f0301406,0x801206049e4f20c,0xe41220048180c0c,0x244009048b04009,0x18182004880122c,0x300c7b030e41820,0x18f4063d0301209,0xb0400c1c830400c,0x300a0c10024123b,0x241820180306020,0x1e8727a3d0e41809,0x20906024187a,0x41200008000005,0x801400000000401,0x9c0000998f00000,0x80009000240027,0x50000400,0x280000000080409,0x1c2f004cc0200,0x80002000240009,0x200000001400,0x402019a0240209,0xb01209048080402,0x3012090f8301209,0x24123a1d0241206,0x24122c048887239,0xb0120915824441f,0x240a091d8242e09,0x24440c048241209,0x28580904888122c,0x4020c060301209,0x24180c064d42e0c,0x3012250b85c1809,0x80400a028144409,0x3056229b0305822,0xe875341e0e4442c,0x8876391389c7422,0xec4a171105c4a3b,0x801405110144005,0x88580c110305822,0x944425110804420,0x280a0a060280a0a,0xf01825050144a05,0x4e02e251389c1937,0x5c2e171285c4a0c,0x145a05100144a17,0xb05805100140a05,0x804020100805a2c,0x140a05168804020,0xb40a2d028b40a2d,0xb45805168145a05,0xe40a05168b00a05,0x140a2d1d0140a2d,0x145a58028145a3b,0xb0582c160b0582c,0x160b02c160b0582c,0x2c160b058]) n128_cfg n128_l6 n128_len6 rfl (by decide +kernel)
def n128_d7_2 : List (List Nat) := [[w22,w58,w83,w95,w108,w118],[w32,w58,w83,w95,w108,w114,w118],[w32,w58,w83,w95,w108,w118],[w58,w78,w83,w100,w108,w114,w118],[w58,w83,w95,w108,w115,w118],[w58,w77,w83,w100,w108,w114,w118],[w7,w58,w83,w95,w108,w118],[w55,w58,w83,w100,w108,w114,w118],[w55,w83,w100,w108,w114,w118],[w39,w83,w100,w108,w114,w118],[w58,w83,w95,w108,w117,w118],[w58,w83,w99,w108,w114,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_l7_2 : LevelN true n128_T 7 n128_d7_2 :=
  levelStep_fast (nl := 38) (nx := n128_x6) (hintWords 512 7 [0x880a051685c0a22,0xb01805110b01805,0x140a221d0140a22,0x14445e128144439,0x140a2d028887625,0x881822060880a20,0x944425110804420,0x145a05060145a0c,0xb01825028b44a2d,0xb05825160b0182c,0x178bc5e128b04a0c,0x301209028144a5e,0xe4403a1c830582c,0x283e09100b0180a,0x1a0762c060b04009,0xb00a09028247620,0x80582c160b00c20,0x280a0a160b05820,0x1a0580a050b05805,0xb1369a160b05939,0x14d02c340b0d068,0xb01417100280a05,0x28582c1002a7420,0xe44020050e84039,0x80400a34080760a,0x800a0502880143b,0xb05820100b05805,0x804020100804020,0x141405050141420,0xb00a0a028280a0a,0x1a0589b4d8b2769a,0x1a0d068341a0593c,0x28000c001a0d068,0x24180c05030140c,0x210140a008041409,0x8180004828600a,0x1e41409048081430,0x30140a054f4180a,0x24400916024f279,0xe4122004830120c,0x801220048b05809,0x1ec5839060b0580c,0x80120504cf4182c,0x30587a161e80a0c,0x1f0181e1c8303c39,0x1e8f40c0f1e81820,0x30720910024720c,0x1e8f4393d1e8723a,0x24f40c10024760c,0xa00018003b,0x280000160b01473,0xc01484050280201,0x28600206024120a,0x24120a528281402,0x28153e1602814a6,0xb05822532994c0a,0xac0a22028b05622,0xac722210080193e,0xec44391c8ac443a,0x88762515888f825,0x80182c11080442c,0xe44420110b0400c,0xb0580c128884a22,0xb04a2c548b0720c,0xe4181e1c8304a7c,0x327e7c0f1f04a1e,0xe4f87c129f04a7c,0xc00000004a7c,0x210000003004000a,0x24000e180000037,0x400010001200,0xc01000140006,0x2400090021400af,0x5001201010000400,0x240402010040201,0x180205000180002,0x2c90a0058abc0006,0x400048001200,0x180a0c008041802,0x81809048300c05,0x41801060080a06,0x141201a08b00a0c,0x2cc1805008080a01,0x2cc040c048241801,0x2cc1202012cd66b3,0x240c0902825660c,0x240a31048180c31,0x241209100244005,0xc41220048801209,0x180a06028c40a06,0x140c05030241205,0x146205188146206,0x14620504826842c,0xb00ab5188140a31,0x2d56ab55a8b01209,0x24122c048b16ab5,0xc4123104814122d,0x1680091c8256e09,0x801205048141341,0xc56c095b0268405,0xb40a2d028c40a2d,0xb40a2d028140a2d,0xc4582c188b05831,0x50d6c2c160c40a2c,0x247205160b05831,0x2d8723a028141205,0x2476055b2d872b6,0x18120504ad80a05,0x240a0c028240a09,0x21412b7048180c0c,0x256c09048241209,0x180a0c0281818b6,0x141209028300c05,0x141806028180a0c,0x24762c028300a0c,0xc00a0c028300a09,0x30120906014600c,0x316cb65b2d96cb6,0x95b0316c09]) n128_cfg n128_l6 n128_len6 rfl (by decide +kernel)
def n128_d7_3 : List (List Nat) := [[w54,w58,w83,w100,w108,w114,w118],[w58,w83,w96,w108,w114,w118],[w10,w58,w83,w95,w108,w118],[w58,w83,w108,w114,w123],[w58,w83,w95,w98,w108,w118],[w58,w83,w95,w105,w108,w118],[w19,w58,w83,w95,w108,w118],[w58,w83,w95,w112,w118],[w58,w83,w95,w108,w123],[w3,w4,w65,w68,w83,w100,w114],[w68,w72,w83,w100,w108,w114,w118],[w68,w73,w83,w98,w108,w114,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_l7_3 : LevelN true n128_T 7 n128_d7_3 :=
  levelStep_fast (nl := 38) (nx := n128_x6) (hintWords 512 7 [0x1400030000000,0x6000420003e01,0x80002000240009,0x40009008001400,0x80401008045809,0x28120a048141202,0x257c09030301220,0x2f01209048241285,0x28140a050297809,0x240a09050141405,0x300a0a028280a0c,0xec582c06028180a,0x281805050141209,0x24120c050c01830,0x2f178bc5e2f1780c,0x24560904830120c,0xb0142c04880122c,0xb0720902814622c,0xec122c160e8122c,0x24582c5e024582c,0xc41231048281205,0x2578091c8257c09,0x1414310501414bc,0xc40a0a028280a0a,0xb0622c160c4582c,0x2f17839160b0622c,0x4e4582c9aaf17839,0x2143c2c182110830,0x5146030a20b27e85,0x50c582c182105830,0xb06030a3078582c,0x51c6030160c07230,0xc0601d160c18830,0x30400c16030763b,0x30580c100305820,0x30720c10030582c,0x30582c060801820,0x304020028b2900c,0xb0f42c3d8b07205,0xe4182015830587a,0x78f40c0f0e4181e,0x804039061e8f40c,0x80760c1c8e4740c,0x1e8723b101e81820,0xb45a053d1e8727a,0x5000a2d160b05805,0x140a2d028b68205,0xe56eb71cd240a20,0xb00a055b2d96cb6,0x140a2d028b40a05,0x145a05168145a05,0xb0582c028b00a2d,0x2d8582c160b0582c,0xe40a2c160b0594a,0x140a2d1d0140a2d,0x145ab6028145a3b,0x296cb61cad96c39,0xb05820050b0582b,0x280a05028b0580a,0xb0583a050b05839,0xb1780a160b0760a,0xb0580a02814142c,0x2f072be5f0e4582c,0x140a2c052f178bc,0x141405050b00a05,0xb0582c028280a0a,0xb0582c160b0582c,0x2f072bc5e0e4582c,0x78593b160b26ebc,0x2007281408e4581e,0xb0582c162019acd,0x334583b160e85839,0x799a2c1d8ec722c,0xe59acd1cb34762c,0xb2782c164e076cd,0x250722c9f8783c1e,0xb298cf67d2c7294,0xb0721e160b2942c,0xb058cf165345894,0xec761e1c8b03c39,0x2518839a7250723b,0x88cdc2a371b646,0x36db64606b6c1a02,0x11c8edc24121b646,0x11c8e7d6eb748cdc,0x12090473e9f49048,0x10000c001f48c47,0x1008040582c140a,0x10081003810080a,0x101600048101a07,0x640804020080819,0x640e0a050a8160a,0x30180c058241809,0x2c160b0582c160b,0x3941603058240c0c,0x2c16090482c720b,0x2c160c05b98167a,0x281605058300c0b,0xf47a]) n128_cfg n128_l6 n128_len6 rfl (by decide +kernel)
def n128_d7_4 : List (List Nat) := [[w68,w72,w83,w98,w108,w114,w118],[w45,w68,w73,w83,w95,w108,w118],[w24,w68,w83,w95,w108,w118],[w9,w68,w73,w83,w95,w108,w118],[w68,w83,w95,w99,w108,w118],[w68,w73,w95,w105,w108,w118],[w19,w68,w73,w95,w108,w118],[w68,w73,w83,w95,w112,w118],[w68,w73,w83,w95,w108,w123],[w68,w83,w100,w114,w121,w124],[w66,w83,w95,w100,w108,w118],[w59,w83,w100,w108,w114,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_l7_4 : LevelN true n128_T 7 n128_d7_4 :=
  levelStep_fast (nl := 38) (nx := n128_x6) (hintWords 512 7 [0x30180c058241809,0xc160b0582c160b,0xe4160b72b94160b,0x150160b0482416e6,0x2c160b0602dcc0b,0x3a0140b1502c1806,0x8c46231183046e9,0x8c460c118304620,0x8de6241188de424,0x880a23060b8462e,0x3018231188c0a23,0x8c18230608c4623,0x94462e118904624,0x3018241708c460c,0x882e05110b8482e,0x304405040881005,0x88102206014442a,0x144425110944408,0x881822028204408,0x94440811020440c,0x141805168304a22,0x940a2d128b40a2d,0x94542a060a9e80c,0x1784a5e12830545e,0x8c182312978bc5e,0x8d7a231188c460c,0xb8462411890460c,0x8c46090608c5c23,0xc46050608c4623,0x8c5c231208c4823,0xb8462311830462e,0x305c24170301824,0x30180c060201808,0x14180ca0814540c,0x30100c040300a0c,0x145a05060201808,0x140a2d028301805,0xb40a2d028b40a0c,0x441805088305a05,0x44220c088441811,0x302211088329eb6,0x141805060141805,0x316cb67b2d96cf6,0x30180c06030180c,0x300a08060200a0c,0x201808060201808,0x140a0506030180c,0x300a0c028300a0c,0x44220c028440a05,0x30221106044220c,0x145a05168142211,0x2d9ec05168145af3,0x8c10235b2d9ecb6,0x8c0a230288c460c,0x904624118140a05,0x8c222e118b9e623,0x30180c0608c180c,0x30102e04090480c,0x14182302830462e,0x8c5c231208c4823,0x44222408890182e,0xb8222e06044222e,0xa848245e3d97824,0x301024120a8180c,0x90180c060301824,0x90100c040301024,0x4448110609022cd,0x244482412090480c,0x444811488912224,0x3cc482412090480c,0x3cc221108a444891,0x3d8221106044220c,0xa8182466bd99a24,0x30100c060a8180c,0x30540c060441808,0x30100c04030100c,0x218180c088750c08,0x310c0c088329e11,0x2181886062181886,0x30221108a190c0c,0x540228608a182286,0x44220c08a182286,0x3d9e61108844220c,0x4180e94623daa294,0x2f57abd5eaf40f06,0x41832418341882bd,0x1c1a07038343306,0x1e0f0603c180f06,0x1e0c078301e0f06,0x41a0cbd2081c0e07,0x3433068306482bd,0x41a0d06830340e07,0x1c1a198301c0e0d,0xb4022d008360c07,0x143e01060041801,0x40a01028040341,0xb4022d008b4022d,0x40a0c060145a0c,0xb40a2d028300a01,0x14220c168145a05,0x30221106044220c,0x44220ca92cc2211,0x41801060041811,0x2cc8ab359914020c,0x1818050481812b3,0x241220048801206,0x304009100241209,0x180a06028300a06,0x140c0506024120c,0x141805060141806,0x141805048243c2c,0x300ab5060140a0c,0x2d56ab55a8301209,0x120c048316ab5]) n128_cfg n128_l6 n128_len6 rfl (by decide +kernel)
def n128_d7_5 : List (List Nat) := [[w68,w83,w100,w108,w117,w123],[w55,w83,w99,w108,w114,w118],[w68,w81,w83,w100,w108,w114,w123],[w68,w83,w100,w114,w123,w125],[w60,w83,w95,w100,w108,w118],[w68,w83,w100,w105,w108,w123],[w68,w81,w83,w95,w100,w108,w123],[w68,w83,w95,w100,w123,w125]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_l7_5 : LevelN true n128_T 7 n128_d7_5 :=
  levelStep_fast (nl := 38) (nx := n128_x6) (hintWords 512 7 [0x2183c31470c51c31,0xc50c31430c46343,0x5490c1e18c48628e,0x448628618a186231,0x4486286470c51c31,0x2190c86474490c8e,0x21862864744a2428,0xc69e86430c62431,0xc62431430c50c31,0x44a2486188c62486,0xc42886890a22428,0x14120604a186312,0x2562b1048180c0c,0x241209048262c85,0x300a06062cc1285,0x240a0c030140c05,0x180a06028300a09,0xb00a0c028300a0c,0x300a0c028241341,0x241805428300a05,0x45d0b1742acc1809,0x262e0c0f82418b3,0x150225404030100c,0x34a8115eaf68cbd,0x401a0c43218180d,0x301a0d06834200d,0x21818861885062bd,0x2181a0d08af41a86,0x341a0d430445011,0x341a0d06af42286,0x15082412a0341ac2,0x3359acda3b34a8cd,0x150a8542a1059acd,0x341a0d068341a41,0x10482cd20b341a0d,0x341a55209045041,0x1041a0d068341a0d,0x341a4166b359acd,0x341a0d068341a0d,0x341a0d068341a0d,0x341a0d068341a0d,0x41801168045a01,0x4034102d4c020c,0xb4022d008140205,0x145a0c168045a01,0x300a0100814180c,0x145a05168145a05,0x44220c02844182d,0x2cc221106044220c,0x41811088441954,0x114020c00830020c,0x2391cb35991566b3,0x23a94860f2191c8e,0x2183c8e432390c86,0x590c8e432391d54,0x2398c8e0f2398a8e,0x2390c86472190c86,0x2191c86432191c86,0x2191c86475550c8e,0x2191c8ea7a190c86,0x2190c86432190c86,0x2390c8e432190c86,0x590c8e432382886,0x2018c56605aacc5,0x4a2501108ca0100c,0x325d2e5eaf69abd,0x21818860885022bd,0x4beaf2e062190c0c,0x2190c169733e5f2d,0x2f4228608d542286,0x4b90d2f088442350,0x4422115e8450d2e,0x15584cf94b3e5330,0x156625520cc48241,0x3369ccd2ab348255,0x4ba5d3166b359acd,0x104832d974ba5b31,0x106a2cd2a9048356,0x1065d2e679059acd,0x33450cd20cba5d2d,0x5028140a0502814,0x4ba5ccd0a4ba5ccd,0xb05a5c14]) n128_cfg n128_l6 n128_len6 rfl (by decide +kernel)
def n128_d7 : List (List Nat) := ((n128_d7_0 ++ (n128_d7_1 ++ n128_d7_2)) ++ (n128_d7_3 ++ (n128_d7_4 ++ n128_d7_5)))
theorem n128_l7 : LevelN true n128_T 7 n128_d7 := (LevelN_append (LevelN_append n128_l7_0 (LevelN_append n128_l7_1 n128_l7_2)) (LevelN_append n128_l7_3 (LevelN_append n128_l7_4 n128_l7_5)))
def n128_x7 := toC16 n128_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_len7 : 68 = n128_d7.length := by decide +kernel
def n128_d8_0 : List (List Nat) := [[w48,w68,w83,w100,w108,w114,w118],[w45,w48,w68,w83,w100,w108,w114,w118],[w45,w68,w83,w100,w108,w114,w118],[w42,w68,w83,w100,w108,w114,w118],[w68,w83,w100,w108,w114,w118,w119],[w1,w48,w68,w83,w100,w108,w114,w118],[w1,w68,w83,w100,w108,w114,w118],[w48,w58,w68,w83,w100,w108,w114,w118],[w48,w58,w83,w100,w108,w114,w118],[w34,w48,w83,w100,w108,w114,w118],[w48,w65,w83,w100,w108,w114,w118],[w36,w48,w83,w100,w108,w114,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_l8_0 : LevelN true n128_T 8 n128_d8_0 :=
  levelStep_fast (nl := 68) (nx := n128_x7) (hintWords 512 7 [0xc06020180c00,0x180205000180217,0x1c20000301c1a00,0x60000604844000d,0x1a02098000c09,0xc0603018040d,0x217000180806,0xc00038000c01,0x80006048001211,0x101404008100400,0x2c08090201c0807,0x1c020c010103204,0x42e090085c1801,0x24120c008300202,0x8341a0d01c0407,0x140000048301202,0x4004000140000,0x21038000001,0x1200048003407,0xa00000080002,0x40000030040004,0x2400070001c0006,0x400010001200,0x240001000000004,0x8040100cc81201,0x44020020140a00,0x426607068000c06,0x4c1a27038400026,0x243000140242200,0x34000d0104c0011,0x140005040002602,0x5c02000085c0004,0x245200040000e00,0x80002000a41200,0x100e04050100204,0x64080b020240807,0x300207008300404,0x42e0900cd05417,0x241801060040417,0x5c5e17038080e09,0x180209060240402,0x3c0c06008180206,0x280c01030280c01,0x302e06008180206,0x34020606040020d,0x40c0c140040c0c,0x34180d008181811,0x180206040042601,0x403350b818020a,0x200208008180206,0x40c0c008305201,0x40206050200208,0x280c0a030281406,0x181406050301431,0x42e0c00830020c,0x41801060042e0c,0x5c6432060c4620c,0xc41831060c82e32,0x182e020c8080c02,0x34040d010180c02,0x80c02030080c02,0x340406010081a02,0x640c19030081a02,0x18320d0c8343206,0x343219030080c19,0x34320d0c8180402,0x5c1a0d068340c02,0x3404170b85c2e17,0x341a0d0b808040d,0x341a0d06814040d,0x8040d068341a02,0x34040d068341a0d,0x342202010341a02,0x340428010341a0d,0xcc000009800000d,0x40001000d00800,0x1200038000e00,0x100000000080009,0xe00008000200,0x9000240007,0x100006010001a02,0x41200008000000,0x106a0d000080401,0xa01068006c0d,0x340e0d0005c020d,0x241a000681c1a00,0x340411048340028,0x5c000400018000d,0xe000b8040001,0x8000900024000d,0x101404008100400,0x2c08090201c0807,0x1c020c010103204,0x42e090085c1801,0x24120c008300202,0x81a0d0681c0407,0x5c0000048301202,0xa00000180000,0x200005000000c00,0x40000030040000,0x240006000180006,0x400010001200,0x6030000000,0xe00008004004,0x8000900024001a,0x280000030000400,0x180200000040020,0x1200030000c00,0x240202000080009,0x8040200804021e,0x3620030002e00,0x80400a028180005,0x140005030042e00,0x181c009a85c0c01,0x78000e030dc0037,0x3c090f8003e09,0x3804170005c040e,0x280c00030800c00,0x4000030180220,0x441200048440038,0x4020a010000400,0x24140605018140a,0x30040a030081809,0x4d83c17060041801,0x404170085c1201,0x24120c0085c1817,0x82e380b8e0040c,0x180c01048301202,0x4020606018020a,0x30020c008302e06,0x41811008300206,0x5c020603028020c,0x40c01028040c01,0x180c3d008180c0f,0x303c01030303c01,0x5c02060303c0206,0x281401008280c06,0x301431050181406,0x30020c030280c0a,0x42e0c0085c1801,0xc4620c00830020c,0xf82e3e0b8f87c0c,0x18000018830620c,0x2c0c00088003611,0x4000114800221c,0x240006000180029,0xc09088002206,0x182206000080002,0x422000882c0c00,0x440011000a40200,0x80002000180c09,0x2c0c0b06004020b,0x18040b048241606,0x30020c00830040b,0x40401148240211,0x8180904830020c,0x2404029c1166e3f,0x180c0904844181f,0x30120606018120b,0x241829048301206,0x24181103024120c,0xa412060302c120c,0x240c0903030120c,0x242209030241206,0x2c0c0b030240c09,0x24160605818160c,0x300c0b0302c1609,0x241211061141820,0x30920c100301829,0x1143849228301209,0x120c048309234]) n128_cfg n128_l7 n128_len7 rfl (by decide +kernel)
def n128_d8_1 : List (List Nat) := [[w48,w68,w73,w83,w100,w108,w114,w118],[w48,w68,w83,w95,w100,w108,w118],[w11,w48,w68,w83,w100,w108,w118],[w48,w68,w83,w100,w114,w118,w124],[w4,w48,w68,w83,w100,w114,w118],[w58,w83,w93,w100,w108,w114,w118],[w68,w83,w89,w100,w108,w114,w118],[w68,w83,w87,w100,w108,w114,w118],[w23,w58,w68,w83,w100,w108,w114,w118],[w23,w58,w83,w100,w108,w114,w118],[w23,w34,w83,w100,w108,w114,w118],[w23,w68,w83,w95,w100,w108,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_l8_1 : LevelN true n128_T 8 n128_d8_1 :=
  levelStep_fast (nl := 68) (nx := n128_x7) (hintWords 512 7 [0x100817020001804,0x180804028100006,0x100c0a020100804,0x1c0807020181404,0x103204058101604,0x100006020300019,0x280804020300805,0x2808040202c160a,0x101204038100e04,0x4080202064080b,0x4e4160a0c8100804,0x140a010c81c140a,0x78181100880400a,0x5e6401088303c01,0x740a17008140334,0x4942d0b0042e01,0x5c5a14008585a4a,0x14402d0a0b42e01,0x302201100280a01,0x4d82e1e008441801,0xb402170085c0201,0x285a01168045a01,0x4033905030142d,0x285a0a168281417,0x302e1e060b4142d,0x5c181e260303c4b,0x30020c0b930181e,0x1309801060041801,0x2450012605c9817,0x24024d008a0124d,0x241609148041229,0x249c090b878180a,0x14024f0485c124f,0x42e01100801405,0x540217008140205,0x42a5028804a250,0x54a0170085ca015,0x801405008144050,0x42e01008042e01,0x1400250009400250,0x28a00a05004020a,0x41850051401450,0x148020c00830020c,0x14c04520b9482e52,0x10c2e021b1500e35,0x154041721874041d,0x8aa43140085043,0x4c040d010340413,0x1c1a020681c2602,0x1ca602299508613,0x5c86022185c0454,0x838430110e6e02,0x10c0407010080402,0x1c86072181c8607,0x1c0e02038640443,0x5c2e170b85c0e07,0x1c34020d0680417,0x68041a0d0083407,0x8341a0d0680e07,0x68040d238688e0d,0x11c8e190111c8e02,0x68341a0d0683419,0x158041a0d068341a,0x11c2e021b1503235,0x58041723874041d,0x82c47140085047,0x4c040d010340413,0x150325601158a847,0x82e470111c2e02,0x80434238088f38,0x648e19238640402,0x64321a0111c3247,0x5c2e170b85c0433,0x6804020d0680417,0x14100602820041a,0x180c08028801005,0x2010082b8204008,0x140c57040801008,0x180a08028181005,0x141005030200c05,0x141005040180a06,0x201c05028200a08,0x781005040dc0a05,0x140a080f0200a08,0x14105802814100e,0xb00a08028200a08,0x200a0802820101e,0x16410052c0200a05,0x160b4582d168105a,0x14185a04160105a,0x141c0c028201808,0x18180506018180e,0x301806060141805,0x201808060700a06,0x30100c06030180c,0x140a06030141808,0x300a06030300c0c,0xc41806028180a06,0x300c05030141831,0x300a05068300c06,0x141811060340a10,0x14260c02830500c,0x174180502834180d,0x440a0c028141805,0x300a0c02830181e,0xc418052c0300a05,0x160ba582e9741831,0x140231060c4185d,0x142e01028200208,0x140c01028040c01,0x4033b02ce8020f,0x200208008140205,0x41001060041801,0x140206008141808,0x300206008300c0c,0xc41806028180a06,0x40c05030141831,0x300a01068300c06,0x140211060340210,0x4260c02804500c,0x4180500834180d,0x6781102830020c,0x30020c028040a0c,0x17cbe0c188c41801,0x30620c2f978be5e,0x800000030000031,0x2e00000180000,0x40000040002e00,0xdc013a008000020,0x1200048001c00,0x80002,0x4006000000c03,0x240035000800001,0x400010001200,0x40006000140c00,0xc00030040000,0x80009000240006,0x4021e048040400,0xa00010080401,0x140005000744005,0x40a00028140c17,0x140a01028000a05,0x14003702814013b,0x3e09028001c05,0x1780405000781205,0x180a00070080a00,0x180205100140005,0x240060000800006,0x300400010001200,0x180a06028300201,0x140c0206024120c,0x141801060041802,0x140205048067a2c,0x30025e060140202,0x180bc60010301209,0x4120c04808045e,0x180206030180c06,0x40a01030040a01,0x3c0c06008f40c06,0x300c010f0300c01,0x18025e03018021e,0x41801030301e06,0x30020c028180206,0x41801060041801,0x18180100830020c,0x306231060180c06,0x30020c030180c06,0x40a0c008141801,0xc4620c00830020c,0x184bc612f184c20c,0x5c0a0118830620c,0x441805008140a2d,0x40a01088300a01,0x140205008740a05,0x49405028067805,0x1780a05008580a05,0xb40a010a0140a01,0x41801028805a05,0x4033d02878020c,0xb4022d008140205,0x145a0c168045a01,0x300a0100814180c,0x145a05168145a05,0x44220c02844182d,0x30221106044220c,0x30020c008302211,0x18cbc63318041801,0xc65e]) n128_cfg n128_l7 n128_len7 rfl (by decide +kernel)
def n128_d8_2 : List (List Nat) := [[w11,w23,w68,w83,w100,w108,w118],[w68,w70,w83,w100,w108,w114,w118],[w31,w58,w83,w100,w108,w114,w118],[w31,w68,w73,w83,w100,w108,w114,w118],[w45,w58,w68,w83,w100,w108,w114,w118],[w22,w58,w68,w83,w100,w108,w114,w118],[w32,w68,w83,w100,w108,w114,w118],[w34,w58,w83,w108,w114,w118],[w58,w83,w100,w108,w114,w116,w118],[w8,w58,w83,w100,w108,w114,w118],[w58,w68,w83,w95,w108,w118],[w45,w58,w83,w100,w108,w114,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_l8_2 : LevelN true n128_T 8 n128_d8_2 :=
  levelStep_fast (nl := 68) (nx := n128_x7) (hintWords 512 7 [0x45009268240a01,0xc1201048240205,0x1901205088300609,0x4ca092f024ca09,0x1402050280c2e05,0x40a01028040a01,0x540a05009440a05,0x140a012f0140a01,0x80a005018140215,0x140201008140205,0x4a00128004a001,0xc0a03008041850,0x300605018140605,0x41801060041801,0x30cc5e33178cc66,0x14140605038400e,0x300a08050140c0c,0x280c0a100301405,0x30100c0e0800c0c,0x80180c060781808,0x282e0a04030100c,0x181420050181406,0x401810050341806,0x30400a088301a0a,0x341413060441428,0x2a7c0a098281a0c,0x18140605028400a,0x280c0a06028620a,0x28ce0c100281806,0x80180a0f078400c,0x1a0182005030400a,0x1a4d20c188c4180a,0x30620c349a0d268,0x5c400a028141031,0x280a0a02828400a,0x801437100381420,0x283c08100281c6b,0x1a0400e050781020,0x180c0a071ac400a,0x200c06040280c08,0x201011041b01020,0x28d808100202208,0x18140605028140a,0x280c0a040280c0a,0x80100a040281006,0x801420040283c1e,0x201468040801408,0x1b0d06c36020d86d,0x10d80834020d868,0x140804030100808,0x102e04020180804,0x100805050100804,0x100e04038127c0a,0x6408190202c080b,0x140808030101004,0x281404060100804,0x10140402010160b,0x2c080b0201c0807,0x1014040c8103204,0x28540b050640804,0xc00000640e0a,0x180200100000a00,0x3800001b8dc0000,0x8000900024000e,0x800c00000000400,0x200100100000,0x240009000bc0007,0x1000010000400,0x4fc020000004000a,0x1200040001000,0x240202000080009,0x80402008040340,0x2e000005c0000,0x6e009d0040006,0x8000900024000e,0xc0000000000400,0x200100180006,0x240009001c00020,0x1000010000400,0x180200000040008,0x1200040001000,0x240202000080009,0x80402008040341,0x180806028180a04,0x5c40040e8804020,0x280a04030280c04,0x400810038340820,0x10500b088101a07,0x343213020441620,0x184004098641a04,0x804004028800c05,0x1c0e7110018140a,0x800c0b059c84006,0x2840040c8800c19,0x1c0807020801404,0x103204058101604,0x80400a03828e219,0x8014200582a8473,0x2c0e71050801419,0x1cd0713401c3207,0x381e20059a01619,0x18e806030180c06,0x7838060e0700c75,0x4fcea1d030743a06,0x1bcdc20378800c06,0x74406f10078401e,0x183c0637018de6f,0x1bc0c1d031bc0c1e,0x1bc3a6f379b8de6e,0x24de1d0e9bcde1d,0x240c06060801206,0x242220049d81220,0x804009088244009,0x800c0c3b0244009,0x2418063c018ee0c,0x240a09a18301809,0x18f4063b8141820,0x78400c3b830400c,0x30400c10024121e,0x80120504d104020,0x80400c0e8800a0c,0x301209061dcf40c,0x301c09100241c0c,0x1dcf4773d1dcee37,0x24180906080f809,0x24f40c100241c0c,0x74407c001f0000e,0x7c007d088000a00,0x3c08028000a08,0x14001d029f0027c,0x201c000f1f03c01,0x80120e040dc0037,0x1f0007c010380020,0x44000100001c02,0xfc0010000f81c,0x444009000801211,0x4020c010000400,0x24187e3f9fcfc0c,0x30047c3e0081809,0x783c7c060041801,0x4047c009f01201,0x24120c009f0187c,0x8f87e3e1f8040c,0x80127c061f01202,0x8282209a5003a1d,0x803c1e0f0803d42,0x744080402044080,0x4f43c1e104d83c80,0x783c200f0783c20,0xe8403b1d878401e,0x80763b1d8ec743a,0x783c3b1d8743a1d,0xec763a1d0ec3c1e,0xe83c3a1d8ec3a1d,0xec3a1e0e8ec3c3b,0xec3a3b0e8ec761d,0x44020050140a00,0x519040e004d42f45,0x384e2f1b8006e37,0x7c001f04878000e,0x2e02070003c09,0xa20028380417,0x2f3f008801405,0x1229000bc0020,0x280400010005209,0x141405050280201,0x280a0206024120a,0x5c1801060041802,0x5c0217048069147,0x3002170605c0202,0xbc2e2f010301209,0x120c048080417]) n128_cfg n128_l7 n128_len7 rfl (by decide +kernel)
def n128_d8_3 : List (List Nat) := [[w58,w83,w92,w100,w108,w114,w118],[w22,w58,w83,w100,w108,w114,w118],[w32,w58,w83,w100,w108,w114,w118],[w58,w83,w100,w108,w114,w115,w118],[w7,w58,w83,w100,w108,w114,w118],[w58,w83,w100,w108,w114,w117,w118],[w10,w58,w83,w100,w108,w114,w118],[w58,w83,w95,w108,w114,w118],[w58,w83,w95,w108,w118],[w51,w68,w83,w100,w108,w114,w118],[w34,w83,w88,w100,w108,w114,w118],[w34,w51,w83,w100,w108,w114,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_l8_3 : LevelN true n128_T 8 n128_d8_3 :=
  levelStep_fast (nl := 68) (nx := n128_x7) (hintWords 512 7 [0x140a05030144005,0x2580c06030144005,0xb04020162584020,0x140a064b0804096,0x140a06028180a05,0x180a06028180a06,0x180a05030140c05,0x380a05030140a05,0x140a061b8140a06,0x140c1f028140c1e,0x18b005028181c05,0x140a05028140a05,0x140a0502816922c,0xb00a58028140a05,0x258b0964b0b12c97,0x12c2c2c0b12c58,0x140205028182e05,0x6e05028027605,0x7c1205000380a05,0x80a000f0240a00,0x14000e01014005e,0x180205100140a06,0x240070000800006,0x300400010001200,0x180a06028300201,0x140c0206024120c,0x141801060041802,0x14020504806942c,0x30025e060140202,0x1c0bc70010301209,0x14120c04808045e,0x801417100280a05,0x28400a028280a0a,0x38e220050dc400e,0x80400a0f880400a,0x80146810038141e,0x140a05100281c71,0x80e220100800a20,0x80402039080e220,0x80147110080e220,0x280a0a10028140a,0x141405050141405,0x801420051c40a0a,0x284020055329620,0x28d02010028e220,0x1a0e271511c54471,0x1c4d068389c4d071,0x80400c100244009,0x784009518244009,0x804009100244009,0x80400c518244009,0x2418a352291460c,0x240a09a68301809,0x28cf47a518141820,0x78400c51830400c,0x30400c10024134e,0x80120504d104020,0x80400c0e8800a0c,0x3012090628cf40c,0x301c09100241c0c,0x28cf4a33d28d4637,0x24180906080f809,0x24f40c100241c0c,0x7c3e003e878000e,0x78034f0f8140005,0x6ea7070003c7c,0x4020048395037,0x38047c001f0040e,0x1f03c01100004000,0x243c00540004000,0x4000f0801220,0x29d500c008041802,0x818090483150a7,0x4180106008f87c,0x1f01201a8078f80c,0x1f0187c00808f801,0x2a0040c048241801,0x1f01202011f1507c,0x14120604824f80c,0x2b812ad048180c31,0x16a209048241209,0x801205048141352,0xc55c095b026a605,0x180a06028c40a06,0x140c05048780a05,0x180a06028140a06,0xb00a31028c40a31,0xc40a31028241354,0x14120504d540a05,0x140a310e8140a31,0xb01209160156c31,0x140a09028241c05,0x2ed6cbb5b2ed7637,0xb16c09160157809,0x140a090701412b6,0x80121f0481412b6,0x2f43c0aab0244009,0x243a05160297809,0x3813575e0b01405,0x241c2c1b8246e2c,0x25782c070240a05,0x2812050483858bc,0x30012bf04af03c31,0x257809048241209,0x14140a0502814c0,0x140a090f0280a0a,0xc40a0a028283c05,0x56058bc18828620a,0x28622c052f01209,0x24122c052f062bc,0x30178c05e301802c,0xb05947048b0122c,0x70581ea2078594b,0x783c2c1ca050239,0x75001e165403d4e,0xe4582c160b1001d,0x550581e160b0742c,0x74583b0f0b2b02c,0x78722c0f0e4582c,0x743c1d160743a2c,0xec581d1d8745959,0xe4742c1d8e47439,0xec583b0e8e43a3b,0x520763b0e8b03a1d,0x7aa15a0f5329549,0x743a80402050280,0xe8761eae56c3c80,0xec761d0e8ec763a,0x7476ce1d8eaba3a,0x74763b0e8ec3b5e,0x180206020ec3a3b,0x180c01030103a06,0x180217020180c04,0x1c1a04030040a04,0x44080d038400806,0x100c0b140100c0b,0x18320d020343213,0x100c01030180c04,0x1802010085c0206,0x2c3c01030040e01,0x640206008180c01,0x100c0a020042e04,0x2c080b0201c0807,0x1c02d40c8103204,0x42e0b0085c2e01,0x2c0ed40085c0219,0x1c2ed40b81c3207,0x180c060585c1619,0x180c01030040c06,0x40c01030140c01,0x180206008180206,0x40a06030180c01,0x180c06030180c01,0x180c06030180c06,0x140206008140206,0x180c01078180c01,0x18021e03018023d,0x41e06030043c06,0x40a06009780c06,0x140a01028140205,0x359aa01028040a01,0x179ae5e6bb5daad7,0x1802d76a979aad7,0x180c06008181406,0x1802060b8180206,0x780206008180c01,0x180c0a008180206,0x40a01030042e01,0xf402060303c0206,0x40c060f0040c06,0x180c0f008180c1e,0x42e0a030182e01,0x181406050181401,0x280c0a030280c0a,0x5c2e010b805a806,0x5c02d40085c2e01,0x351a8d86a361a801,0x5c2ed46a05da817,0xd4]) n128_cfg n128_l7 n128_len7 rfl (by decide +kernel)
def n128_d8_4 : List (List Nat) := [[w3,w65,w68,w83,w100,w108,w114,w118],[w65,w68,w83,w100,w114,w118,w124],[w4,w65,w68,w83,w100,w114,w118],[w68,w73,w83,w100,w108,w114,w116,w118],[w68,w79,w83,w100,w108,w114,w118],[w68,w83,w98,w100,w108,w114,w118],[w68,w83,w98,w108,w114,w118],[w8,w68,w73,w83,w100,w108,w114,w118],[w8,w25,w68,w83,w100,w108,w114,w118],[w49,w68,w83,w100,w108,w114,w118],[w68,w80,w83,w100,w108,w114,w118],[w45,w68,w73,w83,w100,w108,w114,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_l8_4 : LevelN true n128_T 8 n128_d8_4 :=
  levelStep_fast (nl := 68) (nx := n128_x7) (hintWords 512 7 [0x103e112a0340004,0x200011000441a11,0x4020c010080008,0x2418166cb642c0c,0x10160b030181809,0x1f4140a088100c06,0x640c060681c0e0d,0x1f4fa0b058641a0d,0x180c020302c1606,0x365b6d96d9f42202,0x8242801379bd5f,0x37c82530114c8255,0x1f43a020e9f4fa02,0x8260270150827d,0x4c041301034040d,0x826d9068081ad9,0x1f4041c2a0088337,0xa0a8543e9f4047d,0x804022a1045002,0x104fad9013640402,0x8824120904827d,0x105b2416c809b241,0x8827d3e9f4fa41,0x365b2d96c809b2d9,0x10404d920b65b202,0x82c160b36482d9,0x58040d0b0582c0d,0x582c020b0582c02,0x582c160b0588c46,0x3642c16230582c46,0x1588c16010482c02,0x582c02709182c02,0x588c7d0b058041d,0x34040d010580416,0x15004469c0082602,0x1f4fa023e9f404e2,0x588c1601058a816,0x1f48c7d010080402,0x3640446231188c46,0x582c460157db246,0x9b2d901118fa16,0x240416233642c02,0x2c180c0602c120c,0x2c160b05830160b,0x24161605b901603,0x241760058101609,0x14160b030240806,0x2c180b7182cf40b,0x18160b0202c080b,0x2c180b058a8160c,0x300a0b0502c1561,0x2c167a3d01c1607,0xc0c04058301619,0xc0806020180606,0x2a860c030100606,0x180e0706018180a,0x640c0c0582c220c,0x100c06020641806,0x181405020181560,0x1c20040301c1a04,0x60080605844080d,0x101a03098100c0b,0x28080a02018060d,0x181604038100e04,0x1006e70202c5004,0x301407050300c03,0x28320a0f82c141e,0x640e0b03830140c,0x2c32071a39c3807,0x30100c04030160c,0x14180606038400e,0x5104020060800c0c,0x800c0c100300c0c,0x80180806020181c,0x30400c10030181e,0x180d60060201808,0x1ac20c030304020,0x19cc06060804006,0x3981831188300ce5,0x300c0606018f406,0x35cc1006040400d,0x30400c0a044400c,0x80260c028303020,0x398181373034180d,0x31cce6728304020,0x801820060783c20,0x81cc0c100303e28,0xc418e6731e81820,0x1e9cc7a733981831,0x180c31060c418e6,0x184006a20800c06,0x70380672819cc1c,0x39838060e0a00c1e,0x184006b1018a806,0xa00c1e033940ce6,0x81cc062a019cc06,0x7c50200f079cce5,0x395cce62a081cc20,0xd1cc1c73399cae6,0x3016e62a151cce6,0xa0b058600800,0x2c081e0202c0a0b,0x280a0a0582c080b,0x200e07058a8180b,0x320b0402c160b,0x2c160c0602c000c,0x2c060b00804160c,0x2c12090585816ea,0x4020b0102cf802,0x2c540b063ac160b,0xc000c059f0f80b,0x6014000f0280606,0xc140c018180603,0xc180a0500c1403,0x200603018200608,0x40003060001003,0x5806ea0182c1601,0xcf802018241203,0xc1803018301802,0x3006ec0082c020b,0x18080c019f0f803,0x100c09030100c09,0x100c0a268100c06,0x180e0d020181405,0x2422040681c2004,0x4c0806048440806,0x100c19068101a19,0x1341206020240c06,0x240e09030c4120a,0x181209048241206,0x101404050103209,0x1012110201c0807,0xc432040c8100c0b,0x241211188280e0a,0x44143105064144d,0x5838070c81c1209,0x101211048640e34,0x180806010180406,0x80c04010180c04,0x1c0406030081417,0x80c02058081a02,0x101a0d020080402,0x181405020181417,0x1c20040301c1a04,0xa0080605844080d,0x101a02098100c0b,0x10141702018040d,0x100e04038100c0a,0x64080605810161e,0x1c140d01034080d,0x282e0b0505c2e0a,0x2c0e0d010341402,0x8340d0d01c0407,0x101804010341602,0x280820020100c04,0x1008f0038100806,0x10160405811e207,0xa04060640819,0x281404020100a04,0x10140402010160b,0x2c08090201c0807,0x100204010103204,0x2ac60b050640804,0x640e0a]) n128_cfg n128_l7 n128_len7 rfl (by decide +kernel)
def n128_d8_5 : List (List Nat) := [[w24,w68,w83,w100,w108,w114,w118],[w30,w68,w73,w83,w100,w108,w114,w118],[w9,w68,w73,w83,w100,w108,w114,w118],[w10,w68,w73,w83,w100,w108,w114,w118],[w68,w73,w83,w95,w108,w114,w118],[w68,w73,w83,w95,w108,w118],[w50,w68,w83,w100,w108,w114,w118],[w68,w83,w100,w108,w114,w118,w121],[w68,w76,w83,w100,w114,w118,w124],[w4,w68,w76,w83,w100,w114,w118],[w66,w83,w100,w108,w114,w118],[w37,w83,w100,w108,w114,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_l8_5 : LevelN true n128_T 8 n128_d8_5 :=
  levelStep_fast (nl := 68) (nx := n128_x7) (hintWords 512 7 [0x1810050005c0a00,0x40c00028200c00,0x340005008140006,0x1a08028002008,0x441205000a01205,0x81a00068080a00,0x141000040140013,0xa01000040a00,0x240009000200008,0x4020c010000400,0x241806028180a0c,0x300405030081809,0x5905405060041801,0x40405008141201,0x8180904830020c,0x2404022f3d4bcf5,0x5c080406010120c,0x127c0a0205c0804,0x2c080b0201c0807,0x1018040c8103204,0x280804028101806,0x2808040202c160a,0x101604038100e04,0x28081902064080b,0xa8160a0c8100804,0x1018040c81c140a,0x2f4080408810080c,0x1c0807020441404,0x1032040c8101604,0x10080a05010120c,0x100e04038101404,0x100a0b020141204,0x10080a020640819,0x594160a0c8100804,0x1010040c81c140a,0x1408045e010080c,0x102204020140804,0x100805050100804,0x100e0403810220a,0xc4081902064080b,0x100804050280809,0x1008070201c080a,0x100a0b020100a09,0x10080a020640819,0x283204058100804,0x2c320705028220b,0x20160b15030182a,0x30180c06030160c,0xa81611060201808,0x30100c08830540b,0x14180b088741608,0x2c0c0c0882c3611,0x141611058141605,0x14161f08d941611,0x180a0b0282c0a0b,0x141606060441611,0x2c0a0b0882c0a0b,0x2c0af3058141611,0x441811088302205,0x44220c028141811,0x3c8161106044220c,0x75e6f608831e60b,0x741611063cc3af6,0x1669637982c220c,0xa80a059c8aac805,0x3c9e4f3088a85411,0x740af30e875e6f3,0x143f65b3014221d,0x740af802be40af8,0x16d011b38142205,0x15e6f302bc80af3,0x46d2f208bcc0a1d,0x3cc236a0e8459cf3,0x3cc3af30ebcde61d,0x181406000180c00,0x42e00030280c00,0x340006008140006,0x1a08080000c08,0x181218000181211,0x81a00068082600,0x280c00030200006,0xc01000042e00,0x1211000200008,0x280400010000c09,0x181406050280201,0x280c0206024120a,0x5c1801060041802,0x3002020085c1201,0x400040c048241801,0x3012020105e0017,0x2f57a190180c3209,0x341a0d5eaf57abd,0x3432110180c220d,0xc1a032a064320d,0xc32030c818320d,0x4140603018640619,0x6407040cc140603,0xc1a038200c060d,0x341a0d06818060d,0x6422bd0180d7a11,0x2f433040c8341a0d,0x340a190680c1a03,0x341a0d0c8340603,0x34320d0c8341b6b,0x641a190680c1a03,0x440603068340611,0x6426030680c1a03,0x154a9082a81c1a0d,0x1c8241039500e55,0x1057abd5eaf57abd,0x6609040c9045028,0x42450078201c0f04,0x2f43a070eaf57a07,0x6426078514c82bd,0x410320d03dac1a55,0x1c1a070981c2613,0x1040e410384c0e0d,0x14c8228038a0a641,0x1c0e070c81c3207,0x1057abd5eaf48207,0x1c0f040cc120819,0x1c821920c103304,0x582c160b05a0807,0x582c16068642c16,0x1182c460c858320d,0x1182c160b0582c19,0x6608160b1182c16,0x5832e20b1502c16,0x2f57abd0c9188c19,0x1182c16232f57abd,0x4242c190cc120819,0x582c190e8582c19,0x642c190b0588cbd,0x11832130c834320d,0x5832162b1188c19,0xcc3219820642c46,0x1197a160b0588c19,0x1182c190cc120819,0x5483e06030180c19,0x4340c400f8180a06,0x1880060c0182206,0x1000c05030140c28,0x182206088183606,0x4340a400306c0c40,0x143e2802db02205,0x1021a1102acc0a40,0x1006640199008011,0x1880330887c5011,0x180a1c030180c06,0x1a22068801ada20,0x4440c54030440c28,0x6c0d11030140c05,0x1a2206088182206,0x440b1002c440c1b,0x1622050f8a00a1e,0x4442311880440ab5,0x15023111a4443911,0x22211]) n128_cfg n128_l7 n128_len7 rfl (by decide +kernel)
def n128_d8_6 : List (List Nat) := [[w68,w83,w95,w100,w108,w117,w118],[w68,w83,w99,w100,w108,w114,w118],[w68,w83,w99,w108,w114,w118],[w68,w83,w96,w100,w108,w114,w118],[w10,w68,w83,w95,w100,w108,w118],[w67,w68,w83,w100,w108,w114,w118],[w3,w4,w68,w83,w100,w114],[w19,w68,w83,w100,w108,w114,w118],[w68,w83,w100,w108,w114,w123],[w11,w68,w83,w95,w108,w118],[w68,w83,w95,w100,w105,w108,w118],[w19,w68,w83,w95,w100,w108,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_l8_6 : LevelN true n128_T 8 n128_d8_6 :=
  levelStep_fast (nl := 68) (nx := n128_x7) (hintWords 512 7 [0xc46231168c45a31,0xc46354028786231,0xb4622d188146205,0xc40a31b60143c31,0xb4621e028806205,0x140a2d028c45a31,0xc40a05168146231,0x140a2d168145a05,0x142231168145a05,0xc42211188442231,0x5b96c11088c40a11,0xc40a31088442231,0x146366028146205,0xc43a05028c40a31,0x146216028146205,0x2da2616250140a31,0x14621402c4d6c16,0x30100c028c56c05,0x1819520287c1808,0x303805030300a0c,0x141806065540a1f,0x30100c0f8140c0c,0x20180c060301808,0x140c0602830100c,0x180c05060181805,0x140c05030300a05,0x300a31188141806,0x180c0c030140c05,0x14200c028141a0c,0x14181408814180d,0x4c1805062f00a0c,0x300a05068301a05,0x140b15060140b14,0x300a0cb30440a0c,0x45018050607c5005,0x300a055b0300a05,0x4516d148a0306231,0x2d818b61883228b6,0x5bc3e06030180c31,0x4540d140f8180a06,0x1a2806140182206,0x4500c05030140c28,0x440c1b088183606,0x4500c1b034500c1b,0xa00b66088162a05,0x440a2802c500a1f,0x45067148a0462915,0xcc221f140462833,0x44180a060201514,0x300c0c0f8280c0a,0x31780a0555d781f,0x3018080602018bc,0x28100c04030180c,0x181411050181411,0x28141105028220a,0x280a31050141405,0x280a0a028280a0c,0x30200a068317811,0x502211060341411,0x14140602830220a,0x281a0c06828220c,0x44180a060281813,0x283e115e030220a,0xc4620c05030140c,0x46179185e462300c,0xc43c0a18830620c,0x441411188801411,0x2f0220a028146211,0x280a1105014141f,0x1281411088581411,0x2822110a0282211,0x2862050504422bc,0x2f03c31188c46231,0xc578315e0281558,0x46c62bc18858631a,0x280c31050180a0a,0x14140a088281411,0xc40a0a028280a0a,0x446211088c57811,0x442231088446211,0xc41431050c41431,0x46d78165e46c2c0a,0x183206000341a00,0x42e00030640c00,0x340006008140006,0x1a0d080000c06,0x181218000181211,0x81a00068082600,0x640c00030180006,0xc01000042e00,0x1211000340006,0x34000d010000c09,0x18320c008043202,0x81809048641a19,0x41801060083219,0x80217048042e0c,0x301209060041801,0x8041a068681a02,0x34260d068241809,0x4ca80d2a0341a13,0x343a0d0e8342613,0x4c1a13068a01a28,0x3426130684c260d,0x4c1a130684c1a13,0x743a1d2a158ac33,0x1505054af8743a1d,0xa0ac332b074ac1d,0x743a1d0e8743a56,0x440c04030443c04,0x297804088440811,0x340811050140806,0x101a07080102207,0x2c2204030141605,0x343213020742211,0x140a04088641a04,0x2f1780a052f17804,0x2c16110b01c0e16,0x2f008195e2f03211,0x100e0408828080a,0x2c0805058440807,0x5832040c8102205,0x2c1411088280e0a,0x4414bc0506414bc,0x5978070c81c1607,0x781611058640ebc,0x5643a1e0e9502211,0x401a1d0e8743a1d,0x7850540f0441a10,0x443a5406834a811,0x441a1008834221d,0x36e01e08846dc11,0x441a1008034220d,0x343a110e8743a1d,0x34220d0b0363c0d,0x74220d62036e20d,0x783c280a0501a0d,0x44221f140783c28,0x47c2c140a8749a4d,0x7a401d0ec802d1f,0x443c1e088782211,0x743b220b4864216,0x442c11088442322,0x44221d08c882321,0x74221e0b0443c16,0x7644160ec88221e,0xb45a2d16c883a16,0x143c05168445a11,0xb40a2d028145b5b,0x145a0516dc80a1e,0x4985a160f014402d,0x140a2d5b0b64e2d,0x140a05168140a11,0x145a05028b6ce05,0xb40a2d028140a2d,0x142205168145a05,0x442211088142205,0x5cd6c11088442211,0x140a05088442211,0x140a05168145b66,0x140a05028143a05,0x145a16028140a05,0xb42805028b49405,0x49c2c0516ad80a05,0x443c0a93ad82cb6,0x441411088801411,0x2f0220a028140a11,0x740a1105014141f,0x2822110b028220a,0x44221405044224a,0x140a0a08845780a,0x79781108844220a,0x2f178bc0502ab8bc,0x2f1792b0b4aa5416,0x140a0502844152b,0x2815685e0441411,0x141405050441411,0x2f02211028280a0a,0x442211088442211,0x282c11088442211,0x5814bc054ac14bc,0x12b5e059792b]) n128_cfg n128_l7 n128_len7 rfl (by decide +kernel)
def n128_d8_7 : List (List Nat) := [[w68,w83,w95,w100,w112,w118],[w68,w83,w95,w100,w108,w123],[w68,w82,w83,w100,w108,w114,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_l8_7 : LevelN true n128_T 8 n128_d8_7 :=
  levelStep_fast (nl := 68) (nx := n128_x7) (hintWords 512 7 [0x7a581196044221e,0x3359b5d668799a11,0x58944a0b3359acd,0x4422110a3359a14,0x459acd08da59a11,0x3342214089282216,0x502816668799a11,0x599a14088799a11,0x519acd0a0599acd,0x7828cd0b3359a16,0x783c1e088782211,0x76bc1d0f074221e,0x4b65a160e8743a1d,0x44221e67b3c3c16,0x46d41d0f0442373,0x465a110b0443a1d,0x743c1d08b3c2374,0x503c16088782c11,0x742c1d0e8582814,0x5aeb2d0b0503a1d,0xc0c030f8125ac4,0xc061f02018081f,0x2f4140a5eaf4081f,0x2c220d0381c1abd,0x10320d06864220b,0x100a0a5e8101a0d,0x400e0d022f41405,0x2c22040681c2004,0x41416130204c2704,0x34080d0184c0806,0x28080a5e8100c03,0x1c20040801c08bd,0x2c5004144141604,0xc1a040680c0905,0x297a110501c140d,0x281a0a0c8297a0b,0x4100e190382c0e0d,0x2c1a0b0c81e080d]) n128_cfg n128_l7 n128_len7 rfl (by decide +kernel)
def n128_d8 : List (List Nat) := (((n128_d8_0 ++ n128_d8_1) ++ (n128_d8_2 ++ n128_d8_3)) ++ ((n128_d8_4 ++ n128_d8_5) ++ (n128_d8_6 ++ n128_d8_7)))
theorem n128_l8 : LevelN true n128_T 8 n128_d8 := (LevelN_append (LevelN_append (LevelN_append n128_l8_0 n128_l8_1) (LevelN_append n128_l8_2 n128_l8_3)) (LevelN_append (LevelN_append n128_l8_4 n128_l8_5) (LevelN_append n128_l8_6 n128_l8_7)))
def n128_x8 := toC16 n128_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_len8 : 87 = n128_d8.length := by decide +kernel
def n128_d9_0 : List (List Nat) := [[w48,w68,w83,w100,w108,w114,w118],[w68,w83,w93,w100,w108,w114,w118],[w23,w68,w83,w100,w108,w114,w118],[w31,w68,w83,w100,w108,w114,w118],[w58,w68,w83,w100,w108,w114,w118],[w58,w83,w100,w108,w114,w118],[w34,w68,w83,w100,w108,w114,w118],[w34,w83,w100,w108,w114,w118],[w65,w68,w83,w100,w108,w114,w118],[w68,w83,w100,w108,w114,w116,w118],[w8,w68,w83,w100,w108,w114,w118],[w36,w68,w83,w100,w108,w114,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_l9_0 : LevelN true n128_T 9 n128_d9_0 :=
  levelStep_fast (nl := 87) (nx := n128_x8) (hintWords 512 7 [0x4cc381c0306c3606,0x4d40c1d0b8740d34,0x184c2113018261a,0x7c3e1f030783c13,0x4de6c06098683c06,0x18361c0304c0d38,0x5c0d3a9c8700c1b,0x780c210306a7606,0x18353d030780d3c,0x680c17034f80c34,0x183e060f0184206,0x842e1a030cc0c1a,0x5e801f0bcfc3c1a,0x68421a0d05c2e1a,0x6a841aa08683421,0x6c38060d0783e1a,0x6c38060d8183606,0x16c38060281a8620,0x18380608818b806,0x6c3606031500c5b,0x6c0c5b030140c05,0x18b606088182206,0x143606a20140c1b,0x6c0c132d86c0c1d,0x183c11098184c1b,0x4cb61b03078221b,0x16c26061a06c3606,0x780a1e08814b805,0x440a580296c0a1f,0x16c385b2d844b65c,0x18b6112a044b634,0x6c0c1b0d81a641b,0x1a8a050d8183a05,0x4c6a1b030983613,0x4436060f8443606,0x6c0c330d84c0c1e,0x1836060d8182635,0x180a06a3d18361c,0x182206310186b48,0x140c34030d40c1e,0x1836061a8180a06,0x6c0c35030440c11,0x5242205310146a06,0x1780a3502d283e05,0xd46a111a9882205,0x443e111a8cc6a33,0x4c838060d86c0c35,0x803a060e8803806,0x980c263504c0d4b,0x183c1c0e0182636,0xd0a81303078381c,0x183806098d83806,0x1a98200d8700c1b,0x18d4061b0700c20,0xd838060e0183c1c,0x184006a6818a806,0x780c1e031a80c36,0x806c062a0186c06,0x7c3c200f0786c6a,0x1a86c36340806c20,0xd06c1c1b0d8d436,0x7440362a1506c36,0x6e9e1b104d29c1d,0x4c1c1d0e082a020,0x78260e130dc4c20,0x78401f0f87c401e,0x383a1d0e880260e,0x51e8d43104ea7213,0x74401d0e8829820,0x801c0ea88743820,0x1343c0e070dc6e37,0x389a20a987aa420,0x381c1d0e874400e,0xdc6e0e0e880401d,0x741c1e0f87c3c0e,0x741c1d100381c1d,0x803a1d105503c1d,0x383a1d0e8801c1d,0x741c0e1b8386e0e,0x383a1d070383a0e,0x76a21dac55ead55,0x56ab24d070dc6e0e,0x743a0e0e8741c4d,0x1341c371b8383a1d,0x383a1d07136b95b,0x5743a1d070743a0e,0x383a1d0e8743b5e,0xdc1c0e0e8743a1d,0x741c1d070386e0e,0x740c0e0e8741c0e,0x6c0c1b030700c1d,0x4c0c1d0e082be06,0x18260f130184c3d,0x78381c03078381c,0x3c3a060e8742606,0x5200c1c034ec0c13,0x1aa21d0e0803806,0x181e0f0e874401d,0x78380f030f47a3d,0x3c38060f0703806,0x3c0c1d0e8740c0f,0xf40c0f030800c1d,0x181e060f0183c06,0x741e1d1003c0c1d,0x801e200e874401d,0x3c7a0f1e83c1e1d,0x741e0f0e83c3a0f,0x76c21cb00701e1d,0x701e3d1e83c3b51,0x3c3a1d07878381e,0xf47a0f0e8743a1d,0x741e1e0f87c3c0f,0x741e1d0e83c1e1d,0x741e1d0e8743a1d,0x3c7a0f1e83c1e1d,0x741e0f0e83c3a0f,0x78221e0f0781e1d,0x443e110d8443611,0x1343c1d08874fa1e,0x584c11130582611,0x7826110e0702213,0x4f03c136c878221f,0x1f49a1e0f0702211,0x59b4da0b078387d,0x70221e0f078381c,0x1f4224d6c87838d9,0x4422116d0442c11,0x58236208b642211,0x78fa1e08859b47d,0x45b27d3eb64224d,0x5ac6d90b0442c16,0x78221f0f045b364,0x5484006030180cd9,0x3900ce30e0184006,0x1838280f0703806,0x1500ce30e0700c1c,0x19c6061001aca06,0x180c28030780ce4,0x6c0c1c0306c0d66,0x39040e3031500ce3,0x803e28100783ce3,0x183a06b4072ce20,0x81c61d0e074401c,0x38dc8e37238dc67a,0x99c813030980c13,0xa1c63471871c6e3,0x38dc6542a38c381e,0x4c0c342a0700c13,0x6c3c1f0c0783c1e,0x1f03e180f0783618,0x4c241e0f074301d,0xa02612130604cea,0x603c2809848381c,0x703c1c0f04c241f,0x483c1c3e1f2a61e,0x70501e0f049d4ea,0x485028090603018,0x3a9d412b51f0f969,0xa0241e140a03c12,0x7824ea3e0482428,0x1f0247c0f8a0f81e,0x49d41275048247c,0xa0241277049da12,0x70380609078501f,0x1836060d8183806,0x740c1d100700d6b,0x184c16098189a20,0x183c1c0884c2c26,0x4dc01c030d0a813,0x8038060301a7a06,0x182c1c030800c4d,0x6038060e0440cef,0x1340c54033803018,0x19de060b0184006,0x1500ce0030440c11,0x782216778802c06,0x2c040e0089343c20,0x3802c110b05822e0,0x44a811700d02c1c,0xe0]) n128_cfg n128_l8 n128_len8 rfl (by decide +kernel)
def n128_d9_1 : List (List Nat) := [[w68,w83,w100,w108,w114,w118,w120],[w2,w68,w83,w100,w108,w114,w118],[w68,w73,w83,w100,w108,w114,w118],[w25,w68,w83,w100,w108,w114,w118],[w68,w76,w83,w100,w108,w114,w118],[w68,w83,w100,w108,w114,w117,w118],[w10,w68,w83,w100,w108,w114,w118],[w28,w68,w83,w100,w108,w114,w118],[w68,w83,w100,w108,w114,w118,w122],[w3,w68,w83,w100,w108,w114,w118],[w68,w83,w95,w100,w108,w114,w118],[w68,w83,w95,w100,w108,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_l9_1 : LevelN true n128_T 9 n128_d9_1 :=
  levelStep_fast (nl := 87) (nx := n128_x8) (hintWords 512 7 [0x183a20030180c06,0x342006068740c20,0x4c2613030a00c1c,0x4c260609818380d,0x400c0d030800c1d,0x342606140183c0d,0x34360db60180c0d,0x3420100686c0c1c,0x4c401d0e8803a1d,0x741a1d1004c1a0d,0x34200d0e8803a0d,0x34260d098341a10,0x34260d09834260d,0x785013068342613,0x343c280e034380d,0x4e01a130984c3813,0x3468340d8343634,0x743a1d068743a1d,0x34260d09834260d,0x7c1a1f140781a13,0x15068130e0343c28,0x743a1d0e874a834,0x1503c0d080401a1d,0x4c380d0984ca828,0x343a1d0e8742613,0x7850280f0342010,0x40200d098341a13,0x743a1d0e8743a0d,0x34200d098341a13,0x34260d098341a10,0x16696d098341a13,0x167c1cb7db80a1c,0x740a050e8769a05,0x5949af1783c1e21d,0x15e21d0ebc49b69,0x4de21b0d8143a1d,0x1342605133c04c05,0x780a1fb807c0a1e,0x143a1d0e81426f1,0x143a050e86c0a13,0x149a0578015e21b,0x143a0578bc40b71,0x743a050e815e2f1,0x740a1d0e816e772,0x3c5e0f1028740af1,0x3c43af10ebc5e2f0,0x183606788743af1,0x6c0d740306c0c1c,0x6c26060e86c0a1b,0x6c0c138086c0c26,0x183c110d8183e11,0x4e021b030743613,0x183a1d030180c06,0x1a0406808740c05,0x740d01035a80c11,0x6c0a1b0306c0a06,0x1822060d81a021d,0x18360680c040c11,0x7422050e8160301,0x740b01028743a05,0x406021180c082205,0x443a1180876021d,0x783c1c0f0782301,0x783c11088783811,0x40c2c1e0f2f57a4d,0x410221e0f0442d03,0x443e1e08c103c1e,0x1343c1d088757a1e,0x584c11130582611,0x7826110d86c2213,0x449a13820782375,0x4423030885822bd,0x41036110f0443c1b,0x5a06bd0b0446611,0x410224d0f2f43c11,0x442c1608c117abd,0x4609770b5da0816,0x180c0603410221e,0x42c3e060281ab61f,0x1850060881a1806,0x183606bc06c3e06,0x1a17790d8700c1b,0x42c0c05030140c28,0x443c1b088183606,0x42c361b0306c0c1b,0x161805858183606,0x140a1f14016f411,0x6c0c1b035f0377b,0x2d80b0b0e86c3a05,0x4e161185c302205,0x42c4c1b098183606,0x7c230b19c2c670b,0x42c66110f8a0221b,0x18661b0d818270b,0x70501c0887c5013,0x7c501e0f0443e11,0x426fa110eaf03a11,0x4c22268c8982213,0x3b822138486c3611,0x44221f098443e28,0x7c3cbc5e5703e1e,0xa0501184c663309,0x46e309140a21211,0x44231908c2422bc,0x4243c1b0886c221e,0x42632bc848445011,0x424221f142f2fc11,0x46131908c2578bc,0x4612ee84bb61309,0x700c1b034242228,0x6c36060f0183606,0x1436060e8143606,0x6c0c260b04c0c4d,0x4c0c1e0d8442616,0x18270a0d818661b,0x140c4d0f0180c06,0x440d1c030583c06,0x183c06850183c06,0x6c0c16030140c05,0x6c221b0306c2206,0x142c060d81a141e,0x1343c050f0440b1c,0x5822058e8161405,0xcc2c33850582216,0x4283c1119878230a,0x183a1d030180c06,0x342006068740c05,0x341a13030a00c11,0x6c1a1b06dfc0c06,0x340c05030143806,0x182206088342006,0x4c0c1b0684c2613,0x3420050684c2606,0x4c0a1d0e8143a11,0x6c1a1d028141a0d,0x34200d0e814360d,0x34260d098341a11,0x34260d09834260d,0x782213068342213,0x343e110d834360d,0x3438549c0343613,0x342613098cca81c,0x743a1d068743a1d,0x34260d09834260d,0x7c1a1f140781a13,0x6c66130d8343c28,0x743a1d0e874a81b,0x152c40d080401a1d,0x74260d0684ca828,0x3420100686c3a1b,0x3426130d8a03633,0x40200d0984c261b,0x743a1d0e8743a0d,0x34200d098341a13,0x4c1a130684c1a10,0x4c1a0d098370013,0x783c110f044221e,0x783a1c088783c1c,0x743a1d0e876ba1d,0x783c110b1289416,0x74281e088783c1e,0x4436110f044281d,0x7423720e86c2381,0x44224a08858221d,0x78237e08de8221e,0x743c1d088742214,0x444c260f0582611,0x742213098782c26,0x6083a1e0e84c221d,0x5826130e8503a11,0x743a1d0e8583a1d,0x74281d08e0c3c1d,0x5894160a044281d,0x583a140b1282214,0x443a1d0a044281d,0x7a921e9f850281d,0x76a81d0f0783c1e,0x503a1d0e8743b5e,0x503a1d0a050944a,0x76e61d0f617081e,0x50944a0a0743a1d,0x77061d0a0743a14,0x519c14256189414,0x74281d0a0770e1d,0x50281d0e850281d,0x140e8503a14]) n128_cfg n128_l8 n128_len8 rfl (by decide +kernel)
def n128_d9_2 : List (List Nat) := [[w11,w68,w83,w100,w108,w114,w118],[w11,w68,w83,w100,w108,w118],[w68,w83,w100,w114,w118,w124],[w4,w68,w83,w100,w114,w118],[w68,w83,w100,w108,w114,w118,w126],[w6,w68,w83,w100,w108,w114,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_l9_2 : LevelN true n128_T 9 n128_d9_2 :=
  levelStep_fast (nl := 87) (nx := n128_x8) (hintWords 512 7 [0x13438280e0783e28,0x6c501b2687c504d,0x4c2a1d0f0749a4d,0x742615131444c51,0x743a1d098543a1d,0x783e1e0f84c2a1d,0x543a1d0e8743a1d,0x7c504d0f054a251,0x743a15268783e28,0x1442a1d0e8743a15,0xa03e28268782a51,0x543a1d0a9343c1f,0x783a1d0a8743a15,0x543a1d0e8743b83,0x144a2150a8543a1d,0x742a15289442a15,0x743a150a8543a15,0x7c9a1f0a8543a1d,0x60c3a4d0f9343e4d,0x742a15289442a1d,0x743f4a0fd002a1d,0x1442a1d0e8743a1d,0x742a1d0e8542a51,0x54a2510a8743a1d,0x743a150a8743a15,0x542a150e8742a15,0xcc39410a8742a1d,0x743a1d0e8743a1c,0x4c26130e3b43963,0x743a130984c2613,0x4c66ed19dd83a1d,0x4c26130984c2613,0x4c3a1d0e8743a1d,0x4c26130984c2613,0x4c26130984c2613,0x4c26130984c2613,0x4c26130984c2613,0x4c26130984c2613,0x7468331a5082613,0xd2c81d0e8743a1d,0x7426130984c68ee,0xcddc33bb8743a1d,0x7427800984c2613,0x4c261d0e8743a1d,0x7c26130984c2613,0x743a1d0e9503e54,0x781a10080343a1d,0x3426540f8a0a81f,0x34380d0f950260d,0x743a1d0e870a81f,0x7c501e06840200d,0x4c1a0d098cc3c28,0x7c3e0d0d837101f,0x743a0d080401a1b,0x741a130e8743a1d,0x741a1d0e84c260d,0x34200d0e8743a0d,0x34260d098341a10,0x34260d09834260d,0x4c3c0d0984c2613,0x78260d0984c2613,0x150380d0e1503c0d,0x6c1a1b088781a1e,0x343a1d0e835dc11,0x4c1a13068743a1d,0x4c261109834260d,0x15022110f04c3c0d,0x343a1d0e8743a1d,0xa0a81e088342010,0x74260d0684c221e,0x342011068443a11,0x4c3c11088cc2211,0x342010068441a0d,0x4c221d0e8743a11,0x441a160684c1a0d,0x441a130684c1a0d,0x2613098781a13]) n128_cfg n128_l8 n128_len8 rfl (by decide +kernel)
def n128_d9 : List (List Nat) := (n128_d9_0 ++ (n128_d9_1 ++ n128_d9_2))
theorem n128_l9 : LevelN true n128_T 9 n128_d9 := (LevelN_append n128_l9_0 (LevelN_append n128_l9_1 n128_l9_2))
def n128_x9 := toC16 n128_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_len9 : 30 = n128_d9.length := by decide +kernel
def n128_d10_0 : List (List Nat) := [[w68,w83,w100,w108,w114,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_l10_0 : LevelN true n128_T 10 n128_d10_0 :=
  levelStep_fast (nl := 30) (nx := n128_x9) (hintWords 512 7 [0x766f369acd26732,0x4c4c2609ce6701d,0x4fe7c139ecf2773a,0x9827410e8768013,0x4e8b44a1d082626,0x4c4c1d0984e8f46,0x4c3b4ba50769348,0x9826260984c3a1d,0x4c274d09d302613,0x4e9f4e]) n128_cfg n128_l9 n128_len9 rfl (by decide +kernel)
def n128_d10 : List (List Nat) := n128_d10_0
theorem n128_l10 : LevelN true n128_T 10 n128_d10 := n128_l10_0
def n128_x10 := toC16 n128_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_len10 : 1 = n128_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_L : LowN true n128_R n128_T 11 :=
  lowSearch n128_B n128_l10 (by decide +kernel)


def raw : Nat := 7812703344750821248
def wit : Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 0]⟩, ⟨.and, [10, 8]⟩, ⟨.not, [11]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [16, 15]⟩, ⟨.or, [17, 14]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n128_T) (V := 13) (p0 := 8) (p1 := 28) (p2 := 29) (p3 := 31)
    (by decide +kernel) (by decide +kernel) n128_B n128_L h hlt

end PEqualNP.Outside.V_meta_127852__k13

theorem PEqualNP.Outside.V_meta_127852__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (7812703344750821248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (7812703344750821248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127852__k13.upper, PEqualNP.Outside.V_meta_127852__k13.lower⟩
