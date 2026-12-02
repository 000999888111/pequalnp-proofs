import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127894__k14

theorem engine_credit_bchase_V_meta_127349_k13_Apache2 : True := trivial

open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 128
def zero : Sig := 0
def one : Sig := BitVec.allOnes 128
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Fin 128) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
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
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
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
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,ite_eq_left h,ite_eq_left (this.mpr h)]
  · simp only [cost,ite_eq_right h,ite_eq_right (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev Row := Fin 128
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simp [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2
def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws
def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p
def W (a : Nat) : Sig := BitVec.ofNat 128 a
def full : Nat := 0xffffffffffffffffffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000
  | _ => 0xffffffffffffffff0000000000000000
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W
  rw [BitVec.getLsbD_ofNat]
  simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext
  intro r
  rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0
    exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1
    exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb
    rw [nbeq h0,nbeq h1,nbeq h2,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩
    simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin,h0,h1,h2]
theorem W_full : W full = one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^128) (hb : b < 2^128) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^128) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 128) && decide (e.2.2 < 128) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^128 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^128 := h.1
theorem BaseP.plain {T R} (h : BaseP T R) : plainWord (W T) = true := h.2.1
theorem BaseP.nodup {T R} (h : BaseP T R) : (rootsW R).Nodup := h.2.2.1
theorem BaseP.plainR {T R} (h : BaseP T R) : (rootsW R).all plainWord = true := h.2.2.2.1
theorem BaseP.ess {T R} (h : BaseP T R) : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := h.2.2.2.2.1
theorem BaseP.prop {T R} (h : BaseP T R) : proper (W T) := h.2.2.2.2.2
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [←hE] at hi
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]
      simpa using h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0
    simp [plainWord,this]
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi)
    simp [plainWord,this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh
        rw [hh,bit_zero,bit_zero] at hd
        exact hd rfl
      · intro hh
        rw [hh,bit_one,bit_one] at hd
        exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K+1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.nodup,rootsW,List.length_map] at this
  omega
def rowOf : List Nat → Nat → Nat → Nat
  | [],w,_ => w
  | v::vs,w,r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)
def sliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
theorem mkSlice {u R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk R T R' G d vs w = true) : SliceN u R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r
    change bit (f r) (W T) = bit r (W G)
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    exact observe_proper b'.prop
  · rw [obs]
    exact hL
def sliceChkN (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == !(G.testBit r))) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
theorem available_of_inv {S : Type} {bank : List (Wire S)} {a : Wire S} (h : Available true bank (inv a)) :
    Available true bank a := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨rfl,h⟩)
  · exact Or.inr (Or.inl (inv_inv' a ▸ inv_constant h))
  · rw [inv_inv'] at h
    exact Or.inl h
theorem mkSliceN {R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN true R' G L) (h : sliceChkN R T R' G d vs w = true) : SliceN true R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChkN,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
    funext r
    change bit (f r) (W T) = !(bit r (W G))
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    intro hc
    exact observe_proper b'.prop (inv_inv' (observe (W G)) ▸ inv_constant hc)
  · rw [obs]
    intro p bank hp ha
    exact hL p bank hp (available_of_inv ha)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || (bif u then P.any (fun x => Nat.beq x m || Nat.beq x (Nat.xor d m)) else P.any (Nat.beq m))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c::cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) :
    RF f (Nat.land v d) = RF f v := by
  funext r
  have h := dom r
  rw [bit_W] at h
  rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by
  funext r
  rw [rf_apply]
  exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by
  funext r
  exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) :
    RF f (Nat.xor d m) = inv (RF f m) := by
  funext r
  have h := dom r
  rw [bit_W] at h
  change RF f (Nat.xor d m) r = !(RF f m r)
  rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [←rf_land dom v]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]
        exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
        exact ⟨true,rfl⟩
    rw [cost,ite_eq_left c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  rw [←rf_land dom v]
  cases u
  · simp only [av,Bool.cond_false,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h]; exact hP x hx
  · simp only [av,Bool.cond_true,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h | h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [←Nat.eq_of_beq_eq_true h]; exact hP x hx
    · have e := hP x hx
      rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
      have e' := avail_inv rfl e
      rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p+1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧
      ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p+cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p+1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,?_⟩
        intro v hv
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]
          exact h3
    obtain ⟨next,h1,this⟩ := big
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1) = p+1+cs.length by omega]; exact o1,o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (u : Bool) (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av u d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) : CutV → Bool
  | (d, L, p, P) =>
    let kp := Nat.add k p
    Nat.blt kp (Nat.add L (Nat.add rest.length 3)) &&
    let sc := Nat.add L (Nat.add (Nat.add (sumc d rest) (cn d z)) (Nat.add (keepC d ka a) (keepC d kb b)))
    Nat.blt kp sc &&
    (bif av u d P z then true else Nat.blt (Nat.add kp 1) sc && av u d P a && av u d P b) &&
    keepB u d P ka a && keepB u d P kb b && rest.all (av u d P)
def same (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1) || Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b) && rest.all (same u p)
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 128 && Nat.blt p.2 128 && T.testBit p.1 && !(T.testBit p.2)
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig :=
  W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih =>
    rw [List.map_cons,mass_cons]
    exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC,kept]
  · rw [kept,ite_eq_left rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  rcases c with ⟨d,L,p,P⟩
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨_,⟨⟨⟨⟨hkp,hzb⟩,h2⟩,h3⟩,h1⟩⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' P ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < L + ((sumc d rest + cn d (nb o a b)) + (keepC d ka a + keepC d kb b)) := by
    cases hz : av u d P (nb o a b)
    · rw [hz,Bool.cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at hzb
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP hzb.1.2) (av_ok dom hP hzb.2)
      exact ⟨_,next,n1,n2,n3,hzb.1.1⟩
    · exact ⟨_,bank,hr,hP,av_ok dom hP hz,Nat.blt_eq.mp hkp⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
      intro v hv
      cases kb
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        exact av_ok dom r2 (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact av_ok dom r2 h3
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
          exact av_ok dom r2 (h1 x hx)
    cases ka
    · exact kb' v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact av_ok dom r2 h2
      · exact kb' v hv
  have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
  rw [kid_map,mass_cons] at bound
  have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
  have m2 := mass_keep dom kb b (rest.map (RF f))
  have m3 := sumc_ok dom rest
  have m4 := cn_ok dom (nb o a b)
  dsimp at *; omega
theorem kid_mem {rest : List Nat} {a b z : Nat} {ka kb : Bool} {v : Sig} (hv : v ∈ kidW rest a b z ka kb) :
    ∃ x, v = W x ∧ (x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨z,rfl,Or.inl rfl⟩
  have low : ∀ v ∈ kept kb (W b) (rest.map W), ∃ x, v = W x ∧ ((kb = true ∧ x = b) ∨ x ∈ rest) := by
    intro v hv
    cases kb
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
      exact ⟨x,e.symm,Or.inr hx⟩
    · rcases List.mem_cons.mp hv with e | hv
      · exact ⟨b,e,Or.inl ⟨rfl,rfl⟩⟩
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        exact ⟨x,e.symm,Or.inr hx⟩
  cases ka
  · obtain ⟨x,h1,h2⟩ := low v hv
    exact ⟨x,h1,Or.inr (Or.inr h2)⟩
  · rcases List.mem_cons.mp hv with e | hv
    · exact ⟨a,e,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨x,h1,h2⟩ := low v hv
      exact ⟨x,h1,Or.inr (Or.inr h2)⟩
theorem sep_sound {u T k rest a b o ka kb p} (hT : sepOK T p = true)
    (h : sepEval u rest a b (nb o a b) ka kb p = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨p1,p2⟩,t1⟩,t2⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have all : ∀ v ∈ kidW rest a b (nb o a b) ka kb, ∃ x, v = W x ∧ same u p x = true := by
    intro v hv
    obtain ⟨x,rfl,hx⟩ := kid_mem hv
    refine ⟨x,rfl,?_⟩
    rcases hx with rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩ | hx
    · exact h1
    · subst q; exact h2.resolve_left (by simp)
    · subst q; exact h3.resolve_left (by simp)
    · exact h4 x hx
  intro k' _ run
  cases u
  · obtain ⟨v,hv,hp,hn⟩ := mono_row_difference run rfl (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t2)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    rw [bit_W] at hp hn
    simp only [same,Bool.cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,Bool.cond_true,beq_iff_eq] using hx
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
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩
    exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩
    rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩
    exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d=0 ∨ d=1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n
    split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩
      rw [show v = z from e] at hv
      exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [←H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [←H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw,?_⟩
      by_cases h : d=0
      · rw [ite_eq_left h] at e2 ⊢
        exact e2
      · rw [ite_eq_right h] at e1 ⊢
        exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card=k+1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d=0 ∨ d=1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 128 && Nat.blt n 128 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
def findW (l : List Nat) (p n : Nat) : Nat := (l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n))).getD 0
def kwOK (T : Nat) (q : KwD) : Bool :=
  T.testBit q.1 && T.testBit q.2.2.2.1 && T.testBit q.2.2.2.2.2 && !(T.testBit q.2.1) && !(T.testBit q.2.2.1) && !(T.testBit q.2.2.2.2.1)
def kwList (l : List Nat) (q : KwD) : Bool :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
  (bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then !(Nat.testBit a q.1 && !(Nat.testBit a q.2.1))
   else only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 128) (hn : n < 128), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm,h1,h2⟩ := H.valid hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv
    exact hv
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^128) (q : KwD)
    (hT : kwOK T q = true) (h : kwList l q = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  simp only [kwList,Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨hp,hna,o1⟩ := only_own H h1 t1 t5
  obtain ⟨hpa,hn,o2⟩ := only_own H h2 t2 t4
  have own := H.rect o1 o2
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,Bool.cond_false] at h3
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h3
    obtain ⟨⟨h4,h5⟩,h6⟩ := h3
    obtain ⟨_,hnb,o3⟩ := only_own H h4 t1 t6
    obtain ⟨hpb,_,o4⟩ := only_own H h5 t3 t4
    have own' := H.rect o3 o4
    have ee := H.unique own own'
    have mem : ∀ {a : Nat}, W a ∈ (l.map W).toFinset → ∃ x ∈ l, W x = W a := by
      intro a ha
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact ⟨x,hx,e⟩
    have fw : ∀ p n, findW l p n < 2^128 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 128
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,Bool.cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs) :: (picks xs).map fun p => (p.1,x::p.2)
def pairs : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | x::xs => ((picks xs).map fun p => (x,p.1,p.2)) ++ (pairs xs).map fun p => (p.1,p.2.1,x::p.2.2)
theorem picks_ok {l : List Nat} {a : Nat} (h : a ∈ l) : ∃ p ∈ picks l, p.1 = a ∧ (a::p.2).Perm l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(a,xs),by simp [picks],rfl,List.Perm.refl _⟩
    · obtain ⟨p,hp,rfl,q⟩ := ih h
      refine ⟨(p.1,x::p.2),?_,rfl,?_⟩
      · simp only [picks,List.mem_cons,List.mem_map]
        exact Or.inr ⟨p,hp,rfl⟩
      · exact (List.Perm.swap x p.1 p.2).trans (q.cons x)
theorem pairs_ok {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ p ∈ pairs l, (p.1::p.2.1::p.2.2).Perm l ∧ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a)) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have first (c : Nat) (hc : c ∈ xs) : ∃ p ∈ pairs (x::xs), (p.1::p.2.1::p.2.2).Perm (x::xs) ∧ p.1 = x ∧ p.2.1 = c := by
      obtain ⟨p,hp,rfl,q⟩ := picks_ok hc
      refine ⟨(x,p.1,p.2),?_,q.cons x,rfl,rfl⟩
      simp only [pairs,List.mem_append,List.mem_map]
      exact Or.inl ⟨p,hp,rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨p,h1,h2,h3,h4⟩ := first b hb
        exact ⟨p,h1,h2,Or.inl ⟨h3,h4⟩⟩
    · rcases List.mem_cons.mp hb with e | hb
      · subst e
        obtain ⟨p,h1,h2,h3,h4⟩ := first a ha2
        exact ⟨p,h1,h2,Or.inr ⟨h3,h4⟩⟩
      · obtain ⟨p,hp,q,e⟩ := ih ha2 hb
        refine ⟨(p.1,p.2.1,x::p.2.2),?_,?_,e⟩
        · simp only [pairs,List.mem_append,List.mem_map]
          exact Or.inr ⟨p,hp,rfl⟩
        · exact ((List.Perm.swap x p.2.1 p.2.2).cons p.1).trans ((List.Perm.swap x p.1 _).trans (q.cons x))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def beqL : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => Nat.beq x y && beqL xs ys
  | _,_ => false
theorem beqL_ok {a b : List Nat} (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp [beqL] at h
  | cons x xs ih => cases b with
    | nil => simp [beqL] at h
    | cons y ys =>
      simp only [beqL,Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def ins (z : Nat) : List Nat → List Nat
  | [] => [z]
  | x::xs => bif Nat.ble z x then z::x::xs else x :: ins z xs
theorem mem_ins {z v : Nat} {l : List Nat} : v ∈ ins z l ↔ v = z ∨ v ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · simp only [Bool.cond_false,List.mem_cons,ih]
      tauto
    · simp
def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)
theorem kid_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v
  cases ka <;> cases kb <;> simp [kidN,kidW,kept,mem_ins] <;> aesop
def keeps : List (Bool × Bool) := [(true,true),(true,false),(false,true),(false,false)]
def bl (b : Bool) : Nat := bif b then 1 else 0
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[])
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2) c.2)
inductive RTree (α : Type)
  | empty
  | leaf (v : α)
  | node (l r : RTree α)
def RTree.get? {α : Type} : RTree α → Nat → Option α
  | .empty, _ => none
  | .leaf v, _ => some v
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get? (Nat.shiftRight i 1) else r.get? (Nat.shiftRight i 1)
def RTree.All {α : Type} (P : α → Prop) : RTree α → Prop
  | .empty => True
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
theorem RTree.get_all {α : Type} {P : α → Prop} {t : RTree α} (h : t.All P) {i : Nat} {v : α}
    (hg : t.get? i = some v) : P v := by
  induction t generalizing i with
  | empty => cases hg
  | leaf x => cases hg; exact h
  | node l r ihl ihr =>
    unfold RTree.get? at hg
    cases hb : Nat.beq (Nat.land i 1) 0
    · rw [hb, Bool.cond_false] at hg; exact ihr h.2 hg
    · rw [hb, Bool.cond_true] at hg; exact ihl h.1 hg
def RTree.allB {α : Type} (p : α → Bool) : RTree α → Bool
  | .empty => true
  | .leaf v => p v
  | .node l r => l.allB p && r.allB p
theorem RTree.allB_ok {α : Type} {p : α → Bool} {t : RTree α} (h : t.allB p = true) :
    t.All (fun v => p v = true) := by
  induction t with
  | empty => trivial
  | leaf v => exact h
  | node l r ihl ihr =>
    simp only [RTree.allB, Bool.and_eq_true] at h
    exact ⟨ihl h.1, ihr h.2⟩
def RTree.map {α β : Type} (f : α → β) : RTree α → RTree β
  | .empty => .empty
  | .leaf v => .leaf (f v)
  | .node l r => .node (l.map f) (r.map f)
theorem RTree.all_map {α β : Type} {f : α → β} {P : α → Prop} {Q : β → Prop} {t : RTree α}
    (ht : t.All P) (hf : ∀ x, P x → Q (f x)) : (t.map f).All Q := by
  induction t with
  | empty => trivial
  | leaf v => exact hf v ht
  | node l r ihl ihr => exact ⟨ihl ht.1, ihr ht.2⟩
inductive BTree (α : Type)
  | leaf (xs : List α)
  | node (l r : BTree α)
def BTree.get {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get (Nat.shiftRight i 1) else r.get (Nat.shiftRight i 1)
def h6Aux (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    let v := Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61) (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63
    h6Aux (Nat.land (Nat.xor (Nat.mul acc 3) v) 63) xs
def h6 (s : List Nat) : Nat := h6Aux 0 s
abbrev Tabs := Nat × Nat × RTree CutV × RTree (Nat × Nat) × RTree KwD
def Tabs.nc (t : Tabs) : Nat := t.1
def Tabs.ns (t : Tabs) : Nat := t.2.1
def Tabs.cuts (t : Tabs) : RTree CutV := t.2.2.1
def Tabs.seps (t : Tabs) : RTree (Nat × Nat) := t.2.2.2.1
def Tabs.kws (t : Tabs) : RTree KwD := t.2.2.2.2
abbrev StP := List Nat × List Nat
def hintOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.beq i 0 then
    let kid := kidN rest a b z ka kb
    (next.get (h6 kid)).any (fun p => beqL kid p.1)
  else bif Nat.blt (i - 1) t.ns then (match t.seps.get? (i - 1) with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt (i - 1 - t.ns) t.nc then (match t.cuts.get? (i - 1 - t.ns) with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else (match t.kws.get? (i - 1 - t.ns - t.nc) with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
def kidOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t p.2.2 hints p.1 p.2.1 z)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^128)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^128 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [asc,Nat.blt_eq] at h
      simpa using h
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨?_,i1⟩,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,?_⟩
  refine nd.map_on ?_
  intro x hx y hy e
  exact W_inj (h2 x hx) (h2 y hy) e
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : List Nat × List Nat) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  (pairs st.1).all (fun pr => pairOK u k next t st.1 pr st.2)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  t.cuts.All (CutP u R T) ∧ t.seps.All (fun q => sepOK T q = true) ∧ t.kws.All (fun q => kwOK T q = true)
theorem TabsP.c {u R T t} (h : TabsP u R T t) : t.cuts.All (CutP u R T) := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.All (fun q => sepOK T q = true) := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.All (fun q => kwOK T q = true) := h.2.2
theorem cutsGoodT {u R T} {Z : List SliceD} {C : RTree (Nat × List (Nat × Nat × Nat))}
    (hZ : ∀ s ∈ Z, SliceN u R T s)
    (hC : C.allB (fun c => Nat.blt c.1 Z.length) = true) : (C.map (mkCut u Z)).All (CutP u R T) := by
  refine RTree.all_map (RTree.allB_ok hC) ?_
  intro q hq
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using hq
  have hm : Z.getD q.1 (0,0,[]) ∈ Z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[])).1 (Z.getD q.1 (0,0,[])).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCut] using b1
def LevelNT (u : Bool) (T k : Nat) (D : BTree StP) : Prop :=
  ∀ b, ∀ p ∈ D.get b, Impossible u (W T) k ((p.1).map W).toFinset
theorem stStep {u R T E t k next st} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : LevelNT u T k next)
    (h : stOK u T t k next st = true) : Impossible u (W T) (k+1) (st.1.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOK,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ st.1.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x st.1 = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
    rw [hT] at this
    exact Bool.noConfusion this
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a ≠ c := fun h => hab (by rw [h])
  have inOps : ∀ {o : Nat}, allowed u o → o ∈ opsOf u := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · have : o = 0 ∨ o = 1 := by omega
        simpa [opsOf] using this
      · exact Bool.noConfusion h
    · have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases h with h | ⟨_,h⟩ <;> omega
      simpa [opsOf] using this
  have opk : ∀ {o : Nat}, allowed u o → opOK u o = true := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  have hx : pairOK u k next t st.1 p st.2 = true := List.all_eq_true.mp hz p hp
  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ st.1 ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
      rw [←perm.mem_iff]
      simp
    rcases hf with ((hf | hf) | hf) | hf
    · exfalso
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp hf
      apply fresh
      rw [←hW,←Nat.eq_of_beq_eq_true e]
      exact List.mem_map_of_mem hy
    · exfalso
      apply hprop.1
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      rfl
    · exfalso
      apply hprop.2
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      exact W_full
    have hk := List.all_eq_true.mp hf (ja,jb) (by cases ja <;> cases jb <;> simp [keeps])
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,ite_true,List.mem_cons,not_or]
          exact ndp.1
      refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
      intro hm
      apply fresh
      rw [←hW]
      have sub : W (nb o p.1 p.2.1) ∈ (p.1::p.2.1::p.2.2).map W := by
        rcases mem_kept hm with h | h
        · rw [h]; simp
        · rcases mem_kept h with h | h
          · rw [h]; simp
          · simp [h]
      exact (perm.map W).mem_iff.mp sub
    rcases hk with hk | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^128 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ st.1 := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [Bool.cond_true,Bool.cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h0 : Nat.beq i 0
      · rw [h0,Bool.cond_false] at hi
        cases h1 : Nat.blt (i - 1) t.ns
        · rw [h1,Bool.cond_false] at hi
          cases h2 : Nat.blt (i - 1 - t.ns) t.nc
          · rw [h2,Bool.cond_false] at hi
            cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some q =>
              rw [hg] at hi
              simp only [Bool.and_eq_true,Bool.not_eq_true'] at hi
              obtain ⟨⟨hu,hlen⟩,hkw⟩ := hi
              rw [←kid_fin]
              have sz := Nat.eq_of_beq_eq_true hlen
              have nd' : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).Nodup := by
                apply List.dedup_eq_self.mp
                apply (List.dedup_sublist _).eq_of_length
                have c1 : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).toFinset.card = (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).length := by
                  rw [kid_fin,List.toFinset_card_of_nodup nk]
                rw [List.card_toFinset] at c1
                rw [c1,List.length_map]
                have il : ∀ (z : Nat) (l : List Nat), (ins z l).length = l.length + 1 := by
                  intro z l
                  induction l with
                  | nil => rfl
                  | cons x xs ih =>
                    unfold ins
                    cases Nat.ble z x
                    · rw [Bool.cond_false,List.length_cons,ih,List.length_cons]
                    · rfl
                unfold kidN kidW
                cases ja <;> cases jb <;> simp [kept,il]
              subst hu
              exact kw_sound nd' sz sub q (RTree.get_all ht.k hg) hkw
          · rw [h2,Bool.cond_true] at hi
            cases hg : t.cuts.get? (i - 1 - t.ns) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some c =>
              rw [hg] at hi
              exact cut_sound (RTree.get_all ht.c hg) (opk ho4) nk hi
        · rw [h1,Bool.cond_true] at hi
          cases hg : t.seps.get? (i - 1) with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact sep_sound (RTree.get_all ht.s hg) hi
      · rw [h0,Bool.cond_true] at hi
        obtain ⟨q, hq, e⟩ := List.any_eq_true.mp hi
        rw [←kid_fin, beqL_ok e]
        exact hn _ q hq
  have rp : (((st.1.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (st.1.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((st.1.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (st.1.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (st.1.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r
def bad2 (f : Nat → Bool) : List Nat → Option (List Nat)
  | [] => some []
  | x :: xs =>
    match bad2 f xs with
    | none => none
    | some bs =>
      bif f x then some bs
      else match bs with
        | [] => some [x]
        | [y] => some [x, y]
        | _ => none
theorem bad2_ok {f : Nat → Bool} {l bs : List Nat} (h : bad2 f l = some bs) :
    ∀ x ∈ l, x ∉ bs → f x = true := by
  induction l generalizing bs with
  | nil => intro x hx; cases hx
  | cons a xs ih =>
    unfold bad2 at h
    cases hb : bad2 f xs with
    | none => rw [hb] at h; cases h
    | some bs' =>
      rw [hb] at h; dsimp at h
      cases hfa : f a
      · rw [hfa, Bool.cond_false] at h
        cases bs' with
        | nil =>
          injection h with h; subst h; intro x hx hnx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact False.elim (hnx (by simp))
          · exact ih hb x hx (by simp)
        | cons y ys =>
          cases ys with
          | nil =>
            injection h with h; subst h; intro x hx hnx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact False.elim (hnx (by simp))
            · exact ih hb x hx (fun hxy => hnx (by simp at hxy ⊢; right; exact hxy))
          | cons _ _ => cases h
      · rw [hfa, Bool.cond_true] at h
        injection h with h; subst h; intro x hx hnx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hfa
        · exact ih hb x hx hnx
def allIn2 (a b : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => (Nat.beq x a || Nat.beq x b) && allIn2 a b xs
theorem allIn2_ok {a b : Nat} {bs : List Nat} (h : allIn2 a b bs = true) :
    ∀ x ∈ bs, x = a ∨ x = b := by
  induction bs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [allIn2, Bool.and_eq_true, Bool.or_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
    · exact ih h.2 x hx
theorem not_mem1_ok {x : Nat} {l : List Nat} (h : !(mem1 x l) = true) : x ∉ l := by
  intro hm
  have : mem1 x l = true := List.any_eq_true.mpr ⟨x, hm, Nat.beq_refl x⟩
  rw [this] at h; exact Bool.noConfusion h
theorem sumc_perm {d : Nat} {l1 l2 : List Nat} (hp : l1.Perm l2) : sumc d l1 = sumc d l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [sumc, ih]
  | swap x y l => simp only [sumc, Nat.add_eq]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
def splitHints (t : Tabs) : List Nat → Bool × List (Nat × Nat) × List CutV × List KwD
  | [] => (false, [], [], [])
  | i :: hs =>
    let r := splitHints t hs
    bif Nat.beq i 0 then (true, r.2.1, r.2.2.1, r.2.2.2)
    else bif Nat.blt (i - 1) t.ns then
      match t.seps.get? (i - 1) with
      | some q => (r.1, q :: r.2.1, r.2.2.1, r.2.2.2)
      | none => r
    else bif Nat.blt (i - 1 - t.ns) t.nc then
      match t.cuts.get? (i - 1 - t.ns) with
      | some c => (r.1, r.2.1, c :: r.2.2.1, r.2.2.2)
      | none => r
    else
      match t.kws.get? (i - 1 - t.ns - t.nc) with
      | some q => (r.1, r.2.1, r.2.2.1, q :: r.2.2.2)
      | none => r
theorem splitHints_ok {t : Tabs} {hs : List Nat} :
    ((splitHints t hs).1 = true → ∃ i ∈ hs, Nat.beq i 0 = true) ∧
    (∀ q ∈ (splitHints t hs).2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = true ∧ t.seps.get? (i - 1) = some q) ∧
    (∀ c ∈ (splitHints t hs).2.2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = true ∧ t.cuts.get? (i - 1 - t.ns) = some c) ∧
    (∀ q ∈ (splitHints t hs).2.2.2, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = false ∧ t.kws.get? (i - 1 - t.ns - t.nc) = some q) := by
  induction hs with
  | nil => simp [splitHints]
  | cons i hs ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have lift0 : (splitHints t hs).1 = true → ∃ j ∈ i :: hs, Nat.beq j 0 = true :=
      fun h => let ⟨j, hj, e⟩ := h0 h; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift1 : ∀ q ∈ (splitHints t hs).2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = true ∧ t.seps.get? (j - 1) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h1 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift2 : ∀ c ∈ (splitHints t hs).2.2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = true ∧ t.cuts.get? (j - 1 - t.ns) = some c :=
      fun c hc => let ⟨j, hj, e⟩ := h2 c hc; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift3 : ∀ q ∈ (splitHints t hs).2.2.2, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = false ∧ t.kws.get? (j - 1 - t.ns - t.nc) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h3 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    unfold splitHints
    cases hi0 : Nat.beq i 0
    · simp only [Bool.cond_false]
      cases hi1 : Nat.blt (i - 1) t.ns
      · simp only [Bool.cond_false]
        cases hi2 : Nat.blt (i - 1 - t.ns) t.nc
        · simp only [Bool.cond_false]
          cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some q0 =>
            refine ⟨lift0, lift1, lift2, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift3 q hq
        · simp only [Bool.cond_true]
          cases hg : t.cuts.get? (i - 1 - t.ns) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some c0 =>
            refine ⟨lift0, lift1, fun c hc => ?_, lift3⟩
            rcases List.mem_cons.mp hc with rfl | hc
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift2 c hc
      · simp only [Bool.cond_true]
        cases hg : t.seps.get? (i - 1) with
        | none => exact ⟨lift0, lift1, lift2, lift3⟩
        | some q0 =>
          refine ⟨lift0, fun q hq => ?_, lift2, lift3⟩
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨i, List.mem_cons_self .., hi0, hi1, hg⟩
          · exact lift1 q hq
    · simp only [Bool.cond_true]
      exact ⟨fun _ => ⟨i, List.mem_cons_self .., hi0⟩, lift1, lift2, lift3⟩
abbrev SepS := (Nat × Nat) × List Nat
abbrev CutS := Nat × Nat × Nat × List Nat × List Nat × Nat
abbrev SepP := (Nat × Nat) × Bool × Bool
abbrev CutP0 := Nat × Nat × Nat × List Nat × Nat × Nat × Bool × Bool
def mkSepsS (u : Bool) (s : List Nat) (ss : List (Nat × Nat)) : List SepS :=
  ss.filterMap fun q => match bad2 (same u q) s with | some bs => some (q, bs) | none => none
def mkCutsS (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      bif Nat.blt (Nat.add k pr) (Nat.add L sLen1) then
        match bad2 (av u d P) s with | some bs => some (d, L, pr, P, bs, sumc d s) | none => none
      else none
def mkSepsP (a b : Nat) (sepsS : List SepS) : List SepP :=
  sepsS.filterMap fun q => bif allIn2 a b q.2 then some (q.1, !(mem1 a q.2), !(mem1 b q.2)) else none
def mkCutsP (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      bif allIn2 a b bs then some (d, Nat.add k pr, Nat.add L tot, P, cn d a, cn d b, !(mem1 a bs), !(mem1 b bs)) else none
def mkSepsZ (u : Bool) (z : Nat) (sepsP : List SepP) : List (Bool × Bool) :=
  sepsP.filterMap fun q => bif same u q.1 z then some q.2 else none
def mkCutsZ (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      let ltz := Nat.add lt (cn d z)
      bif Nat.blt kp ltz then
        let avz := av u d P z
        bif avz || (ava && avb) then some (kp, ltz, ca, cb, ava, avb, avz) else none
      else none
def pairOKF (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsP k a b cutsS
  (opsOf u).all fun o =>
    let z := nb o a b
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      let sepsZ := mkSepsZ u z sepsP
      sepsZ.any (fun q => q.1 && q.2) ||
        let remK := keeps.filter fun kk =>
          !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
            sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
        remK.isEmpty ||
          let cutsZ := mkCutsZ u z cutsP
          remK.all fun kk =>
            cutsZ.any (fun c => match c with
              | (kp, ltz, ca, cb, ava, avb, avz) =>
                (!kk.1 || ava) && (!kk.2 || avb) &&
                Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                  (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
            (un && (let kid := kidN rest a b z kk.1 kk.2; (next.get (h6 kid)).any (fun q => beqL kid q.1))) ||
            (!u && !kws.isEmpty && (let kid := kidN rest a b z kk.1 kk.2; Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid)))
def stOKF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKF u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsS u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem pairs_perm : ∀ (l : List Nat), ∀ q ∈ pairs l, (q.1 :: q.2.1 :: q.2.2).Perm l
  | [], _, hq => by cases hq
  | x :: xs, q, hq => by
    simp only [pairs, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨⟨y, r⟩, hy, rfl⟩ | ⟨⟨a, b, r⟩, hab, rfl⟩
    · have hp1 : ∀ (m : List Nat), ∀ pr ∈ picks m, (pr.1 :: pr.2).Perm m := by
        intro m; induction m with
        | nil => intro pr hpr; cases hpr
        | cons z zs ihz =>
          intro pr hpr; simp only [picks, List.mem_cons, List.mem_map] at hpr
          rcases hpr with rfl | ⟨⟨w, rw_⟩, hw, rfl⟩
          · exact List.Perm.refl _
          · exact (List.Perm.swap _ _ _).trans ((ihz _ hw).cons z)
      exact (hp1 xs _ hy).cons x
    · have h1 := (pairs_perm xs (a, b, r) hab).cons x
      exact ((List.Perm.swap x b r).cons a).trans ((List.Perm.swap x a (b :: r)).trans h1)
theorem stOKF_sound {u T t k next st} (h : stOKF u T t k next st = true) :
    stOK u T t k next st = true := by
  unfold stOKF at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨ha, hT⟩, hpairs⟩ := h
  unfold stOK; simp only [Bool.and_eq_true, ha, hT, true_and]
  obtain ⟨nd, _⟩ := asc_nodup ha
  obtain ⟨hsh0, hsh1, hsh2, hsh3⟩ := splitHints_ok (t := t) (hs := st.2)
  rw [List.all_eq_true]; intro p hp
  have hpf := List.all_eq_true.mp hpairs p hp
  have hperm : (p.1 :: p.2.1 :: p.2.2).Perm st.1 := pairs_perm st.1 p hp
  have hndp : (p.1 :: p.2.1 :: p.2.2).Nodup := hperm.nodup_iff.mpr nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hndp
  have hlen : p.2.2.length + 2 = st.1.length := by have := hperm.length_eq; simp at this; omega
  unfold pairOK; unfold pairOKF at hpf; rw [List.all_eq_true] at hpf ⊢
  intro o ho; have hfo := hpf o ho; simp only [Bool.or_eq_true] at hfo ⊢
  rcases hfo with ((hz | h0) | hf) | hrest
  · exact Or.inl (Or.inl (Or.inl hz))
  · exact Or.inl (Or.inl (Or.inr h0))
  · exact Or.inl (Or.inr hf)
  · right; rw [List.all_eq_true]; intro kk hkk; simp only [kidOK, Bool.or_eq_true]
    cases hbud : Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2)))
    · right
      let sepsZ := mkSepsZ u (nb o p.1 p.2.1) (mkSepsP p.1 p.2.1 (mkSepsS u st.1 (splitHints t st.2).2.1))
      have sep_hit : ∀ qr ∈ sepsZ, (!kk.1 || qr.1) && (!kk.2 || qr.2) = true →
          st.2.any (hintOK u k next t p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) kk.1 kk.2) = true := by
        intro qr hqr hqok
        simp only [sepsZ, mkSepsZ, mkSepsP, mkSepsS, List.mem_filterMap] at hqr
        obtain ⟨⟨q0, sa, sb⟩, ⟨⟨q1, bs⟩, ⟨q2, hq2, hbad⟩, hall⟩, hsz⟩ := hqr
        cases hbd : bad2 (same u q2) st.1 with
        | none => rw [hbd] at hbad; cases hbad
        | some bs' =>
          rw [hbd] at hbad; cases hbad
          cases ha2 : allIn2 p.1 p.2.1 bs with
          | false => rw [ha2, Bool.cond_false] at hall; cases hall
          | true =>
            rw [ha2, Bool.cond_true] at hall; cases hall
            cases hsz' : same u q1 (nb o p.1 p.2.1) with
            | false => rw [hsz', Bool.cond_false] at hsz; cases hsz
            | true =>
              rw [hsz', Bool.cond_true] at hsz; cases hsz
              obtain ⟨i, hi, hi0, hi1, hg⟩ := hsh1 q1 hq2
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_true, hg, sepEval, hsz', true_and, Bool.and_eq_true]
              simp only [Bool.and_eq_true] at hqok
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · cases hkk1 : kk.1
                · rfl
                · rw [hkk1] at hqok
                  have h1 : !(mem1 p.1 bs) = true := by simpa using hqok.1
                  simpa using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
              · cases hkk2 : kk.2
                · rfl
                · rw [hkk2] at hqok
                  have h2 : !(mem1 p.2.1 bs) = true := by simpa using hqok.2
                  simpa using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
              · rw [List.all_eq_true]; intro x hx
                apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                · exact hndp.1.2 hx
                · exact hndp.2.1 hx
      rcases hrest with hsepsAll | hrest
      · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hsepsAll
        simp only [Bool.and_eq_true] at hqok
        exact sep_hit qr hqr (by simp [hqok.1, hqok.2])
      · cases hseps1 : sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2))
        · have hmemRem : kk ∈ keeps.filter (fun kk =>
              !(Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2))) ||
                sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))) := by
            rw [List.mem_filter]; refine ⟨hkk, ?_⟩; simp only [hbud, Bool.false_or, hseps1, Bool.not_false]
          rcases hrest with hempty | hallRem
          · rw [List.isEmpty_iff] at hempty; rw [hempty] at hmemRem; cases hmemRem
          · have hkk_ok := List.all_eq_true.mp hallRem kk hmemRem
            simp only [Bool.or_eq_true] at hkk_ok
            rcases hkk_ok with (hcut | hnext) | hkw
            · obtain ⟨cz, hcz, hczok⟩ := List.any_eq_true.mp hcut
              simp only [mkCutsZ, mkCutsP, mkCutsS, List.mem_filterMap] at hcz
              obtain ⟨⟨d, kp, lt, P, ca, cb, ava, avb⟩, ⟨⟨d1, L, pr, P1, bs, tot⟩, ⟨⟨d2, L2, pr2, P2⟩, hc2, hbad⟩, hall⟩, hczm⟩ := hcz
              cases hlt0 : Nat.blt (Nat.add k pr2) (Nat.add L2 (Nat.add st.1.length 1)) with
              | false => rw [hlt0, Bool.cond_false] at hbad; cases hbad
              | true =>
                rw [hlt0, Bool.cond_true] at hbad
                cases hbd : bad2 (av u d2 P2) st.1 with
                | none => rw [hbd] at hbad; cases hbad
                | some bs' =>
                  rw [hbd] at hbad; cases hbad
                  cases ha2 : allIn2 p.1 p.2.1 bs with
                  | false => rw [ha2, Bool.cond_false] at hall; cases hall
                  | true =>
                    rw [ha2, Bool.cond_true] at hall; cases hall
                    cases hlt1 : Nat.blt (Nat.add k pr2) (Nat.add (Nat.add L2 (sumc d2 st.1)) (cn d2 (nb o p.1 p.2.1))) with
                    | false => rw [hlt1, Bool.cond_false] at hczm; cases hczm
                    | true =>
                      rw [hlt1, Bool.cond_true] at hczm
                      cases hav0 : av u d2 P2 (nb o p.1 p.2.1) || (!(mem1 p.1 bs) && !(mem1 p.2.1 bs)) with
                      | false => rw [hav0, Bool.cond_false] at hczm; cases hczm
                      | true =>
                        rw [hav0, Bool.cond_true] at hczm; cases hczm
                        obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh2 (d2, L2, pr2, P2) hc2
                        rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
                        simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_true, hg, cutEval, Bool.and_eq_true]
                        have hsum : sumc d2 st.1 = cn d2 p.1 + cn d2 p.2.1 + sumc d2 p.2.2 := by
                          rw [←sumc_perm hperm]; simp only [sumc, Nat.add_eq]; omega
                        have hrest_av : p.2.2.all (av u d2 P2) = true := by
                          rw [List.all_eq_true]; intro x hx
                          apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                          intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                          · exact hndp.1.2 hx
                          · exact hndp.2.1 hx
                        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.add_eq] at hczok hlt0
                        have hka : keepB u d2 P2 kk.1 p.1 = true := by
                          cases hkk1 : kk.1
                          · rfl
                          · rw [hkk1] at hczok
                            have h1 : !(mem1 p.1 bs) = true := by simpa using hczok.1.1
                            simpa [keepB] using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
                        have hkb : keepB u d2 P2 kk.2 p.2.1 = true := by
                          cases hkk2 : kk.2
                          · rfl
                          · rw [hkk2] at hczok
                            have h2 : !(mem1 p.2.1 bs) = true := by simpa using hczok.1.2
                            simpa [keepB] using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
                        have hsc : (bif av u d2 P2 (nb o p.1 p.2.1) then k + pr2 else k + pr2 + 1) <
                            L2 + ((sumc d2 p.2.2 + cn d2 (nb o p.1 p.2.1)) + (keepC d2 kk.1 p.1 + keepC d2 kk.2 p.2.1)) := by
                          have h1 := hczok.2
                          cases hkk1 : kk.1 <;> cases hkk2 : kk.2 <;> simp only [hkk1, hkk2, keepC, Bool.cond_true, Bool.cond_false] at h1 ⊢ <;> omega
                        refine ⟨?_, ⟨⟨⟨⟨?_, ?_⟩, hka⟩, hkb⟩, hrest_av⟩⟩
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]; omega
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]
                          cases havz : av u d2 P2 (nb o p.1 p.2.1) <;> simp only [havz, Bool.cond_true, Bool.cond_false] at hsc <;> omega
                        · cases havz : av u d2 P2 (nb o p.1 p.2.1)
                          · rw [havz, Bool.false_or, Bool.and_eq_true] at hav0
                            simp only [havz, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at hsc ⊢
                            exact ⟨⟨hsc, bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.1)⟩,
                              bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.2)⟩
                          · rfl
            · simp only [Bool.and_eq_true] at hnext
              obtain ⟨i, hi, hi0⟩ := hsh0 hnext.1
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_true]; exact hnext.2
            · simp only [Bool.and_eq_true] at hkw
              obtain ⟨q, hq, hqok⟩ := List.any_eq_true.mp hkw.2.2
              obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh3 q hq
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_false, hg, Bool.and_eq_true]
              exact ⟨⟨hkw.1.1, hkw.2.1⟩, hqok⟩
        · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hseps1
          exact sep_hit qr hqr hqok
    · exact Or.inl (by simpa [Nat.add_zero] using hbud)
def stK {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f m) (Nat.succ n)
theorem stK_eq {α : Type} (n : Nat) (f : Nat → α) : stK n f = f n := by
  cases n <;> rfl
def avF (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (P.any (Nat.beq m))
          (stK (Nat.xor d m) fun dm => P.any (fun x => Nat.beq x m || Nat.beq x dm)) u)
        true (Nat.beq m d))
      true (Nat.beq m 0)
theorem avF_eq (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : avF u d P v = av u d P v := by
  unfold avF av
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> cases u <;> simp [h0, hd]
def cnF (d v : Nat) : Nat :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq m d))
      1 (Nat.beq m 0)
theorem cnF_eq (d v : Nat) : cnF d v = cn d v := by
  unfold cnF cn
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> simp [h0, hd]
def btreeGetF {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => stK i fun i =>
    Bool.rec (motive := fun _ => List α)
      (btreeGetF r (Nat.shiftRight i 1))
      (btreeGetF l (Nat.shiftRight i 1))
      (Nat.beq (Nat.land i 1) 0)
theorem btreeGetF_eq {α : Type} (t : BTree α) (i : Nat) : btreeGetF t i = t.get i := by
  induction t generalizing i with
  | leaf xs => rfl
  | node l r ihl ihr =>
    unfold btreeGetF BTree.get
    rw [stK_eq]
    cases Nat.beq (Nat.land i 1) 0 <;> simp [ihl, ihr]
def h6AuxF (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    stK (Nat.land (Nat.xor (Nat.mul acc 3)
      (Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61)
        (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63)) 63) fun acc' =>
      h6AuxF acc' xs
theorem h6AuxF_eq (acc : Nat) (l : List Nat) : h6AuxF acc l = h6Aux acc l := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    unfold h6AuxF h6Aux
    rw [stK_eq]
    exact ih _
def sumcF (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cnF d v) (sumcF d l)
theorem sumcF_eq (d : Nat) (l : List Nat) : sumcF d l = sumc d l := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [sumcF, sumc, cnF_eq, ih]
def mkCutsSF (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      Bool.rec (motive := fun _ => Option CutS) none
        (match bad2 (avF u d P) s with | some bs => some (d, L, pr, P, bs, sumcF d s) | none => none)
        (Nat.blt (Nat.add k pr) (Nat.add L sLen1))
theorem mkCutsSF_eq (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) :
    mkCutsSF u k s cs = mkCutsS u k s cs := by
  unfold mkCutsSF mkCutsS
  dsimp only
  congr 1; funext c
  rcases c with ⟨d, L, pr, P⟩
  have hav : avF u d P = av u d P := funext (avF_eq u d P)
  cases h : Nat.blt (Nat.add k pr) (Nat.add L (Nat.add s.length 1)) <;> simp [h, hav, sumcF_eq]
def mkCutsPF (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      Bool.rec (motive := fun _ => Option CutP0) none
        (some (d, Nat.add k pr, Nat.add L tot, P, cnF d a, cnF d b, !(mem1 a bs), !(mem1 b bs)))
        (allIn2 a b bs)
theorem mkCutsPF_eq (k a b : Nat) (cutsS : List CutS) :
    mkCutsPF k a b cutsS = mkCutsP k a b cutsS := by
  unfold mkCutsPF mkCutsP
  congr 1; funext c
  rcases c with ⟨d, L, pr, P, bs, tot⟩
  cases h : allIn2 a b bs <;> simp [h, cnF_eq]
def mkCutsZF (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      stK (Nat.add lt (cnF d z)) fun ltz =>
        Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
          (let avz := avF u d P z
           Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
             (some (kp, ltz, ca, cb, ava, avb, avz)) (avz || (ava && avb)))
          (Nat.blt kp ltz)
theorem mkCutsZF_eq (u : Bool) (z : Nat) (cutsP : List CutP0) :
    mkCutsZF u z cutsP = mkCutsZ u z cutsP := by
  unfold mkCutsZF mkCutsZ
  congr 1; funext c
  rcases c with ⟨d, kp, lt, P, ca, cb, ava, avb⟩
  dsimp only
  simp only [stK_eq, cnF_eq, avF_eq]
  cases Nat.blt kp (Nat.add lt (cn d z))
  · rfl
  · cases av u d P z <;> cases ava <;> cases avb <;> rfl
def pairOKK (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsPF k a b cutsS
  (opsOf u).all fun o =>
    stK (nb o a b) fun z =>
      mem1 z s || Nat.beq z 0 || Nat.beq z full ||
        let sepsZ := mkSepsZ u z sepsP
        sepsZ.any (fun q => q.1 && q.2) ||
          let remK := keeps.filter fun kk =>
            !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
              sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
          remK.isEmpty ||
            let cutsZ := mkCutsZF u z cutsP
            remK.all fun kk =>
              cutsZ.any (fun c => match c with
                | (kp, ltz, ca, cb, ava, avb, avz) =>
                  (!kk.1 || ava) && (!kk.2 || avb) &&
                  Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                    (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
              (let kid := kidN rest a b z kk.1 kk.2
               (un && stK (h6AuxF 0 kid) fun hk => (btreeGetF next hk).any (fun q => beqL kid q.1)) ||
               (!u && !kws.isEmpty && (Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid))))
theorem pairOKK_eq (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) :
    pairOKK u k next un sepsS cutsS kws s p = pairOKF u k next un sepsS cutsS kws s p := by
  unfold pairOKK pairOKF
  dsimp only
  simp only [mkCutsPF_eq]
  congr 1; funext o
  simp only [stK_eq, mkCutsZF_eq, h6AuxF_eq, btreeGetF_eq, h6, Bool.or_assoc]
def stOKK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKK u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsSF u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem stOKK_eq (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) :
    stOKK u T t k next st = stOKF u T t k next st := by
  unfold stOKK stOKF
  simp only [mkCutsSF_eq]
  congr 1; congr 1; funext p
  exact pairOKK_eq ..
def stOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (p : StP) : Bool :=
  stOKK u T t k next p
def levelOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (D : List StP) : Bool :=
  D.all (stOKP u T t k next)
theorem levelLeaf {u R T E t k next xs} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (h : levelOKP u T t k next xs = true) :
    LevelNT u T (k+1) (.leaf xs) := by
  intro _ p hp
  exact stStep hB ht hI (stOKF_sound (stOKK_eq u T t k next p ▸ List.all_eq_true.mp h p hp))
theorem levelEmpty {u T k} : LevelNT u T k (.leaf []) := by
  intro _ _ hp; cases hp
theorem levelNode {u T k l r} (hl : LevelNT u T k l) (hr : LevelNT u T k r) :
    LevelNT u T k (.node l r) := by
  intro b p hp
  unfold BTree.get at hp
  cases hb : Nat.beq (Nat.land b 1) 0
  · rw [hb, Bool.cond_false] at hp; exact hr _ p hp
  · rw [hb, Bool.cond_true] at hp; exact hl _ p hp
theorem lowSearchT {u R T E K D} (hB : baseOK T R E = true) (hI : LevelNT u T K D)
    (b : Nat) (h : (D.get b).any (fun p => beqL (R.map xN) (p.1)) = true) : LowN u R T (K+1) := by
  apply lowOf hB
  obtain ⟨q, hq, e⟩ := List.any_eq_true.mp h
  have := hI b q hq
  rw [←beqL_ok e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def wiresLe (r s : Row) (w : List Sig) : Prop :=
  ∀ i, bit r (w.getD i zero) = true → bit s (w.getD i zero) = true
theorem mono_step {r s : Row} {w : List Sig} {g : Gate}
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (w ++ [gv w g]) := by
  have hv : bit r (gv w g) = true → bit s (gv w g) = true := by
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · clear hnot
      induction l with
      | nil => simp [gv, bit_one]
      | cons a l ih =>
        change bit r (prime false _ _) = true → bit s (prime false _ _) = true
        simp only [bit_prime, Bool.false_eq_true, ite_false, Bool.and_eq_true]
        exact fun ⟨h1, h2⟩ => ⟨hle a h1, ih h2⟩
    · clear hnot
      induction l with
      | nil => simp [gv, bit_zero]
      | cons a l ih =>
        change bit r (prime true _ _) = true → bit s (prime true _ _) = true
        simp only [bit_prime, ite_true, Bool.or_eq_true]
        exact fun h => h.elim (fun h1 => Or.inl (hle a h1)) (fun h2 => Or.inr (ih h2))
    · simp [isNot] at hnot
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hv
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem mono_exec {r s : Row} (gs : List Gate) (w : List Sig)
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : ∀ g ∈ gs, isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (execute gs w) := by
  induction gs generalizing w with
  | nil => exact hle
  | cons g gs ih =>
    exact ih (w ++ [gv w g])
      (fun a ha => hleg a (by simp [ha]))
      (fun a ha => hnot a (by simp [ha]))
      (mono_step (hleg g (by simp)) (hnot g (by simp)) hle)
theorem execute_append (gs1 gs2 : List Gate) (w : List Sig) :
    execute (gs1 ++ gs2) w = execute gs2 (execute gs1 w) :=
  List.foldl_append ..
theorem split_one_not (gs : List Gate) (h1 : gs.countP isNot = 1) :
    ∃ gs1 g gs2, gs = gs1 ++ g :: gs2 ∧ isNot g = true ∧
      (∀ x ∈ gs1, isNot x = false) ∧ (∀ x ∈ gs2, isNot x = false) := by
  induction gs with
  | nil => simp at h1
  | cons x xs ih =>
    rw [List.countP_cons] at h1
    cases hx : isNot x
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
      obtain ⟨gs1, g, gs2, rfl, hg, h1', h2'⟩ := ih h1
      exact ⟨x :: gs1, g, gs2, rfl, hg, fun a ha => by rcases List.mem_cons.mp ha with rfl | ha; exact hx; exact h1' a ha, h2'⟩
    · simp only [hx, ↓reduceIte] at h1
      have h0 : xs.countP isNot = 0 := by omega
      have hall : ∀ y ∈ xs, isNot y = false := by
        intro y hy
        cases hy' : isNot y
        · rfl
        · have : 0 < xs.countP isNot := List.countP_pos_iff.mpr ⟨y, hy, hy'⟩
          omega
      exact ⟨[], x, xs, rfl, hx, by simp, hall⟩
theorem wiresLe_append_not {r s : Row} {w : List Sig} {h : Sig}
    (hle : wiresLe r s w) (hn : bit r (neg h) = true → bit s (neg h) = true) :
    wiresLe r s (w ++ [neg h]) := by
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hn
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem one_not_collapse {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (h1 : gs.countP isNot = 1)
    (h0r : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w0)
    (hr1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w0)
    (hT0 : bit ⟨0, by omega⟩ T = true) (hT1 : bit ⟨127, by omega⟩ T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    ∃ gs1, gs1.length < gs.length ∧
      (∀ g ∈ gs1, g ∈ gs) ∧
      (∀ g ∈ gs1, isNot g = false) ∧
      (∃ i, (execute gs1 w0).getD i zero = neg T) := by
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hw2 : execute (gs1 ++ g :: gs2) w0 = execute gs2 (w1 ++ [neg h]) := by
    rw [execute_append]
    change execute gs2 (w1 ++ [gv w1 g]) = _
    rw [hgv]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := hw2 ▸ hout
  have h0w1 : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (h0r r)
  have hrw1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (hr1 r)
  have h_eq : h = neg T := by
    have h01_ne : bit ⟨0, by omega⟩ h ≠ bit ⟨127, by omega⟩ h := by
      intro heq
      have hle_all : wiresLe ⟨0, by omega⟩ ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 ⟨127, by omega⟩) (by rw [bit_neg, bit_neg, heq]; exact id)
      have hfinal := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_all outIdx
      rw [hout2, hT0, hT1] at hfinal
      exact Bool.noConfusion (hfinal rfl)
    have hle_h : bit ⟨0, by omega⟩ h = true → bit ⟨127, by omega⟩ h = true := by
      cases hi : g.inputs with
      | nil => simp [h, hi, bit_zero]
      | cons idx _ =>
        simp only [h, hi, List.map_cons, List.headD_cons]
        exact h0w1 ⟨127, by omega⟩ idx
    have hh0 : bit ⟨0, by omega⟩ h = false := by
      cases hb : bit ⟨0, by omega⟩ h
      · rfl
      · exact False.elim (h01_ne (hb.trans (hle_h hb).symm))
    have hh1 : bit ⟨127, by omega⟩ h = true := by
      cases hb : bit ⟨127, by omega⟩ h
      · exact False.elim (h01_ne (hh0.trans hb.symm))
      · rfl
    apply bit_ext
    intro r
    rw [bit_neg]
    cases hbr : bit r h
    · have hle_r : wiresLe ⟨0, by omega⟩ r (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 r) (by rw [bit_neg, bit_neg, hh0, hbr]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT0] at hfin
      rw [hfin rfl]; rfl
    · have hle_r : wiresLe r ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (hrw1 r) (by rw [bit_neg, bit_neg, hbr, hh1]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT1] at hfin
      cases htr : bit r T
      · rfl
      · exact Bool.noConfusion (hfin htr)
  refine ⟨gs1, by simp, fun x hx => by simp [hx], h1not, ?_⟩
  cases hi : g.inputs with
  | nil =>
    have : h = zero := by simp [h, hi]
    rw [this] at h_eq
    have := congrArg (bit ⟨127, by omega⟩) h_eq
    rw [bit_zero, bit_neg, hT1] at this
    exact Bool.noConfusion this
  | cons idx _ =>
    refine ⟨idx, ?_⟩
    simpa [h, hi, w1] using h_eq


theorem wiresLe_of_all {r s : Row} {w0 : List Sig}
    (h : w0.all (fun w => !bit r w || bit s w) = true) : wiresLe r s w0 := by
  intro i hi
  simp only [List.getD_eq_getElem?_getD] at hi ⊢
  by_cases hlt : i < w0.length
  · rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hi ⊢
    have hm := List.all_eq_true.mp h w0[i] (List.getElem_mem hlt)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hm
    rcases hm with h0 | h1
    · rw [hi] at h0; exact Bool.noConfusion h0
    · exact h1
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none, bit_zero] at hi
    exact Bool.noConfusion hi

theorem one_drop_implies_one_not {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    1 ≤ gs.countP isNot := by
  by_contra hlt
  have h0 : gs.countP isNot = 0 := by omega
  have hno : ∀ g ∈ gs, isNot g = false := fun g hg =>
    Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
  have hfin := mono_exec gs w0 hleg hno hle01 outIdx
  rw [hout, hT0, hT1] at hfin
  exact Bool.noConfusion (hfin rfl)

theorem two_drops_implies_two_nots {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 r2 r3 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0) (hle12 : wiresLe r1 r2 w0) (hle23 : wiresLe r2 r3 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hT2 : bit r2 T = true) (hT3 : bit r3 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    2 ≤ gs.countP isNot := by
  have hge1 := one_drop_implies_one_not hleg hle01 hT0 hT1 hout
  by_contra hlt
  have h1 : gs.countP isNot = 1 := by omega
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := by
    rw [execute_append] at hout
    change (execute gs2 (w1 ++ [gv w1 g])).getD outIdx zero = T at hout
    rwa [hgv] at hout
  have hw01 : wiresLe r0 r1 w1 := mono_exec gs1 w0 hleg1 h1not hle01
  have hw12 : wiresLe r1 r2 w1 := mono_exec gs1 w0 hleg1 h1not hle12
  have hw23 : wiresLe r2 r3 w1 := mono_exec gs1 w0 hleg1 h1not hle23
  have hh_mono : ∀ {a b : Row}, wiresLe a b w1 → bit a h = true → bit b h = true := by
    intro a b hab
    cases hi : g.inputs with
    | nil => simp [h, hi, bit_zero]
    | cons idx _ => simp only [h, hi, List.map_cons, List.headD_cons]; exact hab idx
  cases hb1 : bit r1 h
  · have hb0 : bit r0 h = false := by
      cases h0 : bit r0 h
      · rfl
      · have := hh_mono hw01 h0; rw [hb1] at this; exact Bool.noConfusion this
    have hle_neg : wiresLe r0 r1 (w1 ++ [neg h]) :=
      wiresLe_append_not hw01 (by rw [bit_neg, bit_neg, hb0, hb1]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT0, hT1] at hfin; exact Bool.noConfusion (hfin rfl)
  · have hb2 : bit r2 h = true := hh_mono hw12 hb1
    have hb3 : bit r3 h = true := hh_mono hw23 hb2
    have hle_neg : wiresLe r2 r3 (w1 ++ [neg h]) :=
      wiresLe_append_not hw23 (by rw [bit_neg, bit_neg, hb2, hb3]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT2, hT3] at hfin; exact Bool.noConfusion (hfin rfl)

namespace LB
abbrev RE {α : Type} : RTree α := RTree.empty
abbrev RL {α : Type} := @RTree.leaf α
abbrev RN {α : Type} := @RTree.node α
abbrev BL {α : Type} := @BTree.leaf α
abbrev BN {α : Type} := @BTree.node α
abbrev LL {u R T E t k next xs} := @levelLeaf u R T E t k next xs
abbrev LN {u T k l r} := @levelNode u T k l r
abbrev K := levelOKP
def w0:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w1:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w2:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w3:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w4:=0x30303030303030303030303030303030
def w5:=0x44444444444444444444444444444444
def w6:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w7:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w8:=0xcccccccccccccccccccccccccccccccc
def w9:=0x22222222222222222222222222222222
def w10:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w11:=0x77227722772277227722772277227722
def w12:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w13:=0x55005500550055005500550055005500
def w14:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w15:=0x88888888888888888888888888888888
def w16:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w17:=0xa8a0a8a0a8a0a8a0a8a0a8a0a8a0a8a0
def w18:=0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w19:=0xfca8fca8fca8fca8fca8fca8fca8fca8
def w20:=0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
def w21:=0x54505450545054505450545054505450
def w22:=0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w23:=0xddd0ddd0ddd0ddd0ddd0ddd0ddd0ddd0
def w24:=0xf000f000f000f000f000f000f000f0
def w25:=0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
def w26:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w27:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w28:=0xff0aff0aff0aff0aff0aff0aff0aff0a
def w29:=0x33003300330033003300330033003300
def w30:=0x3b0a3b0a3b0a3b0a3b0a3b0a3b0a3b0a
def w31:=0x44f444f444f444f444f444f444f444f4
def w32:=0xce0ace0ace0ace0ace0ace0ace0ace0a
def w33:=0xeca0eca0eca0eca0eca0eca0eca0eca0
def w34:=0xace0ace0ace0ace0ace0ace0ace0ace
def w35:=0xf5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0
def w36:=0x75307530753075307530753075307530
def w37:=0xccfcccfcccfcccfcccfcccfcccfcccfc
def w38:=0xa0eca0eca0eca0eca0eca0eca0eca0ec
def w39:=0xcf8acf8acf8acf8acf8acf8acf8acf8a
def w40:=0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def w41:=0x33303330333033303330333033303330
def w42:=0xff30ff30ff30ff30ff30ff30ff30ff30
def w43:=0x54fc54fc54fc54fc54fc54fc54fc54fc
def w44:=0xa8fca8fca8fca8fca8fca8fca8fca8fc
def w45:=0xf020f020f020f020f020f020f020f020
def w46:=0xff22ff22ff22ff22ff22ff22ff22ff22
def w47:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w48:=0xcececececececececececececececece
def w49:=0xf020f020f020f020f020f020f020f02
def w50:=0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w51:=0xcc80cc80cc80cc80cc80cc80cc80cc80
def w52:=0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w53:=0x77707770777077707770777077707770
def w54:=0x88f888f888f888f888f888f888f888f8
def w55:=0xba30ba30ba30ba30ba30ba30ba30ba30
def w56:=0xf3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0
def w57:=0xb3a0b3a0b3a0b3a0b3a0b3a0b3a0b3a0
def w58:=0xee0eee0eee0eee0eee0eee0eee0eee0e
def w59:=0xeee0eee0eee0eee0eee0eee0eee0eee0
def w60:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w61:=0xbbb0bbb0bbb0bbb0bbb0bbb0bbb0bbb0
def w62:=0x33203320332033203320332033203320
def w63:=0x33223322332233223322332233223322
def w64:=0xf3f2f3f2f3f2f3f2f3f2f3f2f3f2f3f2
def w65:=0x3f2a3f2a3f2a3f2a3f2a3f2a3f2a3f2a
def w66:=0x5f4c5f4c5f4c5f4c5f4c5f4c5f4c5f4c
def w67:=0x74747474747474747474747474747474
def w68:=0xcfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0
def w69:=0xfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0c
def w70:=0xdc00dc00dc00dc00dc00dc00dc00dc
def w71:=0xeee0eee0eee0eee0eee0eee0eee0eee
def w72:=0xf000f000f000f000f000f000f000f000
def w73:=0xff44ff44ff44ff44ff44ff44ff44ff44
def w74:=0x44ee44ee44ee44ee44ee44ee44ee44ee
def w75:=0xe0eee0eee0eee0eee0eee0eee0eee0ee
def w76:=0xfac8fac8fac8fac8fac8fac8fac8fac8
def w77:=0xfa00fa00fa00fa00fa00fa00fa00fa
def w78:=0xf000f000f000f000f000f000f000f00
def w79:=0x2f222f222f222f222f222f222f222f22
def w80:=0x32323232323232323232323232323232
def w81:=0x50dc50dc50dc50dc50dc50dc50dc50dc
def w82:=0xdc00dc00dc00dc00dc00dc00dc00dc00
def w83:=0xff88ff88ff88ff88ff88ff88ff88ff88
def w84:=0x30ba30ba30ba30ba30ba30ba30ba30ba
def w85:=0xcfcccfcccfcccfcccfcccfcccfcccfcc
def w86:=0x4f444f444f444f444f444f444f444f44
def w87:=0x8f888f888f888f888f888f888f888f88
def w88:=0xcae0cae0cae0cae0cae0cae0cae0cae
def w89:=0x73507350735073507350735073507350
def w90:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w91:=0xff0cff0cff0cff0cff0cff0cff0cff0c
def w92:=0xae0cae0cae0cae0cae0cae0cae0cae0c
def w93:=0xeecceecceecceecceecceecceecceecc
def w94:=0x32fa32fa32fa32fa32fa32fa32fa32fa
def w95:=0x50505050505050505050505050505050
def w96:=0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
def w97:=0xdc50dc50dc50dc50dc50dc50dc50dc50
def w98:=0xf3a2f3a2f3a2f3a2f3a2f3a2f3a2f3a2
def w99:=0xf5c4f5c4f5c4f5c4f5c4f5c4f5c4f5c4
def w100:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w101:=0xaf8caf8caf8caf8caf8caf8caf8caf8c
def w102:=0xc8fac8fac8fac8fac8fac8fac8fac8fa
def w103:=0xd5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0
def w104:=0xfa32fa32fa32fa32fa32fa32fa32fa32
def w105:=0xfc54fc54fc54fc54fc54fc54fc54fc54
def w106:=0xddccddccddccddccddccddccddccddcc
def w107:=0x22f222f222f222f222f222f222f222f2
def w108:=0x5d0c5d0c5d0c5d0c5d0c5d0c5d0c5d0c
def w109:=0xfcccfcccfcccfcccfcccfcccfcccfccc
def w110:=0xaaf0aaf0aaf0aaf0aaf0aaf0aaf0aaf0
def w111:=0xc0eac0eac0eac0eac0eac0eac0eac0ea
def w112:=0xeac0eac0eac0eac0eac0eac0eac0eac0
def w113:=0xf222f222f222f222f222f222f222f222
def w114:=0xf444f444f444f444f444f444f444f444
def w115:=0xf888f888f888f888f888f888f888f888
def w116:=0xc0d0c0d0c0d0c0d0c0d0c0d0c0d0c0d0
def w117:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w118:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def w119:=0xffccffccffccffccffccffccffccffcc
def w120:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w121:=0x54545454545454545454545454545454
def w122:=0xecececececececececececececececec
def w123:=0xfc00fc00fc00fc00fc00fc00fc00fc00
def w124:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def w125:=0x55505550555055505550555055505550
def w126:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def w127:=0xfffcfffcfffcfffcfffcfffcfffcfffc
def w128:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w129:=0xaa22aa22aa22aa22aa22aa22aa22aa22
def w130:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
def w131:=0xcc88cc88cc88cc88cc88cc88cc88cc88
def w132:=0xaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
def w133:=0xfafafafafafafafafafafafafafafafa
def w134:=0xcceecceecceecceecceecceecceeccee
def w135:=0xee00ee00ee00ee00ee00ee00ee00ee
def w136:=0x88aa88aa88aa88aa88aa88aa88aa88aa
def w137:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w138:=0xf0faf0faf0faf0faf0faf0faf0faf0fa
def w139:=0x30f030f030f030f030f030f030f030f0
def w140:=0xff50ff50ff50ff50ff50ff50ff50ff50
def w141:=0xbbaabbaabbaabbaabbaabbaabbaabbaa
def w142:=0xaa88aa88aa88aa88aa88aa88aa88aa88
def w143:=0xdd00dd00dd00dd00dd00dd00dd00dd00
def w144:=0x5f005f005f005f005f005f005f005f00
def w145:=0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w146:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w147:=0x55445544554455445544554455445544
def w148:=0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c
def w149:=0xfcf8fcf8fcf8fcf8fcf8fcf8fcf8fcf8
def w150:=0xff32ff32ff32ff32ff32ff32ff32ff32
def w151:=0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
def w152:=0xae00ae00ae00ae00ae00ae00ae00ae
def w153:=0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w154:=0xc000c000c000c000c000c000c000c
def w155:=0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def w156:=0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w157:=0x4f0a4f0a4f0a4f0a4f0a4f0a4f0a4f0a
def w158:=0x4040404040404040404040404040404
def w159:=0xf300f300f300f300f300f300f300f300
def w160:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w161:=0xcc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c
def w162:=0xbabababababababababababababababa
def w163:=0xfa00fa00fa00fa00fa00fa00fa00fa00
def w164:=0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w165:=0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c
def w166:=0x5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a
def w167:=0x66666666666666666666666666666666
def w168:=0x70707070707070707070707070707070
def w169:=0xbcbcbcbcbcbcbcbcbcbcbcbcbcbcbcbc
def w170:=0xdadadadadadadadadadadadadadadada
def w171:=0xe6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6
def w172:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w173:=0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a
def w174:=0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0
def w175:=0x20202020202020202020202020202020
def w176:=0x40404040404040404040404040404040
def w177:=0x8080808080808080808080808080808
def w178:=0x2020202020202020202020202020202
def w179:=0xfefefefefefefefefefefefefefefefe
def w180:=0x80808080808080808080808080808080
def w181:=0x10101010101010101010101010101010
def w182:=0x77777722777777227777772277777722
def w183:=0xffff0000ffff0000ffff0000ffff0000
def w184:=0xbbb00000bbb00000bbb00000bbb0
def w185:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w186:=0xfff00000fff00000fff00000fff0
def w187:=0xff00aa00ff00aa00ff00aa00ff00aa
def w188:=0x303030c0303030c0303030c0303030c0
def w189:=0x333333cc333333cc333333cc333333cc
def w190:=0xffffff00ffffff00ffffff00ffffff00
def w191:=0xaaffaa30aaffaa30aaffaa30aaffaa30
def w192:=0xf0f3f0a2f0f3f0a2f0f3f0a2f0f3f0a2
def w193:=0xff300000ff300000ff300000ff30
def w194:=0x55555500555555005555550055555500
def w195:=0xffaa0000ffaa0000ffaa0000ffaa
def w196:=0xcccf888acccf888acccf888acccf888a
def w197:=0x4f4f4f444f4f4f444f4f4f444f4f4f44
def w198:=0x8f8f8f888f8f8f888f8f8f888f8f8f88
def w199:=0x808080d0808080d0808080d0808080d0
def w200:=0xccccfcfcccccfcfcccccfcfcccccfcfc
def w201:=0xff000000ff000000ff000000ff00
def w202:=0xcf00ce00cf00ce00cf00ce00cf00ce
def w203:=0xff54ff54ff54ff54ff54ff54ff54ff54
def w204:=0xf3f3f3fcf3f3f3fcf3f3f3fcf3f3f3fc
def w205:=0xf7f7f7f2f7f7f7f2f7f7f7f2f7f7f7f2
def w206:=0xccc0ddd0ccc0ddd0ccc0ddd0ccc0ddd0
def w207:=0xccef88aaccef88aaccef88aaccef88aa
def w208:=0xffffffaaffffffaaffffffaaffffffaa
def w209:=0x33333322333333223333332233333322
def w210:=0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00
def w211:=0xf3f3f3f2f3f3f3f2f3f3f3f2f3f3f3f2
def w212:=0xffff00aaffff00aaffff00aaffff00aa
def w213:=0xf300f200f300f200f300f200f300f2
def w214:=0x303030c0303030c0303030c0303030c
def w215:=0xf0f0f000f0f0f000f0f0f000f0f0f000
def w216:=0x8a8acfca8a8acfca8a8acfca8a8acfca
def w217:=0xff500000ff500000ff500000ff50
def w218:=0x33113310331133103311331033113310
def w219:=0xf3f3f3f0f3f3f3f0f3f3f3f0f3f3f3f0
def w220:=0xfff88f88fff88f88fff88f88fff88f88
def w221:=0xffff5500ffff5500ffff5500ffff5500
def w222:=0xc0c0c0d0c0c0c0d0c0c0c0d0c0c0c0d0
def w223:=0xc0c0c030c0c0c030c0c0c030c0c0c030
def w224:=0xcfcfcf8acfcfcf8acfcfcf8acfcfcf8a
def w225:=0x33103310331033103310331033103310
def w226:=0x3030330030303300303033003030330
def w227:=0xf0f0ff00f0f0ff00f0f0ff00f0f0ff0
def w228:=0xc0c0cc00c0c0cc00c0c0cc00c0c0cc0
def w229:=0xc0c0c00cc0c0c00cc0c0c00cc0c0c00c
def w230:=0xcfcfcffccfcfcffccfcfcffccfcfcffc
def w231:=0xfff44f44fff44f44fff44f44fff44f44
def w232:=0xffff5550ffff5550ffff5550ffff5550
def w233:=0xf0ffa0aaf0ffa0aaf0ffa0aaf0ffa0aa
def w234:=0x3322f3f23322f3f23322f3f23322f3f2
def w235:=0xff00fff0ff00fff0ff00fff0ff00fff0
def w236:=0xaafe0000aafe0000aafe0000aafe
def w237:=0xfff0aaa0fff0aaa0fff0aaa0fff0aaa0
def w238:=0xffdcffdcffdcffdcffdcffdcffdcffdc
def w239:=0x8888fff88888fff88888fff88888fff8
def w240:=0xf0f00000f0f00000f0f00000f0f0
def w241:=0xaa00fa00aa00fa00aa00fa00aa00fa
def w242:=0xfcf0fcc0fcf0fcc0fcf0fcc0fcf0fcc
def w243:=0x5f554f445f554f445f554f445f554f44
def w244:=0xababab00ababab00ababab00ababab00
def w245:=0xffff5510ffff5510ffff5510ffff5510
def w246:=0x3232ff323232ff323232ff323232ff32
def w247:=0xccff88aaccff88aaccff88aaccff88aa
def w248:=0xffffbbb0ffffbbb0ffffbbb0ffffbbb0
def w249:=0xf0f0f000f0f0f000f0f0f000f0f0f00
def w250:=0xfaf0faa0faf0faa0faf0faa0faf0faa
def w251:=0x2222fff22222fff22222fff22222fff2
def w252:=0xbbbabbbabbbabbbabbbabbbabbbabbba
def w253:=0xff55ff50ff55ff50ff55ff50ff55ff50
def w254:=0xff50cc40ff50cc40ff50cc40ff50cc40
def w255:=0x55f544f455f544f455f544f455f544f4
def w256:=0xffffccccffffccccffffccccffffcccc
def w257:=0xffff5454ffff5454ffff5454ffff5454
def w258:=0xff55f050ff55f050ff55f050ff55f050
def w259:=0xf050f040f050f040f050f040f050f04
def w260:=0xff55ff44ff55ff44ff55ff44ff55ff44
def w261:=0xf0f0f040f0f0f040f0f0f040f0f0f04
def w262:=0xfcfcfca8fcfcfca8fcfcfca8fcfcfca8
def w263:=0xf0c5f4c0f0c5f4c0f0c5f4c0f0c5f4c
def w264:=0xff00ffaaff00ffaaff00ffaaff00ffaa
def w265:=0xf8f8f888f8f8f888f8f8f888f8f8f888
def w266:=0x75757530757575307575753075757530
def w267:=0xff00ffdcff00ffdcff00ffdcff00ffdc
def w268:=0x33333300333333003333330033333300
def w269:=0xaaaaaa22aaaaaa22aaaaaa22aaaaaa22
def w270:=0x33f322f233f322f233f322f233f322f2
def w271:=0xffffff54ffffff54ffffff54ffffff54
def w272:=0xffff7770ffff7770ffff7770ffff7770
def w273:=0xa8a8a8fca8a8a8fca8a8a8fca8a8a8fc
def w274:=0xf050f040f050f040f050f040f050f040
def w275:=0xff0fff0aff0fff0aff0fff0aff0fff0a
def w276:=0x33223332332233323322333233223332
def w277:=0xff22fff2ff22fff2ff22fff2ff22fff2
def w278:=0xff44fff4ff44fff4ff44fff4ff44fff4
def w279:=0xff88fff8ff88fff8ff88fff8ff88fff8
def w280:=0xf0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a
def w281:=0xffff00f0ffff00f0ffff00f0ffff00f0
def w282:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
def w283:=0x5544f5f45544f5f45544f5f45544f5f4
def w284:=0x5f0f5d0c5f0f5d0c5f0f5d0c5f0f5d0c
def w285:=0xf333f222f333f222f333f222f333f222
def w286:=0xf555f444f555f444f555f444f555f444
def w287:=0xfff0ffa0fff0ffa0fff0ffa0fff0ffa0
def w288:=0xf0f0fcc0f0f0fcc0f0f0fcc0f0f0fcc
def w289:=0xaaf0fa00aaf0fa00aaf0fa00aaf0fa
def w290:=0xccf0fc00ccf0fc00ccf0fc00ccf0fc
def w291:=0x8888f8f88888f8f88888f8f88888f8f8
def w292:=0xfff04440fff04440fff04440fff04440
def w293:=0xaaaaaaeeaaaaaaeeaaaaaaeeaaaaaaee
def w294:=0x4444f4f44444f4f44444f4f44444f4f4
def w295:=0xfff08880fff08880fff08880fff08880
def w296:=0xcfcfcececfcfcececfcfcececfcfcece
def w297:=0xf0f0f080f0f0f080f0f0f080f0f0f08
def w298:=0xf5f5f5f0f5f5f5f0f5f5f5f0f5f5f5f0
def w299:=0xff30aa20ff30aa20ff30aa20ff30aa20
def w300:=0xff005400ff005400ff005400ff0054
def w301:=0x77557350775573507755735077557350
def w302:=0xf0f3a0a2f0f3a0a2f0f3a0a2f0f3a0a2
def w303:=0xfeaa0000feaa0000feaa0000feaa
def w304:=0x33332222333322223333222233332222
def w305:=0x33fa33fa33fa33fa33fa33fa33fa33fa
def w306:=0xffffff30ffffff30ffffff30ffffff30
def w307:=0xff0fcc0cff0fcc0cff0fcc0cff0fcc0c
def w308:=0x3030ff303030ff303030ff303030ff30
def w309:=0xfcfcfcccfcfcfcccfcfcfcccfcfcfccc
def w310:=0xfcfcececfcfcececfcfcececfcfcecec
def w311:=0xfff0aaa0fff0aaa0fff0aaa0fff0aaa
def w312:=0x55105510551055105510551055105510
def w313:=0xcccccc88cccccc88cccccc88cccccc88
def w314:=0xffff7530ffff7530ffff7530ffff7530
def w315:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w316:=0xff00f000ff00f000ff00f000ff00f0
def w317:=0x70707770707077707070777070707770
def w318:=0xfff0ccc0fff0ccc0fff0ccc0fff0ccc0
def w319:=0xf3f3f2f2f3f3f2f2f3f3f2f2f3f3f2f2
def w320:=0xff440000ff440000ff440000ff44
def w321:=0x77777770777777707777777077777770
def w322:=0xff88f888ff88f888ff88f888ff88f888
def w323:=0x73737350737373507373735073737350
def w324:=0xfff03330fff03330fff03330fff03330
def w325:=0xfff00f00fff00f00fff00f00fff00f00
def w326:=0xffff00fcffff00fcffff00fcffff00fc
def w327:=0x33333310333333103333331033333310
def w328:=0xffff7350ffff7350ffff7350ffff7350
def w329:=0xff0faa0aff0faa0aff0faa0aff0faa0a
def w330:=0xbbbbbbaabbbbbbaabbbbbbaabbbbbbaa
def w331:=0xf0ccfc00f0ccfc00f0ccfc00f0ccfc
def w332:=0x33f333f033f333f033f333f033f333f0
def w333:=0xcfcf8a8acfcf8a8acfcf8a8acfcf8a8a
def w334:=0xfcfca8a8fcfca8a8fcfca8a8fcfca8a8
def w335:=0x5550000055500000555000005550
def w336:=0x55115510551155105511551055115510
def w337:=0xff33ff30ff33ff30ff33ff30ff33ff30
def w338:=0x55f555f055f555f055f555f055f555f0
def w339:=0xafaf8c8cafaf8c8cafaf8c8cafaf8c8c
def w340:=0xff30ba30ff30ba30ff30ba30ff30ba30
def w341:=0x3ff02aa03ff02aa03ff02aa03ff02aa
def w342:=0x5510000055100000551000005510
def w343:=0xff540000ff540000ff540000ff54
def w344:=0xfcfcfc00fcfcfc00fcfcfc00fcfcfc00
def w345:=0xfff0faf0fff0faf0fff0faf0fff0faf0
def w346:=0xaa00fe00aa00fe00aa00fe00aa00fe
def w347:=0xb0b0bbb0b0b0bbb0b0b0bbb0b0b0bbb0
def w348:=0x10105510101055101010551010105510
def w349:=0x33333030333330303333303033333030
def w350:=0xaaaaffaaaaaaffaaaaaaffaaaaaaffaa
def w351:=0x333333f0333333f0333333f0333333f0
def w352:=0x77337530773375307733753077337530
def w353:=0xffcfff8affcfff8affcfff8affcfff8a
def w354:=0xf2f2f222f2f2f222f2f2f222f2f2f222
def w355:=0xfffcffa8fffcffa8fffcffa8fffcffa8
def w356:=0xfc00ec00fc00ec00fc00ec00fc00ec
def w357:=0xaaaafffaaaaafffaaaaafffaaaaafffa
def w358:=0x5454ff545454ff545454ff545454ff54
def w359:=0x77777070777770707777707077777070
def w360:=0xf030f020f030f020f030f020f030f020
def w361:=0xff33ff22ff33ff22ff33ff22ff33ff22
def w362:=0xff33f030ff33f030ff33f030ff33f030
def w363:=0xfc54fc00fc54fc00fc54fc00fc54fc
def w364:=0xff77ff70ff77ff70ff77ff70ff77ff70
def w365:=0x55555510555555105555551055555510
def w366:=0xf0f0faa0f0f0faa0f0f0faa0f0f0faa
def w367:=0x2f2f2f222f2f2f222f2f2f222f2f2f22
def w368:=0xffffff50ffffff50ffffff50ffffff50
def w369:=0xbbbbb0b0bbbbb0b0bbbbb0b0bbbbb0b0
def w370:=0xaaa0bbb0aaa0bbb0aaa0bbb0aaa0bbb0
def w371:=0xff0fee0eff0fee0eff0fee0eff0fee0e
def w372:=0x555555aa555555aa555555aa555555aa
def w373:=0xffa00000ffa00000ffa00000ffa0
def w374:=0xaaaafafaaaaafafaaaaafafaaaaafafa
def w375:=0x5500f5f05500f5f05500f5f05500f5f0
def w376:=0xffffa0a0ffffa0a0ffffa0a0ffffa0a0
def w377:=0xccccfffcccccfffcccccfffcccccfffc
def w378:=0xff00ee00ff00ee00ff00ee00ff00ee
def w379:=0xffccaa88ffccaa88ffccaa88ffccaa88
def w380:=0xaaaa0000aaaa0000aaaa0000aaaa
def w381:=0xffc00000ffc00000ffc00000ffc0
def w382:=0x55554444555544445555444455554444
def w383:=0x3300f3f03300f3f03300f3f03300f3f0
def w384:=0xfcfcfcf0fcfcfcf0fcfcfcf0fcfcfcf0
def w385:=0x2222ff222222ff222222ff222222ff22
def w386:=0x4444ff444444ff444444ff444444ff44
def w387:=0x8888ff888888ff888888ff888888ff88
def w388:=0xaaaaffeeaaaaffeeaaaaffeeaaaaffee
def w389:=0xffffff22ffffff22ffffff22ffffff22
def w390:=0xf3f00000f3f00000f3f00000f3f0
def w391:=0xf5f00000f5f00000f5f00000f5f0
def w392:=0xfaf00000faf00000faf00000faf0
def w393:=0xfcf00000fcf00000fcf00000fcf0
def w394:=0xcc00fc00cc00fc00cc00fc00cc00fc
def w395:=0xffff00faffff00faffff00faffff00fa
def w396:=0xfe00fe00fe00fe00fe00fe00fe00fe
def w397:=0xafaaafaaafaaafaaafaaafaaafaaafaa
def w398:=0xaafaaafaaafaaafaaafaaafaaafaaafa
def w399:=0xafaeafaeafaeafaeafaeafaeafaeafae
def w400:=0xfafa00fafafa00fafafa00fafafa00fa
def w401:=0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
def w402:=0xba00ba00ba00ba00ba00ba00ba00ba
def w403:=0xf0f000a0f0f000a0f0f000a0f0f000a0
def w404:=0xffff4444ffff4444ffff4444ffff4444
def w405:=0xcccc000ccccc000ccccc000ccccc000c
def w406:=0xcc00fcf0cc00fcf0cc00fcf0cc00fcf0
def w407:=0xd000d000d000d000d000d000d000d0
def w408:=0x2222f2f22222f2f22222f2f22222f2f2
def w409:=0xaa00faf0aa00faf0aa00faf0aa00faf0
def w410:=0xffaafffaffaafffaffaafffaffaafffa
def w411:=0xffccfffcffccfffcffccfffcffccfffc
def w412:=0xffcceeccffcceeccffcceeccffcceecc
def w413:=0xcccc0000cccc0000cccc0000cccc
def w414:=0xff00fffcff00fffcff00fffcff00fffc
def w415:=0xffffffa0ffffffa0ffffffa0ffffffa0
def w416:=0xffff2222ffff2222ffff2222ffff2222
def w417:=0xf8f80000f8f80000f8f80000f8f8
def w418:=0xffff8888ffff8888ffff8888ffff8888
def w419:=0xff00cc00ff00cc00ff00cc00ff00cc
def w420:=0xfcfc0000fcfc0000fcfc0000fcfc
def w421:=0xffccf0c0ffccf0c0ffccf0c0ffccf0c0
def w422:=0x55555050555550505555505055555050
def w423:=0xff0fff0cff0fff0cff0fff0cff0fff0c
def w424:=0xffff00ccffff00ccffff00ccffff00cc
def w425:=0x888888aa888888aa888888aa888888aa
def w426:=0xfc000000fc000000fc000000fc
def w427:=0xff880000ff880000ff880000ff88
def w428:=0xccfeccfeccfeccfeccfeccfeccfeccfe
def w429:=0xff002200ff002200ff002200ff0022
def w430:=0xddddd0d0ddddd0d0ddddd0d0ddddd0d0
def w431:=0xf000fcccf000fcccf000fcccf000fccc
def w432:=0xfffff000fffff000fffff000fffff000
def w433:=0xcfcc0000cfcc0000cfcc0000cfcc
def w434:=0xdcdc0000dcdc0000dcdc0000dcdc
def w435:=0xddcc0000ddcc0000ddcc0000ddcc
def w436:=0xfccc0000fccc0000fccc0000fccc
def w437:=0xffcc0000ffcc0000ffcc0000ffcc
def w438:=0xaa000a00aa000a00aa000a00aa000a
def w439:=0xcc000c00cc000c00cc000c00cc000c
def w440:=0xc0cff0c0c0cff0c0c0cff0c0c0cff0c
def w441:=0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w442:=0xfff05550fff05550fff05550fff05550
def w443:=0xffff3330ffff3330ffff3330ffff3330
def w444:=0xffff3030ffff3030ffff3030ffff3030
def w445:=0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a
def w446:=0xff0c0000ff0c0000ff0c0000ff0c
def w447:=0xf0f000a0f0f000a0f0f000a0f0f000a
def w448:=0xccfc0000ccfc0000ccfc0000ccfc
def w449:=0xf0fc0000f0fc0000f0fc0000f0fc
def w450:=0xfffc0000fffc0000fffc0000fffc
def w451:=0xf200f200f200f200f200f200f200f2
def w452:=0xccccffccccccffccccccffccccccffcc
def w453:=0xdddddd00dddddd00dddddd00dddddd00
def w454:=0xf00cfcc0f00cfcc0f00cfcc0f00cfcc
def w455:=0xffff0f0affff0f0affff0f0affff0f0a
def w456:=0xffffff0affffff0affffff0affffff0a
def w457:=0xcfcfcf00cfcfcf00cfcfcf00cfcfcf00
def w458:=0xffaa0f0affaa0f0affaa0f0affaa0f0a
def w459:=0xffcc0f0cffcc0f0cffcc0f0cffcc0f0c
def w460:=0xffffaaa0ffffaaa0ffffaaa0ffffaaa0
def w461:=0xfff2fff2fff2fff2fff2fff2fff2fff2
def w462:=0xff000a00ff000a00ff000a00ff000a
def w463:=0xf0f0f0fcf0f0f0fcf0f0f0fcf0f0f0fc
def w464:=0xffff0c0cffff0c0cffff0c0cffff0c0c
def w465:=0x33333330333333303333333033333330
def w466:=0xc0c0ffc0c0c0ffc0c0c0ffc0c0c0ffc0
def w467:=0xfffffc00fffffc00fffffc00fffffc00
def w468:=0xffff3232ffff3232ffff3232ffff3232
def w469:=0xffffffccffffffccffffffccffffffcc
def w470:=0xf4f40000f4f40000f4f40000f4f4
def w471:=0xf000fa00f000fa00f000fa00f000fa
def w472:=0xf0aafa00f0aafa00f0aafa00f0aafa
def w473:=0xff00fa00ff00fa00ff00fa00ff00fa
def w474:=0x5f5f5f005f5f5f005f5f5f005f5f5f00
def w475:=0x5050ff505050ff505050ff505050ff50
def w476:=0xffcc3300ffcc3300ffcc3300ffcc3300
def w477:=0xcc000000cc000000cc000000cc
def w478:=0xffff3322ffff3322ffff3322ffff3322
def w479:=0xfafa0000fafa0000fafa0000fafa
def w480:=0xffeeffeeffeeffeeffeeffeeffeeffee
def w481:=0xf800f800f800f800f800f800f800f8
def w482:=0x77777700777777007777770077777700
def w483:=0xaaff88ccaaff88ccaaff88ccaaff88cc
def w484:=0xffbaffbaffbaffbaffbaffbaffbaffba
def w485:=0xf030f000f030f000f030f000f030f0
def w486:=0xf0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c
def w487:=0xff00fffaff00fffaff00fffaff00fffa
def w488:=0xaaaafefeaaaafefeaaaafefeaaaafefe
def w489:=0xf0f0fffcf0f0fffcf0f0fffcf0f0fffc
def w490:=0xaafeaafeaafeaafeaafeaafeaafeaafe
def w491:=0xff00f000ff00f000ff00f000ff00f000
def w492:=0xfafac8c8fafac8c8fafac8c8fafac8c8
def w493:=0xff008800ff008800ff008800ff0088
def w494:=0xff00ffccff00ffccff00ffccff00ffcc
def w495:=0xfff0fffcfff0fffcfff0fffcfff0fffc
def w496:=0xffff0f0cffff0f0cffff0f0cffff0f0c
def w497:=0xffffff0cffffff0cffffff0cffffff0c
def w498:=0xffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a0
def w499:=0xfffffcfcfffffcfcfffffcfcfffffcfc
def w500:=0xffff5050ffff5050ffff5050ffff5050
def w501:=0xaa000000aa000000aa000000aa
def w502:=0xf0f0fff0f0f0fff0f0f0fff0f0f0fff0
def w503:=0xffaa5500ffaa5500ffaa5500ffaa5500
def w504:=0xff00c000ff00c000ff00c000ff00c0
def w505:=0x33ff30f033ff30f033ff30f033ff30f0
def w506:=0xcccccc00cccccc00cccccc00cccccc00
def w507:=0xfffffff0fffffff0fffffff0fffffff0
def w508:=0xccffc0f0ccffc0f0ccffc0f0ccffc0f0
def w509:=0xf3f3f300f3f3f300f3f3f300f3f3f300
def w510:=0xff00a000ff00a000ff00a000ff00a0
def w511:=0x55ff50f055ff50f055ff50f055ff50f0
def w512:=0xf5f5f500f5f5f500f5f5f500f5f5f500
def w513:=0xffff0a0affff0a0affff0a0affff0a0a
def w514:=0xffee0000ffee0000ffee0000ffee
def w515:=0xffffff88ffffff88ffffff88ffffff88
def w516:=0xff005000ff005000ff005000ff0050
def w517:=0xfff8fff8fff8fff8fff8fff8fff8fff8
def w518:=0xffff5544ffff5544ffff5544ffff5544
def w519:=0xffffff44ffffff44ffffff44ffffff44
def w520:=0xf0500000f0500000f0500000f050
def w521:=0x700070007000700070007000700070
def w522:=0xfafafa00fafafa00fafafa00fafafa00
def w523:=0xfffff0fafffff0fafffff0fafffff0fa
def w524:=0xfefe0000fefe0000fefe0000fefe
def w525:=0xafafaf00afafaf00afafaf00afafaf00
def w526:=0xffaacc88ffaacc88ffaacc88ffaacc88
def w527:=0xff003000ff003000ff003000ff0030
def w528:=0xbbbbbb00bbbbbb00bbbbbb00bbbbbb00
def w529:=0xff000c00ff000c00ff000c00ff000c
def w530:=0xfcfc00fcfcfc00fcfcfc00fcfcfc00fc
def w531:=0xff220000ff220000ff220000ff22
def w532:=0xf0000000f0000000f0000000f0
def w533:=0xcfcecfcecfcecfcecfcecfcecfcecfce
def w534:=0xff00aa00ff00aa00ff00aa00ff00aa00
def w535:=0xf0003000f0003000f0003000f00030
def w536:=0xfcecfcecfcecfcecfcecfcecfcecfcec
def w537:=0xfeaafeaafeaafeaafeaafeaafeaafeaa
def w538:=0xf2f20000f2f20000f2f20000f2f2
def w539:=0xf000fc00f000fc00f000fc00f000fc
def w540:=0xff00fc00ff00fc00ff00fc00ff00fc
def w541:=0x3f3f3f003f3f3f003f3f3f003f3f3f00
def w542:=0xf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfc
def w543:=0xfff0ccc0fff0ccc0fff0ccc0fff0ccc
def w544:=0xf0ffc0ccf0ffc0ccf0ffc0ccf0ffc0cc
def w545:=0xbaba0000baba0000baba0000baba
def w546:=0xccccccfcccccccfcccccccfcccccccfc
def w547:=0xcfcfcfcccfcfcfcccfcfcfcccfcfcfcc
def w548:=0xfa000000fa000000fa000000fa
def w549:=0xaafa0000aafa0000aafa0000aafa
def w550:=0xbbaa0000bbaa0000bbaa0000bbaa
def w551:=0xf0fa0000f0fa0000f0fa0000f0fa
def w552:=0xfffa0000fffa0000fffa0000fffa
def w553:=0xf400f400f400f400f400f400f400f4
def w554:=0xb0a0b0a0b0a0b0a0b0a0b0a0b0a0b0a0
def w555:=0xf00afaa0f00afaa0f00afaa0f00afaa
def w556:=0xf000faaaf000faaaf000faaaf000faaa
def w557:=0xf0f0f0faf0f0f0faf0f0f0faf0f0f0fa
def w558:=0xffff3300ffff3300ffff3300ffff3300
def w559:=0xddddddccddddddccddddddccddddddcc
def w560:=0xff0a0000ff0a0000ff0a0000ff0a
def w561:=0xffffffc0ffffffc0ffffffc0ffffffc0
def w562:=0xfff0fcf0fff0fcf0fff0fcf0fff0fcf0
def w563:=0xff004400ff004400ff004400ff0044
def w564:=0xffff0f00ffff0f00ffff0f00ffff0f00
def w565:=0xaaffa0f0aaffa0f0aaffa0f0aaffa0f0
def w566:=0xafaa0000afaa0000afaa0000afaa
def w567:=0xfaaa0000faaa0000faaa0000faaa
def w568:=0xb000b000b000b000b000b000b000b0
def w569:=0xffffeeeeffffeeeeffffeeeeffffeeee
def w570:=0xa0aff0a0a0aff0a0a0aff0a0a0aff0a
def w571:=0xa0a0ffa0a0a0ffa0a0a0ffa0a0a0ffa0
def w572:=0xf0f00030f0f00030f0f00030f0f00030
def w573:=0xb0a0b0a0b0a0b0a0b0a0b0a0b0a0b0a
def w574:=0xfff4fff4fff4fff4fff4fff4fff4fff4
def w575:=0xfffafffafffafffafffafffafffafffa
def w576:=0xf0f0fafaf0f0fafaf0f0fafaf0f0fafa
def w577:=0xfffffafafffffafafffffafafffffafa
def w578:=0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0
def w579:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
def w580:=0xccccc0c0ccccc0c0ccccc0c0ccccc0c0
def w581:=0xff00cc00ff00cc00ff00cc00ff00cc00
def w582:=0xffffc0c0ffffc0c0ffffc0c0ffffc0c0
def w583:=0xffffaa00ffffaa00ffffaa00ffffaa00
def w584:=0xffffcc00ffffcc00ffffcc00ffffcc00
def w585:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def w586:=0xffffffff00000000ffffffff00000000
def s1_T : Nat := 0x1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,7,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RL (1,0)) (RL (3,7))) (RN (RL (4,6)) (RL (4,5)))) (RN (RN (RL (1,5)) (RL (4,0))) (RL (3,2)))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D0 : BTree StP := BL []
theorem s1_I0 : LevelNT true s1_T 0 s1_D0 := levelEmpty
noncomputable def s1_G1x0 : List StP :=[([w0,w1],[1,7]),([w2,w3],[1,7])]
noncomputable def s1_D1 : BTree StP :=(BL s1_G1x0)
set_option maxHeartbeats 0 in theorem s1_C1x0 : K true s1_T s1_t 0 s1_D0 s1_G1x0 = true := by decide +kernel
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := (LL s1_B s1_W s1_I0 s1_C1x0)
noncomputable def s1_G2x0 : List StP :=[([w4,w0,w3],[1,7,2]),([w5,w0,w3],[0,2,6,4,3]),([w0,w6,w3],[0,1,7,5,3]),([w0,w7,w3],[2,6,1])]
noncomputable def s1_D2 : BTree StP :=(BL s1_G2x0)
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := by decide +kernel
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LL s1_B s1_W s1_I1 s1_C2x0)
noncomputable def s1_G3x0 : List StP :=[([w0,w8,w3],[0,1,2,3,4,5,6,7])]
noncomputable def s1_D3 : BTree StP :=(BL s1_G3x0)
set_option maxHeartbeats 0 in theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := by decide +kernel
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearchT s1_B s1_I3 63 (rfl)
def s2_T : Nat := 0x1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,7,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (1,0)) (RL (4,5))) (RN (RL (2,6)) (RL (4,0)))) (RN (RN (RL (1,5)) (RL (4,6))) (RL (2,0)))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D0 : BTree StP := BL []
theorem s2_I0 : LevelNT true s2_T 0 s2_D0 := levelEmpty
noncomputable def s2_G1x0 : List StP :=[([w7,w3],[1,5])]
noncomputable def s2_D1 : BTree StP :=(BL s2_G1x0)
set_option maxHeartbeats 0 in theorem s2_C1x0 : K true s2_T s2_t 0 s2_D0 s2_G1x0 = true := by decide +kernel
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := (LL s2_B s2_W s2_I0 s2_C1x0)
noncomputable def s2_G2x0 : List StP :=[([w9,w8,w3],[0,2,3]),([w5,w0,w3],[0,2,3]),([w0,w7,w3],[2,7,1]),([w8,w7,w3],[2,3,7,4]),([w7,w3],[1,5,2,7])]
noncomputable def s2_D2 : BTree StP :=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := by decide +kernel
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
noncomputable def s2_G3x0 : List StP :=[([w0,w8,w3],[0,1,2,3,4,5,6])]
noncomputable def s2_D3 : BTree StP :=(BL s2_G3x0)
set_option maxHeartbeats 0 in theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := by decide +kernel
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0x8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,6,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RL (1,0)) (RL (2,0))) (RL (1,5))) (RN (RN (RL (7,6)) (RL (7,5))) (RL (2,6)))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D2 : BTree StP := BL []
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := levelEmpty
noncomputable def s3_G3x0 : List StP :=[([w0,w8,w3],[1,2,3,4,5,6])]
noncomputable def s3_D3 : BTree StP :=(BL s3_G3x0)
set_option maxHeartbeats 0 in theorem s3_C3x0 : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := by decide +kernel
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LL s3_B s3_W s3_I2 s3_C3x0)
theorem s3_L : LowN true s3_R s3_T 4 := lowSearchT s3_B s3_I3 63 (rfl)
def s4_T : Nat := 0x9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a9a
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := []
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  intro s hs; cases hs
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s4_t : Tabs := (0,7,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RL (1,0)) (RL (4,0))) (RN (RL (1,5)) (RL (4,5)))) (RN (RN (RL (7,6)) (RL (7,5))) (RL (4,6)))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D0 : BTree StP := BL []
theorem s4_I0 : LevelNT true s4_T 0 s4_D0 := levelEmpty
noncomputable def s4_G1x0 : List StP :=[([w4,w0],[1,7])]
noncomputable def s4_D1 : BTree StP :=(BL s4_G1x0)
set_option maxHeartbeats 0 in theorem s4_C1x0 : K true s4_T s4_t 0 s4_D0 s4_G1x0 = true := by decide +kernel
theorem s4_I1 : LevelNT true s4_T 1 s4_D1 := (LL s4_B s4_W s4_I0 s4_C1x0)
noncomputable def s4_G2x0 : List StP :=[([w4,w0],[1,7,3,5]),([w4,w0,w8],[1,7,2,4]),([w4,w0,w3],[1,7,3]),([w0,w6,w3],[0,1,2]),([w0,w8,w10],[0,1,2])]
noncomputable def s4_D2 : BTree StP :=(BL s4_G2x0)
set_option maxHeartbeats 0 in theorem s4_C2x0 : K true s4_T s4_t 1 s4_D1 s4_G2x0 = true := by decide +kernel
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := (LL s4_B s4_W s4_I1 s4_C2x0)
noncomputable def s4_G3x0 : List StP :=[([w0,w8,w3],[0,1,2,3,4,5,6])]
noncomputable def s4_D3 : BTree StP :=(BL s4_G3x0)
set_option maxHeartbeats 0 in theorem s4_C3x0 : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := by decide +kernel
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LL s4_B s4_W s4_I2 s4_C3x0)
theorem s4_L : LowN true s4_R s4_T 4 := lowSearchT s4_B s4_I3 63 (rfl)
def s5_T : Nat := 0xacacacacacacacacacacacacacacacac
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := []
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  intro s hs; cases hs
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s5_t : Tabs := (0,4,s5_C.map (mkCut true s5_Z),(RN (RN (RL (2,0)) (RL (5,1))) (RN (RL (2,6)) (RL (3,1)))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D1 : BTree StP := BL []
theorem s5_I1 : LevelNT true s5_T 1 s5_D1 := levelEmpty
noncomputable def s5_G2x0 : List StP :=[([w0,w8,w3],[1,2,3,4])]
noncomputable def s5_D2 : BTree StP :=(BL s5_G2x0)
set_option maxHeartbeats 0 in theorem s5_C2x0 : K true s5_T s5_t 1 s5_D1 s5_G2x0 = true := by decide +kernel
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := (LL s5_B s5_W s5_I1 s5_C2x0)
theorem s5_L : LowN true s5_R s5_T 3 := lowSearchT s5_B s5_I2 63 (rfl)
def s6_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  intro s hs; cases hs
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s6_t : Tabs := (0,4,s6_C.map (mkCut true s6_Z),(RN (RN (RL (1,0)) (RL (5,7))) (RN (RL (2,0)) (RL (5,4)))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D1 : BTree StP := BL []
theorem s6_I1 : LevelNT true s6_T 1 s6_D1 := levelEmpty
noncomputable def s6_G2x0 : List StP :=[([w0,w8,w3],[1,2,3,4])]
noncomputable def s6_D2 : BTree StP :=(BL s6_G2x0)
set_option maxHeartbeats 0 in theorem s6_C2x0 : K true s6_T s6_t 1 s6_D1 s6_G2x0 = true := by decide +kernel
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := (LL s6_B s6_W s6_I1 s6_C2x0)
theorem s6_L : LowN true s6_R s6_T 3 := lowSearchT s6_B s6_I2 63 (rfl)
def s7_T : Nat := 0x8bd28bd28bd28bd28bd28bd28bd28bd2
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[2,3,1]),(0x55555555555555555555555555555555,4,[2,1,3]),(0x33333333333333333333333333333333,4,[0,3,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,3,1]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[2,1,0]),(0xcccccccccccccccccccccccccccccccc,3,[0,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,3,[3,0,1]),(0xff00ff00ff00ff00ff00ff00ff00ff00,3,[2,1,0])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSliceN (w:=1) s7_B s1_B s1_L rfl,mkSlice (w:=0) s7_B s1_B s1_L rfl,mkSlice (w:=0) s7_B s2_B s2_L rfl,mkSlice (w:=0) s7_B s3_B s3_L rfl,mkSlice (w:=0) s7_B s4_B s4_L rfl,mkSlice (w:=2) s7_B s5_B s5_L rfl,mkSliceN (w:=4) s7_B s6_B s6_L rfl,mkSliceN (w:=8) s7_B s6_B s6_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (1,[])) (RL (4,[(0,1,2)]))) (RL (2,[(2,0,1)]))) (RN (RN (RL (2,[])) (RL (0,[(1,0,1)]))) (RL (2,[(1,0,1)])))) (RN (RN (RN (RL (7,[])) (RL (1,[(0,1,2)]))) (RL (2,[(3,0,1)]))) (RN (RN (RL (6,[])) (RL (1,[(0,1,2),(1,0,3)]))) (RL (4,[(3,1,2)]))))) (RN (RN (RN (RN (RL (4,[])) (RL (4,[(1,1,2)]))) (RL (1,[(1,0,1)]))) (RN (RN (RL (3,[])) (RL (0,[(0,1,2)]))) (RL (1,[(3,0,1)])))) (RN (RN (RN (RL (0,[])) (RL (1,[(3,1,2)]))) (RL (0,[(3,1,2)]))) (RN (RN (RL (5,[])) (RL (0,[(0,1,2),(1,0,3)]))) (RL (0,[(3,0,1)]))))))
def s7_t : Tabs := (24,37,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RN (RN (RN (RL (1,0)) (RL (7,13))) (RL (4,5))) (RN (RL (7,5)) (RL (6,3)))) (RN (RN (RN (RL (4,12)) (RL (9,0))) (RL (6,0))) (RN (RL (11,10)) (RL (6,10))))) (RN (RN (RN (RN (RL (1,3)) (RL (15,3))) (RL (1,13))) (RN (RL (6,14)) (RL (4,2)))) (RN (RN (RL (6,2)) (RL (7,3))) (RN (RL (15,13)) (RL (15,5)))))) (RN (RN (RN (RN (RN (RL (15,14)) (RL (9,5))) (RL (9,13))) (RN (RL (8,12)) (RL (7,14)))) (RN (RN (RL (11,3)) (RL (15,12))) (RN (RL (4,13)) (RL (4,0))))) (RN (RN (RN (RN (RL (1,5)) (RL (8,14))) (RL (7,2))) (RN (RL (8,0)) (RL (6,12)))) (RN (RN (RL (8,10)) (RL (1,2))) (RN (RL (4,14)) (RL (11,13))))))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D1 : BTree StP := BL []
theorem s7_I1 : LevelNT true s7_T 1 s7_D1 := levelEmpty
noncomputable def s7_G2x0 : List StP :=[([w11,w10,w12],[1,17,4,27,50])]
noncomputable def s7_D2 : BTree StP :=(BL s7_G2x0)
set_option maxHeartbeats 0 in theorem s7_C2x0 : K true s7_T s7_t 1 s7_D1 s7_G2x0 = true := by decide +kernel
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := (LL s7_B s7_W s7_I1 s7_C2x0)
noncomputable def s7_G3x0 : List StP :=[([w9,w13,w10,w12],[0,8,34,27,1,17,12,48]),([w11,w8,w3,w12],[0,1,11,8,4,10,6,50]),([w11,w3,w10,w14],[0,1,22,6,4,27,8,52]),([w15,w10,w16,w12],[0,27,23,8,1,3,17,50]),([w17,w8,w18,w16],[3,9,1,29,4,17]),([w0,w8,w19,w12],[1,26,30,23,3,28]),([w0,w8,w18,w20],[1,26,3,9,4,30,5])]
noncomputable def s7_G3x1 : List StP :=[([w9,w21,w18,w14],[5,12,1,32,30,17]),([w0,w22,w18,w14],[1,13,3,32,4,18]),([w0,w23,w10,w14],[1,13,3,8,27,32])]
noncomputable def s7_D3 : BTree StP :=(BN (BL s7_G3x0) (BL s7_G3x1))
set_option maxHeartbeats 0 in theorem s7_C3x0 : K true s7_T s7_t 2 s7_D2 s7_G3x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C3x1 : K true s7_T s7_t 2 s7_D2 s7_G3x1 = true := by decide +kernel
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := (LN (LL s7_B s7_W s7_I2 s7_C3x0) (LL s7_B s7_W s7_I2 s7_C3x1))
noncomputable def s7_G4x0 : List StP :=[([w24,w0,w8,w25,w14],[1,3,2,9,12,17,4,19,5,10,6]),([w26,w0,w8,w18,w14],[0,3,5,15,1,13,12,4,17,39]),([w17,w0,w8,w18,w14],[0,3,5,32,1,30,4,17,25,12,39,60]),([w0,w27,w8,w3,w28],[19,17,13,7,3,9,11,8,6,44]),([w0,w27,w8,w3,w20],[0,1,2,30,3,9,10,11,8,43])]
noncomputable def s7_G4x1 : List StP :=[([w29,w0,w8,w3,w20],[1,30,26,10,3,9,5,33,38,58]),([w30,w0,w8,w3,w14],[3,30,17,11,18,9,6,1,16,2,39]),([w31,w0,w8,w3,w14],[1,3,7,18,11,12,17,9,26,22]),([w15,w8,w3,w16,w12],[0,1,11,26,8,10,6,3,4,13,50]),([w0,w8,w32,w3,w14],[3,30,17,13,5,6,9,4,39]),([w0,w8,w33,w3,w14],[1,2,3,15,30,5,4,11,12,38,39])]
noncomputable def s7_G4x2 : List StP :=[([w34,w0,w8,w3,w14],[3,30,17,5,6,23,8,1,40]),([w4,w0,w8,w35,w14],[1,5,6,17,3,8,4,9]),([w13,w0,w8,w10,w12],[0,1,7,5,17,9,10,3,27,29,26,12,34,39]),([w36,w0,w8,w3,w14],[1,3,5,6,17,7,8,10]),([w15,w0,w37,w3,w14],[27,16,18,6,8,23,1,24,3,5,13]),([w38,w0,w8,w3,w14],[1,30,5,23,9,8,17,11,12,13,53]),([w0,w8,w39,w3,w14],[3,30,17,13,5,6,23,9,40]),([w0,w8,w3,w40,w16],[9,8,5,26,12,13,1,4,16])]
noncomputable def s7_G4x3 : List StP :=[([w41,w15,w0,w3,w14],[5,6,21,23,8,1,17,9,10,13]),([w13,w0,w8,w3,w42],[3,7,8,10,1,17,11,13]),([w15,w3,w10,w14,w16],[0,27,6,23,8,1,3,4,17,5,9,13,54])]
noncomputable def s7_G4x4 : List StP :=[([w24,w9,w0,w10,w14],[9,13,12,8,32,18,6,1,4,27,5,25]),([w24,w15,w0,w10,w14],[1,12,6,17,27,23,3,4,5,13]),([w43,w0,w8,w3,w14],[1,5,7,18,9,15,17,12,26,47]),([w13,w0,w8,w3,w40],[9,8,1,17,5,12,4,26]),([w44,w0,w8,w3,w14],[1,7,9,8,12,17,10,6]),([w0,w8,w45,w3,w46],[8,13,31,2,12,6,4,30,5,29])]
noncomputable def s7_G4x5 : List StP :=[([w47,w0,w48,w3,w14],[30,17,23,5,13,24,16,11,9,12,8,38]),([w49,w0,w8,w3,w46],[8,13,31,2,5,4,30,17,16,12,35]),([w9,w13,w3,w10,w14],[0,1,15,27,8,6,13,4,5,22,52]),([w4,w0,w8,w50,w14],[1,5,2,11,7,17,3,4,21,9,12]),([w0,w51,w8,w3,w20],[0,1,26,30,3,5,4,27,28,11,9,43]),([w0,w8,w3,w19,w14],[0,1,2,30,9,12,23,6,3,40])]
noncomputable def s7_G4x6 : List StP :=[([w24,w0,w8,w52,w14],[1,9,8,17,12,6,4,5]),([w9,w13,w8,w3,w12],[0,8,10,34,6,1,24,4,17,5,16,12,48]),([w53,w0,w8,w3,w14],[1,3,5,6,17,23,8,10]),([w54,w0,w8,w3,w14],[1,23,10,9,8,12,6,17]),([w0,w55,w8,w3,w14],[1,3,5,7,18,11,17,15,26,8])]
noncomputable def s7_G4x7 : List StP :=[([w9,w0,w3,w56,w14],[5,6,3,15,13,22,1,4]),([w4,w13,w0,w8,w12],[1,3,8,17,5,29,4,9,26,12]),([w4,w0,w8,w16,w12],[3,5,26,7,29,23,8,1,4,9,10,34]),([w15,w0,w3,w56,w14],[5,6,1,3,17,9,4,13]),([w0,w57,w8,w3,w14],[1,3,30,11,18,15,13,17,5,58]),([w0,w8,w58,w3,w14],[3,30,17,13,5,6,9,18]),([w0,w8,w59,w3,w14],[1,2,3,15,30,18,5,11])]
noncomputable def s7_G4x8 : List StP :=[([w60,w13,w0,w8,w3],[19,9,8,7,1,17,10,5,13]),([w9,w0,w3,w18,w14],[5,3,13,15,12,22,1,4,8,41,52]),([w9,w0,w10,w14,w12],[0,8,27,5,18,23,9,1,26,12,34,32,42]),([w15,w0,w10,w14,w12],[0,1,27,5,17,23,8,3,9,33,12,34,13,42]),([w0,w61,w8,w3,w14],[1,3,5,7,18,11,17,9,22,58]),([w0,w8,w3,w18,w16],[3,5,26,9,12,13,1,4,16,6,38,50]),([w0,w8,w10,w16,w12],[0,7,5,26,9,10,23,1,3,27,16,34,39])]
noncomputable def s7_G4x9 : List StP :=[([w62,w0,w8,w3,w20],[1,30,26,10,3,27,5,16,11,9,38,58]),([w63,w0,w3,w64,w14],[16,13,6,2,9,3,4,30,17,31,36]),([w65,w0,w8,w3,w14],[3,4,11,7,6,8,1,9,13,2,40]),([w66,w0,w8,w3,w14],[1,4,11,7,13,9,8,19,5,38]),([w67,w0,w3,w10,w14],[1,5,17,12,27,23,8,6,42]),([w0,w8,w68,w14,w12],[1,13,3,8,5,29,19,7]),([w0,w8,w69,w10,w14],[1,13,12,6,27,21,7,9,10])]
noncomputable def s7_G4x10 : List StP :=[([w70,w0,w22,w3,w14],[1,4,27,13,12,3,5,8,34,31,41,47]),([w71,w0,w8,w3,w14],[3,4,5,6,30,13,15,2,24]),([w9,w0,w18,w14],[0,4,8,5,3,13,32,12,1,60,52]),([w0,w8,w72,w3,w73],[1,2,3,15,4,7,5,10])]
noncomputable def s7_G4x11 : List StP :=[([w74,w8,w3,w14],[1,2,24,22,4,5,10,11,7,12]),([w0,w27,w3,w46],[4,13,30,8,31,3,5,2,16,52,40]),([w0,w8,w75,w3,w14],[3,4,5,8,10,13,11,2,7,37]),([w0,w8,w72,w3,w46],[8,13,15,12,2,6,4,19,30,5]),([w0,w8,w3,w76,w14],[1,2,4,11,12,23,3,8,15]),([w0,w8,w18,w16],[0,3,4,7,5,26,29,9,12,1,61,50])]
noncomputable def s7_G4x12 : List StP :=[([w77,w29,w0,w8,w3],[4,17,10,3,13,5,16,11,23,12,8,41]),([w63,w0,w3,w46],[4,30,13,16,8,6,31,2,3,40,45])]
noncomputable def s7_G4x13 : List StP :=[([w47,w0,w22,w3,w14],[1,4,7,5,12,13,3,28,41,47]),([w78,w15,w8,w3,w16],[4,8,7,26,13,1,3,16,12,10,6,50,52]),([w78,w0,w8,w3,w46],[8,13,31,5,2,1,4,30,16,12,10]),([w79,w0,w8,w3,w14],[4,5,7,8,13,2,3,19,16,12,22,45,52]),([w80,w0,w27,w3,w14],[4,17,13,3,5,12,30,11,8,15,44]),([w81,w0,w8,w3,w14],[1,4,5,7,8,12,13,3,17,16,47]),([w13,w8,w3,w46],[4,8,7,13,1,31,10,6,17,2,5,52,50]),([w0,w27,w22,w3,w14],[0,1,2,4,3,5,12,27,16,8,43]),([w0,w82,w22,w3,w14],[0,1,22,4,3,12,27,5,33,8,34,43])]
noncomputable def s7_G4x14 : List StP :=[([w78,w0,w8,w3,w83],[1,33,26,8,5,13,3,4,19,12,10]),([w84,w0,w8,w3,w14],[3,4,17,13,5,7,11,8,19]),([w63,w15,w3,w14],[4,16,23,6,1,13,8,17,10,2,3,50,52]),([w5,w0,w85,w3,w14],[4,5,7,6,1,11,3,13,22,54]),([w86,w0,w8,w3,w14],[1,3,4,5,7,8,13,11,19]),([w11,w8,w3,w14],[0,1,2,4,8,6,7,10,50,52]),([w87,w0,w8,w3,w14],[1,4,5,6,23,13,3,30,8,41])]
noncomputable def s7_G4x15 : List StP :=[([w88,w0,w8,w3,w14],[3,4,5,6,30,13,15,2,24]),([w89,w0,w8,w3,w14],[1,3,4,5,6,10,17,23,8,13,46]),([w90,w0,w8,w3,w91],[4,9,8,10,1,18,15,5,26,13,48]),([w0,w92,w8,w3,w14],[1,4,5,6,9,13,18,15,30,21]),([w0,w6,w93,w3,w14],[1,2,5,11,4,18,7,9])]
noncomputable def s7_G4x16 : List StP :=[([w94,w0,w8,w3,w14],[3,4,17,13,5,12,8,30,23,39]),([w95,w0,w8,w18,w14],[0,3,5,1,12,13,32,30,17,42]),([w21,w0,w8,w18,w14],[0,3,5,12,1,32,4,30,17,20,42,61]),([w13,w0,w8,w3,w96],[3,4,8,10,1,27,5,14,26,6]),([w0,w8,w97,w3,w14],[1,2,3,4,5,12,30,28,23,8,39,41]),([w0,w8,w3,w98,w14],[4,9,6,7,13,2,3,5,29,26,31,40,50]),([w0,w8,w3,w99,w14],[1,2,3,15,4,10,5,11,6])]
noncomputable def s7_G4x17 : List StP :=[([w100,w63,w0,w3,w14],[16,13,6,9,2,1,3,4,30,27,31]),([w63,w0,w6,w3,w14],[11,13,6,3,2,8,4,30,21,9]),([w63,w0,w27,w3],[4,13,30,16,6,3,5,2,8,50,40]),([w0,w101,w8,w3,w14],[1,4,5,6,23,13,3,30,8,41]),([w0,w102,w8,w3,w14],[3,4,17,11,12,8,10,1,23,26,38]),([w0,w8,w103,w3,w14],[1,2,3,4,11,8,10,6,27]),([w0,w8,w3,w104,w14],[4,17,5,7,8,12,15,1,16,2,38]),([w0,w8,w3,w105,w14],[1,2,3,15,4,5,12,7])]
noncomputable def s7_G4x18 : List StP :=[([w100,w9,w13,w3,w14],[4,10,8,6,1,24,27,5,13,31,22,48,50]),([w100,w0,w106,w3,w14],[1,28,6,9,13,4,10,3,5,7]),([w107,w0,w8,w3,w14],[4,17,13,9,8,10,5,12,38]),([w108,w0,w8,w3,w14],[1,4,9,8,10,13,5,6,38])]
noncomputable def s7_G4x19 : List StP :=[([w15,w0,w3,w109,w14],[4,28,6,7,8,23,1,24,3,12,13]),([w0,w110,w8,w3,w12],[1,3,17,9,5,29,8,10,6,39]),([w0,w111,w8,w3,w14],[3,4,5,8,10,13,11,2,27,14]),([w0,w8,w112,w3,w14],[1,2,3,15,4,18,5,11]),([w0,w8,w3,w113,w14],[4,12,7,8,13,15,6,2,5,29,38]),([w0,w8,w3,w114,w14],[1,2,3,15,4,11,12,7]),([w0,w8,w3,w115,w14],[1,2,4,12,23,6,3,29,8,15])]
noncomputable def s7_G4x20 : List StP :=[([w63,w0,w116,w3,w14],[16,13,6,2,3,8,4,30,9,32]),([w0,w8,w23,w3,w14],[0,1,2,3,4,5,8,10,12,38])]
noncomputable def s7_D4 : BTree StP :=(BN (BN (BN (BN (BL s7_G4x0) (BL s7_G4x1)) (BN (BN (BL s7_G4x2) (BL s7_G4x3)) (BN (BL s7_G4x4) (BL s7_G4x5)))) (BN (BL s7_G4x6) (BN (BL s7_G4x7) (BL s7_G4x8)))) (BN (BN (BL s7_G4x9) (BN (BN (BL s7_G4x10) (BL s7_G4x11)) (BN (BN (BL s7_G4x12) (BL s7_G4x13)) (BL s7_G4x14)))) (BN (BN (BL s7_G4x15) (BL s7_G4x16)) (BN (BN (BL s7_G4x17) (BL s7_G4x18)) (BN (BL s7_G4x19) (BL s7_G4x20))))))
set_option maxHeartbeats 0 in theorem s7_C4x0 : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C4x1 : K true s7_T s7_t 3 s7_D3 s7_G4x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C4x2 : K true s7_T s7_t 3 s7_D3 s7_G4x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C4x3 : K true s7_T s7_t 3 s7_D3 s7_G4x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C4x4 : K true s7_T s7_t 3 s7_D3 s7_G4x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C4x5 : K true s7_T s7_t 3 s7_D3 s7_G4x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C4x6 : K true s7_T s7_t 3 s7_D3 s7_G4x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C4x7 : K true s7_T s7_t 3 s7_D3 s7_G4x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C4x8 : K true s7_T s7_t 3 s7_D3 s7_G4x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C4x9 : K true s7_T s7_t 3 s7_D3 s7_G4x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C4x10 : K true s7_T s7_t 3 s7_D3 s7_G4x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C4x11 : K true s7_T s7_t 3 s7_D3 s7_G4x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C4x12 : K true s7_T s7_t 3 s7_D3 s7_G4x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C4x13 : K true s7_T s7_t 3 s7_D3 s7_G4x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C4x14 : K true s7_T s7_t 3 s7_D3 s7_G4x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C4x15 : K true s7_T s7_t 3 s7_D3 s7_G4x15 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C4x16 : K true s7_T s7_t 3 s7_D3 s7_G4x16 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C4x17 : K true s7_T s7_t 3 s7_D3 s7_G4x17 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C4x18 : K true s7_T s7_t 3 s7_D3 s7_G4x18 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C4x19 : K true s7_T s7_t 3 s7_D3 s7_G4x19 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C4x20 : K true s7_T s7_t 3 s7_D3 s7_G4x20 = true := by decide +kernel
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LN (LN (LN (LN (LL s7_B s7_W s7_I3 s7_C4x0) (LL s7_B s7_W s7_I3 s7_C4x1)) (LN (LN (LL s7_B s7_W s7_I3 s7_C4x2) (LL s7_B s7_W s7_I3 s7_C4x3)) (LN (LL s7_B s7_W s7_I3 s7_C4x4) (LL s7_B s7_W s7_I3 s7_C4x5)))) (LN (LL s7_B s7_W s7_I3 s7_C4x6) (LN (LL s7_B s7_W s7_I3 s7_C4x7) (LL s7_B s7_W s7_I3 s7_C4x8)))) (LN (LN (LL s7_B s7_W s7_I3 s7_C4x9) (LN (LN (LL s7_B s7_W s7_I3 s7_C4x10) (LL s7_B s7_W s7_I3 s7_C4x11)) (LN (LN (LL s7_B s7_W s7_I3 s7_C4x12) (LL s7_B s7_W s7_I3 s7_C4x13)) (LL s7_B s7_W s7_I3 s7_C4x14)))) (LN (LN (LL s7_B s7_W s7_I3 s7_C4x15) (LL s7_B s7_W s7_I3 s7_C4x16)) (LN (LN (LL s7_B s7_W s7_I3 s7_C4x17) (LL s7_B s7_W s7_I3 s7_C4x18)) (LN (LL s7_B s7_W s7_I3 s7_C4x19) (LL s7_B s7_W s7_I3 s7_C4x20))))))
noncomputable def s7_G5x0 : List StP :=[([w47,w117,w0,w8,w3,w14],[0,17,7,10,5,8,2,1,3,4,16,11,20,38,40,39,41,42]),([w47,w26,w0,w8,w3,w14],[0,1,7,10,5,8,15,3,4,17,16,25,11,13,38,40,39,41]),([w0,w8,w3,w20],[0,1,26,3,30,5,6,9,18,7,8,38,43,40])]
noncomputable def s7_G5x1 : List StP :=[([w24,w9,w0,w8,w3,w14],[0,12,10,8,13,18,6,1,3,4,19,5,22,38,40,39,41,42,45]),([w24,w5,w0,w8,w3,w14],[0,1,3,12,10,17,9,6,4,19,5,8,13,22,40,39,41,43]),([w24,w15,w0,w8,w3,w14],[0,1,8,12,10,6,17,24,3,4,19,5,13,42,43]),([w24,w0,w8,w7,w3,w14],[0,3,13,12,10,6,9,18,1,24,4,19,5,8,41,38,40]),([w118,w0,w8,w3,w14],[3,17,13,5,6,15,30,7,8,4,44,41,40,39,42,45]),([w9,w0,w8,w3,w14,w12],[0,5,10,8,13,18,1,3,4,16,29,12,22,38,40,39,41,42,45]),([w5,w0,w8,w3,w14,w12],[0,1,3,15,17,5,10,11,4,29,12,8,13,22,44,58,43]),([w15,w0,w8,w3,w14,w12],[0,1,8,5,10,17,24,3,4,16,29,12,13,40,42,39,43,44]),([w0,w8,w7,w3,w14,w12],[0,3,13,15,5,10,18,11,1,24,4,29,12,8,58,38,40]),([w0,w8,w3,w14,w12],[1,2,3,15,5,10,11,8,18,4,29,12,40,39,38,41,42,43,44,45])]
noncomputable def s7_G5x2 : List StP :=[([w29,w26,w0,w8,w3,w14],[0,1,30,3,11,9,10,13,4,17,5,16,25,8,38,39,41])]
noncomputable def s7_G5x3 : List StP :=[([w117,w0,w8,w3,w14,w119],[0,17,7,2,11,8,6,30,1,3,4,5,28,20,45,38,42]),([w26,w0,w8,w3,w14,w119],[0,1,30,13,7,11,8,15,3,4,17,5,25,28,10,40,38,39]),([w0,w8,w3,w25,w14],[0,1,2,3,5,6,15,7,4,44,41,42,39,40]),([w0,w8,w3,w16,w12],[0,3,5,26,10,6,9,11,8,18,13,1,4,29,40,38,39,43,50,58])]
noncomputable def s7_G5x4 : List StP :=[([w120,w0,w8,w3,w10,w14],[0,5,13,7,9,23,12,15,1,3,4,27,14,6,47,41,44]),([w90,w0,w8,w3,w10,w14],[0,1,5,7,9,17,12,15,3,4,27,26,6,13,44,47,43]),([w0,w8,w37,w3,w14],[0,1,2,7,18,11,12,9,6,3,45,43,40,38,39,41])]
noncomputable def s7_G5x5 : List StP :=[([w9,w0,w3,w10,w14],[0,5,27,8,9,13,12,23,6,15,22,1,4,32,45,41,42,43,47,52]),([w41,w0,w8,w3,w14],[0,1,5,6,7,18,2,3,17,9,45,39,40,38,41,42,44]),([w15,w0,w3,w10,w14],[0,5,6,1,27,17,23,8,9,12,15,3,4,13,47,42,54,43]),([w0,w8,w3,w40,w14],[0,1,2,5,9,8,12,7,11,23,4,44,42,40,38,39,41]),([w0,w8,w3,w10,w14],[1,2,5,6,7,9,12,23,15,3,4,27,44,42,47,39,40,41,43]),([w0,w8,w3,w10,w14,w16],[0,7,9,6,13,23,1,3,4,27,5,26,31,40,45,38,39,41,42])]
noncomputable def s7_G5x6 : List StP :=[([w120,w4,w0,w8,w3,w14],[0,3,7,8,5,23,12,13,1,4,14,21,9,6,38,41,43]),([w24,w0,w8,w10,w14],[0,1,13,9,12,6,7,15,10,17,23,18,3,4,5,43,39,42,44]),([w60,w0,w8,w3,w14],[0,1,7,18,9,8,2,12,17,5,40,39,44,45,38,41]),([w4,w0,w8,w3,w14,w16],[0,3,7,6,13,23,8,1,4,5,21,9,26,40,45,38,39,41,42]),([w121,w0,w8,w3,w10,w14],[5,6,1,7,9,23,12,3,4,27,17,45,47]),([w13,w0,w8,w3,w10,w14],[0,1,6,7,9,17,3,4,27,5,14,13,31,39,44,42,43,45]),([w0,w8,w48,w3,w14],[0,30,17,13,5,6,23,3,10,9,45,38,44,39,40,42]),([w0,w8,w122,w3,w14],[1,2,30,5,6,23,9,10,15,3,45,38,43,39,40])]
noncomputable def s7_G5x7 : List StP :=[([w4,w13,w0,w8,w3,w14],[0,1,6,3,7,8,17,4,5,14,21,9,13,39,43]),([w4,w90,w0,w8,w3,w14],[0,1,5,3,7,17,11,4,21,9,26,12,8,6,13,43,38,42,45]),([w13,w0,w8,w3,w12],[0,3,8,10,1,17,18,5,6,9,11,4,26,12,58,39,48,43]),([w0,w8,w3,w52,w14],[0,1,2,5,9,8,12,23,6,4,44,38,42,39,40]),([w0,w8,w3,w123,w10,w14],[1,2,7,9,15,12,3,4,27,5,44,40,43]),([w0,w8,w3,w14,w28],[0,3,30,17,13,18,9,6,8,7,5,40,38,44,39,42,45]),([w0,w8,w3,w14,w20],[0,1,2,3,30,15,18,7,8,5,40,38,43,42,45])]
noncomputable def s7_G5x8 : List StP :=[([w117,w0,w27,w8,w3,w14],[0,3,5,17,7,2,9,1,4,28,11,20,12,8,39,44,43]),([w4,w0,w8,w14,w12],[0,1,13,3,8,5,29,10,7,17,23,18,4,9,12,43,42,39,44]),([w26,w0,w27,w8,w3,w14],[0,1,30,13,3,5,9,4,17,25,28,11,12,8,39,43]),([w0,w8,w3,w56,w14],[0,1,2,3,5,6,15,10,18,4,44,39,45,38,41,42]),([w0,w8,w3,w35,w14],[0,1,2,3,5,6,15,10,8,4,44,39,41,42,45])]
noncomputable def s7_G5x9 : List StP :=[([w124,w0,w8,w3,w14],[3,17,13,5,6,15,30,10,4,41,44,45,39,40,42]),([w125,w0,w8,w3,w14,w12],[3,8,10,5,18,1,4,17,29,9,6,40,38,39]),([w0,w126,w8,w3,w14,w12],[1,2,3,5,10,11,4,29,9,12,44,43,45]),([w0,w8,w3,w50,w14],[0,1,2,3,5,15,12,18,11,8,4,44,38,39,42,45]),([w0,w8,w3,w14,w42],[0,1,2,3,7,18,8,5,15,11,40,43,45,38,39,41]),([w0,w8,w3,w14,w127],[1,2,5,6,7,18,9,8,3,4,12,40,38,41,44,45])]
noncomputable def s7_G5x10 : List StP :=[([w117,w29,w0,w8,w3,w14],[0,3,11,6,17,7,9,10,1,4,5,16,20,8,2,38,39,41]),([w0,w8,w3,w18,w14],[0,1,2,3,5,15,12,11,4,44,39,42,38,41]),([w0,w8,w10,w14,w12],[0,1,13,5,7,9,10,29,23,18,32,3,27,12,34,44,39,43,42])]
noncomputable def s7_G5x11 : List StP :=[([w95,w0,w8,w3,w14,w119],[0,1,4,13,11,23,8,6,3,30,17,5,28,20,45,41,42]),([w0,w6,w8,w3,w14,w16],[0,3,4,6,13,30,8,2,1,27,5,7,9,26,10,40,42,39]),([w0,w8,w3,w128,w14],[17,13,5,6,9,8,4,18,30,44,38,45,39,40,42]),([w0,w8,w3,w14,w91],[0,1,2,4,9,8,10,6,5,40,42,44,38,39,41]),([w0,w8,w3,w14,w96],[0,1,2,3,4,15,10,11,8,5,40,42,43,38,41])]
noncomputable def s7_G5x12 : List StP :=[([w100,w0,w8,w3,w14,w16],[0,4,9,6,13,30,2,1,3,5,21,7,26,10,15,50,40]),([w9,w0,w8,w72,w3,w14],[0,4,12,7,8,13,6,2,1,3,5,29,10,22,39,45,42]),([w5,w0,w8,w72,w3,w14],[0,1,3,15,4,12,7,5,29,8,10,6,13,22,39,41,38]),([w15,w0,w8,w72,w3,w14],[0,1,8,4,12,6,23,24,3,30,5,29,10,13,38,39,41,42]),([w129,w8,w3,w14],[1,2,4,5,8,7,15,11,12,10,38,42,52,40]),([w0,w8,w7,w72,w3,w14],[0,3,13,15,4,12,30,6,2,1,24,5,29,8,10,39,41]),([w0,w8,w130,w3,w14,w119],[1,2,4,11,8,6,15,3,7,28,12,40,44])]
noncomputable def s7_G5x13 : List StP :=[([w9,w0,w27,w3,w14],[0,4,10,5,13,8,3,9,12,2,1,16,22,15,52,56]),([w0,w131,w3,w14],[1,2,3,4,5,6,15,10,23,8,41,42,40,54]),([w0,w8,w18,w14],[0,1,13,3,4,5,32,10,7,29,12,39,42,44]),([w132,w8,w3,w14],[1,2,24,4,5,6,15,10,7,8,41,42,40,55])]
noncomputable def s7_G5x14 : List StP :=[([w120,w5,w8,w3,w14],[0,4,7,5,3,22,11,1,13,12,17,10,2,8,6,46,38,39,41]),([w29,w0,w8,w3,w133,w14],[0,3,11,4,17,18,2,1,30,5,16,25,23,8,39,41,38,42,45]),([w90,w8,w7,w3,w14],[0,4,24,15,5,10,11,13,1,18,17,7,12,2,8,6,55,38,41,42]),([w0,w8,w134,w3,w14],[4,5,6,13,10,3,7,9,2,1,24,8,45,38,40,55,43,44]),([w0,w8,w93,w3,w14],[0,1,2,4,5,6,7,15,10,3,45,38,39,43,44]),([w0,w8,w3,w46],[0,4,7,5,6,8,13,31,2,38,50,45,40])]
noncomputable def s7_G5x15 : List StP :=[([w47,w0,w8,w3,w16],[0,4,7,5,13,8,6,15,12,2,1,3,16,26,40,50,38,39]),([w135,w0,w8,w3,w14],[3,4,13,8,10,5,7,9,12,2,1,14,11,40,41,45,46,43,44]),([w136,w8,w3,w14],[1,2,3,4,5,6,7,8,9,10,38,39,45,46]),([w0,w27,w8,w3,w16],[0,4,7,3,13,6,5,9,12,2,1,11,26,8,50,59])]
noncomputable def s7_G5x16 : List StP :=[([w9,w29,w0,w3,w14],[0,4,10,3,13,16,8,6,9,2,1,5,22,31,45,52,41,42]),([w80,w0,w8,w3,w14],[0,4,17,13,5,6,7,8,18,3,45,41,44,39,40,42]),([w63,w0,w8,w3,w14],[0,4,11,13,7,6,10,2,1,3,5,16,45,41,52,38,40,43,44]),([w0,w8,w22,w3,w14],[0,1,2,4,5,7,6,12,18,3,45,41,43,39,40]),([w0,w8,w106,w3,w14],[0,1,2,4,11,7,8,6,10,3,5,28,45,39,41,43,44]),([w0,w22,w3,w14],[0,1,22,3,4,5,12,27,8,9,18,6,41,43,45])]
noncomputable def s7_G5x17 : List StP :=[([w78,w9,w0,w8,w3,w14],[0,4,5,7,8,13,2,1,3,19,16,12,10,22,52,38]),([w78,w5,w0,w8,w3,w14],[0,1,3,4,5,7,11,19,12,8,10,13,22,53,38,39,42]),([w78,w15,w0,w8,w3,w14],[0,1,8,4,5,23,24,3,19,30,16,12,10,13,54,38,41]),([w78,w0,w8,w7,w3,w14],[0,3,13,4,5,30,11,2,1,24,19,7,12,8,10,45,55,42]),([w78,w0,w8,w3,w16],[0,3,4,7,26,8,13,5,6,11,9,1,12,10,53,39,40,43,50]),([w137,w0,w8,w3,w14,w119],[1,13,4,11,8,6,15,30,5,7,28,9,40,43]),([w0,w8,w3,w138,w14],[3,17,13,5,8,4,12,23,11,9,30,38,44,40,39,42,45])]
noncomputable def s7_G5x18 : List StP :=[([w47,w0,w8,w3,w133,w14],[0,4,17,5,8,15,12,23,1,3,16,7,25,11,2,41,38,40]),([w139,w0,w8,w14],[1,3,4,5,6,7,8,13,17,9,10,39,42,43]),([w29,w15,w0,w3,w14],[0,4,10,1,16,6,3,8,23,17,9,5,13,15,54,57,41]),([w63,w0,w3,w14],[0,3,4,16,13,30,8,6,9,10,2,41,52,40,45]),([w0,w27,w8,w3,w133,w14],[0,3,5,4,17,2,12,1,30,25,28,11,23,8,42,44,43]),([w0,w8,w85,w3,w14],[0,1,2,4,5,6,7,8,3,45,39,44,38,41,42]),([w0,w8,w3,w14,w140],[1,2,3,4,15,10,5,11,23,8,12,40,41,43,42,45]),([w141,w8,w3,w14],[1,2,3,4,11,22,6,7,10,41,39,50,45])]
noncomputable def s7_G5x19 : List StP :=[([w9,w13,w8,w3,w14],[0,4,10,8,6,1,13,7,17,2,24,5,22,52,38,48,41])]
noncomputable def s7_G5x20 : List StP :=[([w120,w0,w6,w8,w3,w14],[0,3,4,8,10,5,13,11,2,1,27,14,7,9,6,38,42]),([w100,w90,w0,w8,w3,w14],[0,1,5,4,9,18,15,3,30,21,7,26,6,13,51,39,41,42]),([w29,w95,w0,w8,w3,w14],[0,1,4,3,11,6,18,30,17,5,16,20,23,8,13,41,45,38,42]),([w90,w0,w6,w8,w3,w14],[0,1,5,3,4,11,18,30,27,7,9,26,8,6,13,38,42,41])]
noncomputable def s7_G5x21 : List StP :=[([w47,w95,w0,w8,w3,w14],[0,1,4,5,8,23,12,13,3,17,16,7,11,20,41,42,38]),([w77,w0,w8,w3,w14],[0,3,4,17,13,15,10,12,23,8,5,40,41,44,39,42,45]),([w100,w13,w0,w8,w3,w14],[0,1,6,4,9,10,3,5,14,21,7,13,15,48,41,38]),([w41,w0,w8,w3,w14,w12],[1,2,3,5,10,11,17,7,29,9,6,44,42,43]),([w13,w0,w6,w8,w3,w14],[0,1,6,3,4,8,10,27,5,14,7,9,13,39,38,41,42])]
noncomputable def s7_G5x22 : List StP :=[([w47,w13,w0,w8,w3],[0,4,7,1,8,15,5,6,12,17,10,3,11,13,48,49,38]),([w137,w0,w8,w3,w14],[1,5,6,9,8,13,4,30,17,7,44,39,40,38,41,42,45]),([w95,w0,w27,w8,w3,w14],[0,1,4,13,3,5,12,30,17,28,11,20,23,8,42,43]),([w15,w8,w3,w14,w16],[0,4,8,6,7,13,1,23,10,17,2,3,5,26,50,41,54,38]),([w142,w0,w8,w3,w14,w119],[4,1,23,11,8,6,15,30,5,28,13,40,41,54]),([w0,w8,w143,w3],[1,2,3,4,5,6,7,8,9,10,38,39,45,48]),([w0,w8,w3,w14,w46],[0,4,8,13,7,15,10,2,1,3,5,31,40,38,50,41,43,44,45])]
noncomputable def s7_G5x23 : List StP :=[([w144,w0,w8,w3],[1,3,4,5,6,7,8,13,17,9,10,38,39,43]),([w145,w0,w8,w3,w10,w14],[5,6,1,7,9,23,12,30,27,17,8,45,41,42]),([w146,w0,w8,w3,w14,w12],[3,15,1,5,10,18,30,17,29,12,8,40,58]),([w0,w8,w3,w14,w73],[0,1,2,3,4,15,10,11,7,8,5,40,41,42,43,44]),([w0,w8,w3,w14,w83],[0,1,2,4,8,10,6,15,7,3,5,33,40,42,38,43,44]),([w0,w8,w3,w14,w119],[1,2,4,7,11,8,6,15,10,3,5,28,40,39,38,41,43,44])]
noncomputable def s7_G5x24 : List StP :=[([w120,w100,w0,w8,w3,w14],[0,4,9,10,5,13,15,2,1,3,14,21,7,6,40,46,39]),([w60,w0,w8,w3,w10,w14],[1,2,7,9,15,17,12,27,5,8,10,44,39,43]),([w100,w9,w0,w3,w14],[0,5,6,4,10,13,22,9,8,15,1,3,27,51,42,43,45,52]),([w147,w0,w8,w3,w14,w119],[4,7,11,8,6,15,1,3,28,13,40,38,48]),([w148,w0,w3,w14],[1,3,4,5,6,8,10,13,23,17,9,41,42,43]),([w0,w8,w3,w133,w14,w119],[0,4,17,2,11,23,8,15,1,3,30,5,25,28,18,40,39,41]),([w0,w8,w3,w109,w14],[0,1,2,4,11,12,7,15,6,3,45,39,43,38,41])]
noncomputable def s7_D5 : BTree StP :=(BN (BN (BN (BN (BL s7_G5x0) (BN (BN (BL s7_G5x1) (BL s7_G5x2)) (BL s7_G5x3))) (BN (BN (BL s7_G5x4) (BL s7_G5x5)) (BL s7_G5x6))) (BN (BL s7_G5x7) (BN (BL s7_G5x8) (BN (BL s7_G5x9) (BL s7_G5x10))))) (BN (BN (BL s7_G5x11) (BN (BN (BN (BL s7_G5x12) (BL s7_G5x13)) (BN (BL s7_G5x14) (BL s7_G5x15))) (BN (BN (BL s7_G5x16) (BL s7_G5x17)) (BN (BL s7_G5x18) (BL s7_G5x19))))) (BN (BN (BL s7_G5x20) (BL s7_G5x21)) (BN (BN (BL s7_G5x22) (BL s7_G5x23)) (BL s7_G5x24)))))
set_option maxHeartbeats 0 in theorem s7_C5x0 : K true s7_T s7_t 4 s7_D4 s7_G5x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x1 : K true s7_T s7_t 4 s7_D4 s7_G5x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x2 : K true s7_T s7_t 4 s7_D4 s7_G5x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x3 : K true s7_T s7_t 4 s7_D4 s7_G5x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x4 : K true s7_T s7_t 4 s7_D4 s7_G5x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x5 : K true s7_T s7_t 4 s7_D4 s7_G5x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x6 : K true s7_T s7_t 4 s7_D4 s7_G5x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x7 : K true s7_T s7_t 4 s7_D4 s7_G5x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x8 : K true s7_T s7_t 4 s7_D4 s7_G5x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x9 : K true s7_T s7_t 4 s7_D4 s7_G5x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x10 : K true s7_T s7_t 4 s7_D4 s7_G5x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x11 : K true s7_T s7_t 4 s7_D4 s7_G5x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x12 : K true s7_T s7_t 4 s7_D4 s7_G5x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x13 : K true s7_T s7_t 4 s7_D4 s7_G5x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x14 : K true s7_T s7_t 4 s7_D4 s7_G5x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x15 : K true s7_T s7_t 4 s7_D4 s7_G5x15 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x16 : K true s7_T s7_t 4 s7_D4 s7_G5x16 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x17 : K true s7_T s7_t 4 s7_D4 s7_G5x17 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x18 : K true s7_T s7_t 4 s7_D4 s7_G5x18 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x19 : K true s7_T s7_t 4 s7_D4 s7_G5x19 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x20 : K true s7_T s7_t 4 s7_D4 s7_G5x20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x21 : K true s7_T s7_t 4 s7_D4 s7_G5x21 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x22 : K true s7_T s7_t 4 s7_D4 s7_G5x22 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x23 : K true s7_T s7_t 4 s7_D4 s7_G5x23 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x24 : K true s7_T s7_t 4 s7_D4 s7_G5x24 = true := by decide +kernel
theorem s7_I5 : LevelNT true s7_T 5 s7_D5 := (LN (LN (LN (LN (LL s7_B s7_W s7_I4 s7_C5x0) (LN (LN (LL s7_B s7_W s7_I4 s7_C5x1) (LL s7_B s7_W s7_I4 s7_C5x2)) (LL s7_B s7_W s7_I4 s7_C5x3))) (LN (LN (LL s7_B s7_W s7_I4 s7_C5x4) (LL s7_B s7_W s7_I4 s7_C5x5)) (LL s7_B s7_W s7_I4 s7_C5x6))) (LN (LL s7_B s7_W s7_I4 s7_C5x7) (LN (LL s7_B s7_W s7_I4 s7_C5x8) (LN (LL s7_B s7_W s7_I4 s7_C5x9) (LL s7_B s7_W s7_I4 s7_C5x10))))) (LN (LN (LL s7_B s7_W s7_I4 s7_C5x11) (LN (LN (LN (LL s7_B s7_W s7_I4 s7_C5x12) (LL s7_B s7_W s7_I4 s7_C5x13)) (LN (LL s7_B s7_W s7_I4 s7_C5x14) (LL s7_B s7_W s7_I4 s7_C5x15))) (LN (LN (LL s7_B s7_W s7_I4 s7_C5x16) (LL s7_B s7_W s7_I4 s7_C5x17)) (LN (LL s7_B s7_W s7_I4 s7_C5x18) (LL s7_B s7_W s7_I4 s7_C5x19))))) (LN (LN (LL s7_B s7_W s7_I4 s7_C5x20) (LL s7_B s7_W s7_I4 s7_C5x21)) (LN (LN (LL s7_B s7_W s7_I4 s7_C5x22) (LL s7_B s7_W s7_I4 s7_C5x23)) (LL s7_B s7_W s7_I4 s7_C5x24)))))
noncomputable def s7_G6x0 : List StP :=[([w24,w0,w8,w3,w14],[0,1,3,2,9,12,10,8,6,17,18,4,5,19,43,39,40,38,41,42]),([w117,w0,w8,w3,w14],[0,3,5,6,8,7,17,10,2,9,1,4,20,38,43,44,39,41,42]),([w4,w0,w8,w3,w14],[0,1,5,6,2,3,7,17,8,23,4,21,9,43,42,45,38,39,41]),([w26,w0,w8,w3,w14],[0,3,5,6,15,1,7,13,10,8,4,17,25,38,43,39,42]),([w0,w8,w3,w10,w14],[0,1,2,5,6,7,9,12,23,15,3,4,27,42,43,44,45,38,39,41]),([w0,w8,w3,w14,w12],[0,1,2,3,15,5,10,11,8,18,4,29,12,39,40,43,44,38,41,42])]
noncomputable def s7_G6x1 : List StP :=[([w47,w0,w8,w3,w14],[0,1,4,7,2,5,8,15,12,10,3,11,16,42,39,40,38,41,43]),([w9,w0,w8,w3,w14],[0,4,5,7,6,8,13,10,2,1,3,22,38,42,45,39,41,43]),([w5,w0,w8,w3,w14],[0,4,5,7,6,1,3,11,15,17,10,8,13,22,41,42,39,43]),([w15,w0,w8,w3,w14],[0,4,5,6,7,1,8,23,17,10,3,13,24,42,38,39,43]),([w0,w27,w8,w3,w14],[0,1,2,4,3,5,7,12,9,10,11,8,28,39,42,38,41,43]),([w0,w8,w7,w3,w14],[0,4,5,6,10,3,13,15,7,2,1,24,8,41,42,45,38,39,43]),([w0,w8,w72,w3,w14],[0,1,2,3,15,4,12,7,6,8,5,10,29,39,43,38,41,42])]
noncomputable def s7_G6x2 : List StP :=[([w120,w0,w8,w3,w14],[0,3,4,8,10,5,2,7,9,11,12,13,1,6,14,38,39,40,41,42,43]),([w90,w0,w8,w3,w14],[0,3,4,15,1,18,5,7,8,17,11,12,6,13,26,38,39,42,43])]
noncomputable def s7_G6x3 : List StP :=[([w78,w0,w8,w3,w14],[0,1,3,8,13,4,5,7,17,11,9,19,12,10,39,43,44,38,41,42]),([w29,w0,w8,w3,w14],[0,1,4,10,2,3,11,6,7,9,5,16,8,39,42,45,38,41,43]),([w13,w0,w8,w3,w14],[0,3,4,8,10,1,6,7,17,9,5,14,13,39,41,42,43]),([w0,w8,w3,w133,w14],[0,3,5,8,6,4,17,12,2,23,9,18,1,7,25,41,43,44,38,39,42])]
noncomputable def s7_G6x4 : List StP :=[([w100,w0,w8,w3,w14],[0,1,5,6,13,4,9,10,17,15,3,7,21,42,43,44,38,39,41]),([w95,w0,w8,w3,w14],[0,3,5,6,1,4,8,13,23,9,18,17,7,20,41,43,39,42]),([w0,w6,w8,w3,w14],[0,1,2,5,6,3,4,11,8,10,7,9,27,42,43,38,39,41]),([w0,w8,w3,w14,w16],[0,3,4,7,8,6,13,10,9,2,1,5,26,41,39,40,38,42,43]),([w0,w8,w3,w14,w119],[0,1,2,4,7,11,8,6,15,10,3,5,28,39,40,42,45,38,41,43])]
noncomputable def s7_D6 : BTree StP :=(BN (BL s7_G6x0) (BN (BN (BL ([] : List StP)) (BN (BN (BL s7_G6x1) (BL s7_G6x2)) (BL s7_G6x3))) (BL s7_G6x4)))
set_option maxHeartbeats 0 in theorem s7_C6x0 : K true s7_T s7_t 5 s7_D5 s7_G6x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C6x1 : K true s7_T s7_t 5 s7_D5 s7_G6x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C6x2 : K true s7_T s7_t 5 s7_D5 s7_G6x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C6x3 : K true s7_T s7_t 5 s7_D5 s7_G6x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C6x4 : K true s7_T s7_t 5 s7_D5 s7_G6x4 = true := by decide +kernel
theorem s7_I6 : LevelNT true s7_T 6 s7_D6 := (LN (LL s7_B s7_W s7_I5 s7_C6x0) (LN (LN levelEmpty (LN (LN (LL s7_B s7_W s7_I5 s7_C6x1) (LL s7_B s7_W s7_I5 s7_C6x2)) (LL s7_B s7_W s7_I5 s7_C6x3))) (LL s7_B s7_W s7_I5 s7_C6x4)))
noncomputable def s7_G7x0 : List StP :=[([w0,w8,w3,w14],[0,1,2,3,4,5,6,7,8,9,10])]
noncomputable def s7_D7 : BTree StP :=(BL s7_G7x0)
set_option maxHeartbeats 0 in theorem s7_C7x0 : K true s7_T s7_t 6 s7_D6 s7_G7x0 = true := by decide +kernel
theorem s7_I7 : LevelNT true s7_T 7 s7_D7 := (LL s7_B s7_W s7_I6 s7_C7x0)
theorem s7_L : LowN true s7_R s7_T 8 := lowSearchT s7_B s7_I7 5 (rfl)
def s8_T : Nat := 0x6060606060606060606060606060606
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := []
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  intro s hs; cases hs
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s8_t : Tabs := (0,6,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RL (1,0)) (RL (2,0))) (RL (1,5))) (RN (RN (RL (1,3)) (RL (2,3))) (RL (2,6)))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D0 : BTree StP := BL []
theorem s8_I0 : LevelNT true s8_T 0 s8_D0 := levelEmpty
noncomputable def s8_G1x0 : List StP :=[([w117,w100],[1,6]),([w133,w10],[1,6])]
noncomputable def s8_D1 : BTree StP :=(BL s8_G1x0)
set_option maxHeartbeats 0 in theorem s8_C1x0 : K true s8_T s8_t 0 s8_D0 s8_G1x0 = true := by decide +kernel
theorem s8_I1 : LevelNT true s8_T 1 s8_D1 := (LL s8_B s8_W s8_I0 s8_C1x0)
noncomputable def s8_G2x0 : List StP :=[([w117,w8,w3],[0,2,5,3,4]),([w100,w0,w3],[0,1,6,3,4]),([w0,w3,w10],[0,1,6,3,4]),([w8,w3,w133],[0,2,5,3,4])]
noncomputable def s8_D2 : BTree StP :=(BL s8_G2x0)
set_option maxHeartbeats 0 in theorem s8_C2x0 : K true s8_T s8_t 1 s8_D1 s8_G2x0 = true := by decide +kernel
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := (LL s8_B s8_W s8_I1 s8_C2x0)
noncomputable def s8_G3x0 : List StP :=[([w0,w8,w3],[0,1,2,3,4,5,6])]
noncomputable def s8_D3 : BTree StP :=(BL s8_G3x0)
set_option maxHeartbeats 0 in theorem s8_C3x0 : K true s8_T s8_t 2 s8_D2 s8_G3x0 = true := by decide +kernel
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := (LL s8_B s8_W s8_I2 s8_C3x0)
theorem s8_L : LowN true s8_R s8_T 4 := lowSearchT s8_B s8_I3 63 (rfl)
def s9_T : Nat := 0x3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := []
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  intro s hs; cases hs
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s9_t : Tabs := (0,6,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RL (1,0)) (RL (3,7))) (RL (5,7))) (RN (RN (RL (2,0)) (RL (4,0))) (RL (2,6)))),RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D0 : BTree StP := BL []
theorem s9_I0 : LevelNT true s9_T 0 s9_D0 := levelEmpty
noncomputable def s9_G1x0 : List StP :=[([w8,w128],[1,4]),([w48,w3],[1,3])]
noncomputable def s9_D1 : BTree StP :=(BL s9_G1x0)
set_option maxHeartbeats 0 in theorem s9_C1x0 : K true s9_T s9_t 0 s9_D0 s9_G1x0 = true := by decide +kernel
theorem s9_I1 : LevelNT true s9_T 1 s9_D1 := (LL s9_B s9_W s9_I0 s9_C1x0)
noncomputable def s9_G2x0 : List StP :=[([w117,w8,w3],[0,2,3,1,5]),([w9,w8,w3],[0,4,6,1,3]),([w8,w7,w3],[4,6,2]),([w8,w3,w133],[2,3,4])]
noncomputable def s9_D2 : BTree StP :=(BL s9_G2x0)
set_option maxHeartbeats 0 in theorem s9_C2x0 : K true s9_T s9_t 1 s9_D1 s9_G2x0 = true := by decide +kernel
theorem s9_I2 : LevelNT true s9_T 2 s9_D2 := (LL s9_B s9_W s9_I1 s9_C2x0)
noncomputable def s9_G3x0 : List StP :=[([w0,w8,w3],[0,1,2,3,4,5,6])]
noncomputable def s9_D3 : BTree StP :=(BL s9_G3x0)
set_option maxHeartbeats 0 in theorem s9_C3x0 : K true s9_T s9_t 2 s9_D2 s9_G3x0 = true := by decide +kernel
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := (LL s9_B s9_W s9_I2 s9_C3x0)
theorem s9_L : LowN true s9_R s9_T 4 := lowSearchT s9_B s9_I3 63 (rfl)
def s10_T : Nat := 0x38e038e038e038e038e038e038e038e
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,3,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0,1,2]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,3,[3,2,1])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s10_B s8_B s8_L rfl,mkSlice (w:=0) s10_B s9_B s9_L rfl,mkSlice (w:=0) s10_B s3_B s3_L rfl,mkSliceN (w:=1) s10_B s5_B s5_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (1,[(1,0,2)]))) (RL (3,[]))) (RN (RN (RL (2,[])) (RL (1,[(1,0,1)]))) (RL (0,[(1,0,2)])))) (RN (RN (RN (RL (1,[])) (RL (0,[(2,1,2)]))) (RL (0,[(2,0,2)]))) (RN (RL (1,[(2,0,2)])) (RL (0,[(1,1,2)])))))
def s10_t : Tabs := (11,26,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RN (RN (RL (1,0)) (RL (9,13))) (RN (RL (7,5)) (RL (8,4)))) (RN (RN (RL (2,6)) (RL (3,10))) (RL (1,11)))) (RN (RN (RN (RL (2,0)) (RL (2,4))) (RL (8,12))) (RN (RN (RL (9,11)) (RL (7,11))) (RL (3,0))))) (RN (RN (RN (RN (RL (1,5)) (RL (1,4))) (RN (RL (8,0)) (RL (3,14)))) (RN (RN (RL (7,15)) (RL (7,13))) (RL (8,14)))) (RN (RN (RN (RL (2,10)) (RL (3,11))) (RL (8,10))) (RN (RN (RL (7,6)) (RL (8,13))) (RL (9,10)))))),RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D1 : BTree StP := BL []
theorem s10_I1 : LevelNT true s10_T 1 s10_D1 := levelEmpty
noncomputable def s10_G2x0 : List StP :=[([w47,w3,w98],[1,8,2,5]),([w47,w149,w16],[1,8,2,5])]
noncomputable def s10_D2 : BTree StP :=(BL s10_G2x0)
set_option maxHeartbeats 0 in theorem s10_C2x0 : K true s10_T s10_t 1 s10_D1 s10_G2x0 = true := by decide +kernel
theorem s10_I2 : LevelNT true s10_T 2 s10_D2 := (LL s10_B s10_W s10_I1 s10_C2x0)
noncomputable def s10_G3x0 : List StP :=[([w120,w8,w10,w12],[1,8,5,10,3]),([w47,w0,w10,w12],[1,8,5,10,3]),([w47,w3,w10,w16],[1,8,19,23,2,3]),([w60,w8,w3,w16],[1,8,13,9,2,26])]
noncomputable def s10_G3x1 : List StP :=[([w47,w63,w3,w16],[2,5,3,21,1,9]),([w47,w131,w3,w16],[0,2,3,6,5,13,8]),([w0,w8,w3,w150],[2,5,13,3,1,21]),([w0,w8,w149,w14],[1,2,3,20,10,5,9]),([w151,w8,w10,w14],[1,4,10,5,14])]
noncomputable def s10_G3x2 : List StP :=[([w152,w8,w3,w14],[2,9,12,11,4]),([w47,w100,w3,w16],[0,1,21,9,8,13,5]),([w47,w63,w0,w3],[2,5,8,1,13,3,15,9]),([w88,w8,w3,w14],[1,2,4,9,8,10,23,14]),([w8,w3,w98,w14],[0,1,2,3,4,5,6,9]),([w8,w149,w14,w16],[0,2,3,5,21,9,10,11])]
noncomputable def s10_D3 : BTree StP :=(BN (BL s10_G3x0) (BN (BL s10_G3x1) (BL s10_G3x2)))
set_option maxHeartbeats 0 in theorem s10_C3x0 : K true s10_T s10_t 2 s10_D2 s10_G3x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C3x1 : K true s10_T s10_t 2 s10_D2 s10_G3x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C3x2 : K true s10_T s10_t 2 s10_D2 s10_G3x2 = true := by decide +kernel
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := (LN (LL s10_B s10_W s10_I2 s10_C3x0) (LN (LL s10_B s10_W s10_I2 s10_C3x1) (LL s10_B s10_W s10_I2 s10_C3x2)))
noncomputable def s10_G4x0 : List StP :=[([w118,w0,w8,w3,w14],[3,20,8,6,7,5,1,2,9,31,36]),([w0,w8,w3,w25,w14],[1,4,9,8,7,20,6,2])]
noncomputable def s10_G4x1 : List StP :=[([w120,w8,w3,w10,w14],[0,1,4,8,10,5,2,3,19,21,9]),([w47,w0,w3,w10,w14],[0,1,8,10,5,2,13,3,19,4,9,12]),([w60,w0,w8,w3,w14],[0,1,5,17,9,12,8,4,10]),([w41,w0,w8,w3,w14],[1,5,17,4,3,13,21,9,8,10,27,28,31]),([w0,w8,w3,w40,w14],[1,9,12,6,10,8,2]),([w0,w3,w10,w14,w119],[1,8,4,9,22,12,2,19,5,10,29]),([w8,w3,w10,w14,w16],[0,1,21,8,5,9,2,3,19,4,23,29])]
noncomputable def s10_G4x2 : List StP :=[([w120,w8,w3,w12],[0,1,8,3,9,4,11,10,2,30,34,29]),([w47,w0,w8,w3,w12],[0,1,8,6,12,10,11,2,13,3,23,28]),([w124,w0,w8,w3,w14],[4,9,8,6,7,1,2,11,16,24,31]),([w118,w8,w3,w14,w16],[3,12,5,21,6,1,2,9,8,31,36]),([w0,w8,w3,w14,w127],[1,8,4,5,11,2,3,21,9,10,12]),([w0,w8,w10,w14,w12],[0,1,8,23,5,9,11,3,19,4,25,29])]
noncomputable def s10_G4x3 : List StP :=[([w100,w0,w8,w10,w14],[0,1,4,10,8,19,5,21,14,27]),([w100,w0,w3,w14,w119],[1,2,11,4,22,8,3,5,10,12,16]),([w100,w8,w3,w14,w16],[0,1,21,8,6,9,2,3,5,4,14,31]),([w0,w8,w3,w14,w91],[1,2,9,12,11,4,21,6,27,31])]
noncomputable def s10_G4x4 : List StP :=[([w47,w0,w8,w3,w16],[0,2,5,13,20,10,12,1,3,21,27]),([w47,w0,w8,w3,w119],[1,8,2,5,13,22,27]),([w47,w8,w3,w16],[0,1,8,2,5,13,21,6,3,27,29]),([w135,w0,w8,w3,w14],[2,9,12,11,8,1,4,10,27,31]),([w100,w151,w8,w3,w14],[0,4,10,1,8,2,9,6,14,16,27]),([w0,w131,w8,w3,w14],[0,1,2,20,10,5,3,9,8,23,31,28])]
noncomputable def s10_G4x5 : List StP :=[([w80,w0,w8,w3,w14],[0,2,4,5,8,3,6,1,15,9,10,28,29]),([w63,w0,w8,w3,w14],[0,2,4,5,8,3,6,1,15,9,10,27,29]),([w0,w8,w133,w10,w14],[4,2,9,20,5,8,10,1,18,3,19,33])]
noncomputable def s10_G4x6 : List StP :=[([w120,w100,w8,w3,w14],[0,1,4,8,10,2,3,5,21,9,11,14,27]),([w47,w100,w0,w3,w14],[0,1,2,12,9,10,8,13,5,4,11,16,28]),([w77,w0,w8,w3,w14],[2,3,8,11,9,4,1,20,10,27,31]),([w100,w153,w8,w3,w14],[4,6,1,8,9,2,3,5,10,14,31]),([w0,w126,w8,w3,w14],[1,2,6,10,8,3,19,5,9,29])]
noncomputable def s10_G4x7 : List StP :=[([w154,w0,w8,w3,w14],[1,2,9,12,11,3,5,4,6,10,27,31]),([w137,w0,w8,w3,w14],[1,4,9,12,6,8,5,27,31]),([w63,w8,w3,w14,w16],[0,2,5,21,3,1,4,15,9,8,23,27,29]),([w0,w155,w8,w3,w14],[1,2,4,8,6,3,19,5,9,10,27]),([w0,w8,w3,w14,w73],[1,2,9,12,11,4,20,8,27,31]),([w151,w8,w3,w14],[0,1,2,4,9,8,10,11,16,6,31,37]),([w131,w8,w3,w14,w16],[0,2,21,5,3,1,9,8,23,10,27,29,31,35])]
noncomputable def s10_D4 : BTree StP :=(BN (BN (BN (BL s10_G4x0) (BL s10_G4x1)) (BL s10_G4x2)) (BN (BN (BL s10_G4x3) (BN (BL s10_G4x4) (BL s10_G4x5))) (BN (BL s10_G4x6) (BL s10_G4x7))))
set_option maxHeartbeats 0 in theorem s10_C4x0 : K true s10_T s10_t 3 s10_D3 s10_G4x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C4x1 : K true s10_T s10_t 3 s10_D3 s10_G4x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C4x2 : K true s10_T s10_t 3 s10_D3 s10_G4x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C4x3 : K true s10_T s10_t 3 s10_D3 s10_G4x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C4x4 : K true s10_T s10_t 3 s10_D3 s10_G4x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C4x5 : K true s10_T s10_t 3 s10_D3 s10_G4x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C4x6 : K true s10_T s10_t 3 s10_D3 s10_G4x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C4x7 : K true s10_T s10_t 3 s10_D3 s10_G4x7 = true := by decide +kernel
theorem s10_I4 : LevelNT true s10_T 4 s10_D4 := (LN (LN (LN (LL s10_B s10_W s10_I3 s10_C4x0) (LL s10_B s10_W s10_I3 s10_C4x1)) (LL s10_B s10_W s10_I3 s10_C4x2)) (LN (LN (LL s10_B s10_W s10_I3 s10_C4x3) (LN (LL s10_B s10_W s10_I3 s10_C4x4) (LL s10_B s10_W s10_I3 s10_C4x5))) (LN (LL s10_B s10_W s10_I3 s10_C4x6) (LL s10_B s10_W s10_I3 s10_C4x7))))
noncomputable def s10_G5x0 : List StP :=[([w0,w8,w3,w10,w14],[0,1,4,8,10,5,9,6,2,3,19,28,33,29,31]),([w0,w8,w3,w14,w12],[0,1,3,9,8,6,11,12,17,2,4,23,29,28,34,31])]
noncomputable def s10_G5x1 : List StP :=[([w120,w8,w3,w14],[0,2,3,11,9,4,1,8,10,5,7,6,29,27,30]),([w47,w0,w8,w3,w14],[0,1,2,5,8,10,7,11,12,3,4,13,29,27,28,31]),([w5,w0,w8,w3,w14],[0,2,4,5,6,9,1,7,10,11,3,8,15,31,27,28,29]),([w0,w8,w7,w3,w14],[0,2,4,11,9,8,10,6,7,5,1,3,16,31,27,28,29]),([w0,w8,w3,w133,w14],[0,3,4,9,6,2,8,10,12,17,1,5,18,31,27,28,29])]
noncomputable def s10_G5x2 : List StP :=[([w100,w0,w8,w3,w14],[0,1,4,6,9,2,8,11,10,3,5,14,28,32,29,31,27]),([w0,w8,w3,w14,w16],[0,2,3,7,5,6,11,9,20,1,4,21,31,27,28,29]),([w0,w8,w3,w14,w119],[0,1,2,5,8,4,6,12,11,7,3,10,22,29,27,28,31]),([w8,w3,w14,w16],[0,2,3,12,5,21,1,8,6,9,11,4,29,31,35,27])]
noncomputable def s10_D5 : BTree StP :=(BN (BL s10_G5x0) (BN (BL s10_G5x1) (BL s10_G5x2)))
set_option maxHeartbeats 0 in theorem s10_C5x0 : K true s10_T s10_t 4 s10_D4 s10_G5x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C5x1 : K true s10_T s10_t 4 s10_D4 s10_G5x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s10_C5x2 : K true s10_T s10_t 4 s10_D4 s10_G5x2 = true := by decide +kernel
theorem s10_I5 : LevelNT true s10_T 5 s10_D5 := (LN (LL s10_B s10_W s10_I4 s10_C5x0) (LN (LL s10_B s10_W s10_I4 s10_C5x1) (LL s10_B s10_W s10_I4 s10_C5x2)))
noncomputable def s10_G6x0 : List StP :=[([w0,w8,w3,w14],[0,1,2,3,4,5,6,7,8,9,10,11,27,28,29])]
noncomputable def s10_D6 : BTree StP :=(BL s10_G6x0)
set_option maxHeartbeats 0 in theorem s10_C6x0 : K true s10_T s10_t 5 s10_D5 s10_G6x0 = true := by decide +kernel
theorem s10_I6 : LevelNT true s10_T 6 s10_D6 := (LL s10_B s10_W s10_I5 s10_C6x0)
theorem s10_L : LowN true s10_R s10_T 7 := lowSearchT s10_B s10_I6 5 (rfl)
def s11_T : Nat := 0x6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := []
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  intro s hs; cases hs
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s11_t : Tabs := (0,5,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RL (1,0)) (RL (3,7))) (RL (2,0))) (RN (RL (6,7)) (RL (5,7)))),RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D0 : BTree StP := BL []
theorem s11_I0 : LevelNT true s11_T 0 s11_D0 := levelEmpty
noncomputable def s11_G1x0 : List StP :=[([w153,w8],[1,5]),([w0,w156],[1,2])]
noncomputable def s11_D1 : BTree StP :=(BL s11_G1x0)
set_option maxHeartbeats 0 in theorem s11_C1x0 : K true s11_T s11_t 0 s11_D0 s11_G1x0 = true := by decide +kernel
theorem s11_I1 : LevelNT true s11_T 1 s11_D1 := (LL s11_B s11_W s11_I0 s11_C1x0)
noncomputable def s11_G2x0 : List StP :=[([w117,w0,w8],[0,3,4,1,5]),([w100,w0,w8],[0,1,2,3,5]),([w26,w0,w8],[3,4,2]),([w0,w6,w8],[1,2,4])]
noncomputable def s11_D2 : BTree StP :=(BL s11_G2x0)
set_option maxHeartbeats 0 in theorem s11_C2x0 : K true s11_T s11_t 1 s11_D1 s11_G2x0 = true := by decide +kernel
theorem s11_I2 : LevelNT true s11_T 2 s11_D2 := (LL s11_B s11_W s11_I1 s11_C2x0)
noncomputable def s11_G3x0 : List StP :=[([w0,w8,w3],[0,1,2,3,4,5])]
noncomputable def s11_D3 : BTree StP :=(BL s11_G3x0)
set_option maxHeartbeats 0 in theorem s11_C3x0 : K true s11_T s11_t 2 s11_D2 s11_G3x0 = true := by decide +kernel
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := (LL s11_B s11_W s11_I2 s11_C3x0)
theorem s11_L : LowN true s11_R s11_T 4 := lowSearchT s11_B s11_I3 63 (rfl)
def s12_T : Nat := 0x83c683c683c683c683c683c683c683c6
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,3,1]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[1,2,0]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[1,2,0]),(0xcccccccccccccccccccccccccccccccc,3,[3,0,2])]
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s12_B s1_B s1_L rfl,mkSlice (w:=0) s12_B s2_B s2_L rfl,mkSliceN (w:=8) s12_B s11_B s11_L rfl,mkSlice (w:=0) s12_B s4_B s4_L rfl,mkSliceN (w:=2) s12_B s6_B s6_L rfl,by simp⟩
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (0,[(1,0,1)]))) (RL (4,[]))) (RN (RL (2,[])) (RL (1,[(3,0,1)])))) (RN (RN (RN (RL (1,[])) (RL (1,[(1,0,1)]))) (RL (2,[(2,0,2)]))) (RN (RL (3,[])) (RL (3,[(1,1,2)])))))
def s12_t : Tabs := (10,22,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RN (RN (RL (1,0)) (RL (1,4))) (RL (6,14))) (RN (RN (RL (2,10)) (RL (8,11))) (RL (2,3)))) (RN (RN (RN (RL (1,3)) (RL (2,4))) (RL (8,12))) (RN (RL (8,10)) (RL (7,4))))) (RN (RN (RN (RN (RL (15,14)) (RL (7,3))) (RL (8,0))) (RN (RN (RL (15,11)) (RL (8,13))) (RL (6,0)))) (RN (RN (RN (RL (1,5)) (RL (6,3))) (RL (15,13))) (RN (RL (6,4)) (RL (6,5)))))),RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D1 : BTree StP := BL []
theorem s12_I1 : LevelNT true s12_T 1 s12_D1 := levelEmpty
noncomputable def s12_G2x0 : List StP :=[([w5,w157,w8],[1,5,19])]
noncomputable def s12_D2 : BTree StP :=(BL s12_G2x0)
set_option maxHeartbeats 0 in theorem s12_C2x0 : K true s12_T s12_t 1 s12_D1 s12_G2x0 = true := by decide +kernel
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := (LL s12_B s12_W s12_I1 s12_C2x0)
noncomputable def s12_G3x0 : List StP :=[([w5,w1,w8,w16],[0,1,5,4,18,14,2]),([w5,w8,w25,w16],[1,5,3,12,19,32]),([w121,w8,w3,w16],[1,9,3,8,4,11,2]),([w151,w8,w3,w16],[3,8,4,13,9,11])]
noncomputable def s12_D3 : BTree StP :=(BL s12_G3x0)
set_option maxHeartbeats 0 in theorem s12_C3x0 : K true s12_T s12_t 2 s12_D2 s12_G3x0 = true := by decide +kernel
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := (LL s12_B s12_W s12_I2 s12_C3x0)
noncomputable def s12_G4x0 : List StP :=[([w124,w0,w8,w3,w14],[3,13,5,8,2,9,4,10]),([w13,w0,w8,w3,w10],[1,5,13,10,18,3,4,19,8,9,2,31]),([w0,w8,w3,w25,w14],[1,2,3,12,5,9,10,4]),([w0,w8,w3,w10,w16],[0,5,2,10,18,8,1,3,4,19,9,12,31])]
noncomputable def s12_G4x1 : List StP :=[([w100,w13,w0,w8,w3],[1,5,13,9,4,8,3,14,18,10,11,2]),([w5,w0,w1,w8,w14],[0,5,4,10,1,6,3,13,14,15,11,31]),([w5,w8,w3,w133,w14],[5,1,17,10,6,2,3,8,9,11,20,21,24]),([w5,w8,w3,w16],[0,1,9,4,3,2,18,12,8,28,32,23]),([w121,w0,w8,w3,w14],[0,3,4,5,8,10,1,13,9,11,22,31])]
noncomputable def s12_G4x2 : List StP :=[([w158,w0,w8,w3,w14],[5,1,2,9,3,12,13,7,31]),([w100,w0,w8,w3,w16],[0,5,2,9,8,4,12,1,3,14,18,11,23]),([w5,w0,w8,w25,w14],[0,5,10,1,3,4,19,18,15,11,2,24]),([w13,w8,w3,w133],[3,5,9,7,17,1,20,13,8,10,11,30,23]),([w0,w151,w8,w3,w14],[0,3,4,5,8,11,10,1,13]),([w0,w155,w8,w3,w14],[1,2,4,6,5,9,10,3]),([w0,w8,w25,w14],[1,2,3,4,5,10,19,11,18,12,31])]
noncomputable def s12_D4 : BTree StP :=(BN (BL s12_G4x0) (BN (BL s12_G4x1) (BL s12_G4x2)))
set_option maxHeartbeats 0 in theorem s12_C4x0 : K true s12_T s12_t 3 s12_D3 s12_G4x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C4x1 : K true s12_T s12_t 3 s12_D3 s12_G4x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C4x2 : K true s12_T s12_t 3 s12_D3 s12_G4x2 = true := by decide +kernel
theorem s12_I4 : LevelNT true s12_T 4 s12_D4 := (LN (LL s12_B s12_W s12_I3 s12_C4x0) (LN (LL s12_B s12_W s12_I3 s12_C4x1) (LL s12_B s12_W s12_I3 s12_C4x2)))
noncomputable def s12_G5x0 : List StP :=[([w100,w0,w8,w3,w14],[0,1,5,2,9,8,4,12,11,13,10,3,6,14,24,23,25,26,27]),([w5,w0,w8,w3,w14],[0,4,5,1,3,10,11,12,9,6,13,8,15,23,24,28,26,27]),([w13,w0,w8,w3],[0,3,4,7,11,1,5,8,13,9,10,6,2,23,26,29]),([w0,w8,w7,w3,w14],[0,4,5,11,3,13,10,12,2,9,6,1,8,16,27,23,24,25,26]),([w0,w8,w3,w133,w14],[0,3,5,7,4,9,2,6,8,10,1,11,17,23,30,24,25,27]),([w0,w8,w3,w10,w14],[0,1,2,5,10,6,8,12,9,18,3,4,19,27,24,31,25,26]),([w0,w8,w3,w16],[0,3,8,4,5,2,9,11,18,10,1,23,25,32])]
noncomputable def s12_D5 : BTree StP :=(BL s12_G5x0)
set_option maxHeartbeats 0 in theorem s12_C5x0 : K true s12_T s12_t 4 s12_D4 s12_G5x0 = true := by decide +kernel
theorem s12_I5 : LevelNT true s12_T 5 s12_D5 := (LL s12_B s12_W s12_I4 s12_C5x0)
noncomputable def s12_G6x0 : List StP :=[([w0,w8,w3,w14],[0,1,2,3,4,5,6,7,8,9,10,11,23,24,25,26])]
noncomputable def s12_D6 : BTree StP :=(BL s12_G6x0)
set_option maxHeartbeats 0 in theorem s12_C6x0 : K true s12_T s12_t 5 s12_D5 s12_G6x0 = true := by decide +kernel
theorem s12_I6 : LevelNT true s12_T 6 s12_D6 := (LL s12_B s12_W s12_I5 s12_C6x0)
theorem s12_L : LowN true s12_R s12_T 7 := lowSearchT s12_B s12_I6 5 (rfl)
def s13_T : Nat := 0xbebebebebebebebebebebebebebebebe
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := []
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  intro s hs; cases hs
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s13_t : Tabs := (0,6,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RL (1,0)) (RL (4,0))) (RL (2,0))) (RN (RN (RL (7,6)) (RL (4,6))) (RL (2,6)))),RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D0 : BTree StP := BL []
theorem s13_I0 : LevelNT true s13_T 0 s13_D0 := levelEmpty
noncomputable def s13_G1x0 : List StP :=[([w5,w133],[1,4]),([w95,w7],[1,6])]
noncomputable def s13_D1 : BTree StP :=(BL s13_G1x0)
set_option maxHeartbeats 0 in theorem s13_C1x0 : K true s13_T s13_t 0 s13_D0 s13_G1x0 = true := by decide +kernel
theorem s13_I1 : LevelNT true s13_T 1 s13_D1 := (LL s13_B s13_W s13_I0 s13_C1x0)
noncomputable def s13_G2x0 : List StP :=[([w5,w0,w3],[0,4,5,1,2]),([w95,w0,w8],[0,3,6,1,2]),([w0,w8,w133],[0,3,6,1,2]),([w0,w7,w3],[0,4,5,1,2])]
noncomputable def s13_D2 : BTree StP :=(BL s13_G2x0)
set_option maxHeartbeats 0 in theorem s13_C2x0 : K true s13_T s13_t 1 s13_D1 s13_G2x0 = true := by decide +kernel
theorem s13_I2 : LevelNT true s13_T 2 s13_D2 := (LL s13_B s13_W s13_I1 s13_C2x0)
noncomputable def s13_G3x0 : List StP :=[([w0,w8,w3],[0,1,2,3,4,5,6])]
noncomputable def s13_D3 : BTree StP :=(BL s13_G3x0)
set_option maxHeartbeats 0 in theorem s13_C3x0 : K true s13_T s13_t 2 s13_D2 s13_G3x0 = true := by decide +kernel
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := (LL s13_B s13_W s13_I2 s13_C3x0)
theorem s13_L : LowN true s13_R s13_T 4 := lowSearchT s13_B s13_I3 63 (rfl)
def s14_T : Nat := 0x8bf88bf88bf88bf88bf88bf88bf88bf8
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0x55555555555555555555555555555555,4,[2,1,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[0,3,1]),(0xff00ff00ff00ff00ff00ff00ff00ff00,3,[2,1,0])]
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s14_B s13_B s13_L rfl,mkSlice (w:=0) s14_B s1_B s1_L rfl,mkSlice (w:=0) s14_B s5_B s5_L rfl,mkSliceN (w:=8) s14_B s6_B s6_L rfl,by simp⟩
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (1,[(3,0,1),(2,2,3)]))) (RL (1,[(3,0,1)]))) (RN (RL (3,[])) (RL (1,[(0,1,2)])))) (RN (RN (RN (RL (2,[])) (RL (1,[(0,1,2),(1,0,3)]))) (RL (1,[(3,1,2)]))) (RN (RL (1,[])) (RL (1,[(1,0,1)])))))
def s14_t : Tabs := (10,16,s14_C.map (mkCut true s14_Z),(RN (RN (RN (RN (RL (3,1)) (RL (6,2))) (RN (RL (8,10)) (RL (11,10)))) (RN (RN (RL (4,0)) (RL (15,13))) (RN (RL (9,13)) (RL (6,12))))) (RN (RN (RN (RL (3,2)) (RL (6,14))) (RN (RL (9,1)) (RL (4,14)))) (RN (RN (RL (4,12)) (RL (6,0))) (RN (RL (15,14)) (RL (4,2)))))),RE)
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s14_D2 : BTree StP := BL []
theorem s14_I2 : LevelNT true s14_T 2 s14_D2 := levelEmpty
noncomputable def s14_G3x0 : List StP :=[([w0,w8,w3,w159],[1,2,3,4,6,11,7,25]),([w0,w8,w18,w14],[1,2,3,4,6,11,7,26])]
noncomputable def s14_D3 : BTree StP :=(BL s14_G3x0)
set_option maxHeartbeats 0 in theorem s14_C3x0 : K true s14_T s14_t 2 s14_D2 s14_G3x0 = true := by decide +kernel
theorem s14_I3 : LevelNT true s14_T 3 s14_D3 := (LL s14_B s14_W s14_I2 s14_C3x0)
noncomputable def s14_G4x0 : List StP :=[([w100,w0,w8,w3,w14],[0,2,4,8,11,3,1,9,10,6,12,19,21]),([w78,w0,w8,w3,w14],[1,2,5,8,3,13,4,9,6,7,18]),([w29,w0,w8,w3,w14],[2,3,7,1,10,4,9,5,13,14,22,17]),([w0,w27,w8,w3,w14],[0,2,3,8,1,4,9,10,5,6,15,18,23]),([w0,w8,w3,w10,w14],[2,4,6,11,9,1,3,14,8,16,24,17])]
noncomputable def s14_D4 : BTree StP :=(BL s14_G4x0)
set_option maxHeartbeats 0 in theorem s14_C4x0 : K true s14_T s14_t 3 s14_D3 s14_G4x0 = true := by decide +kernel
theorem s14_I4 : LevelNT true s14_T 4 s14_D4 := (LL s14_B s14_W s14_I3 s14_C4x0)
noncomputable def s14_G5x0 : List StP :=[([w0,w8,w3,w14],[0,1,2,3,4,5,6,7,8,9,10,11,17,18,19,20])]
noncomputable def s14_D5 : BTree StP :=(BL s14_G5x0)
set_option maxHeartbeats 0 in theorem s14_C5x0 : K true s14_T s14_t 4 s14_D4 s14_G5x0 = true := by decide +kernel
theorem s14_I5 : LevelNT true s14_T 5 s14_D5 := (LL s14_B s14_W s14_I4 s14_C5x0)
theorem s14_L : LowN true s14_R s14_T 6 := lowSearchT s14_B s14_I5 5 (rfl)
def s15_T : Nat := 0x8ac08ac08ac08ac08ac08ac08ac08ac
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[2,3,0]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,3,[1,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,3,[0,1,2])]
theorem s15_Y : ∀ s ∈ s15_Z, SliceN true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSliceN (w:=2) s15_B s3_B s3_L rfl,mkSlice (w:=1) s15_B s6_B s6_L rfl,mkSlice (w:=0) s15_B s5_B s5_L rfl,by simp⟩
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s15_t : Tabs := (3,14,s15_C.map (mkCut true s15_Z),(RN (RN (RN (RN (RL (2,0)) (RL (11,15))) (RN (RL (5,4)) (RL (3,6)))) (RN (RN (RL (2,10)) (RL (2,14))) (RL (5,1)))) (RN (RN (RN (RL (2,6)) (RL (3,1))) (RN (RL (11,10)) (RL (5,9)))) (RN (RN (RL (5,13)) (RL (5,0))) (RL (11,9))))),RE)
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s15_D1 : BTree StP := BL []
theorem s15_I1 : LevelNT true s15_T 1 s15_D1 := levelEmpty
noncomputable def s15_G2x0 : List StP :=[([w100,w146,w14],[1,8,3,14]),([w100,w0,w28],[1,10,3,7])]
noncomputable def s15_D2 : BTree StP :=(BL s15_G2x0)
set_option maxHeartbeats 0 in theorem s15_C2x0 : K true s15_T s15_t 1 s15_D1 s15_G2x0 = true := by decide +kernel
theorem s15_I2 : LevelNT true s15_T 2 s15_D2 := (LL s15_B s15_W s15_I1 s15_C2x0)
noncomputable def s15_G3x0 : List StP :=[([w24,w100,w0,w14],[5,6,1,8,2,14]),([w117,w100,w0,w14],[0,1,8,3,4,7,6]),([w100,w26,w0,w14],[3,4,1,10,12,9]),([w100,w0,w14,w12],[0,1,8,5,6,3,12]),([w160,w0,w3,w14],[1,2,3,4,7,10]),([w146,w8,w3,w14],[0,1,2,3,4,5,6]),([w0,w161,w3,w14],[1,3,4,7,10,2,12,6]),([w0,w8,w3,w28],[0,1,2,3,4,10,9])]
noncomputable def s15_D3 : BTree StP :=(BL s15_G3x0)
set_option maxHeartbeats 0 in theorem s15_C3x0 : K true s15_T s15_t 2 s15_D2 s15_G3x0 = true := by decide +kernel
theorem s15_I3 : LevelNT true s15_T 3 s15_D3 := (LL s15_B s15_W s15_I2 s15_C3x0)
noncomputable def s15_G4x0 : List StP :=[([w120,w0,w8,w3,w14],[1,2,7,8,3,10,5,4,6,9,16]),([w24,w0,w8,w3,w14],[0,1,5,6,3,9,2,4,8,11,15]),([w117,w0,w8,w3,w14],[0,1,3,4,10,2,7,5,6,12,17]),([w100,w0,w3,w14],[0,3,4,5,6,1,7,8,2,15]),([w26,w0,w8,w3,w14],[0,1,3,4,2,10,7,5,6,13,15]),([w0,w8,w3,w14,w12],[0,1,5,8,6,9,2,3,4,14,16])]
noncomputable def s15_D4 : BTree StP :=(BL s15_G4x0)
set_option maxHeartbeats 0 in theorem s15_C4x0 : K true s15_T s15_t 3 s15_D3 s15_G4x0 = true := by decide +kernel
theorem s15_I4 : LevelNT true s15_T 4 s15_D4 := (LL s15_B s15_W s15_I3 s15_C4x0)
noncomputable def s15_G5x0 : List StP :=[([w0,w8,w3,w14],[0,1,2,3,4,5,6,7,8,9,15,16,17])]
noncomputable def s15_D5 : BTree StP :=(BL s15_G5x0)
set_option maxHeartbeats 0 in theorem s15_C5x0 : K true s15_T s15_t 4 s15_D4 s15_G5x0 = true := by decide +kernel
theorem s15_I5 : LevelNT true s15_T 5 s15_D5 := (LL s15_B s15_W s15_I4 s15_C5x0)
theorem s15_L : LowN true s15_R s15_T 6 := lowSearchT s15_B s15_I5 5 (rfl)
def s16_T : Nat := 0x8efe8efe8efe8efe8efe8efe8efe8efe
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2]),(0x55555555555555555555555555555555,3,[1,2,3]),(0x33333333333333333333333333333333,3,[0,2,3])]
theorem s16_Y : ∀ s ∈ s16_Z, SliceN true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s16_B s3_B s3_L rfl,mkSlice (w:=0) s16_B s6_B s6_L rfl,mkSlice (w:=0) s16_B s6_B s6_L rfl,by simp⟩
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s16_t : Tabs := (3,14,s16_C.map (mkCut true s16_Z),(RN (RN (RN (RN (RL (1,0)) (RL (6,14))) (RN (RL (4,0)) (RL (9,12)))) (RN (RN (RL (2,0)) (RL (6,0))) (RL (9,13)))) (RN (RN (RN (RL (15,14)) (RL (10,14))) (RN (RL (4,12)) (RL (10,12)))) (RN (RN (RL (15,13)) (RL (5,0))) (RL (5,13))))),RE)
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s16_D1 : BTree StP := BL []
theorem s16_I1 : LevelNT true s16_T 1 s16_D1 := levelEmpty
noncomputable def s16_G2x0 : List StP :=[([w0,w22,w72],[1,2,3,4]),([w162,w8,w72],[1,2,3,4])]
noncomputable def s16_D2 : BTree StP :=(BL s16_G2x0)
set_option maxHeartbeats 0 in theorem s16_C2x0 : K true s16_T s16_t 1 s16_D1 s16_G2x0 = true := by decide +kernel
theorem s16_I2 : LevelNT true s16_T 2 s16_D2 := (LL s16_B s16_W s16_I1 s16_C2x0)
noncomputable def s16_G3x0 : List StP :=[([w4,w0,w8,w72],[0,1,6,9,2,5,4]),([w95,w0,w8,w72],[0,3,6,8,4,5,2]),([w0,w8,w72,w133],[3,4,6,8,1,10]),([w0,w8,w72,w10],[1,2,6,9,3,7]),([w0,w8,w3,w163],[1,2,3,4,5,7]),([w0,w8,w3,w123],[1,2,3,4,5,10]),([w0,w22,w3,w14],[0,1,2,3,4,6,7]),([w162,w8,w3,w14],[0,1,2,3,4,6,13])]
noncomputable def s16_D3 : BTree StP :=(BL s16_G3x0)
set_option maxHeartbeats 0 in theorem s16_C3x0 : K true s16_T s16_t 2 s16_D2 s16_G3x0 = true := by decide +kernel
theorem s16_I3 : LevelNT true s16_T 3 s16_D3 := (LL s16_B s16_W s16_I2 s16_C3x0)
noncomputable def s16_G4x0 : List StP :=[([w4,w0,w8,w3,w14],[0,1,6,2,9,10,3,5,4,11,16]),([w95,w0,w8,w3,w14],[0,3,6,4,8,7,1,5,2,12,17]),([w0,w8,w7,w3,w14],[5,6,7,8,4,1,3,9,10,2,16]),([w0,w8,w72,w3],[0,1,2,3,4,5,6,8,9,7,15]),([w0,w8,w3,w133,w14],[0,3,4,6,8,7,1,5,2,13,15]),([w0,w8,w3,w10,w14],[0,1,2,6,9,10,3,5,4,14,15])]
noncomputable def s16_D4 : BTree StP :=(BL s16_G4x0)
set_option maxHeartbeats 0 in theorem s16_C4x0 : K true s16_T s16_t 3 s16_D3 s16_G4x0 = true := by decide +kernel
theorem s16_I4 : LevelNT true s16_T 4 s16_D4 := (LL s16_B s16_W s16_I3 s16_C4x0)
noncomputable def s16_G5x0 : List StP :=[([w0,w8,w3,w14],[0,1,2,3,4,5,6,7,8,9,10,15,16,17])]
noncomputable def s16_D5 : BTree StP :=(BL s16_G5x0)
set_option maxHeartbeats 0 in theorem s16_C5x0 : K true s16_T s16_t 4 s16_D4 s16_G5x0 = true := by decide +kernel
theorem s16_I5 : LevelNT true s16_T 5 s16_D5 := (LL s16_B s16_W s16_I4 s16_C5x0)
theorem s16_L : LowN true s16_R s16_T 6 := lowSearchT s16_B s16_I5 5 (rfl)
def s17_T : Nat := 0x16161616161616161616161616161616
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := []
theorem s17_Y : ∀ s ∈ s17_Z, SliceN true s17_R s17_T s := by
  intro s hs; cases hs
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s17_t : Tabs := (0,12,s17_C.map (mkCut true s17_Z),(RN (RN (RN (RN (RL (1,0)) (RL (2,7))) (RL (2,6))) (RN (RN (RL (4,6)) (RL (2,0))) (RL (4,5)))) (RN (RN (RN (RL (1,3)) (RL (1,7))) (RL (2,3))) (RN (RN (RL (1,5)) (RL (4,7))) (RL (4,0))))),RE)
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s17_D0 : BTree StP := BL []
theorem s17_I0 : LevelNT true s17_T 0 s17_D0 := levelEmpty
noncomputable def s17_G1x0 : List StP :=[([w122,w133],[1,6])]
noncomputable def s17_G1x1 : List StP :=[([w164,w165],[1,6]),([w160,w166],[1,6]),([w167,w168],[1,7]),([w0,w169],[1,6]),([w8,w170],[1,6]),([w171,w3],[1,7]),([w2,w10],[1,6]),([w7,w52],[1,7])]
noncomputable def s17_D1 : BTree StP :=(BN (BL ([] : List StP)) (BN (BL s17_G1x0) (BL s17_G1x1)))
set_option maxHeartbeats 0 in theorem s17_C1x0 : K true s17_T s17_t 0 s17_D0 s17_G1x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s17_C1x1 : K true s17_T s17_t 0 s17_D0 s17_G1x1 = true := by decide +kernel
theorem s17_I1 : LevelNT true s17_T 1 s17_D1 := (LN levelEmpty (LN (LL s17_B s17_W s17_I0 s17_C1x0) (LL s17_B s17_W s17_I0 s17_C1x1)))
noncomputable def s17_G2x0 : List StP :=[([w165,w0,w3],[1,7,2,3]),([w166,w26,w8],[0,2,11,4,9]),([w166,w8,w3],[1,2,9,4,11,3]),([w26,w122,w133],[1,6,4,9]),([w0,w172,w10],[0,1,6,4,5]),([w0,w122,w3],[0,1,2,3,5])]
noncomputable def s17_G2x1 : List StP :=[([w165,w0,w10],[1,6,2]),([w145,w7,w3],[0,5,8,2,7]),([w2,w3,w10],[1,7,4]),([w122,w3,w133],[2,11,7,5]),([w7,w3,w52],[1,7,4])]
noncomputable def s17_G2x2 : List StP :=[([w165,w0,w6],[0,1,6,10,5]),([w160,w26,w133],[0,1,6]),([w0,w122,w133],[2,11,1]),([w6,w2,w10],[1,6,10,5]),([w8,w2,w3],[0,1,2,4,11,5]),([w8,w122,w133],[1,6,2]),([w122,w133],[1,6,2,11])]
noncomputable def s17_G2x3 : List StP :=[([w117,w122,w3],[0,2,7]),([w95,w173,w8],[0,2,3]),([w166,w8,w133],[2,11,1]),([w155,w7,w3],[0,4,8,2,3])]
noncomputable def s17_G2x4 : List StP :=[([w117,w8,w174],[0,2,3]),([w175,w8,w133],[0,1,6]),([w9,w156,w3],[0,4,5]),([w4,w8,w2],[0,1,6,7]),([w5,w153,w3],[0,4,5]),([w168,w15,w7],[0,1,7]),([w168,w0,w8],[1,2,3,7]),([w145,w8,w133],[0,11,3,2,6])]
noncomputable def s17_G2x5 : List StP :=[([w100,w0,w1],[0,1,6,7]),([w176,w0,w10],[0,1,6]),([w95,w0,w122],[0,2,3]),([w0,w6,w10],[0,1,6,10,5])]
noncomputable def s17_G2x6 : List StP :=[([w177,w7,w3],[0,1,7]),([w164,w8,w3],[1,2,3,7]),([w160,w0,w3],[1,2,3,7])]
noncomputable def s17_G2x7 : List StP :=[([w9,w8,w52],[0,4,6]),([w4,w148,w0],[0,1,6,7]),([w5,w0,w52],[0,2,5]),([w15,w7,w52],[1,7,2,12]),([w0,w8,w52],[0,1,4,5,11]),([w0,w7,w52],[2,8,1]),([w8,w7,w52],[4,6,8,11]),([w7,w52],[1,7,2,8])]
noncomputable def s17_G2x8 : List StP :=[([w164,w6,w10],[0,1,6]),([w165,w0,w8],[1,6,2,3]),([w166,w0,w8],[2,11,1,7]),([w26,w8,w133],[0,2,11,4,9]),([w7,w133,w10],[0,2,6,7])]
noncomputable def s17_G2x9 : List StP :=[([w100,w2,w3],[0,1,6,7]),([w8,w172,w133],[0,2,11,4,5])]
noncomputable def s17_G2x10 : List StP :=[([w167,w15,w3],[0,4,8,2,12]),([w167,w0,w3],[2,3,4,5]),([w167,w8,w3],[1,4,6,5,8]),([w167,w7,w3],[4,8,1]),([w15,w7,w3],[0,4,8,2,12]),([w0,w155,w10],[0,1,7,2,6]),([w0,w8,w3],[1,2,3,7]),([w0,w2,w10],[2,11,1]),([w8,w2,w10],[1,6,2]),([w2,w10],[1,6,2,11])]
noncomputable def s17_D2 : BTree StP :=(BN (BN (BL s17_G2x0) (BL s17_G2x1)) (BN (BN (BL s17_G2x2) (BL s17_G2x3)) (BN (BN (BL s17_G2x4) (BN (BL s17_G2x5) (BN (BL s17_G2x6) (BL s17_G2x7)))) (BN (BL s17_G2x8) (BN (BL s17_G2x9) (BN (BL ([] : List StP)) (BL s17_G2x10)))))))
set_option maxHeartbeats 0 in theorem s17_C2x0 : K true s17_T s17_t 1 s17_D1 s17_G2x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s17_C2x1 : K true s17_T s17_t 1 s17_D1 s17_G2x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s17_C2x2 : K true s17_T s17_t 1 s17_D1 s17_G2x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s17_C2x3 : K true s17_T s17_t 1 s17_D1 s17_G2x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s17_C2x4 : K true s17_T s17_t 1 s17_D1 s17_G2x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s17_C2x5 : K true s17_T s17_t 1 s17_D1 s17_G2x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s17_C2x6 : K true s17_T s17_t 1 s17_D1 s17_G2x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s17_C2x7 : K true s17_T s17_t 1 s17_D1 s17_G2x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s17_C2x8 : K true s17_T s17_t 1 s17_D1 s17_G2x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s17_C2x9 : K true s17_T s17_t 1 s17_D1 s17_G2x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s17_C2x10 : K true s17_T s17_t 1 s17_D1 s17_G2x10 = true := by decide +kernel
theorem s17_I2 : LevelNT true s17_T 2 s17_D2 := (LN (LN (LL s17_B s17_W s17_I1 s17_C2x0) (LL s17_B s17_W s17_I1 s17_C2x1)) (LN (LN (LL s17_B s17_W s17_I1 s17_C2x2) (LL s17_B s17_W s17_I1 s17_C2x3)) (LN (LN (LL s17_B s17_W s17_I1 s17_C2x4) (LN (LL s17_B s17_W s17_I1 s17_C2x5) (LN (LL s17_B s17_W s17_I1 s17_C2x6) (LL s17_B s17_W s17_I1 s17_C2x7)))) (LN (LL s17_B s17_W s17_I1 s17_C2x8) (LN (LL s17_B s17_W s17_I1 s17_C2x9) (LN levelEmpty (LL s17_B s17_W s17_I1 s17_C2x10)))))))
noncomputable def s17_G3x0 : List StP :=[([w117,w9,w8,w3],[0,11,7,6,5,2,4,8]),([w117,w0,w8,w3],[2,3,1,4,5,9,7]),([w117,w8,w7,w3],[0,2,5,8,1,4,11,6]),([w26,w0,w8,w3],[0,2,3,1,4,5,7]),([w0,w8,w3,w25],[1,2,3,7,4])]
noncomputable def s17_G3x1 : List StP :=[([w178,w0,w8,w3],[11,6,7,3,1,2,4]),([w175,w0,w8,w3],[0,1,2,3,4,5,7]),([w5,w0,w3,w10],[0,1,7,5,4,11,6,3]),([w173,w0,w8,w3],[0,2,3,5,1,4,7]),([w145,w0,w8,w3],[0,11,5,1,2,4,6,8]),([w0,w8,w3,w10],[0,1,6,5,2,4,7,3]),([w0,w7,w3,w10],[0,2,5,6,3,1,4])]
noncomputable def s17_G3x2 : List StP :=[([w100,w4,w0,w3],[0,1,7,6,4,5]),([w4,w0,w8,w3],[1,7,2,4,10,11,5,3]),([w26,w8,w3,w133],[0,2,11,3,4,5,7]),([w0,w8,w48,w3],[6,7,5,8,11]),([w0,w8,w122,w3],[0,1,5,6,8,2]),([w0,w122,w3],[0,1,2,3,5,6,8])]
noncomputable def s17_G3x3 : List StP :=[([w117,w95,w8,w3],[0,2,3,4,5]),([w124,w0,w8,w3],[2,3,6,7,4]),([w160,w26,w0,w3],[0,2,3,1,4,5,7]),([w168,w0,w8,w3],[1,2,3,7,4]),([w0,w1,w8,w3],[0,1,2,7,4,11,5,3]),([w0,w6,w3,w10],[0,1,7,4,5,3]),([w0,w8,w172,w3],[0,1,2,8,4,11,7,3]),([w0,w8,w3,w52],[0,1,11,7,3,4])]
noncomputable def s17_G3x4 : List StP :=[([w95,w0,w8,w3],[2,3,1,4,5,9,7])]
noncomputable def s17_G3x5 : List StP :=[([w158,w0,w8,w3],[1,2,3,7,11,6,5]),([w4,w95,w0,w8],[0,1,5,2,4,11,7,3]),([w4,w0,w8,w133],[0,2,11,4,1,8,7,3]),([w176,w0,w8,w3],[0,1,2,4,11,5,9,3]),([w148,w0,w8,w3],[0,1,4,6,2,5,9,3]),([w0,w6,w8,w3],[0,1,2,4,11,5,8,3])]
noncomputable def s17_G3x6 : List StP :=[([w168,w15,w0,w8],[0,4,5,1,2,11,6]),([w0,w8,w2,w3],[0,2,4,11,8,1]),([w8,w2,w3],[0,1,2,4,11,8,6,7])]
noncomputable def s17_G3x7 : List StP :=[([w117,w26,w8,w3],[0,2,3,9,7]),([w164,w6,w8,w3],[0,1,2,4,11,5,8,3]),([w4,w0,w6,w8],[0,1,6,7,10,5]),([w95,w8,w3,w133],[0,2,3,11,9]),([w0,w8,w174,w3],[0,1,2,3,4,5,7]),([w0,w8,w3,w179],[2,3,4,5,1,11,8])]
noncomputable def s17_G3x8 : List StP :=[([w117,w95,w0,w8],[0,2,3,1,7]),([w117,w0,w8,w133],[0,2,11,9]),([w100,w5,w0,w3],[0,1,3,2,4,6,5,8]),([w100,w0,w8,w3],[1,6,4,2,10,5,8,3]),([w100,w0,w7,w3],[0,4,8,2,1,11,6,5]),([w26,w0,w8,w133],[0,2,11,1,4,7]),([w0,w151,w8,w3],[2,3,4,8,1]),([w0,w155,w8,w3],[0,1,4,11,2,6,5,8])]
noncomputable def s17_G3x9 : List StP :=[([w100,w4,w0,w8],[0,1,6,7,2,3]),([w4,w0,w3,w10],[0,1,7,10]),([w95,w26,w0,w8],[0,2,3,4,9]),([w6,w8,w2,w3],[0,1,2,4,11,8])]
noncomputable def s17_G3x10 : List StP :=[([w177,w0,w8,w3],[0,1,4,5,2,11,6]),([w164,w0,w8,w3],[2,3,4,5,1]),([w160,w0,w8,w3],[1,4,5,6,2]),([w168,w0,w8],[1,2,3,4,5,6,7]),([w180,w0,w8,w3],[0,1,2,3,7]),([w153,w0,w8,w3],[0,4,5,11,1,2,6]),([w0,w8,w3,w128],[11,6,7,3,5])]
noncomputable def s17_G3x11 : List StP :=[([w100,w0,w8,w10],[0,1,6,10]),([w164,w8,w3],[1,2,3,4,5,6,7]),([w160,w0,w3],[1,2,3,4,5,6,7]),([w15,w0,w8,w52],[0,4,5,1,11]),([w26,w0,w122,w3],[0,2,3,1,5]),([w0,w6,w10],[0,1,6,5,2,11,10]),([w0,w156,w8,w3],[0,1,4,5,2,11,6]),([w0,w8,w52],[0,1,4,5,11,7,3])]
noncomputable def s17_G3x12 : List StP :=[([w181,w0,w8,w3],[1,2,4,5,11,8,7,3]),([w80,w0,w8,w3],[4,5,6,7,2]),([w121,w0,w8,w3],[2,3,4,5,6]),([w0,w8,w22,w3],[1,4,5,6,2]),([w0,w8,w133,w10],[0,4,3,5,7,1,2])]
noncomputable def s17_G3x13 : List StP :=[([w9,w8,w3,w133],[0,4,11,3,1,2,5,7]),([w95,w0,w8,w10],[0,1,6,5,2,8,7,3]),([w26,w8,w133],[0,2,11,4,1,6,9]),([w0,w162,w8,w3],[2,4,5,11,1]),([w0,w8,w3,w133],[0,2,11,4,1,5,7,3]),([w8,w7,w3,w133],[0,2,7,4,6,11,5])]
noncomputable def s17_G3x14 : List StP :=[([w100,w0,w6,w3],[0,1,6,7,10,3]),([w0,w6,w8,w10],[0,1,6,2,5,3])]
noncomputable def s17_G3x15 : List StP :=[([w9,w5,w0,w3],[0,4,5,1,6]),([w9,w5,w8,w3],[0,4,5,2,11]),([w9,w15,w8,w3],[0,4,5,6,12]),([w9,w0,w8,w3],[4,5,1,2,11,6,12]),([w9,w0,w7,w3],[0,4,8,12]),([w5,w15,w0,w3],[0,4,5,2,12]),([w5,w0,w8,w3],[4,5,1,2,11,6,12]),([w5,w8,w7,w3],[0,4,5,8,12]),([w15,w0,w8,w3],[0,4,5,1,2,11,6]),([w15,w0,w7,w3],[0,4,8,1,2,6]),([w15,w8,w7,w3],[0,4,5,8,2,11,6]),([w15,w7,w3],[0,4,8,2,1,7,12]),([w0,w8,w7,w3],[0,4,5,8,1,2,11,6])]
noncomputable def s17_D3 : BTree StP :=(BN (BN (BN (BL s17_G3x0) (BN (BL s17_G3x1) (BL s17_G3x2))) (BL s17_G3x3)) (BN (BN (BN (BL s17_G3x4) (BN (BL s17_G3x5) (BL s17_G3x6))) (BN (BL s17_G3x7) (BL s17_G3x8))) (BN (BN (BN (BL s17_G3x9) (BL s17_G3x10)) (BL s17_G3x11)) (BN (BN (BL s17_G3x12) (BL s17_G3x13)) (BN (BL s17_G3x14) (BN (BL ([] : List StP)) (BL s17_G3x15)))))))
set_option maxHeartbeats 0 in theorem s17_C3x0 : K true s17_T s17_t 2 s17_D2 s17_G3x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s17_C3x1 : K true s17_T s17_t 2 s17_D2 s17_G3x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s17_C3x2 : K true s17_T s17_t 2 s17_D2 s17_G3x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s17_C3x3 : K true s17_T s17_t 2 s17_D2 s17_G3x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s17_C3x4 : K true s17_T s17_t 2 s17_D2 s17_G3x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s17_C3x5 : K true s17_T s17_t 2 s17_D2 s17_G3x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s17_C3x6 : K true s17_T s17_t 2 s17_D2 s17_G3x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s17_C3x7 : K true s17_T s17_t 2 s17_D2 s17_G3x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s17_C3x8 : K true s17_T s17_t 2 s17_D2 s17_G3x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s17_C3x9 : K true s17_T s17_t 2 s17_D2 s17_G3x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s17_C3x10 : K true s17_T s17_t 2 s17_D2 s17_G3x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s17_C3x11 : K true s17_T s17_t 2 s17_D2 s17_G3x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s17_C3x12 : K true s17_T s17_t 2 s17_D2 s17_G3x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s17_C3x13 : K true s17_T s17_t 2 s17_D2 s17_G3x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s17_C3x14 : K true s17_T s17_t 2 s17_D2 s17_G3x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s17_C3x15 : K true s17_T s17_t 2 s17_D2 s17_G3x15 = true := by decide +kernel
theorem s17_I3 : LevelNT true s17_T 3 s17_D3 := (LN (LN (LN (LL s17_B s17_W s17_I2 s17_C3x0) (LN (LL s17_B s17_W s17_I2 s17_C3x1) (LL s17_B s17_W s17_I2 s17_C3x2))) (LL s17_B s17_W s17_I2 s17_C3x3)) (LN (LN (LN (LL s17_B s17_W s17_I2 s17_C3x4) (LN (LL s17_B s17_W s17_I2 s17_C3x5) (LL s17_B s17_W s17_I2 s17_C3x6))) (LN (LL s17_B s17_W s17_I2 s17_C3x7) (LL s17_B s17_W s17_I2 s17_C3x8))) (LN (LN (LN (LL s17_B s17_W s17_I2 s17_C3x9) (LL s17_B s17_W s17_I2 s17_C3x10)) (LL s17_B s17_W s17_I2 s17_C3x11)) (LN (LN (LL s17_B s17_W s17_I2 s17_C3x12) (LL s17_B s17_W s17_I2 s17_C3x13)) (LN (LL s17_B s17_W s17_I2 s17_C3x14) (LN levelEmpty (LL s17_B s17_W s17_I2 s17_C3x15)))))))
noncomputable def s17_G4x0 : List StP :=[([w117,w0,w8,w3],[0,2,3,5,7,8,1,4,9]),([w4,w0,w8,w3],[0,1,7,2,5,11,6,4,10,3]),([w26,w0,w8,w3],[0,2,3,1,5,6,8,4,7]),([w0,w8,w3,w10],[0,1,6,5,3,7,2,4])]
noncomputable def s17_G4x1 : List StP :=[([w100,w0,w8,w3],[0,1,6,4,3,8,7,2,5,10]),([w9,w0,w8,w3],[0,4,5,6,3,11,1,2,12]),([w5,w0,w8,w3],[0,4,5,1,2,7,11,6,12]),([w95,w0,w8,w3],[0,2,3,1,4,6,5,9,7]),([w15,w0,w8,w3],[0,4,5,1,11,7,3,2,6]),([w0,w6,w8,w3],[0,1,2,4,11,8,6,7,5,3]),([w0,w8,w7,w3],[0,4,5,2,6,8,1,11]),([w0,w8,w3,w133],[0,2,11,4,7,3,1,5])]
noncomputable def s17_D4 : BTree StP :=(BN (BL s17_G4x0) (BL s17_G4x1))
set_option maxHeartbeats 0 in theorem s17_C4x0 : K true s17_T s17_t 3 s17_D3 s17_G4x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s17_C4x1 : K true s17_T s17_t 3 s17_D3 s17_G4x1 = true := by decide +kernel
theorem s17_I4 : LevelNT true s17_T 4 s17_D4 := (LN (LL s17_B s17_W s17_I3 s17_C4x0) (LL s17_B s17_W s17_I3 s17_C4x1))
noncomputable def s17_G5x0 : List StP :=[([w0,w8,w3],[0,1,2,3,4,5,6,7])]
noncomputable def s17_D5 : BTree StP :=(BL s17_G5x0)
set_option maxHeartbeats 0 in theorem s17_C5x0 : K true s17_T s17_t 4 s17_D4 s17_G5x0 = true := by decide +kernel
theorem s17_I5 : LevelNT true s17_T 5 s17_D5 := (LL s17_B s17_W s17_I4 s17_C5x0)
theorem s17_L : LowN true s17_R s17_T 6 := lowSearchT s17_B s17_I5 63 (rfl)
def s18_T : Nat := 0x838bd200838bd200838bd200838bd2
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8),(4,0,16)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,8,[0,1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,7,[0,3,1,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,7,[0,2,1,4]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[4,3,2,1]),(0xcccccccccccccccccccccccccccccccc,6,[0,2,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,6,[3,4,0,1]),(0x11111111111111111111111111111111,6,[2,3,4]),(0x5050505050505050505050505050505,4,[3,4,1]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,4,[3,4,0]),(0x3030303030303030303030303030303,4,[0,3,4]),(0x550055005500550055005500550055,4,[2,1,4]),(0x330033003300330033003300330033,4,[0,4,2]),(0xaaaa0000aaaa0000aaaa0000aaaa0000,4,[3,1,2]),(0xaaaa0000aaaa0000aaaa0000aaaa,4,[2,3,1]),(0x5555000055550000555500005555,4,[2,1,3]),(0x3333000033330000333300003333,4,[0,3,2]),(0xf0f00000f0f00000f0f00000f0f,4,[0,3,1]),(0xff000000ff000000ff000000ff0000,4,[1,2,0]),(0xff000000ff000000ff000000ff,4,[2,1,0]),(0x88888888888888888888888888888888,3,[2,3,4]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,3,[4,1,3]),(0xf000f000f000f000f000f000f000f0,3,[4,0,1]),(0xcccc0000cccc0000cccc0000cccc,3,[0,2,3]),(0xf0f00000f0f00000f0f00000f0f0,3,[3,0,1]),(0xff000000ff000000ff000000ff00,3,[2,1,0])]
theorem s18_Y : ∀ s ∈ s18_Z, SliceN true s18_R s18_T s := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s18_B s7_B s7_L rfl,mkSlice (w:=0) s18_B s10_B s10_L rfl,mkSlice (w:=0) s18_B s12_B s12_L rfl,mkSliceN (w:=1) s18_B s14_B s14_L rfl,mkSlice (w:=2) s18_B s15_B s15_L rfl,mkSliceN (w:=4) s18_B s16_B s16_L rfl,mkSlice (w:=0) s18_B s17_B s17_L rfl,mkSlice (w:=0) s18_B s8_B s8_L rfl,mkSliceN (w:=6) s18_B s3_B s3_L rfl,mkSlice (w:=0) s18_B s9_B s9_L rfl,mkSlice (w:=0) s18_B s1_B s1_L rfl,mkSlice (w:=0) s18_B s2_B s2_L rfl,mkSliceN (w:=17) s18_B s13_B s13_L rfl,mkSliceN (w:=1) s18_B s1_B s1_L rfl,mkSlice (w:=0) s18_B s1_B s1_L rfl,mkSlice (w:=0) s18_B s2_B s2_L rfl,mkSlice (w:=0) s18_B s3_B s3_L rfl,mkSliceN (w:=16) s18_B s11_B s11_L rfl,mkSlice (w:=0) s18_B s4_B s4_L rfl,mkSlice (w:=3) s18_B s6_B s6_L rfl,mkSliceN (w:=1) s18_B s5_B s5_L rfl,mkSliceN (w:=4) s18_B s6_B s6_L rfl,mkSlice (w:=2) s18_B s5_B s5_L rfl,mkSliceN (w:=4) s18_B s6_B s6_L rfl,mkSliceN (w:=8) s18_B s6_B s6_L rfl,by simp⟩
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (0,[(1,1,3),(3,0,4),(1,2,3)]))) (RL (0,[(1,2,3),(0,1,4)]))) (RN (RL (24,[])) (RL (6,[(1,0,1),(2,1,2)])))) (RN (RN (RN (RL (6,[(1,1,2)])) (RL (0,[(1,0,3),(1,1,2),(1,2,3)]))) (RL (0,[(1,0,3),(1,2,3)]))) (RN (RL (0,[(1,1,3),(3,2,4)])) (RL (17,[(2,0,2)]))))) (RN (RN (RN (RN (RL (0,[(3,0,2)])) (RL (0,[(0,0,1),(2,2,3),(1,4,5)]))) (RL (0,[(1,0,2),(1,1,3)]))) (RN (RL (4,[(2,1,2)])) (RL (6,[(2,0,1),(3,0,1)])))) (RN (RN (RN (RL (1,[(3,0,1)])) (RL (0,[(0,0,1),(1,0,3),(1,1,2),(1,2,3)]))) (RL (1,[(1,0,1),(3,2,4)]))) (RN (RL (2,[(3,0,2)])) (RL (0,[(2,0,1),(2,2,3),(1,4,5)])))))) (RN (RN (RN (RN (RN (RL (0,[(2,0,2)])) (RL (6,[(1,1,2),(0,0,3)]))) (RL (6,[(0,0,2)]))) (RN (RL (0,[(2,1,3),(1,2,3)])) (RL (6,[(1,0,2),(3,1,3)])))) (RN (RN (RN (RL (6,[(3,0,1)])) (RL (5,[(3,1,2),(1,0,4)]))) (RL (0,[(1,0,3),(3,2,3)]))) (RN (RL (0,[(3,1,2),(1,2,3)])) (RL (5,[(1,1,2),(0,2,3)]))))) (RN (RN (RN (RN (RL (0,[(1,0,1)])) (RL (3,[(3,2,3)]))) (RL (0,[(2,1,2),(1,3,4)]))) (RN (RL (2,[(3,1,2)])) (RL (4,[(2,1,2),(1,2,3)])))) (RN (RN (RL (6,[(2,1,2)])) (RL (2,[(1,0,3),(2,1,2)]))) (RN (RL (0,[(0,0,1),(0,2,3)])) (RL (0,[(1,0,3),(1,2,3),(3,1,5)]))))))) (RN (RN (RN (RN (RN (RN (RL (0,[(2,0,3)])) (RL (0,[(3,0,2),(3,1,3),(1,4,5)]))) (RL (0,[(3,0,3),(1,1,4)]))) (RN (RL (18,[])) (RL (1,[(1,1,3),(2,1,3)])))) (RN (RN (RN (RL (9,[])) (RL (11,[(3,0,1)]))) (RL (0,[(1,1,2),(1,3,4)]))) (RN (RL (0,[(2,0,1),(1,1,2)])) (RL (1,[(3,0,2),(1,0,3)]))))) (RN (RN (RN (RN (RL (0,[(0,0,2)])) (RL (0,[(3,1,2),(1,2,3),(3,4,5)]))) (RL (19,[]))) (RN (RL (0,[(1,1,2),(3,3,4)])) (RL (12,[(3,0,2)])))) (RN (RN (RN (RL (1,[(1,1,2)])) (RL (15,[(1,0,1)]))) (RL (5,[(2,0,2)]))) (RN (RL (0,[(1,1,3),(3,0,4)])) (RL (6,[(2,1,2),(1,0,3)])))))) (RN (RN (RN (RN (RN (RL (0,[(3,1,2)])) (RL (0,[(0,0,1),(1,1,2),(1,2,3)]))) (RL (0,[(3,1,3),(1,2,4)]))) (RN (RL (0,[(0,0,1),(2,2,3)])) (RL (6,[(1,0,1),(1,0,2)])))) (RN (RN (RN (RL (11,[])) (RL (0,[(2,0,1),(3,0,3),(1,2,3)]))) (RL (1,[(1,0,1),(3,3,4)]))) (RN (RL (0,[(1,0,3),(3,1,4)])) (RL (2,[(0,0,2),(3,1,3)]))))) (RN (RN (RN (RN (RL (0,[(1,0,3)])) (RL (6,[(3,0,2),(1,1,3)]))) (RL (0,[(3,0,2),(1,3,4)]))) (RN (RL (5,[(0,2,3)])) (RL (7,[(2,0,2)])))) (RN (RN (RL (16,[])) (RL (11,[(1,0,1)]))) (RN (RL (0,[(3,1,3),(2,0,4)])) (RL (13,[(1,0,1)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (2,[(3,0,3),(1,1,2)]))) (RL (0,[(3,2,3),(1,1,4)]))) (RN (RL (5,[(3,0,2)])) (RL (3,[(1,2,3)])))) (RN (RN (RN (RL (7,[])) (RL (1,[(1,1,2),(1,2,3)]))) (RL (0,[(0,1,2),(1,3,4)]))) (RN (RL (0,[(2,0,1),(0,2,3)])) (RL (14,[(1,0,1)]))))) (RN (RN (RN (RN (RL (0,[(3,0,3)])) (RL (2,[(2,1,2),(1,0,4)]))) (RL (0,[(0,2,3),(1,1,4)]))) (RN (RL (0,[(1,1,2),(2,2,3)])) (RL (0,[(2,0,1),(1,1,2),(2,2,3)])))) (RN (RN (RN (RL (2,[(1,0,2)])) (RL (6,[(1,1,2),(2,0,3)]))) (RL (9,[(1,0,1)]))) (RN (RL (0,[(1,1,2),(3,0,4)])) (RL (1,[(3,0,1),(1,3,4)])))))) (RN (RN (RN (RN (RN (RL (0,[(3,2,3)])) (RL (2,[(0,0,2),(1,1,3)]))) (RL (0,[(2,1,3),(1,2,4)]))) (RN (RL (0,[(2,0,1),(2,2,3)])) (RL (6,[(1,0,1),(1,2,3)])))) (RN (RN (RN (RL (6,[(1,0,1)])) (RL (6,[(2,0,1),(3,1,2)]))) (RL (6,[(1,0,1),(3,2,3)]))) (RN (RL (0,[(3,0,2),(3,1,3)])) (RL (10,[(3,0,1)]))))) (RN (RN (RN (RN (RL (0,[(1,0,2)])) (RL (5,[(3,0,1)]))) (RL (0,[(3,1,2),(1,3,4)]))) (RN (RL (0,[(3,0,1),(3,2,3)])) (RL (0,[(0,0,1),(2,2,3),(1,2,4)])))) (RN (RN (RL (2,[(2,1,2)])) (RL (2,[(1,0,1),(3,2,4)]))) (RN (RL (0,[(0,0,1),(1,1,2)])) (RL (0,[(0,0,1),(3,1,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (0,[(2,2,3)])) (RL (0,[(3,0,3),(3,1,2),(1,4,5)]))) (RL (0,[(1,0,1),(1,2,3)]))) (RN (RL (1,[(1,0,3)])) (RL (6,[(2,0,2),(1,1,3)])))) (RN (RN (RN (RL (1,[(2,0,3)])) (RL (9,[(2,0,1)]))) (RL (0,[(3,1,3),(1,0,4)]))) (RN (RL (0,[(1,0,3),(3,1,2)])) (RL (17,[(0,0,2)]))))) (RN (RN (RN (RN (RL (0,[(0,1,2)])) (RL (0,[(2,0,1),(1,2,3),(3,4,5)]))) (RL (6,[(0,1,2)]))) (RN (RL (5,[(1,0,1)])) (RL (0,[(0,0,1),(1,1,2),(2,2,3)])))) (RN (RN (RN (RL (13,[])) (RL (0,[(0,0,1),(1,0,3),(1,2,3),(3,4,5)]))) (RL (10,[(1,0,1)]))) (RN (RL (0,[(1,2,3),(3,0,4)])) (RL (1,[(1,0,3),(2,1,2)])))))) (RN (RN (RN (RN (RN (RL (0,[(3,1,3)])) (RL (0,[(0,0,1),(1,0,3),(1,2,3)]))) (RL (0,[(0,0,1),(1,2,4)]))) (RN (RL (20,[])) (RL (0,[(3,0,2),(1,1,4),(3,3,5)])))) (RN (RN (RN (RL (2,[(2,1,3)])) (RL (4,[(2,0,2),(1,3,4)]))) (RL (2,[(3,0,1),(1,2,4)]))) (RN (RL (0,[(3,0,1),(0,2,3)])) (RL (6,[(0,0,1),(1,2,3)]))))) (RN (RN (RN (RN (RL (0,[(1,2,3)])) (RL (1,[(1,0,3),(0,1,4)]))) (RL (0,[(0,0,2),(1,3,4)]))) (RN (RL (5,[(1,0,2)])) (RL (1,[(1,0,3),(3,1,2)])))) (RN (RN (RL (21,[])) (RL (5,[(2,0,1)]))) (RN (RL (0,[(1,2,3),(0,0,4)])) (RL (1,[(1,0,3),(1,1,2)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (6,[])) (RL (0,[(1,1,3),(1,2,3),(3,0,5)]))) (RL (0,[(2,2,3),(1,1,4)]))) (RN (RL (0,[(2,0,3),(1,2,3)])) (RL (3,[(2,2,3)])))) (RN (RN (RN (RL (17,[])) (RL (3,[(0,1,3)]))) (RL (2,[(1,2,3)]))) (RN (RL (6,[(3,0,2)])) (RL (0,[(2,0,3),(1,1,2)]))))) (RN (RN (RN (RN (RL (3,[])) (RL (0,[(3,0,1),(1,2,3),(3,4,5)]))) (RL (0,[(1,1,2),(0,3,4)]))) (RN (RL (1,[(1,2,3)])) (RL (6,[(2,0,1),(1,1,2)])))) (RN (RN (RN (RL (1,[(1,0,2)])) (RL (0,[(0,0,1),(3,2,3),(1,4,5)]))) (RL (12,[(1,0,2)]))) (RN (RL (0,[(3,0,2),(1,1,3)])) (RL (2,[(3,0,3),(2,1,2)])))))) (RN (RN (RN (RN (RN (RL (0,[(2,1,2)])) (RL (1,[(0,0,2),(1,1,3)]))) (RL (0,[(2,0,3),(1,2,4)]))) (RN (RL (15,[])) (RL (6,[(2,0,1),(1,2,3)])))) (RN (RN (RN (RL (6,[(0,0,1)])) (RL (6,[(1,0,1),(3,1,2)]))) (RL (22,[]))) (RN (RL (0,[(1,0,2),(3,1,4)])) (RL (6,[(3,0,1),(1,1,2)]))))) (RN (RN (RN (RN (RL (0,[(0,2,3)])) (RL (6,[(1,1,2),(1,0,3)]))) (RL (0,[(2,0,1),(1,3,4)]))) (RN (RL (0,[(2,0,1),(3,2,3)])) (RL (0,[(3,0,1),(2,2,3),(1,2,4)])))) (RN (RN (RL (1,[(2,1,3)])) (RL (1,[(1,0,3),(2,1,3)]))) (RN (RL (0,[(0,0,1),(1,2,3)])) (RL (1,[(2,1,2),(1,1,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (0,[(2,1,3)])) (RL (0,[(0,0,1),(1,1,2),(3,4,5)]))) (RL (0,[(1,0,1),(0,2,3)]))) (RN (RL (14,[])) (RL (23,[])))) (RN (RN (RN (RL (6,[(2,0,1)])) (RL (5,[(3,0,2),(1,1,4)]))) (RL (0,[(1,1,2),(1,2,3)]))) (RN (RL (0,[(3,0,3),(3,1,2)])) (RL (3,[(2,1,2)]))))) (RN (RN (RN (RN (RL (0,[(0,0,3)])) (RL (1,[(1,1,3),(1,2,4)]))) (RL (0,[(1,0,3),(1,1,2)]))) (RN (RL (6,[(3,1,2)])) (RL (0,[(1,1,3),(3,0,4),(2,2,3)])))) (RN (RN (RN (RL (8,[])) (RL (0,[(2,0,1),(1,1,2),(1,2,3),(3,4,6)]))) (RL (6,[(2,1,2),(3,1,2)]))) (RN (RL (3,[(1,1,2)])) (RL (17,[(2,1,2)])))))) (RN (RN (RN (RN (RN (RL (4,[])) (RL (5,[(1,0,2),(0,2,3)]))) (RL (0,[(3,0,1),(1,2,4)]))) (RN (RL (0,[(1,0,1),(2,2,3)])) (RL (3,[(3,1,3)])))) (RN (RN (RN (RL (6,[(2,0,2)])) (RL (4,[(1,2,3),(0,0,4)]))) (RL (4,[(2,0,3)]))) (RN (RL (0,[(1,2,3),(3,1,4)])) (RL (18,[(0,1,2)]))))) (RN (RN (RN (RN (RL (0,[(1,1,3)])) (RL (6,[(1,0,1),(0,2,3)]))) (RL (0,[(0,0,1),(1,3,4)]))) (RN (RL (5,[(1,1,2)])) (RL (1,[(1,0,1),(3,1,2)])))) (RN (RN (RL (2,[(1,0,1)])) (RL (2,[(3,0,1),(1,0,3)]))) (RN (RL (0,[(3,0,2),(2,1,4)])) (RL (0,[(3,0,1),(2,2,3),(1,4,5)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (2,[])) (RL (0,[(3,0,3),(1,2,3)]))) (RL (0,[(3,0,2),(1,1,4)]))) (RN (RL (6,[(1,0,2)])) (RL (6,[(1,1,2),(2,1,2)])))) (RN (RN (RN (RL (1,[(1,1,3)])) (RL (9,[(2,0,2)]))) (RL (0,[(1,1,3),(1,2,3)]))) (RN (RL (0,[(2,0,1),(1,2,3)])) (RL (1,[(1,2,3),(3,1,4)]))))) (RN (RN (RN (RN (RL (0,[(0,0,1)])) (RL (6,[(1,0,1),(3,0,1)]))) (RL (0,[(0,1,3),(1,2,4)]))) (RN (RL (0,[(1,0,2),(3,3,4)])) (RL (3,[(3,1,2)])))) (RN (RN (RN (RL (1,[(1,0,1)])) (RL (5,[(1,1,2),(0,3,4)]))) (RL (17,[(0,1,2)]))) (RN (RL (0,[(3,0,3),(1,1,2)])) (RL (0,[(1,0,3),(3,1,2),(1,2,3)])))))) (RN (RN (RN (RN (RN (RL (0,[(2,0,1)])) (RL (0,[(0,0,1),(2,2,3),(1,1,5)]))) (RL (0,[(2,0,1),(1,2,4)]))) (RN (RL (0,[(3,0,1),(2,2,3)])) (RL (6,[(1,0,1),(1,1,2)])))) (RN (RN (RN (RL (1,[(2,2,3)])) (RL (18,[(1,1,2)]))) (RL (5,[(3,1,2)]))) (RN (RL (0,[(1,0,2),(3,1,3)])) (RL (18,[(3,1,2)]))))) (RN (RN (RN (RN (RL (0,[(1,1,2)])) (RL (6,[(2,0,1),(2,2,3)]))) (RL (0,[(3,0,1),(1,3,4)]))) (RN (RL (0,[(0,0,1),(3,2,3)])) (RL (9,[(1,0,2)])))) (RN (RN (RL (2,[(3,0,1)])) (RL (1,[(2,0,2),(2,1,3)]))) (RN (RL (0,[(0,0,1),(1,0,3)])) (RL (1,[(1,1,3),(3,2,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (5,[])) (RL (0,[(0,0,1),(1,2,3),(3,4,5)]))) (RL (0,[(1,1,3),(0,2,4)]))) (RN (RL (0,[(2,1,3),(2,2,3)])) (RL (6,[(2,0,1),(1,0,2)])))) (RN (RN (RN (RL (10,[])) (RL (0,[(3,0,3),(1,1,2),(3,3,5)]))) (RL (6,[(1,1,2),(3,0,3)]))) (RN (RL (4,[(1,2,3)])) (RL (1,[(0,0,2),(1,0,3)]))))) (RN (RN (RN (RN (RL (0,[(0,1,3)])) (RL (3,[(1,1,3)]))) (RL (0,[(2,0,2),(1,3,4)]))) (RN (RL (2,[(2,0,1)])) (RL (1,[(1,1,2),(1,1,3)])))) (RN (RN (RL (2,[(1,1,2)])) (RL (4,[(2,2,3)]))) (RN (RL (2,[(3,0,3)])) (RL (0,[(1,2,3),(3,0,4),(3,1,4)])))))) (RN (RN (RN (RN (RN (RL (0,[(3,0,1)])) (RL (0,[(0,0,1),(1,0,3),(1,1,2)]))) (RL (0,[(0,2,3),(1,0,4)]))) (RN (RL (0,[(1,1,3),(2,2,3)])) (RL (1,[(1,0,3),(3,1,4)])))) (RN (RN (RN (RL (1,[(2,1,2)])) (RL (12,[(1,0,1)]))) (RL (6,[(1,0,1),(2,0,2)]))) (RN (RL (0,[(3,0,1),(1,2,3)])) (RL (0,[(2,0,1),(1,1,2),(1,2,3)]))))) (RN (RN (RN (RN (RL (12,[])) (RL (6,[(0,0,2),(1,1,3)]))) (RL (0,[(1,0,3),(1,1,3)]))) (RN (RL (0,[(1,0,3),(3,2,4)])) (RL (0,[(2,0,3),(3,1,2)])))) (RN (RN (RL (2,[(1,0,3)])) (RL (2,[(1,0,3),(1,1,2)]))) (RN (RL (0,[(3,2,3),(1,0,4)])) (RL (0,[(3,0,3),(3,1,2),(1,3,5)]))))))))))
def s18_t : Tabs := (311,84,s18_C.map (mkCut true s18_Z),(RN (RN (RN (RN (RN (RN (RN (RL (1,0)) (RL (7,3))) (RL (9,13))) (RN (RN (RL (8,24)) (RL (17,19))) (RL (11,19)))) (RN (RN (RN (RL (6,2)) (RL (6,30))) (RL (6,3))) (RN (RL (16,0)) (RL (16,25))))) (RN (RN (RN (RN (RL (4,20)) (RL (8,28))) (RL (6,0))) (RN (RL (9,25)) (RL (9,24)))) (RN (RN (RN (RL (16,20)) (RL (23,3))) (RL (6,10))) (RN (RL (6,14)) (RL (8,2)))))) (RN (RN (RN (RN (RN (RL (1,5)) (RL (23,29))) (RL (4,5))) (RN (RN (RL (6,22)) (RL (11,14))) (RL (17,21)))) (RN (RN (RN (RL (23,21)) (RL (11,26))) (RL (4,2))) (RN (RL (23,31)) (RL (9,5))))) (RN (RN (RN (RN (RL (11,3)) (RL (16,21))) (RL (1,2))) (RN (RL (17,25)) (RL (9,0)))) (RN (RN (RN (RL (23,22)) (RL (17,27))) (RL (6,20))) (RN (RL (4,13)) (RL (11,13))))))) (RN (RN (RN (RN (RN (RN (RL (1,3)) (RL (7,13))) (RL (1,13))) (RN (RN (RL (15,13)) (RL (1,18))) (RL (7,5)))) (RN (RN (RN (RL (8,10)) (RL (4,22))) (RL (7,14))) (RN (RL (1,21)) (RL (16,26))))) (RN (RN (RN (RN (RL (11,27)) (RL (16,22))) (RL (15,12))) (RN (RL (1,19)) (RL (8,0)))) (RN (RN (RN (RL (16,24)) (RL (11,2))) (RL (7,22))) (RN (RL (11,10)) (RL (15,3)))))) (RN (RN (RN (RN (RN (RL (4,12)) (RL (23,27))) (RL (7,2))) (RN (RN (RL (4,21)) (RL (15,10))) (RL (4,28)))) (RN (RN (RN (RL (8,12)) (RL (15,30))) (RL (6,12))) (RN (RL (1,25)) (RL (17,24))))) (RN (RN (RN (RN (RL (15,14)) (RL (17,20))) (RL (15,31))) (RN (RL (23,19)) (RL (16,28)))) (RN (RN (RN (RL (16,18)) (RL (4,0))) (RL (6,18))) (RN (RL (4,14)) (RL (16,19)))))))),RE)
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s18_D3 : BTree StP := BL []
theorem s18_I3 : LevelNT true s18_T 3 s18_D3 := levelEmpty
noncomputable def s18_G4x0 : List StP :=[([w24,w182,w10,w14,w183],[1,17,11,78,14,6,3,43,24,68]),([w182,w10,w14,w12,w183],[1,10,17,30,16,43,5,78,77,68,267])]
noncomputable def s18_D4 : BTree StP :=(BL s18_G4x0)
set_option maxHeartbeats 0 in theorem s18_C4x0 : K true s18_T s18_t 3 s18_D3 s18_G4x0 = true := by decide +kernel
theorem s18_I4 : LevelNT true s18_T 4 s18_D4 := (LL s18_B s18_W s18_I3 s18_C4x0)
noncomputable def s18_G5x0 : List StP :=[([w184,w61,w8,w3,w14,w185],[1,2,4,9,33,29,35,50,19,46,27]),([w186,w61,w8,w3,w14,w185],[1,2,4,12,53,18,35,15,27,28,9,45,46,38,116]),([w187,w67,w3,w10,w14,w183],[17,1,4,35,54,40,50,30,52,10,7,11,170]),([w188,w189,w0,w3,w14,w183],[1,22,32,47,23,2,3,44,80,43,9,50,10,116,117]),([w182,w3,w10,w14,w183,w190],[1,38,43,10,17,40,14,24,27,3,78,49,320,267]),([w0,w191,w8,w3,w42,w183],[1,2,4,5,9,29,23,15,17,59,16]),([w0,w8,w3,w192,w14,w183],[3,50,54,27,17,40,9,10,1,30,8])]
noncomputable def s18_G5x1 : List StP :=[([w193,w194,w0,w8,w3,w42],[2,9,10,12,1,35,4,19,46,7]),([w195,w61,w8,w3,w14,w183],[2,9,30,15,11,27,12,5,1,52,17,38,25,127]),([w186,w0,w8,w196,w3,w14],[2,35,4,5,6,12,77,10,27,15]),([w24,w197,w0,w8,w14,w183],[1,2,5,6,12,10,3,9,30,34,4,54]),([w24,w198,w0,w8,w14,w183],[1,5,6,10,12,30,3,34,9,7,2,4,65]),([w182,w199,w8,w3,w14,w183],[10,17,78,40,27,1,3,30,80,35,16,83,233,117]),([w15,w200,w14,w16,w12,w183],[74,43,10,6,16,24,50,30,2,4,7,15])]
noncomputable def s18_G5x2 : List StP :=[([w201,w202,w0,w8,w3,w185],[2,80,10,65,4,21,28,14,35,5,29,19]),([w201,w8,w3,w10,w203,w185],[1,8,28,4,46,53,29,2,3,43,9,50,54]),([w186,w53,w8,w3,w14,w185],[1,2,4,12,77,10,27,35,46,53,6]),([w189,w0,w3,w204,w14,w183],[1,22,32,47,23,35,50,2,3,43,9,366,149]),([w182,w8,w3,w205,w14,w183],[10,17,78,14,6,3,35,1,80,12,8,40,84,233,163]),([w0,w206,w10,w14,w183,w185],[2,43,4,23,24,10,21,1,74,46,6,15]),([w8,w207,w3,w14,w140,w183],[1,2,3,5,8,75,10,12,65,46,54,153])]
noncomputable def s18_G5x3 : List StP :=[([w195,w67,w3,w10,w14,w183],[7,1,5,35,25,14,43,65,50,10,17,30,68,141]),([w24,w187,w15,w10,w14,w183],[17,1,50,30,35,54,6,2,3,43,4,61,7,16,24,267]),([w24,w9,w194,w10,w14,w183],[0,17,1,30,10,15,11,78,23,3,43,33,6,24,68]),([w24,w15,w10,w14,w183,w208],[0,17,43,10,24,7,14,6,1,2,3,35,5,54,68]),([w187,w15,w37,w3,w14,w183],[43,17,1,32,40,35,50,54,30,12,2,73,7,119]),([w209,w210,w3,w211,w14,w183],[32,74,30,21,23,8,35,6,1,3,80,38,70,118,149]),([w209,w0,w3,w211,w14,w212],[28,74,46,32,21,30,50,6,2,3,80,70,366,149]),([w182,w8,w3,w14,w12,w183],[0,1,10,17,8,16,12,40,27,3,59,78,395,116])]
noncomputable def s18_G5x4 : List StP :=[([w201,w213,w0,w8,w3,w185],[3,50,10,12,28,54,21,14,35,4,5,52]),([w187,w53,w8,w3,w14,w183],[2,65,17,12,10,30,15,40,1,4,52,7,119]),([w214,w189,w0,w3,w14,w183],[1,22,32,23,47,3,50,17,2,80,37,9,252,116]),([w209,w15,w215,w3,w14,w183],[17,7,40,1,30,15,27,35,2,10,12,252]),([w15,w10,w14,w12,w183,w208],[0,43,10,17,24,16,50,30,1,2,35,4,5,46,7,68,267]),([w216,w0,w8,w14,w12,w183],[2,35,5,12,10,6,80,30,24,4,45,50,7])]
noncomputable def s18_G5x5 : List StP :=[([w217,w218,w0,w8,w3,w14],[1,3,4,5,6,27,12,2,65,46,10,25,116]),([w182,w3,w10,w14,w183],[0,1,17,78,38,40,14,43,10,16,27,24,11,3,233,273]),([w15,w3,w219,w14,w183,w208],[2,82,40,38,1,35,7,27,3,4,5,320]),([w0,w8,w14,w12,w220,w183],[1,10,12,17,30,16,25,3,34,4,45,65,46])]
noncomputable def s18_G5x6 : List StP :=[([w193,w0,w8,w3,w42,w221],[1,2,4,9,10,12,35,19,46,7]),([w187,w15,w10,w14,w12,w183],[17,1,43,4,50,10,16,24,30,2,52,46,54,68,119]),([w187,w61,w8,w3,w14,w183],[2,9,17,30,38,15,1,4,40,35,52,12,27,127]),([w209,w210,w222,w3,w14,w183],[32,23,74,21,30,8,1,3,80,35,63,64]),([w189,w0,w223,w3,w14,w183],[1,22,32,23,74,35,2,16,3,37,9,50]),([w0,w8,w224,w14,w12,w183],[2,35,5,12,10,6,80,30,24,4,45,50,7]),([w0,w23,w10,w14,w183,w190],[1,2,43,10,30,17,63,21,4,5,6,23,267])]
noncomputable def s18_G5x7 : List StP :=[([w201,w225,w8,w3,w140,w185],[1,3,12,30,2,4,29,5,28,65,46,10,7,58]),([w24,w182,w8,w3,w14,w183],[0,1,10,17,15,78,12,14,40,3,34,27,393,116,233]),([w226,w227,w0,w8,w14,w183],[1,34,26,17,45,35,2,59,3,37,9,48,50,30]),([w228,w227,w0,w8,w14,w183],[1,34,26,45,48,30,2,3,43,9,50,17]),([w227,w0,w229,w8,w14,w183],[1,34,26,45,48,30,40,62,8,2,3,37,9,50]),([w227,w0,w8,w230,w14,w183],[1,34,26,45,48,30,2,3,43,9,50,17]),([w209,w0,w222,w3,w14,w212],[28,32,74,21,46,30,2,3,82,80,50,63])]
noncomputable def s18_G5x8 : List StP :=[([w201,w67,w3,w10,w14,w185],[1,28,53,35,43,50,40,27,18,82,4,52,65,141]),([w9,w194,w10,w14,w12,w183],[0,10,17,1,30,63,16,15,43,33,21,78,77,68,119,267]),([w0,w8,w14,w12,w231,w183],[1,2,19,10,12,30,21,25,3,34,4,9,45])]
noncomputable def s18_D5 : BTree StP :=(BN (BN (BL s18_G5x0) (BN (BL s18_G5x1) (BL s18_G5x2))) (BN (BN (BL s18_G5x3) (BN (BL s18_G5x4) (BL s18_G5x5))) (BN (BL s18_G5x6) (BN (BL s18_G5x7) (BL s18_G5x8)))))
set_option maxHeartbeats 0 in theorem s18_C5x0 : K true s18_T s18_t 4 s18_D4 s18_G5x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C5x1 : K true s18_T s18_t 4 s18_D4 s18_G5x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C5x2 : K true s18_T s18_t 4 s18_D4 s18_G5x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C5x3 : K true s18_T s18_t 4 s18_D4 s18_G5x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C5x4 : K true s18_T s18_t 4 s18_D4 s18_G5x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C5x5 : K true s18_T s18_t 4 s18_D4 s18_G5x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C5x6 : K true s18_T s18_t 4 s18_D4 s18_G5x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C5x7 : K true s18_T s18_t 4 s18_D4 s18_G5x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C5x8 : K true s18_T s18_t 4 s18_D4 s18_G5x8 = true := by decide +kernel
theorem s18_I5 : LevelNT true s18_T 5 s18_D5 := (LN (LN (LL s18_B s18_W s18_I4 s18_C5x0) (LN (LL s18_B s18_W s18_I4 s18_C5x1) (LL s18_B s18_W s18_I4 s18_C5x2))) (LN (LN (LL s18_B s18_W s18_I4 s18_C5x3) (LN (LL s18_B s18_W s18_I4 s18_C5x4) (LL s18_B s18_W s18_I4 s18_C5x5))) (LN (LL s18_B s18_W s18_I4 s18_C5x6) (LN (LL s18_B s18_W s18_I4 s18_C5x7) (LL s18_B s18_W s18_I4 s18_C5x8)))))
noncomputable def s18_G6x0 : List StP :=[([w137,w194,w0,w8,w3,w14,w183],[50,17,10,7,40,1,27,3,13,4,31,9,30,318,116]),([w4,w0,w8,w14,w12,w183,w232],[1,2,4,5,10,12,15,65,33,24,68,19,3,50,21,7,119,145]),([w5,w8,w3,w233,w14,w183],[1,3,4,17,2,30,15,40,27,9,18,54,35,29,12,64,13,10,38,273,154]),([w125,w8,w3,w14,w46,w183],[3,5,6,10,30,16,15,1,23,24,12,18,4,138,149,119]),([w53,w8,w3,w14,w12,w183,w185],[0,2,1,53,10,35,4,12,40,27,5,45,65,7,15,127,317,348]),([w0,w61,w8,w3,w14,w183,w190],[1,2,9,33,17,18,27,40,35,4,5,38,14,116,139,288,129,202]),([w0,w206,w8,w3,w14,w183,w185],[0,2,3,4,23,10,12,21,40,15,1,19,46,86,116])]
noncomputable def s18_G6x1 : List StP :=[([w195,w24,w5,w8,w3,w14,w183],[1,5,2,30,15,11,35,7,25,14,3,34,10,12,17,27]),([w195,w15,w3,w10,w14,w183],[0,7,14,43,1,5,50,10,16,65,11,25,35,30,27,24,2,3,17,267,141,233]),([w186,w4,w0,w8,w14,w12,w185],[2,10,4,68,12,21,33,77,25,15,1,26,28,9,50,46,138,118,255]),([w9,w0,w10,w14,w12,w183,w190],[0,10,43,50,30,17,63,16,24,15,33,1,4,5,21,14,68,267,320]),([w234,w0,w8,w3,w14,w183],[3,35,4,50,17,7,16,30,6,13,25,12,18,23,24,15,282,116,86,119]),([w15,w0,w10,w14,w12,w183,w190],[0,1,43,10,50,24,16,63,17,6,68,39,2,4,5,30,14,267,322,288]),([w15,w8,w3,w14,w235,w16,w183],[12,17,24,10,16,25,30,1,35,2,4,42,7,75,15,118])]
noncomputable def s18_G6x2 : List StP :=[([w236,w0,w8,w3,w10,w14,w183],[35,54,27,17,9,50,24,15,11,7,2,3,43,5,116,139,376]),([w193,w0,w8,w3,w14,w42,w185],[2,9,33,10,4,19,46,21,1,28,53,149,239]),([w4,w0,w8,w14,w237,w12,w183],[1,21,2,4,68,15,12,25,33,10,80,65,50,54,6,118,121,138]),([w89,w0,w3,w14,w238,w183],[1,3,5,12,6,4,10,2,7,16,18,30,50,25,51,27,58,233,127,121,388]),([w15,w3,w10,w14,w183,w190,w208],[0,43,10,24,50,30,16,17,14,1,2,3,35,7,49,75,68,267,322,311]),([w239,w0,w8,w3,w14,w183],[1,4,65,50,6,8,25,13,23,16,29,10,12,40,149,116,282]),([w198,w0,w8,w3,w14,w183],[0,1,3,4,5,6,10,7,30,24,81,80,35,14,2,233,121,138,390,149])]
noncomputable def s18_G6x3 : List StP :=[([w240,w0,w61,w8,w14,w183],[1,2,4,13,68,9,17,33,18,6,35,25,16,24,29,5,262,121,260]),([w241,w0,w8,w3,w119,w183],[3,35,29,17,78,54,61,40,12,18,27,24,25,7,14,2,44,149,233,86,282]),([w242,w0,w8,w3,w14,w183],[1,3,4,5,6,10,7,15,9,18,16,30,14,24,153,252,116]),([w9,w194,w3,w10,w14,w183,w190],[0,1,43,10,17,18,30,14,40,27,24,3,21,78,49,38,64,267,320]),([w9,w0,w3,w219,w14,w183,w190],[2,30,10,12,18,15,17,16,13,1,3,4,5,21,49,14,320]),([w197,w0,w8,w3,w14,w183],[0,1,2,3,4,5,6,23,9,10,30,11,35,29,116,138,118,139]),([w243,w0,w8,w3,w14,w183],[1,2,3,4,19,21,9,10,30,14,40,11,27,35,13,118,138]),([w15,w0,w3,w219,w14,w183,w190],[0,1,2,10,12,18,17,14,6,51,3,35,4,5,30,49,16,60,322,287]),([w0,w244,w8,w3,w10,w14,w183],[1,4,5,21,23,50,35,9,18,24,2,3,43,47,30,138,86,386]),([w0,w8,w3,w14,w42,w183,w245],[1,2,9,4,5,10,12,15,17,19,7,16,149,119,116,139])]
noncomputable def s18_G6x4 : List StP :=[([w187,w137,w0,w8,w3,w14,w183],[50,17,10,30,15,3,4,40,80,5,52,9,54,7,149,118,125]),([w246,w0,w8,w3,w14,w183],[3,35,4,5,10,27,9,15,16,21,19,30,18,12,14,51,149,116,86,124]),([w95,w8,w247,w3,w14,w183],[1,2,4,17,7,3,15,40,10,33,24,30,11,27,80,46,233,154,330,170]),([w194,w8,w3,w14,w46,w183],[3,10,17,30,15,1,23,16,24,40,12,18,35,31,20,149,124,86]),([w67,w3,w10,w14,w16,w183],[0,5,17,1,7,43,35,50,2,24,30,60,27,81,11,4,10,233,86,263,354]),([w0,w61,w8,w3,w14,w183,w248],[1,2,4,9,33,11,29,35,5,21,19,38,27,358,116]),([w0,w8,w25,w14,w235,w183],[1,2,12,24,17,8,4,9,18,40,25,45,81,15,54,116,121])]
noncomputable def s18_G6x5 : List StP :=[([w217,w225,w0,w8,w3,w14,w183],[1,3,4,27,2,12,25,30,24,5,46,10,16,149,116,118]),([w186,w146,w8,w3,w14,w185],[2,4,12,21,27,18,1,15,13,40,10,33,14,35,46,264,255,178]),([w24,w249,w5,w0,w8,w14,w183],[0,5,6,34,12,3,9,1,2,19,14,4,10,33,30,62,38,13,81,147,149]),([w24,w249,w15,w0,w8,w14,w183],[0,5,6,34,12,3,1,65,62,10,14,39,2,80,4,33,30,13,322]),([w250,w0,w8,w3,w14,w183],[2,3,4,5,6,30,7,9,18,8,16,14,51,153,163,252]),([w251,w0,w8,w3,w14,w183],[3,35,4,50,21,16,27,13,25,15,30,12,10,14,24,282,116,149]),([w225,w252,w8,w3,w14,w140,w183],[3,5,1,4,6,8,12,29,25,2,35,65,7,38,127,138]),([w218,w0,w8,w3,w14,w253,w183],[0,1,3,5,6,12,30,2,4,29,65,10,7,287,116,138]),([w0,w8,w3,w14,w254,w140,w183],[1,2,3,19,8,25,4,29,12,6,65,54,10,149,116,119,124])]
noncomputable def s18_G6x6 : List StP :=[([w195,w4,w0,w8,w14,w12,w183],[30,2,5,68,9,12,16,15,65,10,25,3,4,52,50,17,33,7,118,119]),([w125,w8,w3,w14,w12,w212],[1,2,19,10,46,4,12,30,27,50,17,33,3,28,45,149,127,274]),([w255,w0,w8,w3,w14,w183,w256],[1,9,29,15,23,12,19,6,16,54,81,2,5,47,286,116]),([w53,w0,w8,w3,w14,w183,w190],[1,2,65,12,10,17,40,27,35,4,5,49,14,119,145,153,233,288]),([w0,w8,w196,w3,w14,w12,w183],[0,2,35,5,6,10,12,4,27,15,80,45,54,33,154,233,392,119]),([w0,w8,w3,w10,w14,w257,w190],[1,17,15,14,5,27,40,9,19,2,3,43,4,50,49,24,121]),([w0,w8,w14,w258,w12,w183],[1,2,5,12,8,3,4,18,40,13,59,16,29,65,33,54,17,149,138,118])]
noncomputable def s18_G6x7 : List StP :=[([w259,w0,w8,w3,w14,w260,w183],[1,2,19,21,10,30,3,29,14,80,4,5,9,65,149,119,282]),([w261,w0,w8,w3,w14,w73,w183],[1,2,5,6,10,3,30,29,80,4,9,65,149,121]),([w194,w0,w8,w3,w42,w183,w190],[2,9,14,16,12,17,40,27,1,35,4,31,7,30,49,163,326]),([w67,w3,w10,w14,w183,w185],[0,4,14,1,53,43,35,50,24,2,40,11,18,64,5,10,163,86,317,304,346]),([w0,w8,w224,w3,w14,w183,w190],[2,80,35,30,24,17,14,10,6,4,5,50,49,68,118,145,149]),([w0,w8,w3,w262,w14,w183,w190],[1,80,50,8,24,17,14,6,27,18,2,54,49,25,116,153])]
noncomputable def s18_G6x8 : List StP :=[([w195,w0,w8,w3,w42,w183],[2,9,7,30,14,59,15,16,5,4,25,18,19,24,27,17,149,277,119]),([w263,w0,w8,w3,w14,w183,w185],[3,29,50,10,27,12,21,40,15,1,5,46,116,154]),([w125,w8,w3,w264,w12,w183],[1,2,5,29,6,11,42,12,7,15,10,59,25,30,27,3,149,127,124]),([w0,w8,w3,w265,w14,w183,w190],[1,3,10,8,24,11,17,14,6,27,54,49,25,322,116])]
noncomputable def s18_G6x9 : List StP :=[([w201,w187,w4,w0,w8,w3,w185],[4,6,28,46,52,2,9,73,65,10,3,5,37,50,7,30,14,154,116,118]),([w24,w0,w8,w52,w14,w183,w190],[1,50,10,15,12,17,65,14,24,6,3,5,54,49,8,56,68,153]),([w213,w0,w8,w3,w14,w183,w185],[0,3,50,10,12,21,54,7,15,40,35,4,5,46,116,154]),([w137,w0,w8,w3,w14,w183,w208],[0,50,3,17,10,7,40,80,27,30,15,1,4,5,9,121,116,138]),([w266,w0,w8,w3,w14,w183,w190],[1,2,9,10,12,17,40,14,35,23,4,5,49,163,287]),([w0,w23,w10,w14,w183],[0,1,2,43,4,23,5,21,10,30,63,16,24,15,138,127,267,394]),([w101,w8,w3,w14,w183,w185],[3,4,10,15,27,1,53,24,30,40,18,80,33,35,7,5,46,233,273,125])]
noncomputable def s18_G6x10 : List StP :=[([w201,w67,w0,w3,w10,w14,w183],[0,1,43,50,2,5,14,35,18,25,27,28,4,65,10,17,119,138,121,129,163]),([w195,w0,w8,w10,w14,w12,w183],[30,5,9,68,50,12,15,65,11,25,2,43,4,52,17,59,33,7,63,267,127]),([w0,w22,w3,w14,w267,w183],[1,3,10,11,17,38,4,43,40,25,7,33,51,15,54,254,116,121])]
noncomputable def s18_G6x11 : List StP :=[([w201,w187,w0,w8,w3,w10,w185],[4,46,28,52,21,27,50,9,65,2,3,43,5,44,73,7,30,14,311,116]),([w24,w268,w15,w0,w3,w14,w183],[74,21,1,2,10,35,50,7,14,12,3,32,30,6,62,18,322,163,287]),([w249,w269,w8,w3,w14,w183],[1,4,5,6,10,11,23,3,30,9,15,29,12,320,116,252]),([w270,w0,w8,w3,w14,w183,w185],[3,50,54,10,23,12,21,40,15,35,5,46,86,116]),([w89,w8,w3,w14,w183,w185],[2,3,4,15,27,1,53,12,40,30,24,11,7,5,233,330,86,138]),([w15,w3,w109,w14,w183,w185],[3,44,14,10,53,40,24,1,18,16,15,80,35,7,2,5,30,124,233,86]),([w0,w8,w3,w10,w14,w183,w271],[1,8,5,4,21,50,9,18,14,65,2,3,43,47,54,25,252,116]),([w8,w3,w114,w14,w183,w185],[2,3,29,14,15,1,53,8,76,9,18,64,13,5,309,119]),([w8,w3,w115,w14,w183,w185],[3,54,27,10,15,1,53,8,76,18,24,16,80,5,124,233]),([w8,w3,w10,w14,w16,w183,w257],[1,7,15,60,5,30,9,50,11,2,3,43,4,65,17,24,68,263])]
noncomputable def s18_G6x12 : List StP :=[([w236,w60,w0,w8,w3,w14,w183],[35,9,50,10,17,12,54,15,23,24,5,7,11,147,149]),([w53,w0,w8,w3,w14,w183,w272],[1,2,4,65,12,10,5,7,35,21,47,6,233,139]),([w54,w0,w8,w3,w14,w183,w190],[1,65,50,10,12,17,40,14,15,27,5,54,49,116,153]),([w273,w0,w8,w3,w14,w183,w190],[1,9,50,10,12,17,40,14,35,27,54,49,25,233,391]),([w0,w8,w274,w3,w14,w260,w183],[1,2,19,8,21,18,29,14,3,9,54,25,119,138,149]),([w0,w8,w3,w14,w275,w212],[2,80,5,6,46,30,28,33,10,50,9,14,4,149,369,118]),([w61,w8,w3,w14,w16,w12,w183],[2,5,1,38,35,6,30,25,12,27,4,9,42,59,8,16,163])]
noncomputable def s18_G6x13 : List StP :=[([w201,w225,w0,w8,w3,w140,w183],[0,1,3,5,12,2,30,25,4,29,11,10,17,7,14,58,27,116,124]),([w15,w200,w3,w14,w16,w183],[0,43,74,17,10,7,24,16,50,60,1,35,30,6,13,27,2,4,15,116,119]),([w87,w8,w3,w14,w183,w185],[3,4,10,15,16,27,1,53,24,30,40,80,7,35,5,46,124,233,125]),([w61,w8,w3,w14,w12,w183,w185],[0,2,1,53,18,35,4,12,15,40,27,5,9,45,29,46,38,163,145,358])]
noncomputable def s18_G6x14 : List StP :=[([w249,w15,w8,w3,w14,w16,w183],[5,6,3,10,60,27,1,65,30,8,2,80,4,12,16,15,233,126]),([w225,w8,w3,w14,w140,w183,w185],[0,3,1,53,4,12,2,30,76,29,15,5,65,10,7,127,116,254]),([w86,w8,w3,w14,w183,w185],[2,3,4,15,1,53,9,10,40,30,27,11,29,35,13,34,5,309,304]),([w15,w8,w3,w235,w16,w183],[12,17,7,24,1,10,60,29,40,42,16,25,30,13,27,2,15,116,119,118]),([w0,w8,w3,w235,w46,w183],[4,10,12,24,17,30,23,15,16,40,25,18,29,119,149,283])]
noncomputable def s18_G6x15 : List StP :=[([w240,w15,w8,w14,w16,w12,w183],[0,10,17,12,16,30,25,1,35,68,2,3,4,5,42,7,75,8,13,24,15,124]),([w195,w4,w0,w8,w3,w14,w190],[17,30,5,14,2,9,19,40,27,24,3,20,52,37,50,10,49,124,139,86,149]),([w24,w0,w8,w25,w14,w183,w190],[1,2,15,11,12,9,14,17,3,5,54,49,18,8,40,56,27,116,153]),([w249,w0,w8,w3,w14,w83,w183],[1,5,6,10,30,3,16,65,27,18,80,4,12,7,62,149,119]),([w276,w0,w8,w3,w14,w235,w183],[35,12,24,17,15,4,25,29,16,2,42,7,6,149,118]),([w270,w0,w8,w3,w14,w183],[3,35,5,6,50,54,10,30,12,23,7,13,11,15,147,286,116]),([w5,w85,w3,w14,w183,w185],[3,4,1,53,2,10,15,7,9,11,40,27,35,29,18,13,5,38,16,273,309]),([w0,w8,w3,w14,w277,w183],[3,35,50,17,16,4,13,23,15,40,25,30,29,10,12,24,54,282,119,283]),([w0,w8,w3,w14,w278,w183],[1,2,9,19,8,21,18,51,4,25,12,29,10,81,54,282,116,121]),([w0,w8,w3,w14,w279,w183],[1,65,50,17,8,16,4,13,7,40,25,10,12,27,54,282,233,119]),([w0,w8,w3,w235,w83,w183],[1,4,66,16,12,17,7,51,42,40,25,27,29,24,119,149,86])]
noncomputable def s18_G6x16 : List StP :=[([w241,w29,w0,w8,w3,w183],[3,35,17,40,29,2,12,78,54,16,24,27,50,7,14,4,61,233,305,116]),([w249,w15,w8,w3,w14,w183,w208],[3,10,17,14,40,27,9,30,8,1,2,4,5,12,49,322,119,138,320]),([w249,w0,w8,w3,w14,w73,w183],[1,2,5,6,10,3,30,9,29,4,12,149,121]),([w280,w0,w8,w3,w14,w212],[2,28,29,5,6,46,30,18,80,10,9,3,116,118,252]),([w15,w8,w3,w14,w281,w185],[54,27,12,24,53,1,10,40,19,46,16,2,30,119,315,116]),([w0,w8,w200,w14,w16,w12,w183],[0,19,21,9,51,50,12,30,68,1,2,4,42,59,33,7,63,121,138])]
noncomputable def s18_G6x17 : List StP :=[([w195,w41,w0,w8,w3,w14,w183],[9,7,30,33,5,2,16,15,25,27,50,17,14,58,277,139]),([w195,w5,w8,w3,w14,w12,w183],[0,1,5,2,30,38,15,35,25,27,64,3,52,10,12,17,59,7,337]),([w195,w0,w8,w37,w3,w14,w183],[9,7,30,14,33,5,50,25,11,15,2,17,267,139]),([w282,w0,w8,w3,w14,w221],[1,5,6,50,7,16,3,17,12,14,15,27,18,9,147,139,233]),([w63,w0,w8,w3,w14,w235,w183],[12,24,17,30,29,6,16,25,15,1,2,4,32,7,64,149,118]),([w283,w0,w8,w3,w14,w119,w183],[1,9,19,8,21,13,29,10,7,25,2,4,44,388,282]),([w284,w0,w8,w3,w14,w183],[1,3,5,6,50,7,10,12,30,27,14,15,16,147,116,369]),([w0,w8,w3,w285,w14,w183],[3,19,21,54,10,30,9,18,23,8,15,33,7,13,138,323,116]),([w0,w8,w3,w286,w14,w183],[1,2,3,29,23,19,21,8,9,18,16,13,118,163,323]),([w0,w8,w3,w14,w287,w212],[2,80,46,17,10,33,27,30,40,25,9,50,28,149,119,372,116])]
noncomputable def s18_G6x18 : List StP :=[([w240,w0,w8,w46,w12,w183],[4,10,30,68,13,17,12,16,18,51,6,25,15,59,8,24,3,5,138,149,119]),([w288,w0,w8,w3,w14,w183],[1,3,4,5,6,10,11,7,9,30,15,14,118,252]),([w31,w0,w8,w3,w14,w183,w190],[1,2,9,33,15,11,14,17,5,29,49,18,40,60,27,116,139])]
noncomputable def s18_G6x19 : List StP :=[([w289,w0,w8,w14,w12,w183],[2,35,12,17,10,3,4,13,30,6,25,29,65,33,16,34,5,45,149,119,138]),([w290,w0,w8,w14,w12,w183],[1,19,50,12,8,21,9,51,4,10,29,33,25,15,45,54,149,118]),([w182,w8,w3,w14,w183],[0,1,3,10,17,78,8,40,14,24,16,12,15,27,117,124,154,116,233,102]),([w291,w0,w8,w14,w12,w183],[1,50,12,17,8,16,4,65,13,6,68,25,10,33,45,54,282,119]),([w0,w8,w3,w14,w292,w12,w183],[1,2,19,15,25,4,11,27,12,3,45,54,118]),([w8,w72,w3,w73,w183,w185],[2,1,53,8,3,54,15,76,18,9,29,61,64,13,4,5,12,309,273,149])]
noncomputable def s18_G6x20 : List StP :=[([w186,w5,w8,w3,w14,w12,w185],[0,1,2,15,18,35,4,12,53,27,26,28,45,29,46,10,38,40,196,116,270]),([w186,w15,w8,w3,w14,w12,w185],[0,1,10,53,15,16,35,4,12,27,40,2,26,28,45,30,139,255,270,317]),([w249,w293,w8,w3,w14,w183],[1,39,4,5,6,23,3,10,30,11,15,80,9,27,12,384,116,252]),([w294,w0,w8,w14,w12,w183],[1,2,19,12,8,21,9,51,4,68,18,33,25,81,54,282,119,118]),([w15,w0,w200,w14,w12,w183],[0,74,1,43,4,10,6,24,16,68,50,35,25,33,63,13,2,54,30,119,138,315]),([w0,w8,w3,w14,w295,w12,w183],[1,2,6,25,15,11,4,12,27,3,45,54,40,118])]
noncomputable def s18_G6x21 : List StP :=[([w201,w0,w8,w296,w3,w14,w185],[0,80,2,28,21,65,5,46,19,12,35,4,52,50,53,6,16,14,27,124,182,116]),([w137,w8,w3,w14,w16,w183,w185],[50,3,53,30,10,15,7,76,27,8,80,4,5,9,42,46,125,119,129]),([w297,w0,w8,w3,w14,w83,w183],[1,5,6,10,30,3,7,18,16,27,80,4,65,149,119]),([w4,w0,w8,w298,w14,w183,w190],[1,2,9,12,10,17,8,6,13,14,24,3,35,4,5,50,49,23,153]),([w41,w0,w8,w3,w14,w237,w183],[1,4,9,21,33,27,40,15,2,25,50,370,138,202]),([w15,w0,w37,w3,w14,w183,w190],[43,1,10,50,33,17,40,14,27,11,39,2,32,5,65,30,49,158,119,233]),([w0,w8,w3,w14,w299,w42,w183],[1,2,9,19,21,33,18,4,35,29,10,149,163])]
noncomputable def s18_G6x22 : List StP :=[([w195,w24,w0,w8,w10,w14,w183],[30,5,50,7,14,9,12,15,11,65,25,2,3,43,17,33,68,267]),([w24,w137,w0,w8,w14,w183,w185],[50,10,34,12,3,21,80,33,56,40,1,4,5,9,46,54,13,15,129,149]),([w300,w0,w8,w3,w10,w14,w183],[1,5,21,8,50,9,54,7,11,65,15,2,3,43,4,118,139,381]),([w301,w0,w8,w3,w14,w183],[1,2,3,4,5,6,7,12,16,24,30,50,14,35,118,138]),([w0,w8,w3,w302,w14,w119,w183],[3,17,30,9,29,40,10,27,18,15,4,44,50,12,273,118])]
noncomputable def s18_G6x23 : List StP :=[([w201,w15,w3,w10,w14,w185],[0,1,28,53,43,40,27,35,50,10,16,65,18,2,3,4,52,30,273,86,145,311,185]),([w195,w121,w8,w3,w10,w14,w183],[7,1,5,30,14,9,50,25,15,11,2,3,43,65,17,68,138,141]),([w15,w3,w10,w14,w16,w183,w190],[43,10,24,50,16,1,30,17,60,2,3,5,7,49,75,14,15,68,233,267,263])]
noncomputable def s18_G6x24 : List StP :=[([w303,w0,w8,w3,w10,w14,w183],[54,30,27,5,9,50,15,17,11,65,7,2,3,43,21,376,86]),([w201,w304,w0,w3,w10,w14,w185],[28,21,43,10,50,46,74,40,27,65,3,4,5,73,53,30,63,14,116,141]),([w201,w121,w8,w3,w10,w14,w185],[0,1,28,53,19,46,40,27,9,50,2,3,43,4,52,65,75,141]),([w195,w0,w8,w3,w10,w14,w190],[17,30,5,14,40,27,25,50,9,2,3,43,20,52,47,65,49,267,86,116]),([w77,w305,w0,w8,w3,w183],[2,3,35,5,6,78,16,4,54,23,24,12,50,14,15,29,56,138,305]),([w13,w0,w8,w3,w42,w183,w306],[0,2,9,1,10,12,5,35,17,6,19,7,30,49,14,23]),([w53,w8,w3,w14,w16,w12,w183],[2,5,6,1,35,10,12,30,25,27,4,65,42,59,7,8,16,86,354]),([w0,w8,w3,w14,w307,w16,w183],[3,5,6,50,16,7,80,30,1,4,9,12,60,23,27,124,116])]
noncomputable def s18_G6x25 : List StP :=[([w186,w194,w0,w8,w3,w14,w12],[2,10,1,25,35,12,27,17,40,26,28,31,50,59,33,30,344]),([w24,w9,w0,w10,w14,w183,w190],[0,50,30,10,43,17,63,24,16,15,33,1,3,5,54,21,49,14,68,320,119]),([w24,w15,w0,w10,w14,w183,w190],[0,1,50,10,43,24,17,63,6,14,39,2,3,5,54,30,49,16,60,68,322,119]),([w308,w0,w8,w3,w14,w185],[2,28,9,33,21,10,4,5,46,19,40,18,25,27,1,53,149,154,329,145]),([w15,w0,w3,w309,w14,w183,w190],[3,1,10,18,24,14,17,27,6,39,2,80,44,47,30,49,322,119,233])]
noncomputable def s18_G6x26 : List StP :=[([w201,w0,w8,w3,w310,w14,w185],[80,28,21,65,19,46,40,27,25,1,2,4,73,50,53,14,154,116]),([w186,w41,w0,w8,w3,w14,w185],[0,4,12,77,27,21,2,25,15,6,1,50,46,16,116,138,255]),([w186,w0,w126,w8,w3,w14,w190],[1,8,12,17,2,25,14,40,27,26,28,50,16,24,138,171,129]),([w311,w5,w8,w3,w14,w183],[1,3,4,53,2,8,9,7,40,15,38,14,35,29,12,64,13,10,273,119]),([w41,w0,w8,w3,w14,w183,w232],[1,4,65,12,5,7,15,19,2,17,16,50,21,116,139,287]),([w312,w0,w8,w3,w42,w183,w190],[2,9,4,17,10,12,40,1,23,15,35,5,49,14,57,119]),([w0,w8,w3,w10,w203,w183,w190],[1,14,8,17,4,40,27,9,29,2,3,43,5,50,49,24,121]),([w0,w3,w14,w307,w119,w183],[1,3,5,6,10,8,44,50,16,7,12,18,15,4,149,118])]
noncomputable def s18_G6x27 : List StP :=[([w201,w0,w8,w3,w42,w185],[2,9,33,10,28,4,6,5,46,19,27,14,18,25,1,29,149,145,154,273]),([w249,w0,w313,w3,w14,w183],[1,2,4,5,6,23,3,10,30,11,15,80,65,27,12,322,116,252]),([w36,w0,w8,w3,w14,w183,w314],[1,2,4,9,7,15,12,5,10,35,17,19,16,163,139]),([w0,w8,w68,w14,w12,w183,w185],[2,10,4,68,3,12,80,33,21,1,34,26,5,9,46,6,15,118]),([w0,w8,w3,w42,w183,w221],[0,1,2,9,7,14,15,4,17,12,16,24,18,35,27,5,233,119,327,340])]
noncomputable def s18_G6x28 : List StP :=[([w24,w15,w8,w14,w16,w183,w315],[5,40,10,12,30,16,13,24,7,60,1,2,3,35,54,17,8,15,68]),([w316,w15,w8,w3,w14,w16,w183],[5,6,12,24,10,16,30,1,35,2,54,7,60,15,118]),([w268,w15,w3,w14,w183,w208],[0,3,17,7,40,14,2,10,12,8,80,16,24,1,35,15,27,82,32,74,38,233,315,86,320]),([w31,w8,w3,w14,w16,w183],[2,5,6,9,30,12,1,42,60,15,11,38,8,29,163,147]),([w317,w0,w8,w3,w14,w183],[1,2,4,5,6,65,12,7,10,35,16,14,24,233,124,348,129]),([w0,w8,w3,w14,w16,w318,w183],[2,3,19,6,30,27,16,80,11,25,1,34,4,9,42,7,393,124,116]),([w0,w8,w3,w14,w119,w237,w183],[1,80,21,15,29,10,33,25,18,27,40,2,4,44,121,129])]
noncomputable def s18_G6x29 : List StP :=[([w201,w0,w8,w3,w319,w14,w185],[0,50,10,3,28,21,5,46,33,6,80,35,4,52,53,25,13,14,154,116,118]),([w320,w0,w8,w3,w14,w260],[1,8,2,3,18,12,29,19,21,5,14,9,10,25,28,139,377]),([w186,w53,w0,w8,w3,w14,w183],[0,1,2,4,12,24,27,10,35,25,5,16,116,145]),([w24,w15,w10,w14,w183,w185],[0,54,53,7,43,24,10,16,50,1,6,35,63,14,11,2,3,4,5,30,119,273,163,127,295]),([w107,w0,w8,w3,w14,w183,w190],[3,35,50,10,12,17,30,21,14,40,23,5,54,49,116,153]),([w182,w8,w3,w14,w183,w190],[0,1,3,10,8,24,17,14,40,27,16,12,15,78,49,320,116,124,117]),([w8,w3,w14,w16,w237,w183],[2,80,53,30,1,15,27,18,33,25,76,16,9,8,4,42,149,118,86])]
noncomputable def s18_G6x30 : List StP :=[([w187,w15,w3,w10,w14,w183],[0,17,1,4,43,50,40,30,10,16,24,54,35,11,2,3,52,7,311,170,233,267]),([w31,w0,w8,w14,w183,w315],[1,2,29,13,15,23,9,33,5,40,11,24,54,18,17,297,147]),([w194,w0,w8,w3,w42,w183],[0,2,9,17,7,40,14,1,4,12,10,35,24,18,16,27,30,233,119,340]),([w321,w0,w8,w3,w14,w183],[1,2,4,5,6,65,12,7,10,35,16,13,14,233,287]),([w0,w8,w224,w3,w14,w183],[0,2,80,35,4,5,6,7,30,24,10,16,14,15,50,163,118,138,149]),([w0,w8,w3,w14,w322,w183,w315],[1,54,27,10,18,8,5,40,13,24,3,48,6,285,124])]
noncomputable def s18_G6x31 : List StP :=[([w9,w194,w8,w3,w14,w12,w183],[0,17,10,30,1,12,16,15,35,27,39,3,59,21,78,38,40,116,385,119,149]),([w209,w0,w222,w3,w14,w183,w190],[0,30,2,3,15,10,17,12,40,14,27,80,32,74,50,63,49,163,138]),([w323,w0,w8,w3,w14,w183],[1,2,3,4,5,6,7,12,30,24,50,14,35,10,233,287]),([w266,w0,w8,w3,w14,w183],[1,2,4,5,6,9,7,10,12,35,24,16,14,163,287]),([w0,w3,w14,w119,w324,w183],[1,5,9,10,21,15,29,2,33,11,67,18,25,7,30,16,4,149])]
noncomputable def s18_G6x32 : List StP :=[([w225,w0,w8,w3,w140,w183,w190],[1,3,4,17,12,40,30,29,27,2,5,65,10,49,14,58,116,121,144]),([w5,w0,w8,w14,w325,w12,w183],[0,17,4,12,3,9,68,6,1,2,29,25,34,10,33,30,38,13,11,153,118]),([w15,w0,w8,w14,w325,w12,w183],[0,17,4,68,3,12,6,9,1,65,10,25,39,2,34,33,30,16,13,153]),([w15,w8,w14,w16,w12,w183,w315],[5,12,10,16,30,40,13,24,68,1,2,35,4,48,42,17,59,7,8,15,124]),([w0,w8,w23,w3,w14,w183,w190],[0,1,2,3,8,10,12,17,21,23,40,27,4,5,116,153,124]),([w61,w8,w3,w14,w16,w183],[0,2,5,9,30,12,6,1,27,38,35,16,19,8,4,42,129,262,202,163,337])]
noncomputable def s18_G6x33 : List StP :=[([w201,w8,w3,w73,w185],[1,8,2,3,18,12,28,29,53,46,9,10,4,273,116]),([w217,w8,w3,w14,w140,w185],[1,8,2,3,18,12,4,53,46,76,29,65,10,28,149,330,241,255]),([w186,w4,w0,w8,w14,w12,w190],[1,30,2,10,12,17,25,68,35,4,9,50,13,14,77,24,129,153]),([w24,w15,w10,w14,w16,w183],[0,5,17,50,1,10,16,43,24,7,60,35,30,6,11,2,3,54,15,68,119,267,263]),([w60,w0,w8,w3,w14,w326,w185],[9,33,50,10,5,46,54,23,21,1,53,27,149,139]),([w187,w0,w8,w37,w3,w14,w183],[0,9,17,30,29,50,33,40,54,15,65,2,5,73,7,149,118,383,116]),([w4,w125,w8,w14,w16,w12,w183],[5,6,1,2,10,12,30,65,68,3,4,9,36,50,42,33,7,25,16,124,119]),([w327,w0,w8,w3,w14,w140,w183],[1,3,5,6,12,2,30,4,29,65,10,7,149,127,116,254]),([w89,w0,w8,w3,w14,w183,w328],[1,2,3,4,7,5,12,16,21,65,6,15,330,388,345]),([w15,w10,w14,w12,w183,w185],[0,43,4,10,16,53,24,68,50,1,6,35,63,11,2,5,54,30,317,127,267,119,324]),([w0,w8,w10,w14,w12,w183,w208],[0,9,50,12,17,30,24,68,6,1,2,43,4,5,42,59,33,7,63,121,138,276]),([w8,w3,w14,w329,w16,w183],[2,80,5,75,30,35,42,60,33,11,15,9,10,8,16,1,4,149,147,86])]
noncomputable def s18_G6x34 : List StP :=[([w24,w209,w0,w3,w14,w183],[2,74,21,30,15,11,7,12,14,10,33,3,34,32,163,138,118]),([w24,w330,w8,w3,w14,w183],[1,2,19,17,15,7,11,12,14,30,38,3,34,29,163,138,153]),([w24,w8,w10,w14,w16,w183,w185],[50,53,30,15,12,9,7,60,24,75,2,3,43,5,46,54,33,68,129,304]),([w331,w0,w3,w14,w119,w183],[1,5,21,9,10,8,29,50,16,33,7,18,15,32,44,149,118]),([w187,w5,w8,w3,w14,w12,w183],[0,17,1,2,30,38,15,35,40,4,3,52,45,54,10,12,27,116,139,127]),([w187,w15,w8,w3,w14,w12,w183],[0,17,1,10,30,16,15,35,12,4,2,3,52,45,54,40,27,124,154,315]),([w268,w0,w3,w14,w83,w183],[1,3,74,21,10,12,2,7,8,16,18,27,50,13,32,233,149]),([w209,w0,w8,w215,w3,w14,w183],[0,17,7,30,40,3,14,9,27,8,1,2,12,163,252,138]),([w332,w0,w8,w3,w14,w183],[1,2,4,5,6,12,7,15,11,51,30,14,3,147,287,116]),([w8,w333,w3,w14,w16,w183],[2,80,5,75,30,24,7,35,15,10,27,16,12,8,60,4,42,163,154]),([w8,w3,w334,w14,w16,w183],[80,50,17,30,24,7,1,15,60,76,10,25,12,8,11,27,4,233,154])]
noncomputable def s18_G6x35 : List StP :=[([w335,w4,w0,w8,w14,w12,w183],[1,2,4,68,21,10,12,33,25,15,3,35,5,9,50,7,6,118]),([w217,w0,w8,w3,w14,w253],[0,1,8,2,3,18,12,4,5,6,25,14,29,65,10,28,139,149,378]),([w4,w194,w0,w8,w14,w12,w183],[17,1,2,10,12,68,9,6,33,24,3,4,31,50,7,30,118,145,119,326]),([w268,w15,w3,w14,w16,w183],[3,74,17,10,7,2,16,13,60,1,8,12,6,35,65,27,32,38,15,233,322,354]),([w268,w269,w3,w14,w183],[1,3,22,32,23,10,11,13,17,8,74,12,15,320,116]),([w209,w0,w215,w3,w14,w183],[0,2,17,7,30,40,15,18,27,3,16,80,14,12,320,116,138,117]),([w336,w0,w8,w3,w14,w337,w183],[2,5,9,10,6,12,1,4,23,19,35,41,7,149,86]),([w338,w0,w8,w3,w14,w183],[1,2,4,5,6,12,7,15,11,33,10,13,14,147,163]),([w0,w8,w3,w14,w329,w119,w183],[80,35,5,6,33,10,29,18,7,15,1,2,4,44,149,129]),([w61,w8,w3,w14,w183,w185],[0,2,4,9,15,33,53,1,27,11,35,40,29,18,5,46,38,127,149,358,202,163,273])]
noncomputable def s18_G6x36 : List StP :=[([w187,w41,w0,w8,w3,w14,w183],[9,17,30,2,4,33,40,29,15,65,5,52,50,7,16,149,118,382,116]),([w4,w8,w14,w16,w12,w183,w185],[2,53,30,15,10,12,9,24,68,16,3,4,5,50,42,46,33,7,118,269,124]),([w0,w339,w3,w14,w119,w183],[1,3,5,6,10,44,16,12,30,7,18,51,11,35,67,4,158,129]),([w0,w8,w3,w14,w340,w183,w185],[2,4,9,33,21,10,15,29,18,40,1,5,46,163,154,116,269])]
noncomputable def s18_G6x37 : List StP :=[([w24,w187,w5,w8,w3,w14,w183],[17,1,2,30,15,38,35,40,50,54,3,4,10,12,7,273,116,139]),([w24,w187,w15,w8,w3,w14,w183],[0,17,1,10,30,15,35,16,12,54,2,3,4,7,40,273,154,315]),([w316,w0,w8,w3,w46,w183],[34,28,19,54,10,30,23,13,15,16,18,7,24,138,149,86]),([w341,w0,w8,w3,w10,w14,w183],[4,21,30,40,23,50,15,9,18,65,2,3,43,304,138]),([w304,w0,w10,w14,w12,w183,w185],[0,10,43,4,50,24,68,33,21,6,15,74,46,54,59,30,63,127])]
noncomputable def s18_G6x38 : List StP :=[([w342,w0,w8,w3,w14,w42,w183],[2,9,1,4,19,10,12,21,35,5,41,7,149,129,154]),([w343,w0,w8,w3,w10,w14,w183],[1,4,8,25,14,50,9,18,24,2,3,43,5,46,11,116,149]),([w187,w121,w8,w3,w10,w14,w183],[17,1,4,30,40,54,50,15,9,18,2,3,43,52,65,7,170,138]),([w15,w8,w215,w3,w14,w183,w208],[0,3,10,17,7,40,30,15,27,9,1,2,54,12,25,16,252,233,320])]
noncomputable def s18_G6x39 : List StP :=[([w186,w15,w8,w3,w14,w185],[26,28,53,29,1,10,40,15,12,16,77,35,27,2,30,315,255,145,317]),([w186,w0,w61,w8,w3,w14,w183],[0,1,2,4,12,18,25,35,27,29,16,5,9,45,13,262,145]),([w249,w0,w8,w3,w14,w212],[2,4,5,6,46,30,10,23,3,9,29,50,12,153,116,252]),([w9,w194,w3,w10,w14,w183],[0,17,78,1,30,43,10,18,40,14,15,16,21,27,23,24,11,3,64,233,267,117]),([w9,w0,w3,w344,w14,w183],[3,54,10,17,27,2,30,18,40,24,15,16,21,80,25,23,11,1,64,121,116,320]),([w4,w0,w8,w14,w345,w183,w185],[4,68,9,2,33,24,10,21,15,1,3,5,37,50,46,54,6,154,118]),([w4,w0,w8,w14,w12,w183,w208],[0,2,17,30,12,9,10,24,15,68,1,3,4,5,50,33,7,6,118,121,138,269]),([w0,w8,w3,w10,w14,w326,w185],[54,27,21,5,46,40,9,50,65,1,43,74,10,12,53,304])]
noncomputable def s18_G6x40 : List StP :=[([w184,w0,w61,w8,w3,w14,w183],[0,1,2,4,9,33,27,35,19,50,29,25,5,38,358,116]),([w346,w0,w8,w3,w10,w14,w183],[35,17,54,30,40,9,50,18,2,3,43,4,5,25,282,379]),([w24,w9,w194,w8,w3,w14,w183],[0,17,10,30,1,15,35,78,12,23,40,39,3,34,21,38,27,116,139,233,117]),([w24,w15,w8,w3,w14,w183,w208],[0,10,17,12,30,15,1,35,7,40,14,2,3,34,5,54,27,116,138,139,233,117]),([w316,w0,w8,w3,w73,w183],[1,2,5,6,29,54,12,24,8,11,61,7,35,149,121,116,138]),([w268,w0,w8,w3,w14,w140,w183],[1,3,19,21,12,2,30,29,4,32,65,10,7,149,116,121,119,153]),([w209,w0,w3,w14,w212],[0,2,3,28,32,74,21,46,80,10,30,50,12,116,118,387,117]),([w0,w347,w8,w3,w14,w183],[1,2,4,5,9,33,23,18,40,25,35,16,29,116,129]),([w0,w8,w3,w219,w14,w183,w208],[0,2,12,17,7,30,14,6,50,8,13,1,3,4,5,138,336,287])]
noncomputable def s18_G6x41 : List StP :=[([w240,w53,w0,w8,w14,w12,w183],[1,2,4,68,35,17,10,6,12,25,5,65,7,13,118,138,153]),([w195,w137,w0,w8,w3,w14,w183],[50,7,30,15,27,10,5,3,13,11,9,17,116,139]),([w202,w0,w8,w3,w14,w183,w185],[0,2,80,24,4,10,21,15,35,5,29,46,54,6,149,370,163]),([w24,w304,w0,w10,w14,w183,w185],[50,54,10,43,23,24,33,21,6,15,3,34,4,74,46,30,63,122]),([w60,w194,w0,w8,w3,w14,w183],[9,50,17,10,1,12,40,14,35,23,7,30,116,380,147]),([w348,w308,w0,w8,w3,w14,w183],[2,4,5,9,23,10,19,12,1,24,35,46,149,86]),([w349,w0,w8,w3,w14,w221],[1,5,6,9,7,14,51,2,17,10,15,35,27,50,118,139,147]),([w53,w8,w3,w14,w16,w183],[2,5,6,65,30,1,7,12,35,10,16,27,8,24,4,42,233,124,116,129]),([w15,w350,w3,w10,w14,w183],[5,7,21,14,43,1,24,50,10,16,35,30,6,27,11,2,3,15,129,233,141]),([w15,w10,w14,w16,w12,w183],[0,5,43,10,16,6,24,50,68,1,35,25,30,11,2,4,7,15,129,354,267,389]),([w0,w101,w3,w14,w183,w256],[1,3,4,16,67,47,10,6,30,13,33,18,11,35,7,5,129,388]),([w0,w37,w3,w14,w83,w183],[1,43,5,21,10,33,8,16,50,7,18,27,24,11,32,233,119])]
noncomputable def s18_G6x42 : List StP :=[([w351,w0,w8,w3,w14,w183],[1,2,4,5,6,12,24,7,8,50,35,14,15,116,153]),([w352,w0,w8,w3,w14,w183],[1,2,4,5,6,9,7,51,10,35,15,12,14,233,287]),([w53,w8,w3,w14,w183,w185],[0,2,4,65,15,27,12,53,1,40,10,35,7,16,24,5,233,124,145,127]),([w15,w3,w10,w14,w183,w208],[0,43,17,7,40,14,24,10,50,1,35,30,16,27,11,2,3,4,5,233,267,117,170]),([w0,w8,w3,w14,w353,w183],[2,80,35,5,6,30,24,7,14,10,12,18,16,15,27,4,50,163,116,138,149]),([w8,w10,w14,w16,w12,w183,w185],[9,50,12,53,30,15,68,24,75,2,43,4,5,42,46,59,33,7,63,127,276,124])]
noncomputable def s18_G6x43 : List StP :=[([w24,w194,w0,w8,w10,w14,w183],[0,17,1,50,7,14,6,9,35,12,33,2,3,43,30,24,68,121,138,147]),([w15,w37,w3,w14,w183,w185],[0,43,32,14,10,53,24,40,16,50,1,12,35,7,11,2,5,30,119,233,267]),([w0,w8,w3,w354,w14,w183,w190],[3,10,30,11,15,17,33,40,14,80,23,54,49,25,320,116]),([w0,w8,w3,w14,w355,w183],[1,80,50,17,8,24,7,40,10,25,27,12,11,15,2,4,233,121,149])]
noncomputable def s18_G6x44 : List StP :=[([w201,w148,w3,w14,w185],[1,2,3,10,12,30,28,53,40,27,65,35,50,4,273,116]),([w193,w0,w8,w3,w42,w190],[0,1,8,2,4,9,33,10,19,17,14,40,27,18,25,49,149]),([w356,w0,w8,w3,w14,w183,w185],[80,50,10,24,4,23,21,15,1,29,19,46,6,368,149]),([w349,w0,w8,w14,w16,w12,w183],[5,6,9,51,2,12,10,33,68,1,4,50,42,7,30,124,138,289]),([w15,w37,w3,w14,w16,w183],[43,5,17,10,7,12,50,16,60,1,30,35,24,6,11,27,2,32,15,233,119,267]),([w8,w39,w3,w14,w183,w185],[2,80,4,15,60,24,35,53,30,16,10,76,7,5,46,124,163])]
noncomputable def s18_G6x45 : List StP :=[([w201,w312,w0,w8,w3,w42,w183],[2,9,5,10,12,1,19,4,24,35,46,17,7,14,57,23,163]),([w201,w0,w8,w3,w10,w203,w183],[0,1,8,5,14,4,27,25,50,9,2,3,43,44,47,54,17,121]),([w193,w13,w0,w8,w3,w42,w183],[0,2,9,1,10,12,19,35,4,25,28,5,46,7,30,14,23,119,129]),([w186,w41,w0,w8,w3,w14,w190],[1,12,17,8,24,25,27,6,2,35,4,50,49,16,14,58,77,149,121,153]),([w24,w187,w0,w8,w10,w14,w183],[0,17,30,50,15,12,63,9,24,54,6,2,3,4,5,33,7,118,276]),([w4,w125,w8,w14,w12,w183,w185],[1,21,2,4,68,10,12,33,65,15,3,5,9,36,50,46,7,6,77,138,262]),([w4,w0,w357,w8,w14,w12,w183],[0,21,2,35,4,25,12,65,16,68,1,3,9,41,50,10,33,7,145,118,119]),([w358,w0,w8,w3,w10,w14,w183],[1,4,5,8,14,25,50,9,18,65,2,3,43,47,75,329,116]),([w11,w3,w10,w14,w16,w183],[5,17,43,10,16,50,7,60,15,30,24,27,11,1,3,78,233,267,86]),([w359,w0,w8,w14,w12,w183],[1,2,5,12,6,65,13,4,68,16,30,10,35,33,54,145,138,118]),([w0,w8,w360,w3,w14,w361,w183],[19,10,30,21,14,18,15,80,8,40,2,3,54,58,138,119]),([w8,w3,w42,w16,w183,w185],[2,4,9,7,15,59,53,30,10,76,60,16,18,8,24,27,5,42,149,163,129])]
noncomputable def s18_G6x46 : List StP :=[([w312,w8,w3,w42,w16,w183],[1,2,5,9,12,6,7,30,4,10,16,23,15,19,18,8,24,27,42,233,149]),([w54,w8,w3,w14,w16,w183],[5,65,50,30,17,16,7,1,15,12,60,19,10,8,24,27,54,233,119]),([w0,w350,w8,w3,w42,w183],[2,5,9,7,59,6,14,16,4,30,18,19,8,24,27,1,149,233,119]),([w0,w8,w3,w42,w183,w208],[2,9,7,59,17,30,40,14,4,15,10,18,16,24,27,1,32,5,149,233,119]),([w0,w8,w14,w362,w12,w183],[1,2,5,12,8,4,9,51,40,18,45,19,10,33,15,54,149,118]),([w8,w3,w19,w14,w183,w185],[80,50,54,27,15,24,1,53,8,76,16,18,5,124,233])]
noncomputable def s18_G6x47 : List StP :=[([w24,w349,w0,w8,w14,w16,w183],[5,6,2,12,9,51,10,33,7,1,34,50,54,30,60,68,124,121,138]),([w24,w0,w8,w10,w14,w183,w208],[0,50,17,30,12,9,7,14,24,6,1,2,3,43,5,54,33,68,121,138]),([w363,w0,w8,w3,w14,w183,w185],[4,9,50,23,33,21,15,18,40,1,5,46,311,116]),([w209,w0,w3,w211,w14,w183,w190],[0,30,3,50,15,17,14,12,6,18,2,80,35,32,74,49,40,70,118,117,149,365]),([w67,w0,w3,w10,w14,w183,w190],[1,43,50,2,24,14,17,18,81,27,35,4,5,10,53,49,11,117,163]),([w0,w8,w3,w14,w364,w183],[1,2,5,65,12,6,8,10,4,23,29,18,16,13,54,25,149,287,138]),([w8,w3,w10,w14,w203,w183,w185],[0,1,53,8,4,15,76,9,50,18,2,3,43,5,65,54,304,145])]
noncomputable def s18_G6x48 : List StP :=[([w201,w8,w3,w140,w185],[0,1,8,2,3,18,12,28,4,75,46,65,10,54,116,270,149,139,277]),([w187,w0,w8,w10,w14,w12,w183],[0,17,30,9,50,12,15,63,24,4,6,2,43,5,52,54,33,68,118,127]),([w209,w15,w3,w14,w183,w190],[0,3,24,1,30,14,17,27,40,10,15,35,12,16,2,32,74,49,116,117,315,138,320]),([w365,w0,w8,w3,w14,w42,w183],[2,5,9,10,6,12,1,4,35,41,7,149,119,116,139]),([w198,w0,w8,w3,w14,w183,w190],[1,3,10,30,24,17,14,6,27,2,80,4,5,49,322,116,149]),([w0,w61,w8,w14,w183,w315],[1,2,4,13,5,9,33,40,18,68,35,16,24,29,48,17,262,289,119])]
noncomputable def s18_G6x49 : List StP :=[([w186,w146,w0,w8,w3,w14,w190],[2,12,17,18,1,25,14,40,27,33,35,4,10,124,149,138,153]),([w24,w8,w3,w73,w183,w185],[2,54,15,1,53,29,12,11,8,76,61,35,33,3,5,149,163,122,116]),([w366,w0,w8,w3,w14,w183],[2,3,4,5,6,30,7,15,9,18,16,14,163,118,252]),([w227,w0,w8,w14,w183],[0,1,2,3,34,26,45,48,10,30,9,17,12,16,13,14,15,116,118]),([w367,w0,w8,w3,w14,w183,w190],[3,10,30,15,17,14,40,27,9,33,2,4,5,49,38,320,116]),([w225,w0,w8,w3,w14,w183,w368],[1,3,2,4,5,12,6,30,29,11,10,7,25,116,118,158]),([w125,w8,w3,w14,w212],[1,2,3,28,29,46,19,10,12,30,65,50,17,116,127,119,124]),([w0,w369,w8,w14,w12,w183],[1,2,5,12,4,9,51,40,10,30,68,81,35,45,19,33,54,145,262])]
noncomputable def s18_G6x50 : List StP :=[([w146,w357,w8,w3,w14,w183],[2,4,41,21,1,35,33,25,30,18,14,40,16,13,27,15,149,138,178]),([w370,w0,w8,w3,w14,w183],[1,2,4,9,19,21,33,18,14,35,16,27,13,138,264,119,202,255])]
noncomputable def s18_G6x51 : List StP :=[([w240,w0,w61,w8,w14,w12,w183],[1,2,4,17,18,35,25,12,29,6,68,5,9,38,13,121,153]),([w70,w0,w22,w3,w14,w183,w190],[1,3,15,24,10,17,14,2,5,54,33,30,6,58,27,116,139,121,138,259]),([w209,w210,w3,w14,w183],[0,1,3,32,23,74,21,30,18,24,15,12,16,320,386,116]),([w194,w0,w8,w10,w14,w12,w183],[0,17,1,9,68,6,50,12,33,24,2,43,4,31,59,7,30,63,288,138,119,343]),([w194,w8,w3,w14,w212],[1,2,3,28,46,10,12,30,40,31,9,50,17,78,14,116,118,117]),([w0,w8,w3,w14,w371,w183],[2,80,35,4,5,6,7,30,11,33,18,16,14,15,147,163]),([w0,w8,w3,w361,w12,w183,w185],[4,10,12,14,27,18,59,21,40,23,3,45,19,46,30,58,15,154])]
noncomputable def s18_G6x52 : List StP :=[([w24,w0,w8,w73,w183,w315],[1,2,54,5,40,29,51,8,12,23,11,61,35,33,7,3,17,149,121,297]),([w187,w4,w0,w8,w14,w12,w183],[17,30,2,10,12,15,9,24,4,3,5,52,45,50,54,33,6,68,118,119]),([w189,w0,w3,w14,w183],[0,1,2,3,22,32,23,47,12,10,8,11,17,13,15,116,118,117]),([w194,w0,w8,w3,w14,w42,w183],[2,9,17,10,12,1,40,35,4,31,7,30,340,116,119,149,326]),([w372,w8,w3,w14,w183],[1,2,3,31,20,17,18,8,14,24,46,42,12,16,15,116,118,117]),([w255,w0,w8,w3,w14,w183],[1,2,5,6,9,29,23,33,15,16,18,13,147,163]),([w15,w8,w3,w14,w12,w183,w208],[0,10,17,12,30,16,1,15,35,27,2,3,4,5,59,7,40,124,116,138,139,233])]
noncomputable def s18_D6 : BTree StP :=(BN (BN (BN (BN (BN (BL s18_G6x0) (BL s18_G6x1)) (BN (BN (BL s18_G6x2) (BL s18_G6x3)) (BN (BL s18_G6x4) (BL s18_G6x5)))) (BN (BN (BN (BL s18_G6x6) (BL s18_G6x7)) (BN (BL s18_G6x8) (BL s18_G6x9))) (BN (BL s18_G6x10) (BN (BL s18_G6x11) (BL s18_G6x12))))) (BN (BN (BN (BN (BL s18_G6x13) (BL s18_G6x14)) (BN (BL s18_G6x15) (BL s18_G6x16))) (BN (BN (BL s18_G6x17) (BL s18_G6x18)) (BN (BL s18_G6x19) (BL s18_G6x20)))) (BN (BN (BN (BL s18_G6x21) (BL s18_G6x22)) (BL s18_G6x23)) (BN (BN (BL s18_G6x24) (BL s18_G6x25)) (BN (BL s18_G6x26) (BL s18_G6x27)))))) (BN (BN (BN (BN (BL s18_G6x28) (BL s18_G6x29)) (BN (BL s18_G6x30) (BN (BL s18_G6x31) (BL s18_G6x32)))) (BN (BN (BN (BL s18_G6x33) (BL s18_G6x34)) (BN (BL s18_G6x35) (BL s18_G6x36))) (BN (BN (BL s18_G6x37) (BL s18_G6x38)) (BN (BL s18_G6x39) (BL s18_G6x40))))) (BN (BN (BN (BN (BL s18_G6x41) (BL s18_G6x42)) (BN (BL s18_G6x43) (BL s18_G6x44))) (BN (BN (BL s18_G6x45) (BL s18_G6x46)) (BL s18_G6x47))) (BN (BN (BL s18_G6x48) (BN (BL s18_G6x49) (BL s18_G6x50))) (BN (BL s18_G6x51) (BL s18_G6x52))))))
set_option maxHeartbeats 0 in theorem s18_C6x0 : K true s18_T s18_t 5 s18_D5 s18_G6x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x1 : K true s18_T s18_t 5 s18_D5 s18_G6x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x2 : K true s18_T s18_t 5 s18_D5 s18_G6x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x3 : K true s18_T s18_t 5 s18_D5 s18_G6x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x4 : K true s18_T s18_t 5 s18_D5 s18_G6x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x5 : K true s18_T s18_t 5 s18_D5 s18_G6x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x6 : K true s18_T s18_t 5 s18_D5 s18_G6x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x7 : K true s18_T s18_t 5 s18_D5 s18_G6x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x8 : K true s18_T s18_t 5 s18_D5 s18_G6x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x9 : K true s18_T s18_t 5 s18_D5 s18_G6x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x10 : K true s18_T s18_t 5 s18_D5 s18_G6x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x11 : K true s18_T s18_t 5 s18_D5 s18_G6x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x12 : K true s18_T s18_t 5 s18_D5 s18_G6x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x13 : K true s18_T s18_t 5 s18_D5 s18_G6x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x14 : K true s18_T s18_t 5 s18_D5 s18_G6x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x15 : K true s18_T s18_t 5 s18_D5 s18_G6x15 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x16 : K true s18_T s18_t 5 s18_D5 s18_G6x16 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x17 : K true s18_T s18_t 5 s18_D5 s18_G6x17 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x18 : K true s18_T s18_t 5 s18_D5 s18_G6x18 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x19 : K true s18_T s18_t 5 s18_D5 s18_G6x19 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x20 : K true s18_T s18_t 5 s18_D5 s18_G6x20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x21 : K true s18_T s18_t 5 s18_D5 s18_G6x21 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x22 : K true s18_T s18_t 5 s18_D5 s18_G6x22 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x23 : K true s18_T s18_t 5 s18_D5 s18_G6x23 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x24 : K true s18_T s18_t 5 s18_D5 s18_G6x24 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x25 : K true s18_T s18_t 5 s18_D5 s18_G6x25 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x26 : K true s18_T s18_t 5 s18_D5 s18_G6x26 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x27 : K true s18_T s18_t 5 s18_D5 s18_G6x27 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x28 : K true s18_T s18_t 5 s18_D5 s18_G6x28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x29 : K true s18_T s18_t 5 s18_D5 s18_G6x29 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x30 : K true s18_T s18_t 5 s18_D5 s18_G6x30 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x31 : K true s18_T s18_t 5 s18_D5 s18_G6x31 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x32 : K true s18_T s18_t 5 s18_D5 s18_G6x32 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x33 : K true s18_T s18_t 5 s18_D5 s18_G6x33 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x34 : K true s18_T s18_t 5 s18_D5 s18_G6x34 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x35 : K true s18_T s18_t 5 s18_D5 s18_G6x35 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x36 : K true s18_T s18_t 5 s18_D5 s18_G6x36 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x37 : K true s18_T s18_t 5 s18_D5 s18_G6x37 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x38 : K true s18_T s18_t 5 s18_D5 s18_G6x38 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x39 : K true s18_T s18_t 5 s18_D5 s18_G6x39 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x40 : K true s18_T s18_t 5 s18_D5 s18_G6x40 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x41 : K true s18_T s18_t 5 s18_D5 s18_G6x41 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x42 : K true s18_T s18_t 5 s18_D5 s18_G6x42 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x43 : K true s18_T s18_t 5 s18_D5 s18_G6x43 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x44 : K true s18_T s18_t 5 s18_D5 s18_G6x44 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x45 : K true s18_T s18_t 5 s18_D5 s18_G6x45 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x46 : K true s18_T s18_t 5 s18_D5 s18_G6x46 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x47 : K true s18_T s18_t 5 s18_D5 s18_G6x47 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x48 : K true s18_T s18_t 5 s18_D5 s18_G6x48 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x49 : K true s18_T s18_t 5 s18_D5 s18_G6x49 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x50 : K true s18_T s18_t 5 s18_D5 s18_G6x50 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x51 : K true s18_T s18_t 5 s18_D5 s18_G6x51 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C6x52 : K true s18_T s18_t 5 s18_D5 s18_G6x52 = true := by decide +kernel
theorem s18_I6 : LevelNT true s18_T 6 s18_D6 := (LN (LN (LN (LN (LN (LL s18_B s18_W s18_I5 s18_C6x0) (LL s18_B s18_W s18_I5 s18_C6x1)) (LN (LN (LL s18_B s18_W s18_I5 s18_C6x2) (LL s18_B s18_W s18_I5 s18_C6x3)) (LN (LL s18_B s18_W s18_I5 s18_C6x4) (LL s18_B s18_W s18_I5 s18_C6x5)))) (LN (LN (LN (LL s18_B s18_W s18_I5 s18_C6x6) (LL s18_B s18_W s18_I5 s18_C6x7)) (LN (LL s18_B s18_W s18_I5 s18_C6x8) (LL s18_B s18_W s18_I5 s18_C6x9))) (LN (LL s18_B s18_W s18_I5 s18_C6x10) (LN (LL s18_B s18_W s18_I5 s18_C6x11) (LL s18_B s18_W s18_I5 s18_C6x12))))) (LN (LN (LN (LN (LL s18_B s18_W s18_I5 s18_C6x13) (LL s18_B s18_W s18_I5 s18_C6x14)) (LN (LL s18_B s18_W s18_I5 s18_C6x15) (LL s18_B s18_W s18_I5 s18_C6x16))) (LN (LN (LL s18_B s18_W s18_I5 s18_C6x17) (LL s18_B s18_W s18_I5 s18_C6x18)) (LN (LL s18_B s18_W s18_I5 s18_C6x19) (LL s18_B s18_W s18_I5 s18_C6x20)))) (LN (LN (LN (LL s18_B s18_W s18_I5 s18_C6x21) (LL s18_B s18_W s18_I5 s18_C6x22)) (LL s18_B s18_W s18_I5 s18_C6x23)) (LN (LN (LL s18_B s18_W s18_I5 s18_C6x24) (LL s18_B s18_W s18_I5 s18_C6x25)) (LN (LL s18_B s18_W s18_I5 s18_C6x26) (LL s18_B s18_W s18_I5 s18_C6x27)))))) (LN (LN (LN (LN (LL s18_B s18_W s18_I5 s18_C6x28) (LL s18_B s18_W s18_I5 s18_C6x29)) (LN (LL s18_B s18_W s18_I5 s18_C6x30) (LN (LL s18_B s18_W s18_I5 s18_C6x31) (LL s18_B s18_W s18_I5 s18_C6x32)))) (LN (LN (LN (LL s18_B s18_W s18_I5 s18_C6x33) (LL s18_B s18_W s18_I5 s18_C6x34)) (LN (LL s18_B s18_W s18_I5 s18_C6x35) (LL s18_B s18_W s18_I5 s18_C6x36))) (LN (LN (LL s18_B s18_W s18_I5 s18_C6x37) (LL s18_B s18_W s18_I5 s18_C6x38)) (LN (LL s18_B s18_W s18_I5 s18_C6x39) (LL s18_B s18_W s18_I5 s18_C6x40))))) (LN (LN (LN (LN (LL s18_B s18_W s18_I5 s18_C6x41) (LL s18_B s18_W s18_I5 s18_C6x42)) (LN (LL s18_B s18_W s18_I5 s18_C6x43) (LL s18_B s18_W s18_I5 s18_C6x44))) (LN (LN (LL s18_B s18_W s18_I5 s18_C6x45) (LL s18_B s18_W s18_I5 s18_C6x46)) (LL s18_B s18_W s18_I5 s18_C6x47))) (LN (LN (LL s18_B s18_W s18_I5 s18_C6x48) (LN (LL s18_B s18_W s18_I5 s18_C6x49) (LL s18_B s18_W s18_I5 s18_C6x50))) (LN (LL s18_B s18_W s18_I5 s18_C6x51) (LL s18_B s18_W s18_I5 s18_C6x52))))))
noncomputable def s18_G7x0 : List StP :=[([w240,w0,w8,w56,w14,w183],[1,2,4,7,17,8,6,18,13,12,16,24,25,33,15,27,3,5,118,138,92,121]),([w217,w0,w8,w3,w14,w140,w183],[0,1,2,3,8,4,18,25,12,16,24,29,5,14,116,149,145,118,255,241]),([w373,w0,w8,w3,w14,w183],[1,2,9,14,33,5,8,10,27,11,25,15,19,13,28,4,17,124,116,141,142]),([w60,w0,w8,w3,w10,w14,w16,w183],[5,21,50,9,30,18,65,23,1,43,47,54,10,12,7,60,122,179,263,118,138,147]),([w4,w0,w8,w3,w14,w183,w190,w208],[0,2,9,30,24,14,17,10,6,27,1,3,37,50,7,49,116,153,117,188,149,163,269,308]),([w29,w0,w374,w8,w3,w14,w183],[0,3,17,40,35,29,2,16,13,33,27,8,65,50,7,25,1,4,32,10,233,118,132,116,119]),([w41,w0,w8,w3,w14,w12,w183,w185],[0,2,4,12,27,21,15,40,33,1,5,9,45,50,46,7,16,127,138,233,118,178,202,194]),([w13,w0,w8,w3,w235,w183],[2,12,24,17,40,10,7,1,4,15,23,11,35,29,25,27,42,54,116,118,133]),([w375,w0,w8,w3,w14,w183],[1,2,4,12,24,17,27,8,6,10,11,7,25,15,116,118,133,86,138]),([w0,w8,w3,w76,w14,w183],[1,3,5,6,29,10,8,14,18,24,16,80,33,7,15,119,129,138]),([w0,w8,w3,w14,w127,w183,w190],[1,8,9,50,17,10,33,40,27,24,11,15,2,3,4,5,49,14,149,171,288,116,153,233,143])]
noncomputable def s18_G7x1 : List StP :=[([w201,w0,w8,w3,w14,w376],[1,2,5,9,18,30,12,40,14,46,27,51,19,10,25,28,4,116,118,141,119]),([w186,w0,w8,w377,w3,w14,w183],[1,4,12,8,25,51,23,50,10,15,29,24,2,19,116,149,138,86]),([w378,w0,w8,w3,w14,w183],[2,3,19,21,30,15,10,12,4,24,11,54,29,118,170,119,138]),([w125,w0,w8,w3,w14,w12,w183,w190],[2,1,10,12,17,40,27,33,3,35,4,5,50,23,68,149,203,153,116,124,138,133]),([w0,w126,w8,w3,w14,w12,w183,w190],[0,1,8,17,2,12,40,27,16,3,4,5,50,14,68,149,121,138,143,213,171]),([w0,w8,w3,w233,w14,w183],[0,2,3,4,17,30,40,27,15,9,10,11,54,12,13,118,154,178,292]),([w0,w8,w3,w14,w235,w119,w183],[1,12,17,8,51,10,25,29,40,18,24,15,2,4,44,7,149,118,137,283,116]),([w0,w8,w3,w14,w42,w183,w190],[0,1,2,9,33,8,17,10,40,18,16,24,15,4,5,14,149,143,116,153,288,138,119]),([w0,w8,w3,w14,w379,w183],[1,3,4,5,6,10,7,15,18,24,12,27,129,154,119,138])]
noncomputable def s18_G7x2 : List StP :=[([w380,w125,w8,w3,w14,w12,w183],[0,2,5,4,12,10,1,25,15,27,33,11,19,17,3,35,45,21,7,127,256,149,203,119,124]),([w240,w63,w0,w8,w3,w14,w183],[0,29,23,30,16,17,13,6,8,51,15,24,25,1,2,3,26,5,64,138,116,130,124,261]),([w240,w0,w8,w106,w3,w14,w183],[1,29,23,8,10,17,13,24,21,6,25,15,2,3,26,5,118,138,130,129]),([w240,w141,w8,w3,w14,w183],[1,2,29,60,8,17,38,13,25,16,24,6,15,3,26,5,118,116,138,86,139]),([w201,w26,w8,w3,w14,w185],[2,18,1,28,53,9,30,40,27,46,12,5,10,13,3,35,4,124,141,270,154,93]),([w201,w0,w8,w3,w73,w183],[0,1,2,3,8,5,18,12,14,29,19,27,24,10,25,11,4,17,116,129,121]),([w381,w0,w8,w3,w14,w183],[1,2,3,29,23,8,5,18,12,16,24,15,25,19,129,116,142]),([w70,w0,w22,w3,w14,w183],[0,1,3,5,21,15,43,54,10,23,18,33,30,51,2,4,58,121,122,290,98,291,116,259]),([w24,w0,w8,w138,w14,w183],[2,35,5,6,30,34,12,10,3,14,24,11,33,62,15,4,9,119,149,122,92]),([w60,w0,w8,w3,w14,w183,w326],[0,1,9,50,10,33,15,54,5,23,19,24,30,11,17,27,147,149,121,139]),([w78,w382,w0,w8,w3,w14,w183],[0,2,19,21,1,3,4,9,16,27,29,18,35,13,34,54,12,30,118,138,314,86,98]),([w383,w0,w8,w3,w14,w183],[1,2,4,12,24,17,27,8,6,18,16,7,25,15,118,138,121,86,116]),([w13,w0,w8,w200,w3,w14,w183],[9,19,17,50,1,7,15,51,23,27,21,18,2,4,31,30,233,118,133,138,121]),([w0,w8,w72,w3,w73,w183],[0,1,2,5,8,6,18,3,54,9,29,7,40,61,13,14,81,4,12,121,129,126,116]),([w0,w8,w3,w384,w14,w183,w190],[1,2,8,24,17,18,40,14,27,11,15,3,4,5,49,153,117,171,116]),([w0,w8,w3,w14,w212,w190],[0,2,3,17,30,10,12,14,15,40,27,9,50,28,5,46,49,116,117,118,119]),([w0,w8,w10,w14,w12,w183,w190],[0,1,30,9,50,12,17,68,6,24,63,33,11,15,2,43,4,5,14,171,140,288,138,153,282,118,120])]
noncomputable def s18_G7x3 : List StP :=[([w240,w125,w0,w8,w14,w12,w183],[2,4,68,17,1,10,12,6,33,51,25,50,16,24,3,35,5,7,13,71,262,119,138,149,121,124,92]),([w240,w0,w126,w8,w14,w12,w183],[1,8,17,4,68,2,12,6,13,25,16,33,51,15,3,5,50,54,24,138,121,129,158,92]),([w240,w0,w8,w3,w14,w16,w119,w183],[10,17,13,30,7,24,25,18,6,8,1,2,3,26,5,29,66,42,23,68,130,149,124,116,129,138]),([w240,w0,w8,w35,w14,w183],[1,2,4,23,8,17,18,6,13,12,16,24,29,25,15,3,5,118,116,138,139]),([w195,w24,w0,w8,w3,w14,w183],[0,2,30,15,5,11,7,12,14,25,10,19,33,3,34,17,27,149,124,139,141,257]),([w195,w4,w0,w8,w3,w14,w16,w183],[2,9,5,7,30,16,65,23,25,3,37,50,42,17,14,15,68,124,278,149,235]),([w385,w0,w8,w3,w14,w183],[3,5,10,30,14,21,15,16,9,27,18,23,19,12,13,124,141,238,119,138]),([w386,w0,w8,w3,w14,w183],[1,2,3,5,29,23,8,9,10,19,11,25,12,13,75,116,129,119,138]),([w15,w350,w8,w3,w14,w183],[0,3,5,6,7,14,1,10,24,16,30,80,12,35,8,27,2,15,129,124,208]),([w387,w0,w8,w3,w14,w183],[1,3,5,6,10,7,8,14,12,16,18,24,27,124,129,242,119,138]),([w0,w388,w8,w3,w14,w119,w183],[3,5,6,30,29,10,9,7,13,18,12,8,27,1,2,44,14,149,129,138,86,121]),([w0,w8,w3,w14,w235,w16,w183],[0,2,12,17,24,30,25,10,40,16,13,50,8,1,4,42,7,118,149,136,283,116]),([w0,w8,w3,w14,w46,w183,w389],[0,3,10,30,17,9,15,16,23,40,18,12,13,5,14,149,124,117,154,119,138,98])]
noncomputable def s18_G7x4 : List StP :=[([w390,w0,w8,w3,w14,w183],[1,2,4,12,24,27,8,6,18,25,16,7,15,5,116,138,118,121]),([w391,w0,w8,w3,w14,w183],[1,2,4,12,24,27,8,21,10,25,11,7,6,15,5,116,138,118,121]),([w392,w0,w8,w3,w14,w183],[1,2,4,33,13,27,8,17,18,16,15,54,25,24,5,119,118,130]),([w393,w0,w8,w3,w14,w183],[1,2,4,13,23,8,17,18,16,24,21,29,25,15,3,26,5,121,118,130]),([w186,w120,w0,w8,w3,w14,w183],[2,12,24,25,10,4,30,14,11,29,8,1,31,5,23,149,118,255,138,139,145,115]),([w186,w0,w8,w3,w14,w190],[1,8,2,12,17,18,24,25,14,40,27,10,26,28,49,118,116,171,281,86,138]),([w241,w0,w8,w3,w14,w183],[0,2,3,35,17,30,54,18,12,40,16,24,25,14,4,5,119,118,139,86,149,138]),([w289,w0,w8,w3,w14,w183],[0,2,3,35,4,17,30,14,10,13,6,11,29,65,25,5,119,118,130,116]),([w394,w0,w8,w3,w14,w183],[1,9,19,21,50,10,33,15,54,23,30,13,4,121,118,149,86,116,138]),([w290,w0,w8,w3,w14,w183],[0,1,4,9,19,21,50,10,8,23,51,29,15,121,118,130,138]),([w24,w0,w8,w3,w14,w212],[2,5,6,46,30,18,28,12,50,54,10,33,3,4,56,119,122,118,154,127]),([w24,w0,w8,w3,w119,w183,w190],[1,15,10,14,12,27,17,7,40,18,33,23,2,3,5,61,62,56,67,149,129,164,300,117,118,122,301]),([w77,w0,w8,w3,w14,w183,w395],[2,3,35,30,54,5,18,12,14,16,24,15,19,17,23,119,147,149,139]),([w396,w0,w8,w3,w14,w183],[2,3,35,5,6,30,18,12,54,24,10,14,11,15,4,122,149,92,116,139]),([w4,w0,w8,w14,w12,w183,w190],[0,1,2,17,10,12,30,9,24,68,6,35,33,16,15,3,4,5,50,14,120,129,189,288,153,138,118,140]),([w125,w0,w8,w3,w14,w12,w183,w232],[2,1,4,12,10,5,33,27,11,3,45,17,21,7,15,337,116,202,256,145,287]),([w15,w397,w8,w3,w14,w183],[3,4,5,6,7,1,10,24,16,30,80,35,33,60,2,8,129,124,116,177,119,102]),([w291,w0,w8,w3,w14,w183],[0,1,4,65,50,17,10,40,23,8,13,29,25,16,119,121,227,118]),([w87,w0,w8,w3,w14,w183],[0,1,3,4,5,6,10,7,30,24,16,80,35,27,124,129,119,138,116,139,177]),([w0,w398,w8,w3,w14,w119,w183],[3,5,6,35,12,10,7,18,15,17,24,27,1,2,29,66,54,233,122,116,145,118,147,149]),([w0,w399,w8,w3,w14,w119,w183],[3,5,6,30,29,10,7,13,65,18,33,27,1,2,4,44,233,129,138,118,149,125]),([w0,w8,w3,w400,w14,w183],[2,3,35,5,54,27,30,17,18,12,16,24,15,19,116,119,146]),([w0,w8,w3,w10,w14,w183,w326],[0,1,54,27,15,5,9,50,18,24,19,30,11,43,10,12,17,147,121,138,86,233,268,169]),([w0,w8,w3,w10,w14,w183,w190,w208],[0,9,50,30,24,14,17,27,6,18,1,2,3,43,7,49,116,117,153,188,233,276,310])]
noncomputable def s18_G7x5 : List StP :=[([w240,w0,w8,w18,w14,w183],[1,2,4,23,8,17,18,6,13,16,24,29,25,15,3,5,118,121,130]),([w393,w0,w8,w18,w14,w183],[1,2,4,23,30,63,17,13,16,24,21,45,25,15,3,26,5,118,121,130]),([w201,w0,w8,w401,w3,w14,w185],[0,2,28,21,46,9,10,25,12,40,27,50,14,1,3,4,5,48,53,154,116,118,141]),([w193,w0,w8,w3,w14,w183],[1,2,4,9,23,33,19,8,10,25,11,15,13,27,5,116,118,142,86,138]),([w402,w0,w8,w3,w14,w183],[2,3,35,5,6,30,18,12,29,14,16,24,4,119,122,116,139,102]),([w47,w249,w0,w8,w3,w14,w183],[0,1,5,6,3,4,10,23,15,9,18,30,19,2,32,29,12,153,252,138]),([w137,w0,w8,w3,w14,w16,w183],[0,5,6,50,3,10,7,30,13,27,8,11,1,4,9,42,129,125,282,179,119,116,138,139,319]),([w282,w0,w8,w3,w14,w16,w183],[5,6,50,16,3,7,30,27,80,8,18,12,23,1,4,9,42,116,182,179,124,149]),([w304,w0,w8,w72,w3,w14,w183],[0,19,30,21,10,3,54,9,23,8,40,15,7,13,1,2,4,45,12,38,138,118,126,145]),([w209,w0,w3,w14,w183],[0,2,3,32,23,74,21,30,15,80,10,11,12,13,116,138,98,118,102,139]),([w5,w0,w85,w3,w14,w183],[0,3,4,5,21,1,2,9,7,10,18,29,19,35,13,81,27,30,38,16,129,125,138,121,118]),([w294,w0,w8,w3,w14,w183],[0,1,2,4,9,19,21,7,8,51,18,14,81,116,121,118]),([w86,w0,w8,w3,w14,w183],[0,1,2,3,4,5,6,9,10,30,29,11,27,35,13,34,129,125,121,138,116,139]),([w382,w0,w8,w72,w3,w14,w183],[0,2,19,21,1,3,54,9,18,16,14,7,40,35,13,4,45,12,30,163,118,126,116]),([w15,w0,w200,w3,w14,w183],[0,43,4,74,21,23,1,10,50,51,35,16,65,7,6,18,2,30,119,121,207]),([w0,w8,w403,w3,w14,w212],[0,2,28,46,30,29,18,80,17,50,33,6,27,10,9,25,3,5,48,119,118,221,154]),([w0,w8,w3,w219,w14,w183,w190],[0,1,2,8,12,17,18,14,6,51,27,40,11,15,3,4,5,49,153,171,116,366,188,145]),([w0,w8,w3,w14,w258,w183],[0,1,2,3,4,5,7,8,18,40,13,16,65,14,17,145,152,116,102]),([w0,w8,w3,w14,w253,w183],[0,1,2,3,5,8,6,18,12,4,16,14,24,29,54,25,116,145,287,151,118,138,149,241]),([w0,w8,w3,w14,w12,w183,w404],[0,1,2,15,19,4,11,12,27,33,18,16,3,5,45,54,118,127,121,138,139,196]),([w0,w8,w3,w14,w212,w315],[2,4,5,46,30,18,13,23,40,54,24,10,29,3,48,17,118,152,119,154]),([w330,w8,w3,w14,w183],[0,1,2,3,29,14,19,17,8,9,38,12,64,13,15,116,138,153,102,98])]
noncomputable def s18_G7x6 : List StP :=[([w201,w80,w0,w8,w3,w14,w183],[0,3,35,30,10,5,14,16,24,33,19,23,27,15,9,25,2,28,4,17,116,268,147,271,272,138]),([w201,w0,w8,w22,w3,w14,w183],[1,3,8,5,14,27,24,33,25,19,15,9,2,28,4,17,116,268,141,259,121,138]),([w201,w0,w22,w3,w14,w183],[1,2,3,38,5,18,14,33,25,27,43,16,15,51,28,4,17,116,142,259,121,138]),([w186,w47,w0,w8,w3,w14,w183],[1,12,24,25,4,10,8,23,15,18,2,32,5,29,149,118,255,138,145,115,249]),([w186,w0,w405,w8,w3,w14,w183],[1,4,12,24,27,25,15,50,10,30,14,2,5,116,149,138,145]),([w120,w249,w0,w8,w3,w14,w183],[0,2,5,6,3,10,4,30,9,14,8,11,29,1,31,12,23,153,252,151]),([w77,w29,w0,w8,w3,w183],[0,3,35,5,21,2,29,12,16,54,78,24,7,19,50,14,15,27,4,61,138,122,147,305,102]),([w148,w3,w14,w183,w185],[0,2,3,4,14,1,53,10,40,12,24,30,11,35,7,5,86,145,102,116,155,210]),([w0,w406,w8,w3,w14,w183],[1,2,4,17,13,8,40,23,18,16,24,29,25,15,3,118,121,130]),([w0,w8,w3,w14,w337,w183,w315],[1,2,8,4,5,18,13,40,24,23,19,10,15,9,29,48,17,145,138,116,119])]
noncomputable def s18_G7x7 : List StP :=[([w240,w136,w8,w3,w14,w183],[1,2,4,7,8,17,13,50,6,10,24,25,16,14,15,3,26,5,118,119,130]),([w240,w0,w8,w50,w14,w183],[1,2,4,8,17,68,13,6,18,33,16,24,54,25,15,3,5,118,119,138]),([w217,w0,w8,w3,w14,w183],[1,2,3,4,23,8,25,18,12,16,24,15,29,5,116,118,142,86,138,241]),([w186,w9,w0,w8,w3,w14,w183],[0,4,12,51,23,10,25,30,15,16,24,29,1,2,5,38,138,116,184,118,149]),([w186,w15,w0,w8,w3,w14,w183],[0,4,12,24,27,25,1,10,16,35,14,39,2,5,30,116,255,206,177,118,145,149]),([w407,w0,w8,w3,w14,w46,w183],[5,6,10,30,15,3,16,23,18,12,51,9,54,149,124,122,138,98]),([w70,w0,w8,w3,w14,w183],[1,3,5,6,10,15,54,9,23,18,12,30,51,2,4,58,121,122,149,98,116,139]),([w78,w0,w8,w3,w46,w183],[5,6,10,30,15,3,4,18,9,27,23,16,13,54,12,138,124,154]),([w249,w5,w0,w8,w3,w14,w183],[0,4,5,6,3,1,2,23,9,29,81,19,18,35,10,12,30,38,116,138,126,118,139,252]),([w249,w15,w0,w8,w3,w14,w183],[0,4,5,6,3,1,10,23,65,27,16,80,35,39,2,12,30,138,252,176,321,98,102]),([w9,w0,w8,w215,w3,w14,w183,w190],[0,3,10,30,17,14,40,27,9,21,8,23,1,2,54,12,49,38,25,320,116,252,188]),([w408,w0,w8,w3,w14,w183],[0,3,35,4,50,17,10,7,30,13,21,6,25,33,16,14,24,15,119,130,224,118]),([w79,w0,w8,w3,w14,w183],[3,4,5,6,10,30,23,15,9,16,29,33,13,38,138,124,116,139]),([w225,w0,w8,w3,w14,w140,w183],[0,1,3,5,6,4,12,2,8,29,24,25,16,50,10,7,127,149,132,116,254,138,102]),([w194,w0,w8,w3,w10,w14,w183,w190],[0,1,9,50,17,14,40,27,35,18,24,2,3,43,7,30,49,116,117,153,171,233,120,188,343]),([w15,w0,w8,w215,w3,w14,w183,w190],[0,1,10,3,17,14,40,27,65,39,2,80,54,12,30,49,25,349,116,322,138]),([w409,w0,w8,w3,w14,w183],[1,2,4,17,33,8,40,24,18,14,16,29,25,13,15,119,118,130]),([w0,w61,w8,w3,w14,w12,w183],[0,1,2,5,18,4,12,6,35,25,27,16,29,33,9,45,138,127,121,118,145,129,358]),([w0,w8,w3,w298,w14,w183,w190],[0,1,2,8,12,17,18,14,6,27,13,16,23,40,15,3,4,5,49,116,153,171,129,188]),([w0,w8,w3,w14,w235,w410,w183],[0,2,12,17,24,35,25,10,4,40,30,16,13,29,50,1,7,282,118,119,116,121]),([w0,w8,w3,w14,w235,w411,w183],[1,12,17,8,51,50,25,4,10,40,29,24,15,2,7,282,118,121,116,119,149]),([w0,w8,w3,w14,w42,w183,w306],[0,1,2,9,33,8,5,10,6,4,18,16,24,15,19,14,149,145,118,188,287,116,138,239]),([w0,w82,w22,w3,w14,w183],[1,3,5,38,21,2,54,43,6,16,23,33,50,51,15,4,66,10,121,267,259,374,86,116,139,87])]
noncomputable def s18_G7x8 : List StP :=[([w47,w41,w0,w3,w14,w12,w183],[1,5,12,6,2,10,15,4,18,16,25,30,35,19,33,32,9,29,50,59,58,149,138,127]),([w24,w137,w0,w8,w14,w183],[0,1,5,6,50,10,34,12,30,3,7,13,56,15,33,11,4,9,129,149,137,118,293]),([w0,w8,w3,w14,w28,w183,w190],[2,80,35,30,17,33,11,23,40,10,9,13,15,5,7,49,14,149,124,117,119,138,139]),([w0,w8,w3,w14,w412,w183,w185],[3,4,27,18,9,21,15,40,54,12,13,1,2,5,46,154,118,233,116,119,235,178]),([w0,w8,w3,w14,w119,w183,w208],[0,3,17,30,9,10,7,40,15,27,18,12,13,1,2,5,29,66,14,233,118,138,117,139,121,163]),([w8,w3,w14,w73,w183,w185],[0,2,3,1,53,8,29,15,18,12,76,24,10,64,4,5,86,149,102,273,240,145])]
noncomputable def s18_G7x9 : List StP :=[([w413,w0,w3,w109,w14,w183],[1,3,29,23,8,5,9,16,21,18,11,13,15,2,22,19,118,121,119]),([w47,w24,w0,w3,w14,w183,w256],[1,15,19,6,10,12,16,54,11,23,18,33,30,2,3,34,4,5,7,149,118,122,158]),([w24,w382,w0,w8,w3,w14,w183,w256],[0,1,19,16,6,54,12,11,7,35,14,2,3,34,4,47,21,30,118,158,121,119,138]),([w77,w0,w8,w3,w14,w119,w183],[3,35,5,6,30,12,10,18,24,15,2,29,54,61,149,138,122]),([w0,w8,w3,w14,w414,w183],[1,9,50,17,8,16,4,51,7,40,25,10,12,15,54,118,121,116,283,138]),([w0,w8,w3,w14,w20,w183,w415],[1,2,80,8,17,18,33,40,27,16,9,13,5,14,149,124,145,117,120]),([w0,w8,w3,w14,w416,w315],[4,5,10,11,30,15,7,21,13,40,24,14,3,48,138,118,86]),([w8,w3,w14,w83,w183,w185],[3,10,16,1,53,8,12,7,15,24,27,76,18,4,5,46,86,149,124,154,315,145])]
noncomputable def s18_G7x10 : List StP :=[([w417,w0,w8,w3,w14,w183],[1,4,65,50,16,23,13,8,17,29,21,10,25,15,5,121,118,116]),([w194,w0,w8,w3,w14,w119,w183],[0,3,17,1,10,12,7,40,18,27,24,35,2,29,66,78,30,14,233,153,117,116,121,138,163]),([w0,w8,w69,w10,w14,w183],[1,5,54,7,30,6,9,50,3,63,13,24,17,14,11,15,37,12,121,129,126])]
noncomputable def s18_G7x11 : List StP :=[([w201,w0,w8,w3,w14,w418],[1,3,5,10,11,12,6,14,46,27,65,19,40,25,28,4,75,118,141]),([w195,w0,w8,w3,w10,w14,w16,w183],[5,9,50,7,30,23,65,25,11,2,3,43,42,17,14,15,68,267,279,139,235]),([w24,w419,w0,w8,w3,w14,w183],[1,19,21,10,11,15,12,54,30,33,3,34,4,7,149,118,158,165,116,170]),([w137,w0,w8,w3,w14,w183,w185],[0,4,50,10,7,3,21,15,40,80,27,13,11,1,5,9,46,125,178,116,273,154,282,118]),([w9,w268,w0,w3,w14,w183,w190],[0,3,12,2,30,10,17,14,40,27,15,16,21,23,50,13,1,32,74,49,38,116,320,117]),([w0,w8,w3,w14,w361,w183,w185],[0,3,10,14,9,21,15,18,40,12,23,13,2,4,19,46,30,58,118,154,290,119,178,233]),([w0,w8,w3,w14,w20,w183,w190],[1,2,80,8,17,18,33,40,27,16,9,13,5,14,149,124,145,117,120]),([w0,w8,w3,w14,w237,w12,w183,w185],[2,4,12,27,21,15,11,33,10,1,80,45,46,54,40,25,118,211,178,202])]
noncomputable def s18_G7x12 : List StP :=[([w420,w0,w8,w14,w12,w183],[1,50,30,17,12,16,4,68,9,51,25,21,33,63,15,5,54,118,138,92,121]),([w47,w0,w3,w14,w12,w183,w256],[1,15,19,12,10,6,16,4,11,18,30,33,2,3,32,5,29,54,59,149,118,158,127]),([w29,w95,w8,w3,w14,w183,w185],[0,1,53,3,15,2,29,40,7,33,30,24,11,27,80,4,32,5,36,46,10,233,330,331,86,116,138]),([w53,w0,w8,w3,w14,w12,w183],[0,1,2,5,6,10,12,4,35,27,25,33,16,45,65,7,138,127,145,118,119,124,177,348]),([w0,w8,w3,w14,w421,w183],[1,2,3,5,29,8,40,54,24,18,27,80,10,25,15,129,145,138])]
noncomputable def s18_G7x13 : List StP :=[([w380,w8,w3,w14,w16,w12,w183],[2,5,12,30,11,15,27,17,25,10,33,16,19,8,1,3,4,59,53,7,149,124,127,139,88]),([w47,w0,w8,w3,w12,w183,w190],[1,15,4,17,10,27,12,14,40,18,33,23,2,3,32,5,59,58,68,149,288,157,120,118,121]),([w24,w0,w8,w3,w14,w183,w418],[1,10,11,15,6,54,12,23,40,33,7,3,34,4,5,118,121,119,154]),([w60,w0,w8,w3,w10,w14,w183,w185],[0,9,50,54,21,15,40,23,65,18,1,43,4,5,46,10,12,304,178,147,167,118,138]),([w125,w0,w8,w3,w14,w119,w183],[3,5,6,1,12,10,29,18,7,24,27,2,35,4,44,233,127,138,342,116,118]),([w422,w0,w8,w3,w14,w119,w183],[3,5,6,1,29,10,7,30,13,65,18,33,27,2,35,4,44,233,152,138,129,198,149]),([w67,w0,w3,w10,w14,w183],[0,1,4,23,5,21,35,43,50,24,2,18,81,11,10,121,86,177,346]),([w0,w8,w3,w14,w307,w183],[0,1,3,4,5,6,50,7,8,16,12,14,15,9,158,166,118,368,116,92]),([w0,w8,w3,w14,w423,w183],[1,3,5,6,50,10,8,12,7,14,16,15,4,138,118,158,149,92,369,116,147,165]),([w0,w8,w3,w14,w12,w183,w424],[1,10,81,15,19,4,12,27,18,33,30,3,5,54,59,149,118,127,158])]
noncomputable def s18_G7x14 : List StP :=[([w24,w268,w0,w8,w3,w14,w183],[0,1,19,21,2,12,7,14,15,50,33,30,3,29,10,62,153,138,119,116,117,147,163]),([w24,w0,w3,w14,w119,w183,w256],[0,1,15,19,10,16,6,12,7,11,18,30,33,3,5,29,47,54,61,62,149,118,86,145,233]),([w147,w8,w3,w14,w119,w183,w185],[3,1,21,15,9,29,10,7,18,40,27,35,12,13,2,5,44,46,57,233,273,138,86,149,339]),([w425,w8,w3,w14,w183,w190],[1,2,3,8,17,10,12,40,14,27,24,50,16,15,4,5,49,153,117,119,138]),([w0,w8,w68,w14,w12,w183],[0,1,2,5,10,30,6,4,68,12,3,13,33,25,16,15,34,9,129,138,360,361]),([w0,w8,w3,w109,w14,w183,w185],[0,3,29,23,18,9,21,15,40,13,1,2,5,46,233,118,126,138,121,116]),([w0,w8,w3,w10,w14,w183,w257],[0,1,4,15,5,7,9,50,14,11,65,24,19,18,2,3,43,17,121,152,256,129,199]),([w0,w8,w3,w14,w264,w12,w183],[2,5,30,6,12,11,15,10,25,33,3,4,59,7,149,124,127,139])]
noncomputable def s18_G7x15 : List StP :=[([w426,w0,w8,w3,w10,w14,w183,w190],[1,9,50,8,17,18,40,14,24,27,35,43,54,10,12,49,25,171,121,147,153,254]),([w201,w0,w8,w3,w128,w14,w183],[35,50,10,30,3,5,14,27,25,33,19,15,16,51,28,4,9,17,124,147,141,224,119,138]),([w427,w0,w8,w3,w14,w183],[1,3,10,11,7,14,8,5,12,24,15,19,25,27,17,124,129,116,119,138]),([w120,w0,w8,w3,w12,w183,w190],[2,4,17,12,14,30,27,10,40,11,33,29,8,1,3,31,5,45,57,68,149,288,150,120,118,119]),([w187,w0,w8,w3,w14,w119,w183],[0,3,17,30,9,10,15,29,40,18,12,13,2,4,5,44,73,7,149,118,170,154,102,292]),([w146,w8,w3,w14,w16,w12,w183],[2,5,6,18,12,1,30,27,16,25,33,8,80,35,4,42,59,60,149,124,127,116]),([w0,w8,w3,w52,w14,w183,w190],[0,1,50,10,8,65,17,40,14,27,24,16,15,3,4,5,49,117,171,227,118,124,153,149])]
noncomputable def s18_G7x16 : List StP :=[([w240,w0,w8,w14,w119,w12,w183],[1,8,17,10,12,25,13,29,24,68,6,18,33,15,2,3,4,5,44,7,149,118,119,129,138,262]),([w420,w24,w0,w8,w14,w183],[1,50,16,54,9,51,12,17,7,30,15,25,33,21,63,14,4,5,121,118]),([w120,w0,w8,w3,w14,w235,w183],[2,12,24,17,10,30,4,40,25,11,29,8,1,31,54,149,118,119,283,116,115]),([w24,w249,w0,w8,w14,w183],[0,1,2,5,6,34,12,10,3,30,14,9,11,15,33,62,4,13,153,120,138,165]),([w77,w0,w8,w428,w3,w14,w183],[3,35,5,21,54,2,12,30,11,24,19,14,15,29,10,147,119,138,86,116,139,102]),([w429,w0,w8,w3,w14,w183],[3,10,11,17,30,15,4,12,40,7,24,5,52,14,154,118,170]),([w137,w0,w8,w3,w14,w119,w183,w185],[0,3,29,10,21,15,7,18,40,80,1,4,5,9,44,50,46,27,273,233,138,126]),([w9,w125,w8,w3,w14,w183],[0,3,4,5,21,10,23,12,16,30,1,15,24,29,19,39,35,138,116,102,139]),([w146,w8,w3,w14,w12,w183,w185],[0,2,21,4,12,18,1,27,15,33,40,10,16,80,35,5,45,46,54,178,127,149,211,124,202,119]),([w0,w8,w200,w3,w14,w16,w183],[0,9,19,21,51,50,7,30,23,27,18,8,1,2,4,42,233,130,116,124,136,138,149]),([w0,w8,w23,w3,w14,w183],[0,1,2,3,4,5,21,8,23,10,12,19,29,16,51,15,138,124,127,145,116,363]),([w0,w8,w430,w3,w14,w183],[1,2,3,4,5,21,7,8,16,24,19,10,33,13,14,15,138,145,152]),([w0,w8,w3,w14,w324,w12,w183],[1,2,5,15,4,11,12,25,27,29,21,33,30,16,9,45,7,138,127,118,121,254]),([w8,w3,w14,w16,w119,w183,w185],[0,3,53,30,15,9,10,7,76,27,18,12,8,13,2,5,29,66,42,46,60,149,118,86,129,139,163,339])]
noncomputable def s18_G7x17 : List StP :=[([w240,w15,w8,w3,w14,w16,w183],[0,10,7,17,13,1,30,16,24,60,35,8,6,25,27,2,3,26,4,5,15,116,263,129,118,119]),([w240,w0,w8,w3,w14,w46,w183],[0,10,30,23,17,13,15,18,16,25,51,6,8,24,3,26,4,5,119,130,238,124,149]),([w201,w148,w0,w3,w14,w183],[0,1,2,3,5,10,12,30,14,24,27,11,35,25,28,4,17,116,129,142]),([w249,w0,w8,w3,w14,w16,w183],[0,2,5,6,3,30,23,16,9,27,8,18,1,4,42,12,116,153,138,126,145,233,252]),([w11,w8,w3,w14,w16,w183],[0,3,5,10,17,16,9,7,30,60,15,12,19,8,13,27,1,78,124,86,116,139,102]),([w0,w8,w431,w3,w14,w183],[1,3,5,29,23,18,16,8,40,9,17,13,15,118,121,126]),([w0,w8,w3,w14,w203,w183],[1,2,3,5,8,6,18,12,4,25,24,29,10,81,54,127,116,139,121,151,102]),([w0,w8,w3,w14,w16,w12,w183,w256],[0,19,16,12,30,6,11,27,1,2,3,4,5,47,42,59,33,7,118,127,139,149,124,138,166,202]),([w0,w8,w3,w14,w12,w183,w232],[0,1,2,15,5,4,11,12,27,33,17,10,19,3,45,21,7,118,256,127,139,287,138,145,202]),([w0,w8,w3,w235,w16,w183],[0,2,12,17,7,24,4,42,16,40,25,50,23,13,29,30,27,1,60,116,136,118,149])]
noncomputable def s18_G7x18 : List StP :=[([w413,w0,w8,w3,w14,w432],[1,8,3,5,54,27,40,16,9,21,11,7,13,2,22,118,121,116,87]),([w433,w0,w8,w3,w14,w183],[1,3,4,10,11,7,5,8,9,25,14,15,13,19,129,116,86,138]),([w434,w0,w22,w3,w14,w183],[0,1,3,4,23,38,43,17,16,11,21,51,33,25,15,2,22,5,121,116,98,259]),([w435,w0,w8,w3,w14,w183],[1,3,29,23,10,11,8,5,9,21,12,13,15,19,129,116,119,138]),([w240,w0,w8,w3,w14,w83,w183],[0,1,10,8,7,17,13,16,18,24,25,6,27,3,26,4,5,119,121,242,124,149]),([w240,w0,w8,w14,w16,w12,w183],[0,2,17,30,12,13,25,10,24,68,16,6,50,33,8,1,3,4,5,42,7,149,118,124,121,138,262]),([w436,w0,w8,w3,w14,w183],[1,3,29,23,18,16,8,5,9,21,13,15,19,129,116,121]),([w195,w4,w0,w8,w3,w14,w183],[0,7,30,5,2,9,14,15,16,25,65,27,19,10,24,3,37,50,17,141,257,118,139,163,187,149]),([w437,w95,w0,w8,w3,w14,w119,w183],[1,3,5,29,10,30,65,27,25,35,9,44,19,36,33,16,14,138,129,121,139,149,233]),([w437,w0,w8,w3,w14,w190],[1,8,3,10,17,12,11,5,14,40,27,9,25,22,28,49,118,116,129,86]),([w438,w0,w8,w3,w14,w235,w183],[2,12,24,17,10,35,4,40,30,25,11,29,1,54,282,118,116,283,115]),([w120,w125,w8,w3,w14,w183],[0,2,3,5,6,4,10,12,30,1,57,24,11,29,8,35,7,127,116,149,118,124,138,102]),([w439,w0,w8,w3,w14,w235,w183],[1,12,24,17,50,8,4,40,10,25,15,29,2,54,282,118,283,137,115]),([w24,w0,w8,w3,w14,w264,w183],[2,5,6,30,15,11,12,7,10,33,3,34,54,149,124,122,127]),([w440,w0,w8,w3,w14,w183],[1,3,5,6,50,7,10,8,14,12,13,11,15,27,129,141,237,140]),([w9,w0,w8,w3,w14,w235,w183],[0,12,17,51,4,10,30,15,16,25,21,40,24,29,1,2,54,38,119,116,118,158,149,283]),([w5,w0,w8,w3,w14,w235,w183],[0,12,17,24,4,1,2,18,40,25,35,29,81,54,10,30,38,116,121,118,149,87,115,283]),([w15,w0,w8,w3,w14,w235,w183],[0,12,24,17,4,1,10,40,16,25,35,29,39,2,54,30,119,116,121,118,149,124,315]),([w15,w0,w3,w109,w14,w183],[0,3,5,6,44,23,1,10,24,18,16,80,7,35,39,2,30,119,129,118]),([w15,w8,w3,w441,w14,w183],[3,5,6,54,27,1,10,24,8,16,80,35,33,39,2,30,119,129,116,102]),([w0,w8,w85,w3,w14,w183,w185],[0,3,4,27,10,9,21,15,40,7,13,1,2,5,46,233,118,125,154,116,121,138]),([w0,w8,w7,w3,w14,w235,w183],[12,24,17,4,2,30,40,15,18,25,29,81,1,39,54,10,116,283,134]),([w0,w8,w3,w113,w14,w183],[3,5,54,10,30,21,9,18,23,8,16,15,33,19,7,13,119,129,126,124,116,139]),([w0,w8,w3,w114,w14,w183],[0,1,2,3,5,29,23,8,40,9,18,17,13,81,129,119,126,121,116,139]),([w0,w8,w3,w115,w14,w183],[0,1,3,5,6,54,27,10,8,18,24,16,80,124,121,116,139]),([w0,w8,w3,w14,w140,w119,w183],[1,3,5,8,6,12,10,29,18,25,24,2,4,44,7,149,127,137,138]),([w0,w8,w3,w14,w442,w12,w183],[1,2,5,15,4,11,12,25,27,33,10,19,17,3,45,7,127,118,119,149,139]),([w0,w8,w3,w14,w12,w183,w443],[1,2,15,5,4,11,12,27,21,29,33,30,16,9,45,19,7,138,118,127,116,202,287,194]),([w0,w8,w3,w14,w183,w395],[2,3,35,54,27,30,5,18,12,16,24,15,19,17,116,118,119,275,86,138]),([w0,w8,w3,w14,w444,w185],[2,4,7,9,21,51,5,15,10,40,11,1,46,118,152,145]),([w8,w3,w14,w140,w183,w185],[0,2,3,1,53,8,4,15,18,12,76,24,29,10,16,5,54,145,116,102,127,149,274,241,155])]
noncomputable def s18_G7x19 : List StP :=[([w240,w0,w8,w3,w14,w73,w183],[0,1,2,8,29,17,18,13,25,6,24,10,11,3,26,4,5,121,116,149,129,92]),([w201,w445,w0,w8,w3,w14,w185],[0,2,10,28,21,46,9,5,12,40,27,14,19,50,3,35,4,52,53,25,116,154,118,141]),([w201,w0,w8,w3,w140,w183],[0,1,2,3,8,5,18,12,14,4,25,27,16,24,29,19,54,17,116,142,149,139,277]),([w446,w0,w8,w3,w14,w183],[1,3,50,7,14,10,5,8,12,24,19,15,25,16,27,17,116,129,119,138]),([w186,w0,w8,w3,w14,w119,w183],[1,12,8,25,51,10,29,27,18,15,24,2,4,5,44,138,118,149,116,129,255]),([w47,w0,w8,w3,w14,w235,w183],[1,12,24,17,10,8,4,40,25,15,18,2,32,29,54,149,118,121,283,138,115]),([w316,w15,w0,w8,w3,w14,w183,w315],[1,10,5,13,40,54,35,16,7,24,39,2,4,48,12,17,30,138,145,118,119,124]),([w78,w5,w8,w3,w14,w183,w185],[0,1,53,2,15,3,4,40,9,27,18,29,35,64,13,34,5,46,54,10,12,38,273,309,127,313,116,138]),([w78,w15,w8,w3,w14,w183,w185],[0,10,53,3,4,40,27,1,16,15,24,35,9,2,34,5,54,12,30,124,125,315,316,154,102,127,317]),([w447,w0,w8,w3,w14,w212],[0,2,28,29,46,18,30,80,5,40,33,10,9,3,17,69,154,182,118,119,149,89]),([w249,w0,w8,w3,w14,w183,w208],[0,2,3,17,30,14,40,27,15,9,10,11,1,4,5,12,49,118,116,138,153,252,119,145,233]),([w95,w8,w3,w14,w119,w183,w185],[0,1,53,3,15,29,10,30,24,7,40,18,27,33,2,80,4,5,44,36,46,233,86,145,198,339,116,149,274]),([w0,w374,w8,w3,w14,w119,w183],[0,3,17,35,29,10,40,18,8,13,33,25,7,65,27,1,2,4,44,233,130,129,116,119,282,149]),([w0,w8,w3,w14,w150,w183],[3,35,5,10,6,4,9,16,15,23,19,30,18,12,51,29,127,149,138,116,119,139]),([w0,w8,w3,w14,w12,w212],[0,2,5,46,18,6,30,4,12,27,25,10,33,3,28,45,127,118,119,149,154]),([w0,w8,w3,w14,w281,w185],[0,2,54,27,12,24,21,5,46,10,50,40,19,1,53,116,118,155])]
noncomputable def s18_G7x20 : List StP :=[([w426,w0,w8,w3,w14,w183],[1,9,50,10,17,33,54,27,40,35,30,25,16,13,15,4,5,121,116,118]),([w380,w24,w8,w3,w14,w16,w183],[2,5,12,17,30,11,15,7,60,33,16,19,10,8,1,3,34,54,53,27,149,119,122,139]),([w448,w0,w8,w3,w14,w183],[1,9,29,23,50,16,51,8,17,21,12,25,15,5,121,118,116]),([w240,w47,w0,w8,w14,w12,w183],[0,1,17,10,8,12,13,4,24,15,25,6,18,33,2,3,32,5,29,54,59,149,118,260,115]),([w240,w0,w8,w25,w14,w183],[0,1,2,4,23,8,17,18,13,9,6,24,29,25,11,15,3,26,5,116,121,92]),([w449,w0,w8,w3,w14,w183],[1,4,9,50,16,23,51,8,17,6,29,10,25,15,5,121,118,116]),([w195,w0,w8,w3,w14,w12,w183],[0,2,30,5,12,27,11,15,25,10,19,33,3,4,52,17,59,7,149,124,139,127,141]),([w450,w0,w8,w3,w14,w183],[1,4,9,50,16,23,51,8,25,29,15,10,12,5,116,138,118,121]),([w24,w9,w0,w8,w3,w14,w183,w190],[0,10,30,12,17,14,15,33,21,40,23,1,2,3,5,54,49,38,16,56,27,119,138,149,294,116,153,154,188]),([w24,w5,w0,w8,w3,w14,w183,w190],[0,1,2,12,17,14,11,35,40,3,5,54,10,30,49,38,18,56,60,27,149,163,116,118,139,119,145,153]),([w24,w15,w0,w8,w3,w14,w183,w190],[0,1,10,12,17,14,40,35,39,2,3,5,54,30,49,16,56,60,27,119,158,149,116,153,121,145]),([w24,w0,w8,w7,w3,w14,w183,w190],[2,30,12,17,14,11,15,40,33,23,1,39,3,5,54,10,49,18,56,27,163,116,294,138,139]),([w24,w0,w8,w3,w14,w183,w404],[1,2,15,19,54,11,12,23,7,33,18,16,3,34,4,5,118,121,122,139]),([w451,w0,w8,w3,w14,w183],[3,35,5,6,50,10,30,12,54,7,16,14,51,15,4,119,122,149,116,138,139]),([w118,w0,w8,w3,w14,w183,w190],[2,35,30,9,17,18,40,23,27,13,16,15,3,4,5,49,124,116,138,318,119,145,188]),([w280,w0,w8,w3,w14,w183,w190],[2,35,30,80,17,18,40,14,27,16,9,15,3,4,5,49,116,118,171,252,119,138,188]),([w9,w0,w8,w3,w14,w12,w183,w190],[0,10,30,12,17,27,16,33,21,1,2,3,4,5,38,40,14,15,68,124,116,138,149,119,153,154,127]),([w5,w0,w8,w3,w14,w12,w183,w190],[0,1,2,12,17,18,27,35,40,3,4,5,10,30,38,14,68,149,116,121,118,138,288,196,153,120,171,202]),([w95,w0,w8,w452,w3,w14,w183],[5,6,29,23,10,1,3,30,24,18,33,2,80,35,36,233,141,138,116,129,149]),([w15,w0,w8,w3,w14,w12,w183,w190],[0,1,10,12,17,27,40,35,16,39,2,3,4,5,30,14,68,288,138,119,149,206,116,153,120,171]),([w0,w101,w8,w3,w14,w183],[0,1,3,4,5,6,10,7,30,24,18,80,35,33,27,2,129,125,137,116,139]),([w0,w102,w8,w3,w14,w183],[2,3,35,5,29,21,14,16,12,8,24,19,50,10,7,15,1,119,138,146]),([w0,w8,w453,w3,w14,w183],[1,2,3,17,14,8,24,10,40,27,12,21,23,50,16,15,49,153,117,119,138]),([w0,w8,w7,w3,w14,w12,w183,w190],[2,30,12,17,18,40,27,33,1,39,3,4,5,10,14,15,68,116,288,138,139,134,135,202]),([w0,w8,w3,w14,w361,w183],[0,3,19,21,10,30,15,14,9,18,12,13,23,2,4,58,117,138,118,149,119,154,98]),([w0,w8,w3,w14,w237,w12,w183],[0,1,2,21,15,18,4,12,25,27,33,40,16,80,45,54,178,118,149,370,138,154,202,371])]
noncomputable def s18_G7x21 : List StP :=[([w413,w0,w85,w3,w14,w183],[1,3,4,7,5,21,8,9,16,10,11,13,15,27,2,19,118,125,129,138]),([w240,w9,w0,w8,w14,w12,w183],[0,4,17,10,30,12,13,68,16,33,21,51,25,15,6,8,24,1,2,3,5,54,38,138,119,118,149,124,139]),([w240,w5,w0,w8,w14,w12,w183],[0,4,17,1,2,12,13,68,18,35,6,25,29,24,33,11,3,5,54,10,30,38,121,262,118,149,124,92,115,260]),([w240,w15,w0,w8,w14,w12,w183],[0,4,68,17,1,10,13,12,6,24,16,35,25,33,39,2,3,5,54,30,119,138,206,118,121,124,149]),([w240,w0,w8,w7,w14,w12,w183],[4,68,17,2,30,13,12,6,24,33,18,25,15,8,11,1,39,3,5,54,10,138,262,260,119,124]),([w240,w0,w8,w3,w14,w404],[1,2,4,17,7,19,13,15,18,6,16,24,35,29,25,3,26,118,121,102]),([w120,w194,w8,w3,w14,w183],[0,2,3,17,31,30,10,12,40,14,1,24,11,35,8,78,7,15,153,117]),([w120,w398,w8,w3,w14,w183],[2,3,5,31,30,10,12,17,35,14,11,15,24,19,8,1,7,119,122,149,102]),([w454,w0,w8,w3,w14,w183],[1,3,4,5,6,10,11,7,8,9,13,15,27,118,125,138]),([w0,w8,w3,w14,w140,w238,w183],[1,3,5,8,10,12,6,4,25,18,24,29,2,7,149,127,137,121,138]),([w0,w8,w3,w14,w183,w455],[2,80,35,4,23,24,30,17,18,6,16,29,15,5,118,138,116,121]),([w0,w8,w3,w14,w183,w456],[2,80,35,30,17,24,7,40,14,50,10,12,16,15,27,4,5,116,118,117,119,138])]
noncomputable def s18_G7x22 : List StP :=[([w240,w120,w0,w8,w14,w12,w183],[0,2,17,10,12,30,13,4,24,6,25,50,33,29,8,16,1,3,31,5,45,54,68,149,118,260,115]),([w240,w147,w0,w8,w3,w14,w119,w183],[0,1,29,10,17,13,7,18,25,35,6,24,2,3,26,5,44,30,23,138,129,121,119]),([w9,w194,w8,w3,w14,w183],[0,3,17,78,10,30,12,23,40,1,15,24,16,21,35,14,27,39,38,117,320,116,102,124]),([w0,w8,w457,w3,w14,w183],[1,2,3,4,5,6,8,23,10,24,80,50,16,15,27,153,120,252,116,138]),([w0,w8,w3,w25,w14,w183,w190],[0,1,2,8,9,17,18,40,14,27,81,15,3,4,5,49,116,171,129,117,121,139,149]),([w0,w8,w3,w14,w458,w183],[2,80,35,4,5,6,7,30,24,18,16,23,124,116,136]),([w0,w8,w3,w14,w459,w183],[1,3,4,5,6,50,10,7,15,24,80,30,27,129,282,118,121,138,86,116]),([w0,w8,w3,w14,w12,w183,w460],[1,2,15,21,18,4,12,27,33,40,16,80,5,45,54,118,127,178,154]),([w0,w8,w3,w264,w12,w183],[0,2,4,5,42,11,6,7,12,27,15,10,59,25,30,3,45,127,118,119,149])]
noncomputable def s18_G7x23 : List StP :=[([w434,w0,w8,w3,w14,w183],[1,3,4,16,23,8,17,9,11,29,21,13,33,25,15,2,22,5,121,118,116,87]),([w186,w0,w8,w3,w14,w12,w185],[0,2,10,21,25,15,12,4,27,33,40,50,1,26,28,45,46,118,178,255,116,115,138]),([w24,w0,w8,w3,w14,w16,w183,w256],[0,19,16,6,12,30,11,7,1,2,3,34,5,47,54,33,60,23,27,118,122,149,116,124,121,138,163]),([w107,w0,w8,w3,w14,w183],[0,3,35,5,6,50,54,10,30,12,23,7,16,51,15,119,122,124,325,116,138]),([w5,w8,w72,w3,w14,w183,w185],[0,1,53,2,15,3,54,18,40,9,14,35,7,64,13,4,5,45,46,10,12,38,163,273,309,116,145]),([w15,w8,w72,w3,w14,w183,w185],[0,10,53,3,54,40,1,15,7,24,16,80,14,35,2,4,5,45,12,30,124,304,315,86,154,102]),([w15,w8,w3,w14,w183,w208],[0,3,10,17,7,40,14,24,1,30,15,16,80,12,35,27,2,4,5,117,315,102,124,154,98]),([w0,w8,w200,w14,w12,w183],[0,1,19,30,21,9,51,4,50,12,68,33,63,25,15,2,54,59,138,118,282,121,260]),([w0,w8,w130,w3,w14,w119,w183,w185],[3,29,10,21,15,7,18,40,80,1,2,5,9,44,46,54,27,273,138,233,125]),([w0,w8,w3,w133,w14,w150,w183],[5,10,4,3,35,6,18,16,25,23,24,15,33,8,9,41,29,30,119,138,116,139]),([w0,w8,w3,w14,w260,w183],[0,1,2,3,19,8,21,18,12,29,14,16,24,4,5,117,149,118,116,119,138])]
noncomputable def s18_G7x24 : List StP :=[([w187,w5,w8,w3,w14,w183],[0,3,17,1,4,2,30,15,38,9,40,29,54,35,12,64,13,52,10,7,170,309,116,154,273]),([w187,w15,w8,w3,w14,w183],[0,3,17,1,4,10,30,15,16,24,12,40,35,29,54,2,52,7,154,170,124,102]),([w282,w13,w0,w8,w3,w14,w183],[0,5,50,6,3,1,7,16,12,27,15,18,23,4,31,9,30,147,116,182,138,158]),([w89,w0,w8,w3,w14,w183],[0,1,2,3,4,5,6,7,12,30,24,16,50,27,35,10,127,132,144,345,116,138,233]),([w0,w8,w37,w3,w14,w183,w190],[0,1,9,33,8,50,17,40,14,27,11,24,15,2,5,29,49,188,145,129,116,294,138,149,153,233]),([w0,w8,w3,w64,w14,w16,w183],[5,6,50,16,3,7,30,23,8,12,18,51,27,80,35,4,42,124,365,127,116,139]),([w0,w8,w3,w319,w14,w183,w185],[0,4,50,10,7,3,21,15,6,13,14,33,40,11,80,35,5,46,154,365,152,118,178]),([w0,w8,w3,w14,w46,w461,w183],[0,5,10,30,6,3,16,15,23,18,12,25,51,80,4,138,124,149,119])]
noncomputable def s18_G7x25 : List StP :=[([w201,w0,w8,w3,w10,w14,w185],[0,28,21,5,46,9,50,40,27,25,65,18,19,14,1,2,3,43,4,52,53,141,276,116,154,270,112]),([w462,w0,w8,w3,w14,w183],[2,35,9,17,51,4,10,15,40,30,11,54,29,12,5,52,7,154,118,170]),([w4,w194,w0,w8,w3,w14,w183,w190],[0,1,2,9,17,14,10,40,27,35,24,3,37,50,7,30,49,153,116,145,117,163,326]),([w0,w8,w3,w463,w14,w183,w190],[1,50,10,8,9,17,40,14,27,65,16,15,3,4,5,49,118,117,171,119]),([w0,w8,w3,w40,w14,w183,w190],[1,50,10,8,9,17,40,14,27,24,11,15,3,4,5,171,117,140,116,145,158])]
noncomputable def s18_G7x26 : List StP :=[([w201,w0,w8,w3,w14,w464],[1,3,5,50,30,12,6,14,16,27,18,24,35,19,25,28,4,116,129,92]),([w201,w0,w8,w3,w91,w183],[1,3,50,10,5,8,12,14,7,27,19,25,15,13,11,28,4,17,129,141,237,138]),([w320,w0,w8,w3,w14,w183],[1,2,3,29,23,8,5,9,10,11,25,15,12,13,19,129,116,119,138]),([w9,w0,w3,w10,w14,w183,w190],[0,43,10,50,30,17,14,24,27,40,18,15,16,21,23,11,1,3,4,5,63,49,64,117,254,188,267,119,138,120,320]),([w41,w0,w8,w3,w14,w183,w190],[1,9,33,2,17,27,40,8,16,35,24,15,4,5,50,49,14,58,188,143,116,158,288,171,121,233,254,120,334]),([w465,w0,w8,w3,w14,w183,w190],[1,9,33,2,17,14,40,8,27,35,13,15,4,5,50,49,116,188,118,171,129,336]),([w15,w0,w3,w10,w14,w183,w190],[0,1,43,17,14,40,27,24,10,50,18,35,16,11,2,3,4,5,30,49,117,121,207,138,129,322,145,98]),([w0,w466,w8,w3,w14,w183],[1,2,3,5,29,23,15,40,18,12,16,25,30,13,129,138,141]),([w0,w8,w247,w3,w14,w183],[0,2,3,4,17,15,7,40,9,10,11,27,12,13,1,118,170,154]),([w0,w8,w3,w10,w14,w16,w183,w190],[0,9,50,17,30,23,24,6,27,18,1,2,3,43,5,7,49,14,60,117,116,233,124,153,112,188]),([w0,w8,w3,w10,w14,w183,w221],[1,7,15,14,17,9,50,24,11,27,18,2,3,43,5,117,147,118,139,140,121,327]),([w0,w8,w3,w10,w14,w183,w467],[1,54,27,15,6,9,50,24,11,30,18,40,2,3,43,5,121,171,323,140,233,188]),([w0,w8,w3,w14,w183,w468],[3,35,4,10,11,7,5,30,21,9,33,13,14,15,19,116,138,118,86])]
noncomputable def s18_G7x27 : List StP :=[([w195,w0,w8,w3,w10,w14,w183],[0,7,30,14,5,9,50,15,25,11,65,27,19,18,24,2,3,43,17,141,118,139,147,121,149,233,257,234]),([w24,w0,w8,w3,w14,w183,w424],[1,10,11,15,19,54,12,23,33,30,3,34,4,5,121,118,122,158]),([w24,w0,w8,w3,w14,w183,w469],[1,15,19,21,10,11,12,7,14,33,30,2,3,5,29,54,62,149,138,119,92,116,163,117]),([w77,w0,w8,w3,w119,w183],[3,35,5,6,29,78,54,61,12,18,7,24,14,15,27,2,44,138,122,149]),([w4,w0,w8,w3,w14,w16,w183,w190],[0,2,9,17,30,16,23,24,27,1,3,5,37,50,53,7,49,14,60,116,117,153,145,124,149,163]),([w4,w0,w8,w3,w14,w183,w221],[0,1,7,17,2,9,14,15,16,24,35,27,10,3,5,37,50,117,327,143,116,139]),([w41,w0,w8,w3,w14,w16,w12,w183],[5,6,2,12,30,27,16,25,1,4,9,50,42,59,33,7,127,233,179,132,202]),([w268,w15,w0,w3,w14,w183,w190],[0,3,1,17,14,12,40,27,2,10,24,16,35,50,32,74,30,49,18,116,322,117]),([w0,w8,w3,w14,w12,w183,w418],[0,1,10,81,15,6,4,12,27,40,11,33,3,5,45,54,118,127,119,138,154,206])]
noncomputable def s18_G7x28 : List StP :=[([w240,w0,w8,w3,w14,w424],[1,4,10,17,8,23,11,19,13,6,24,18,25,15,27,3,26,118,121,130]),([w470,w0,w8,w3,w14,w183],[1,2,4,9,51,23,8,17,18,6,16,29,25,15,5,121,118,116]),([w201,w4,w0,w8,w3,w14,w185],[0,28,21,5,46,2,9,10,25,65,40,27,14,19,1,3,4,52,37,50,53,141,269,270,116,145,154]),([w186,w0,w8,w3,w14,w256],[1,8,4,19,12,77,27,25,16,6,11,14,2,47,118,138,86,116]),([w24,w0,w8,w10,w14,w183,w190],[0,1,15,50,17,12,9,63,14,24,6,30,33,23,11,2,3,5,54,49,56,68,129,145,147,153,301,118,119,121,171]),([w471,w0,w8,w3,w14,w183],[2,3,35,5,6,30,18,12,54,16,23,65,15,4,119,122,118,139]),([w472,w0,w8,w3,w14,w183],[2,3,35,5,54,10,12,17,7,11,15,19,65,14,1,119,139,122]),([w77,w0,w8,w3,w14,w183],[2,3,35,5,6,30,18,12,54,16,24,14,15,4,119,122,116,139]),([w60,w0,w8,w3,w14,w183,w190],[0,1,9,50,10,33,15,17,14,40,30,23,24,11,5,54,27,149,140,116,121,138,153,294]),([w419,w0,w8,w3,w14,w12,w183],[1,19,10,21,11,15,12,4,16,30,33,3,29,54,59,149,118,138,158,116,170]),([w473,w0,w8,w3,w14,w183],[2,3,35,5,6,30,18,12,54,16,24,15,4,118,138,102,121]),([w474,w0,w8,w3,w14,w183],[1,2,3,17,14,40,27,10,12,30,11,35,9,13,49,153,117,120]),([w0,w8,w3,w309,w14,w183,w190],[0,1,3,8,18,17,14,24,40,27,11,80,15,2,29,19,49,153,188,120,349,116,233])]
noncomputable def s18_G7x29 : List StP :=[([w186,w0,w126,w8,w3,w14,w183],[0,1,4,12,27,8,25,2,51,16,15,14,5,50,24,138,255,213,92,121]),([w311,w0,w8,w3,w14,w183],[0,2,3,4,21,8,7,9,40,10,15,11,14,12,13,154,118,155]),([w475,w0,w8,w3,w14,w183],[1,2,3,4,5,8,23,18,12,25,16,24,29,19,76,116,144,142,86,138]),([w121,w0,w8,w3,w10,w14,w183,w190],[0,1,9,50,17,14,24,27,6,18,2,3,43,35,4,5,49,233,117,188,121,112,140]),([w0,w8,w215,w3,w14,w183,w469],[0,1,8,17,3,10,11,7,40,27,9,14,15,2,54,12,25,118,116,153,362,129,138]),([w0,w3,w14,w476,w119,w183],[1,3,5,21,12,15,29,10,67,2,18,50,7,30,13,32,16,129,153,86])]
noncomputable def s18_G7x30 : List StP :=[([w477,w249,w0,w8,w3,w14,w183],[0,1,3,4,5,6,10,11,23,9,30,15,27,2,29,19,12,118,252,138,145,153]),([w29,w422,w0,w8,w3,w14,w183],[0,3,5,21,1,2,29,7,16,13,33,30,65,19,50,27,35,4,32,10,233,118,138,116,152]),([w0,w8,w3,w14,w183,w478],[3,29,23,30,16,15,17,9,11,13,12,21,2,22,5,118,117,138,119,98]),([w0,w8,w3,w14,w183,w389],[3,10,30,11,17,14,9,40,27,15,12,13,1,2,4,5,49,116,117,118,119,138,98]),([w0,w8,w3,w42,w183,w190],[0,1,2,9,14,15,33,17,4,10,40,27,35,18,16,24,5,49,149,120,288,239,188,143])]
noncomputable def s18_G7x31 : List StP :=[([w380,w8,w3,w441,w14,w183],[2,3,54,27,5,9,16,15,8,17,18,7,19,33,13,1,20,21,116,119,118,121]),([w413,w24,w0,w3,w14,w119,w183],[0,1,5,21,8,10,12,16,7,11,15,18,33,2,3,29,19,54,61,62,149,118,122]),([w479,w0,w8,w3,w14,w256],[3,35,4,19,7,17,16,6,8,13,11,65,54,33,25,15,2,47,138,116,130]),([w201,w0,w8,w3,w52,w14,w183],[1,50,10,8,5,65,14,27,25,19,15,16,24,3,28,4,17,124,147,129,227,119,138]),([w437,w0,w8,w3,w14,w12,w183],[1,10,8,5,11,29,12,27,25,16,15,33,3,45,19,7,129,149,116,118,138,145,141]),([w120,w125,w8,w3,w14,w12,w183],[0,2,5,10,12,6,1,30,4,11,25,33,29,8,3,35,31,45,55,27,149,127,151,147]),([w24,w0,w8,w3,w14,w480,w183],[5,6,2,30,12,15,7,11,10,23,33,1,3,34,29,54,16,163,138,149,86,119,92]),([w24,w0,w8,w14,w16,w183,w315],[0,2,5,40,12,30,16,13,7,24,23,33,50,10,8,1,3,54,17,60,68,149,118,121,124,138,297]),([w481,w0,w8,w3,w14,w183],[1,5,6,65,50,10,12,15,54,23,30,16,24,4,121,119,149,116,138,139]),([w95,w0,w3,w14,w119,w183,w256],[0,29,16,19,10,6,1,3,7,30,24,18,11,33,67,80,35,4,5,44,47,36,233,86,118,139,149,124,138]),([w482,w0,w8,w3,w14,w183],[1,2,3,17,7,40,14,12,10,24,35,50,16,27,30,153,117,119,138]),([w54,w0,w8,w3,w14,w183],[0,1,5,65,50,54,27,16,21,12,15,19,10,24,119,121,124,357,116,138]),([w0,w483,w8,w3,w14,w183],[1,3,4,19,10,11,23,15,17,9,12,7,6,13,118,158,116]),([w0,w8,w3,w14,w28,w183,w456],[2,80,35,30,17,33,50,7,40,23,10,9,16,13,15,5,14,163,124,170,138]),([w0,w8,w3,w14,w42,w484,w183],[2,5,9,33,35,6,10,4,19,30,16,18,24,1,7,149,127,136,116,119]),([w0,w8,w3,w14,w119,w12,w183,w185],[0,10,12,21,15,29,18,27,33,40,1,2,3,4,5,45,44,46,7,118,127,233,138,248,129,155,178,202])]
noncomputable def s18_G7x32 : List StP :=[([w201,w187,w0,w8,w3,w185],[0,2,3,10,12,4,6,46,28,52,27,9,14,50,73,5,7,30,116,154,266]),([w201,w0,w8,w3,w14,w416],[3,22,5,30,10,12,15,28,21,27,9,19,25,14,11,4,52,116,124,141,138]),([w120,w0,w8,w14,w12,w183,w315],[0,2,5,12,13,10,30,4,40,24,16,33,29,8,1,31,45,48,54,17,68,149,118,289,150]),([w24,w5,w8,w3,w14,w16,w183],[0,5,6,30,2,1,12,7,11,35,60,19,8,38,3,34,54,10,64,27,163,129,88,297,118,139]),([w24,w15,w8,w3,w14,w16,w183],[0,5,6,10,12,30,1,7,16,35,60,8,2,3,34,54,15,27,119,129,124,116,118,139]),([w24,w0,w8,w3,w14,w46,w183],[5,6,10,30,15,12,16,23,18,33,3,34,54,149,124,122,138,98]),([w485,w0,w8,w14,w183,w256],[1,3,4,15,7,24,19,16,6,12,11,30,14,2,5,47,118,158,166]),([w419,w0,w8,w3,w133,w14,w183],[19,10,11,17,4,35,3,15,24,54,8,33,21,1,9,41,29,116,138,118,149,119]),([w316,w0,w8,w3,w14,w16,w183],[0,2,5,6,12,24,16,30,7,18,13,8,1,54,23,149,118,145,138,116,285]),([w137,w0,w8,w3,w14,w183,w190],[0,1,50,10,3,17,30,40,27,13,15,11,4,5,9,49,14,56,129,171,116,145,318,282,117]),([w486,w0,w8,w3,w14,w183,w190],[1,50,10,3,17,30,40,14,27,15,80,16,4,5,9,49,118,171,116,188,145,252]),([w15,w8,w3,w14,w16,w183,w190],[0,3,10,17,30,1,24,60,16,27,40,80,35,12,8,2,5,7,49,14,15,116,129,119,124,153,102]),([w0,w8,w3,w14,w487,w183],[2,3,35,17,4,16,13,7,15,25,40,18,30,65,12,54,139,118,119,282]),([w0,w8,w3,w14,w46,w183,w190],[0,3,10,30,17,13,15,16,23,18,40,12,9,5,14,149,124,117,154,119,138,98]),([w0,w8,w3,w14,w140,w183,w256],[0,1,3,8,4,19,16,24,12,6,29,11,2,5,47,54,116,127,149,166,158,124,138,241]),([w8,w3,w14,w20,w183,w185],[2,80,1,53,8,18,33,15,27,76,9,10,16,13,4,5,46,86,145,124,149,154,264,243])]
noncomputable def s18_G7x33 : List StP :=[([w47,w41,w0,w3,w14,w183],[1,5,9,33,6,4,79,10,2,15,18,16,35,19,30,24,29,50,127,149,138,98,121,118]),([w24,w0,w8,w3,w14,w73,w183],[1,2,5,6,8,12,18,11,35,10,33,3,29,54,149,129,122,138]),([w316,w0,w8,w3,w14,w119,w183],[1,5,6,12,51,15,10,7,18,30,24,2,29,54,61,149,118,138,285,116]),([w4,w0,w350,w8,w3,w14,w183],[0,5,6,7,30,2,9,14,16,24,27,10,8,1,3,37,50,163,141,116,124,149,143]),([w5,w0,w8,w14,w12,w183,w315],[0,4,13,5,12,1,2,18,40,68,35,29,19,24,33,81,45,48,54,10,17,30,38,138,262,129,118,121,149,289]),([w15,w0,w8,w14,w12,w183,w315],[0,4,13,5,12,40,68,1,10,16,24,35,33,39,2,45,48,54,17,30,138,289,206,351,119,149]),([w0,w488,w8,w3,w10,w14,w183],[0,4,17,40,35,14,50,9,30,7,24,18,25,11,1,2,3,43,254,121,138,129,282]),([w0,w8,w3,w10,w14,w414,w183],[1,17,8,4,40,9,50,7,24,25,11,18,15,43,54,10,12,254,121,367,86,233]),([w0,w8,w3,w14,w275,w183,w185],[2,80,7,33,21,15,10,11,14,40,9,35,4,5,46,163,154,116,86,118,233]),([w0,w8,w3,w14,w73,w183,w190],[0,1,2,3,8,17,18,12,40,24,10,81,5,29,14,129,149,116,121,139]),([w0,w8,w3,w14,w183,w326],[1,9,50,54,27,15,10,5,33,19,13,30,16,17,116,118,121,138]),([w8,w3,w14,w16,w12,w183,w185],[0,2,53,30,15,12,10,27,76,16,50,33,8,3,4,5,42,46,59,7,149,118,155,127,245,233])]
noncomputable def s18_G7x34 : List StP :=[([w47,w0,w8,w14,w12,w183,w315],[0,1,15,5,12,13,10,4,24,40,18,19,30,33,2,32,29,48,54,17,59,149,118,289,129]),([w24,w0,w8,w3,w14,w83,w183],[0,1,5,6,10,8,12,16,7,18,35,33,3,54,62,27,149,129,119,138]),([w24,w0,w8,w14,w119,w183,w315],[1,15,5,40,10,12,13,7,24,18,30,33,2,3,29,54,61,17,62,149,118,119,129,138,297]),([w9,w194,w8,w3,w14,w183,w190],[0,3,10,12,17,14,1,30,40,27,15,24,16,21,23,35,39,78,49,38,116,320,117,124]),([w349,w13,w0,w8,w3,w14,w183],[0,5,9,6,2,1,7,51,10,23,35,15,27,4,31,50,30,118,233,145,152,138]),([w146,w0,w8,w3,w14,w12,w183,w190],[0,2,1,18,17,12,40,27,33,80,35,4,5,10,14,68,149,119,138,153,211,116]),([w0,w8,w3,w123,w10,w14,w183,w185],[0,9,50,54,21,15,40,23,65,18,1,2,3,43,4,5,46,304,178,122,233,138]),([w0,w8,w3,w14,w83,w183,w190],[0,1,3,10,8,17,12,16,40,27,18,24,5,7,49,14,149,129,117,119,139]),([w0,w8,w14,w12,w183,w444],[1,2,15,4,9,51,5,12,68,16,10,45,33,30,19,54,118,138,289,189,145,262]),([w0,w3,w14,w16,w119,w183,w256],[3,19,10,16,6,9,30,7,11,18,67,12,8,13,1,5,29,47,66,42,23,149,118,124,138,375])]
noncomputable def s18_G7x35 : List StP :=[([w240,w146,w0,w8,w14,w12,w183],[2,4,68,17,1,18,12,6,33,13,25,16,35,5,9,54,51,72,119,92,260,149,264,124,154]),([w437,w0,w8,w3,w489,w14,w183],[1,29,23,10,8,5,11,9,25,33,16,15,3,19,149,116,129,119]),([w60,w0,w490,w8,w3,w14,w183],[0,5,9,50,10,6,54,12,35,23,24,17,15,11,1,7,147,121,86,149]),([w15,w0,w8,w3,w491,w14,w183,w315],[0,1,10,5,13,40,54,7,24,35,16,39,2,3,4,48,30,25,138,119,145,285,116]),([w0,w8,w333,w3,w14,w183],[0,2,80,35,4,5,6,7,24,10,15,12,16,14,154,182,155,118]),([w0,w8,w3,w492,w14,w183],[1,3,4,19,10,11,23,15,17,24,12,29,6,8,116,138,119]),([w0,w8,w3,w334,w14,w183],[0,1,80,4,50,17,10,40,7,24,15,25,12,14,11,154,121,118]),([w0,w8,w3,w14,w83,w183,w315],[1,10,8,7,5,16,13,40,24,27,18,3,4,48,17,152,149,145,116,119,124,138,315]),([w0,w8,w3,w14,w404,w190],[1,2,3,17,15,14,19,18,12,40,27,9,16,4,49,118,117,121]),([w0,w8,w3,w14,w221,w256],[0,1,3,19,7,15,17,16,14,24,6,12,11,27,2,47,118,117,88])]
noncomputable def s18_G7x36 : List StP :=[([w24,w9,w0,w8,w14,w183,w315],[5,54,10,30,23,13,12,40,15,16,33,51,24,7,1,2,3,4,17,38,138,119,118,145,124,139,149]),([w24,w5,w0,w8,w14,w183,w315],[0,5,54,1,2,12,40,13,23,11,35,19,24,7,33,18,3,4,10,17,30,38,121,297,118,145,124,138,149,284]),([w24,w15,w0,w8,w14,w183,w315],[0,5,40,54,1,10,12,13,7,24,16,35,14,33,39,2,3,4,17,30,119,118,121,145,124,161,138,149,205]),([w24,w0,w8,w7,w14,w183,w315],[5,40,54,2,30,12,13,23,24,15,11,33,7,18,1,39,3,4,10,17,138,297,284,124,134]),([w493,w0,w8,w3,w14,w183],[1,3,10,11,17,15,4,13,40,54,30,9,29,12,28,5,7,154,118,170]),([w5,w8,w3,w14,w16,w12,w183],[0,5,1,2,30,12,6,38,27,35,25,19,8,81,3,4,42,10,59,7,64,129,202,262,337,163,118,138]),([w53,w0,w8,w3,w14,w183],[0,1,2,4,5,6,65,12,7,10,35,16,24,27,127,119,124,348,116,177,233]),([w359,w0,w8,w3,w14,w183],[0,1,2,4,5,6,65,7,13,16,35,30,10,14,145,152,118]),([w15,w8,w3,w14,w16,w12,w183],[0,5,6,10,12,16,30,1,27,35,25,8,2,3,4,42,59,7,15,129,124,116,119,139,118,354,355]),([w0,w8,w3,w133,w14,w119,w183,w190],[3,35,10,17,8,33,40,27,18,1,2,80,5,41,29,49,14,67,116,138,149,86,129,139,153]),([w0,w8,w3,w14,w494,w495,w183],[1,5,10,8,6,81,9,29,33,7,25,18,15,3,4,254,118,122,116]),([w0,w8,w3,w14,w329,w183],[0,2,80,35,4,5,6,7,10,33,11,15,9,14,1,154,155,118,368,138,92]),([w0,w8,w3,w14,w275,w183],[2,80,35,5,6,30,33,7,11,14,10,9,15,4,138,118,154,163,121,116,369]),([w0,w8,w3,w14,w46,w12,w183],[0,5,10,30,6,12,16,15,18,25,33,3,4,59,23,149,124,138,119]),([w0,w8,w3,w14,w73,w183,w315],[0,1,2,8,29,5,18,40,13,24,10,81,3,4,48,17,116,121,149,138,129,145,152]),([w0,w8,w3,w14,w119,w183,w281],[1,12,51,15,5,10,7,27,19,18,30,24,2,54,61,17,149,118,145,116,119,147]),([w0,w8,w3,w14,w183,w496],[1,3,4,50,16,23,15,13,17,6,29,10,30,24,5,118,138,116,121]),([w0,w8,w3,w14,w183,w497],[1,3,50,10,17,8,12,7,40,14,24,16,15,27,4,5,116,118,117,119,138]),([w0,w8,w3,w140,w183,w190],[0,1,2,3,14,8,17,4,18,40,12,27,16,24,29,5,49,116,120,149,288,241])]
noncomputable def s18_G7x37 : List StP :=[([w24,w0,w8,w3,w14,w119,w183,w185],[0,10,12,21,15,7,18,33,40,1,2,3,5,29,46,54,61,62,149,163,118,122,129,233,164,148]),([w24,w0,w8,w52,w14,w183],[0,1,5,50,10,21,15,54,12,7,65,19,33,8,16,14,24,3,4,121,124,119,92,303]),([w125,w8,w3,w14,w12,w183,w185],[0,2,1,21,15,4,12,10,27,33,40,11,3,5,45,46,7,178,202,203,127,149,274,116,138,163,233]),([w15,w8,w3,w14,w16,w183,w315],[0,10,7,5,13,40,16,30,1,60,24,35,8,27,2,3,4,48,17,15,116,152,208,351,354]),([w148,w0,w3,w14,w183,w190],[1,2,3,10,12,17,30,40,14,27,24,11,35,4,5,49,116,129,120,139,117]),([w0,w8,w3,w14,w46,w183,w315],[0,10,30,15,23,16,13,5,40,18,51,24,3,4,48,17,138,154,116,124,149,119,145,152]),([w0,w8,w3,w14,w42,w16,w183],[2,5,9,33,6,30,10,16,19,18,8,24,1,4,7,149,127,136,116,143]),([w0,w8,w3,w14,w83,w12,w183],[1,5,10,8,6,16,12,27,18,25,33,3,4,7,68,149,129,127,119]),([w0,w8,w3,w14,w498,w183],[1,2,80,5,54,27,24,40,8,18,16,25,124,145,116]),([w293,w8,w3,w14,w183,w190],[0,1,39,3,8,17,18,12,40,14,27,16,24,15,4,5,49,116,118,117,121])]
noncomputable def s18_G7x38 : List StP :=[([w47,w268,w0,w3,w14,w183],[1,3,19,21,32,23,10,15,2,12,18,24,50,30,29,16,153,117]),([w24,w0,w8,w3,w14,w183,w416],[10,11,30,15,21,54,12,23,33,7,3,34,4,5,119,118,122,154]),([w24,w0,w8,w14,w183,w499],[1,15,54,5,6,50,7,16,9,51,12,33,30,63,14,2,3,4,17,118,121,138,166,145]),([w60,w0,w8,w3,w10,w14,w183,w190],[1,15,9,50,17,18,40,14,24,43,5,54,10,12,30,27,147,121,171,140]),([w0,w8,w401,w3,w14,w119,w183,w185],[0,80,29,10,21,15,18,27,40,12,1,2,3,4,44,46,17,154,364,182,116,233]),([w0,w8,w3,w14,w73,w12,w183],[1,2,5,8,6,18,12,29,25,10,33,81,3,4,45,149,129,122,127]),([w0,w8,w3,w14,w119,w183,w500],[1,3,15,5,29,24,10,7,19,18,27,33,30,13,2,4,44,17,118,152,137,129,138]),([w0,w8,w14,w16,w12,w183,w315],[0,2,5,12,13,40,30,16,24,68,10,33,8,1,4,48,42,17,59,7,149,118,124,138,262,289]),([w0,w8,w14,w325,w12,w183],[0,1,2,17,10,30,25,4,68,12,3,6,9,33,16,15,34,13,153,138,92])]
noncomputable def s18_G7x39 : List StP :=[([w501,w249,w0,w8,w3,w14,w183],[0,2,3,4,5,6,10,30,23,15,9,11,29,1,12,118,252,138,145,153,253]),([w501,w194,w8,w3,w14,w183],[0,2,3,31,20,30,10,12,17,14,11,15,1,24,35,6,27,7,116,118,117]),([w186,w4,w0,w8,w14,w12,w183],[0,1,2,4,68,25,10,35,12,24,15,16,33,30,5,9,50,13,14,77,138,189,118,119,145,255]),([w5,w0,w8,w3,w502,w14,w183],[0,4,5,12,1,2,23,18,40,35,25,29,19,33,81,3,10,30,38,129,116,138,142]),([w15,w0,w8,w3,w502,w14,w183],[0,4,5,12,1,10,40,23,16,35,25,27,33,39,2,3,30,129,138,206,124,142,177]),([w0,w8,w3,w14,w183,w257],[1,2,3,4,15,7,5,24,16,18,14,9,19,33,17,118,139,121]),([w0,w8,w3,w14,w212,w208],[0,2,3,9,46,28,10,17,30,40,27,50,12,14,4,5,7,116,117,118,119]),([w0,w8,w10,w14,w12,w183,w185],[0,4,9,50,12,68,21,15,24,33,6,63,11,1,2,43,5,46,54,59,127,178,276,282,118,138,122]),([w8,w3,w14,w503,w16,w183],[2,3,5,17,7,30,11,1,60,24,80,12,16,35,19,10,8,27,31,15,116,86,124])]
noncomputable def s18_G7x40 : List StP :=[([w201,w5,w8,w3,w14,w185],[0,1,3,2,46,28,53,9,19,18,12,40,27,4,52,10,75,116,273,86,270]),([w201,w15,w8,w3,w14,w185],[0,3,1,28,53,10,40,27,65,12,16,46,19,2,4,52,30,273,154,116,86,96,270]),([w187,w0,w8,w3,w14,w12,w183],[0,2,17,30,18,15,12,4,40,16,29,33,3,5,52,45,54,27,149,118,154,102,127,170]),([w504,w0,w8,w3,w14,w183],[1,2,3,19,21,15,4,7,24,16,12,18,30,29,145,170,116]),([w9,w0,w10,w14,w12,w183],[0,5,10,21,43,4,50,30,16,33,24,15,68,63,25,11,1,54,138,127,267,119,324]),([w505,w0,w8,w3,w14,w183],[1,2,4,5,6,13,7,15,11,10,24,30,14,3,118,152,138]),([w15,w0,w10,w14,w12,w183],[0,5,1,43,4,10,6,24,16,68,50,35,25,33,63,11,2,54,30,127,177,129,119,353]),([w210,w8,w3,w14,w183,w208],[0,2,3,42,23,46,21,30,18,24,1,15,80,35,12,16,4,5,116,153,117]),([w0,w506,w8,w3,w14,w183,w507],[0,1,8,5,6,2,4,12,24,27,50,14,15,3,54,10,25,116,153,287,138,145]),([w0,w8,w508,w3,w14,w183],[1,2,5,29,12,24,21,8,54,16,27,19,50,10,15,118,138,145]),([w0,w8,w3,w509,w14,w183],[1,2,3,17,7,8,14,6,12,18,40,9,13,11,15,27,153,117,116,138]),([w8,w3,w14,w16,w183,w418],[3,10,16,1,7,15,24,30,75,27,80,12,8,76,60,11,4,5,42,116,129,86,118])]
noncomputable def s18_G7x41 : List StP :=[([w420,w13,w0,w8,w3,w10,w14,w183],[1,7,9,50,17,23,35,21,24,11,43,4,31,5,30,16,13,15,68,121,254,265,139]),([w24,w194,w0,w8,w3,w14,w183],[0,2,17,1,12,7,40,14,10,11,35,33,3,34,30,27,153,163,121,116,138,233,117]),([w510,w0,w8,w3,w14,w183],[1,2,9,17,51,4,15,7,16,40,18,12,30,28,5,14,118,170,145]),([w187,w0,w8,w3,w10,w14,w183],[0,17,30,4,9,50,40,15,24,54,18,29,11,2,3,43,5,52,7,170,118,149,121,138,310,233,292,102,276]),([w187,w0,w8,w3,w10,w14,w183,w185],[0,4,9,50,21,15,24,54,6,18,2,3,43,46,17,7,30,311,279,235,118]),([w4,w8,w3,w14,w16,w183,w185],[0,53,30,7,15,2,9,24,10,16,27,76,8,60,3,4,5,37,50,42,46,163,86,118,187,269,116,149]),([w41,w0,w8,w3,w14,w12,w183,w190],[0,1,2,12,17,8,40,27,35,16,4,5,9,50,68,149,138,153,132,143,129,171,194,334]),([w312,w0,w8,w3,w14,w42,w183],[0,2,5,9,6,4,10,12,1,15,19,24,18,16,35,7,127,119,149,116,139,133]),([w511,w0,w8,w3,w14,w183],[1,2,4,5,6,33,7,15,24,16,18,30,13,14,118,152,138]),([w0,w61,w8,w3,w14,w183],[0,1,2,4,5,9,33,6,18,27,35,16,29,19,127,121,129,358,116,138]),([w0,w369,w8,w3,w14,w183],[0,1,2,4,5,9,7,51,40,18,35,30,19,10,14,81,145,116,152]),([w0,w8,w3,w512,w14,w183],[1,2,3,17,7,8,14,6,12,18,16,40,9,13,15,27,153,117,116,138]),([w0,w8,w3,w14,w127,w183,w185],[4,9,50,21,15,10,33,27,40,7,24,11,1,2,3,5,46,54,233,116,154,127,178,276,149,122])]
noncomputable def s18_G7x42 : List StP :=[([w201,w0,w8,w3,w14,w513],[2,26,35,5,10,12,28,21,8,27,9,15,19,50,6,25,14,4,52,116,124,141,138]),([w437,w0,w8,w3,w14,w119,w185],[3,9,5,15,21,29,10,7,18,40,27,12,25,1,22,28,44,46,233,273,138,139,141]),([w514,w0,w8,w3,w14,w183],[2,3,29,23,30,15,16,24,5,12,18,25,19,116,118,138,121,98]),([w77,w0,w8,w3,w14,w183,w190],[2,3,35,30,17,18,12,40,14,16,24,15,5,54,23,149,116,153,146,138,294,119,188]),([w349,w0,w8,w14,w12,w183],[0,1,5,6,9,51,4,68,2,12,10,30,35,33,15,50,54,138,118,145,289]),([w0,w8,w3,w14,w42,w183,w185],[0,2,9,33,4,10,21,15,40,18,16,24,1,5,29,46,127,145,116,149,154,269,138,163,239,143]),([w0,w8,w3,w14,w362,w183],[0,1,2,4,5,9,7,51,8,40,18,19,10,14,15,145,152,116,98]),([w0,w8,w3,w14,w337,w183],[0,1,2,5,9,33,6,8,10,4,23,19,18,13,15,29,138,118,145,287,116,149]),([w0,w8,w3,w14,w83,w183,w515],[0,1,3,10,8,17,12,16,7,40,18,27,24,5,14,233,124,170,119])]
noncomputable def s18_G7x43 : List StP :=[([w201,w304,w0,w8,w3,w14,w185],[0,3,12,28,21,46,10,19,40,27,9,14,2,4,5,73,53,30,74,116,154,118,141,270]),([w24,w187,w0,w8,w3,w14,w183],[0,2,17,30,15,12,10,11,54,40,33,3,4,5,7,149,118,154,148,116,170,292]),([w516,w0,w8,w3,w14,w183],[1,2,3,5,6,15,54,24,16,7,12,18,30,4,145,118,139]),([w187,w4,w0,w8,w3,w14,w183],[0,17,30,4,2,9,15,10,24,54,40,29,16,3,5,52,37,50,7,170,292,308,118,149,163,154,102,269]),([w187,w4,w0,w8,w3,w14,w183,w185],[0,2,9,4,21,15,10,24,54,3,37,50,46,17,7,30,6,154,278,235,118]),([w4,w125,w0,w8,w14,w12,w183],[0,5,6,2,4,68,10,1,12,65,33,25,16,24,3,35,9,36,50,7,138,127,145,119,124,262]),([w194,w0,w8,w3,w14,w12,w183],[0,2,17,1,10,12,27,40,35,33,11,3,4,31,59,7,30,153,202,138,119,288,163,233,344,116]),([w0,w313,w3,w14,w183,w190],[0,1,2,3,8,17,18,12,40,14,27,16,24,15,4,5,49,116,118,117,121]),([w0,w8,w3,w14,w83,w517,w183],[1,5,10,8,6,16,65,12,7,18,25,27,24,3,4,233,124,119,149]),([w0,w8,w3,w14,w183,w518],[1,2,3,29,15,23,24,16,19,17,12,7,18,5,116,118,117,139]),([w0,w8,w3,w14,w183,w519],[1,2,3,8,19,21,18,12,29,23,16,24,15,4,5,116,118,117,119,138])]
noncomputable def s18_G7x44 : List StP :=[([w520,w0,w8,w3,w14,w212],[2,28,29,46,18,30,3,17,6,8,10,65,25,13,5,9,69,118,119,130]),([w240,w41,w0,w8,w14,w12,w183],[1,4,68,17,2,8,12,6,24,25,35,16,33,15,5,9,50,7,13,70,138,132,260,149,262,129,254]),([w521,w0,w8,w3,w14,w83,w183],[0,1,5,6,10,8,65,7,16,12,35,18,27,24,3,54,233,124,127,149]),([w120,w316,w0,w8,w3,w14,w183],[2,5,12,24,6,16,30,54,18,8,1,4,55,7,149,118,145,285,138]),([w194,w0,w8,w3,w10,w14,w183],[0,17,7,40,14,1,9,50,35,24,27,18,11,2,3,43,30,233,117,138,121,118,200,343]),([w0,w8,w215,w3,w14,w183,w208],[0,2,3,17,7,30,40,15,18,27,9,16,14,1,54,12,25,163,118,121,233,117]),([w0,w8,w3,w522,w14,w183],[1,2,3,54,27,17,40,8,18,24,16,80,33,25,15,116,119,153]),([w0,w8,w3,w14,w212,w523],[2,28,46,30,10,29,3,5,40,54,65,50,13,80,48,17,118,152,119,154])]
noncomputable def s18_G7x45 : List StP :=[([w380,w125,w8,w3,w14,w183],[2,3,4,7,5,15,24,10,1,12,17,11,25,19,57,35,21,116,127,119,139,124]),([w240,w0,w8,w3,w14,w212],[2,28,29,17,30,18,26,15,6,8,10,25,13,24,3,5,69,118,119,130]),([w524,w0,w8,w3,w14,w183],[2,3,35,4,23,17,16,13,15,18,30,9,29,33,25,5,116,138,118,121]),([w193,w0,w8,w3,w14,w42,w183],[0,1,2,9,33,8,4,19,10,25,15,18,16,24,5,14,149,142,255,268,116,239]),([w186,w0,w8,w3,w14,w185],[0,2,26,28,29,21,10,12,25,15,40,50,77,1,46,116,118,178,270,86,138]),([w4,w0,w8,w14,w12,w183,w185],[0,2,4,68,9,12,10,21,15,24,33,6,16,1,3,5,50,46,54,127,155,189,269,138,118]),([w125,w0,w8,w3,w14,w140,w12,w183],[2,5,10,6,12,1,25,4,33,3,45,50,30,27,149,127,119,124]),([w0,w525,w8,w3,w14,w183],[1,2,3,4,5,6,23,10,24,30,11,80,35,29,33,116,153,120]),([w0,w8,w3,w344,w14,w183],[0,1,2,3,54,27,17,40,8,18,24,80,25,11,15,121,153,86,116]),([w0,w8,w3,w14,w423,w183,w256],[1,3,8,7,19,16,6,12,11,14,15,4,5,47,50,158,118,86,116,138]),([w0,w8,w3,w14,w526,w183],[1,3,4,5,6,16,7,8,24,11,12,23,158,124,116]),([w0,w8,w3,w91,w183,w190],[1,3,50,14,15,10,17,7,12,40,27,30,13,11,5,117,149,129,237,171,300])]
noncomputable def s18_G7x46 : List StP :=[([w420,w0,w8,w3,w10,w14,w16,w183],[9,50,17,7,30,23,24,11,25,1,43,4,5,42,53,16,13,68,263,254,233,139]),([w47,w316,w0,w8,w3,w14,w183],[1,5,12,24,6,15,10,54,19,18,30,2,4,7,149,118,145,285,138]),([w24,w5,w8,w3,w14,w183,w185],[0,1,53,2,15,54,12,11,35,7,40,14,33,18,3,34,4,5,46,10,38,163,122,160,145,273,116,149,127]),([w24,w15,w8,w3,w14,w183,w185],[0,10,53,54,12,1,15,7,40,35,16,14,33,2,3,34,4,5,30,119,122,161,124,145,116,149,154,127,159]),([w24,w0,w8,w3,w14,w183,w212],[2,30,15,54,12,11,10,23,33,3,4,5,56,118,119,122,154]),([w24,w0,w8,w3,w14,w183,w208],[0,2,17,30,12,15,7,11,14,40,10,33,1,3,34,5,54,27,149,163,121,92,116,138,139,233,117]),([w24,w0,w8,w3,w73,w183],[0,1,2,5,6,54,29,12,8,11,61,7,35,33,14,3,34,121,122,149,116,129]),([w527,w0,w8,w3,w14,w183],[1,2,5,6,9,51,29,15,16,54,18,7,12,30,4,145,118,285]),([w419,w13,w0,w8,w3,w183],[3,28,10,11,19,1,15,7,4,9,23,54,17,12,13,27,29,30,116,118,170]),([w0,w528,w8,w3,w14,w183],[1,2,3,29,23,19,21,12,18,24,35,81,30,38,116,153,117,98]),([w0,w8,w3,w56,w14,w183,w185],[2,4,7,12,21,15,11,33,6,40,16,27,18,1,3,5,46,118,127,178,116,138,154]),([w0,w8,w3,w14,w91,w183,w497],[1,3,50,10,8,17,12,7,40,13,11,15,5,14,129,149,170,121,138,117]),([w0,w8,w3,w14,w424,w190],[1,3,10,17,8,11,19,14,12,40,27,9,15,4,47,49,118,117,121])]
noncomputable def s18_G7x47 : List StP :=[([w201,w9,w0,w3,w10,w14,w183],[43,10,50,30,15,5,14,16,18,27,25,24,11,23,1,3,28,4,17,63,64,267,268,119,138,142,185,129]),([w201,w15,w0,w3,w10,w14,w183],[0,1,43,5,14,27,50,10,16,24,18,35,25,11,2,3,28,4,17,30,267,119,158,177,207,121,145]),([w529,w0,w8,w3,w14,w183],[1,3,50,17,16,4,15,13,40,29,54,30,10,12,24,28,5,7,118,170,158]),([w41,w125,w0,w8,w3,w14,w183],[0,4,5,6,65,12,7,1,2,16,24,27,35,50,233,127,116,332,138]),([w41,w0,w8,w3,w14,w16,w183],[0,5,6,9,33,2,7,30,16,27,8,24,1,4,50,42,23,79,233,127,116,333,121,138]),([w349,w0,w8,w3,w14,w16,w183],[0,5,6,9,51,2,7,30,23,10,27,8,1,4,50,42,233,152,116,124,138,121,149]),([w95,w0,w8,w3,w14,w119,w183,w190],[1,3,10,17,30,33,27,40,2,80,35,5,29,36,65,49,14,67,149,117,129,233,116,118,139,153,188]),([w15,w3,w10,w14,w16,w183],[0,5,17,43,7,60,24,1,50,10,16,35,30,6,27,11,2,3,4,15,86,233,263,267,354,356]),([w0,w350,w8,w3,w10,w14,w183],[0,5,7,21,14,30,9,50,24,19,27,18,8,11,1,2,3,43,233,141,116,124,140,138,119,139]),([w0,w8,w3,w530,w14,w183],[1,5,9,50,54,27,15,10,21,33,19,30,24,11,121,149,169,140,86,116]),([w0,w8,w10,w14,w16,w12,w183],[0,5,9,50,12,21,30,24,68,19,33,63,25,11,1,2,43,4,42,59,7,127,179,140,124,282,118,138,267,373]),([w8,w3,w14,w16,w183,w404],[2,3,1,7,15,19,30,60,24,16,38,12,80,8,27,4,5,116,86,118,139])]
noncomputable def s18_G7x48 : List StP :=[([w413,w0,w3,w14,w119,w12,w183],[0,1,8,5,12,21,10,16,29,11,67,18,25,33,15,2,3,4,45,19,7,149,118,127]),([w419,w0,w8,w3,w14,w16,w183],[3,19,21,10,11,9,30,12,16,8,13,1,4,7,118,149,170,138,312]),([w4,w194,w0,w8,w3,w14,w183],[0,17,7,1,2,9,40,14,10,35,24,27,16,3,37,50,30,163,117,153,116,119,326,138]),([w41,w0,w8,w3,w14,w183,w185],[0,4,9,27,33,2,21,15,40,16,7,24,1,5,50,46,233,127,116,138,154,269,121]),([w268,w95,w0,w8,w3,w14,w183],[0,29,23,19,21,2,1,3,33,30,24,50,80,35,36,10,233,117,116,138,118]),([w13,w0,w8,w3,w42,w183],[0,2,5,9,1,7,10,12,6,4,15,23,24,35,17,19,18,16,27,29,30,127,143,119,340,133]),([w15,w3,w10,w14,w183,w185],[0,4,14,43,53,40,24,1,50,10,16,35,7,18,11,2,3,5,30,86,233,304,311,207,317,145,185]),([w0,w8,w3,w10,w14,w183,w208],[0,17,7,30,9,50,40,14,24,15,27,18,11,1,2,3,43,4,5,233,116,117,138,121,149,276,141,170]),([w0,w8,w3,w14,w494,w12,w183],[1,5,10,8,6,81,12,29,25,18,33,15,3,4,45,7,149,129,127,119]),([w0,w8,w3,w14,w16,w127,w183],[5,6,9,50,33,30,10,7,25,27,8,24,11,1,2,3,4,42,23,233,149,127,179,116,138]),([w8,w3,w10,w14,w16,w183,w185],[0,53,30,7,15,9,50,76,60,24,27,18,8,11,2,3,43,4,5,42,46,233,86,234,116,276,145,149])]
noncomputable def s18_G7x49 : List StP :=[([w531,w0,w8,w3,w14,w183],[3,10,11,30,14,15,5,13,27,9,19,12,25,4,52,17,124,116,141,119,138]),([w77,w0,w8,w3,w14,w183,w256],[3,35,30,54,19,16,6,12,24,11,14,15,2,4,5,47,138,116,149,147,158]),([w419,w0,w8,w3,w16,w183],[3,28,19,10,7,9,11,4,30,23,16,54,8,13,27,1,42,116,170,118,149]),([w4,w0,w8,w35,w14,w183],[1,4,5,6,7,2,9,10,35,12,8,24,16,23,15,3,50,138,127,143,116]),([w15,w0,w37,w3,w14,w183],[0,43,32,5,21,23,1,10,50,33,35,24,16,7,6,11,2,30,119,121,129,352]),([w0,w8,w37,w3,w14,w183,w185],[0,9,29,23,33,50,21,15,40,24,11,1,2,5,46,233,122,116,138,121,276,139]),([w0,w8,w296,w3,w14,w183,w185],[0,80,4,24,27,2,21,15,16,40,54,12,35,5,50,46,163,154,116,118,233,182])]
noncomputable def s18_G7x50 : List StP :=[([w532,w268,w0,w8,w3,w14,w183],[0,1,2,12,24,17,7,14,40,8,50,35,15,27,3,29,19,10,116,153,119,129,138,171]),([w47,w0,w37,w3,w14,w183],[1,5,9,33,21,15,32,23,10,50,18,19,30,24,11,2,29,121,122,149,98]),([w187,w0,w8,w3,w14,w212],[2,3,46,10,12,30,4,17,40,9,29,50,54,28,5,52,154,118,170]),([w36,w0,w8,w3,w14,w183],[0,1,2,4,5,6,9,7,10,12,35,24,15,16,23,127,133,143,347,116,163]),([w269,w8,w3,w14,w183,w190],[0,1,3,10,8,11,12,17,40,14,27,24,15,4,5,49,116,118,117,119]),([w0,w8,w37,w3,w14,w16,w183],[0,5,9,33,21,50,7,30,23,19,8,24,11,27,1,2,29,42,233,122,116,138,145,139]),([w0,w8,w39,w3,w14,w183],[0,2,80,35,4,5,6,7,30,24,16,10,23,124,125,136,116,139]),([w0,w8,w533,w3,w14,w16,w183],[80,5,6,24,2,7,30,10,27,8,81,23,35,4,50,42,163,124,116,86,139]),([w0,w8,w3,w10,w534,w14,w183,w185],[0,4,9,50,21,15,40,65,54,18,1,2,3,43,5,46,7,311,279,170,178,276,155]),([w0,w8,w3,w14,w73,w183,w519],[0,1,2,3,8,19,18,12,21,29,24,10,81,5,14,149,129,139,86,121]),([w0,w8,w3,w14,w119,w183,w518],[1,3,15,19,29,24,10,7,17,18,12,27,2,5,44,14,129,118,258,117,121,138])]
noncomputable def s18_G7x51 : List StP :=[([w201,w121,w0,w8,w3,w10,w14,w183],[0,1,5,14,9,50,25,27,65,18,2,3,28,43,35,4,47,17,121,268,129,141,138,233]),([w186,w41,w0,w8,w3,w14,w183],[0,1,4,12,24,27,2,25,8,16,35,15,5,50,138,194,255,149,116,233,121,127]),([w24,w0,w8,w3,w14,w494,w183],[1,5,6,10,11,8,12,7,15,33,3,29,54,62,149,129,122,138]),([w4,w0,w8,w3,w534,w14,w183,w185],[0,2,9,4,21,15,10,24,54,1,3,5,37,50,46,7,6,163,154,116,170,269,233]),([w0,w339,w8,w3,w14,w183],[0,1,3,4,5,6,16,7,30,24,12,11,35,14,2,158,116,166]),([w0,w8,w3,w128,w14,w183,w190],[35,50,10,30,3,17,40,14,27,33,16,51,15,80,4,5,49,117,171,224,118,124,153,149]),([w0,w8,w3,w310,w14,w183,w185],[0,80,4,24,27,50,21,15,40,54,12,18,11,1,2,19,46,154,233,221,116,118]),([w0,w8,w3,w42,w16,w183],[0,2,5,9,7,59,6,4,30,16,23,18,19,8,24,27,1,42,127,149,136,143])]
noncomputable def s18_G7x52 : List StP :=[([w201,w0,w8,w3,w42,w183],[0,1,2,9,33,5,8,10,14,4,19,27,25,15,18,16,24,29,17,145,129,149,268,239,142,143,277]),([w535,w0,w8,w3,w14,w494,w183],[1,5,6,10,11,8,9,29,33,15,7,3,54,254,118,127,116]),([w419,w95,w0,w8,w3,w14,w183],[19,21,10,11,4,1,3,24,54,30,33,35,9,29,36,116,170,118,312,149,158,98]),([w0,w8,w3,w19,w14,w183],[0,1,80,5,6,50,54,27,8,16,24,18,124,121,116,139]),([w0,w8,w3,w536,w14,w16,w183],[80,5,6,24,50,7,30,23,27,18,8,11,1,2,29,42,124,233,116,126,139]),([w0,w8,w3,w10,w537,w14,w183],[0,5,54,27,21,30,50,9,24,19,18,8,11,1,2,3,43,233,121,126,119,145,140]),([w0,w8,w3,w14,w183,w515],[1,3,10,8,17,11,12,7,40,14,24,15,27,2,4,5,116,118,117,119,138])]
noncomputable def s18_G7x53 : List StP :=[([w477,w268,w0,w3,w14,w183],[0,1,3,22,32,23,10,11,13,17,2,8,9,50,12,40,15,29,19,116,153]),([w538,w0,w8,w3,w14,w183],[3,35,4,50,16,23,30,17,13,6,29,10,33,25,24,15,5,119,118,130]),([w24,w9,w0,w10,w14,w183],[0,5,21,50,30,54,10,15,43,23,33,63,16,24,7,11,1,3,4,119,165,267,138,295]),([w24,w15,w0,w10,w14,w183],[0,5,21,1,54,7,43,24,50,10,35,63,16,6,33,14,11,2,3,4,30,119,121,129,127,299]),([w24,w0,w8,w10,w14,w16,w183],[0,5,21,50,30,12,9,7,24,23,63,19,33,11,1,2,3,54,60,68,122,124,147,136,118,145,263,129,127,267,165]),([w539,w0,w8,w3,w14,w183],[1,5,6,9,50,10,33,15,54,23,30,16,4,121,118,122,249]),([w331,w0,w8,w3,w14,w183],[0,1,5,9,29,23,50,16,21,33,8,19,15,121,118,122,249]),([w60,w0,w8,w3,w14,w16,w183],[5,6,9,50,33,10,30,23,8,24,11,1,54,7,60,149,122,179,306,116,98]),([w60,w0,w8,w3,w14,w183],[1,5,6,9,50,10,33,15,54,23,30,24,11,4,121,122,149,169,138]),([w540,w0,w8,w3,w14,w183],[1,5,6,9,50,10,33,15,54,30,16,13,4,118,138,116,285,119]),([w4,w0,w8,w3,w14,w183,w208],[0,17,7,30,2,9,24,14,40,15,10,27,16,1,3,4,5,37,50,163,118,117,139,138,187,149,170,269]),([w63,w0,w3,w10,w14,w16,w183],[5,21,43,16,50,7,30,24,23,27,18,8,11,3,32,42,63,15,233,267,139,86,119]),([w268,w0,w8,w3,w14,w183,w208],[0,3,2,17,7,30,40,14,9,12,15,50,13,27,1,29,19,10,233,118,117,138,116,163,336]),([w541,w0,w8,w3,w14,w183],[1,2,3,29,23,19,21,10,12,30,15,9,50,16,13,138,153,117]),([w121,w8,w3,w10,w14,w16,w183],[0,5,17,1,7,30,50,9,60,24,19,27,18,8,11,2,3,43,4,42,233,263,138,86,129,179]),([w44,w0,w8,w3,w14,w183],[1,5,9,50,54,27,15,10,21,12,24,19,11,121,122,140,116,139]),([w0,w8,w3,w14,w96,w183,w190],[1,2,3,8,17,18,12,40,27,16,13,15,5,29,14,129,149,138,119,117]),([w0,w8,w3,w14,w12,w183,w416],[10,30,81,21,12,4,15,27,33,11,3,5,45,54,138,118,127,154,116])]
noncomputable def s18_G7x54 : List StP :=[([w24,w349,w0,w8,w14,w183],[0,1,5,6,2,12,9,54,51,23,15,10,35,33,7,30,4,50,145,165,118,138,284]),([w24,w0,w8,w542,w14,w183],[1,5,50,21,16,54,15,7,12,9,19,65,33,30,63,14,3,4,121,118,122,138]),([w24,w0,w8,w40,w14,w183],[1,5,6,50,10,15,54,12,62,9,24,33,30,14,11,3,4,121,149,122,92]),([w24,w0,w8,w10,w14,w183,w185],[0,50,54,21,15,7,9,12,24,33,6,63,14,11,1,2,3,4,5,46,122,155,118,147,304,145,276,126,127,165]),([w60,w0,w8,w3,w14,w183,w185],[0,9,50,10,33,54,21,15,23,40,24,11,1,4,5,46,122,116,149,154,147,178,307,169,276]),([w543,w0,w8,w3,w14,w183],[1,3,4,19,18,16,23,15,13,40,9,12,7,30,6,158,118,166]),([w4,w0,w8,w502,w14,w183],[1,4,5,40,9,27,2,10,35,12,24,30,14,33,25,16,15,3,50,138,143,189]),([w4,w0,w8,w14,w16,w12,w183],[0,5,6,2,30,9,12,10,24,68,16,33,25,1,3,4,50,42,7,127,136,124,129,328,118]),([w308,w0,w8,w3,w14,w183],[0,1,2,4,5,9,33,27,8,10,19,25,15,18,16,14,24,149,129,142,268,239,329,116,143]),([w304,w0,w3,w10,w14,w183,w185],[0,4,23,43,10,50,21,15,24,40,18,11,3,74,46,30,63,233,311,116,86,118,119]),([w268,w15,w0,w3,w14,w183],[0,3,32,74,21,23,1,10,2,12,24,16,7,6,35,50,30,18,117,138,335,98,129,102,177]),([w268,w0,w8,w3,w14,w16,w183],[0,3,19,21,2,7,30,13,23,9,12,50,8,27,1,29,42,10,233,153,117,138,116,119,179,336]),([w121,w8,w3,w10,w14,w183,w185],[0,4,14,1,53,15,50,9,40,24,29,18,11,2,3,43,5,46,233,304,138,86,199,178]),([w0,w490,w8,w3,w10,w14,w183],[0,5,54,27,35,9,50,17,6,24,15,18,11,1,2,3,43,147,121,138,145,233]),([w0,w8,w3,w544,w14,w183],[1,3,4,19,21,10,11,8,27,9,54,12,13,15,118,138,158]),([w0,w8,w3,w10,w14,w203,w183],[0,1,5,8,4,9,50,21,24,18,25,19,29,11,2,3,43,54,121,127,151,145]),([w0,w8,w3,w14,w91,w183,w190],[1,3,50,10,8,17,12,40,13,11,15,5,7,49,14,129,149,117,121,138,139])]
noncomputable def s18_G7x55 : List StP :=[([w380,w397,w8,w3,w14,w183],[2,3,4,7,5,9,16,17,15,30,18,19,33,13,60,1,53,116,124,125,138]),([w380,w8,w3,w14,w140,w183],[2,3,1,5,8,4,15,18,12,17,16,24,25,29,19,54,53,127,145,116,124,102]),([w545,w0,w8,w3,w14,w183],[2,3,35,4,23,19,9,10,15,17,11,29,33,13,5,119,118,139]),([w437,w0,w8,w3,w14,w185],[3,22,28,29,21,9,10,5,15,40,12,18,25,1,46,116,118,141]),([w120,w24,w8,w3,w14,w183,w185],[2,53,12,30,15,54,11,10,14,76,33,8,1,3,4,5,7,56,149,118,122,145,154]),([w120,w0,w8,w3,w14,w183,w281],[2,12,24,5,16,54,30,14,18,19,8,1,17,55,7,149,118,119,286,145]),([w120,w0,w8,w3,w14,w183,w507],[2,5,12,24,10,30,6,4,14,11,29,8,1,3,31,54,25,23,149,287,151,102,116,115]),([w78,w0,w8,w3,w264,w183],[2,5,6,42,3,4,9,7,16,27,30,15,10,50,13,54,12,124,118,125,119,127]),([w209,w0,w3,w14,w183,w190],[0,2,3,30,10,12,17,40,14,15,27,24,11,32,74,49,116,118,188,138,102,117]),([w31,w0,w8,w3,w14,w183],[0,1,2,5,6,9,29,23,33,15,11,18,121,122,129,338,116,138]),([w0,w8,w546,w3,w14,w183,w190],[1,9,33,8,50,17,40,14,27,13,15,2,29,19,49,116,188,118,120,86]),([w0,w8,w547,w3,w14,w183,w190],[1,3,8,10,17,14,24,40,27,81,80,15,2,4,5,49,153,188,116,252,171,158,233,362]),([w0,w8,w3,w14,w140,w183,w190],[0,1,2,3,8,17,18,12,40,16,24,4,5,14,149,116,120,144,153,288,188]),([w0,w8,w3,w14,w324,w183],[0,1,2,4,5,9,33,7,15,11,21,25,30,16,27,127,118,254,145,121]),([w0,w8,w3,w14,w183,w232],[1,2,3,4,15,7,5,24,16,17,12,18,19,14,21,116,118,139,256,327]),([w0,w8,w3,w14,w183,w368],[1,2,3,8,5,6,18,12,4,23,16,24,29,15,54,25,116,118,120,86,138]),([w0,w8,w3,w14,w444,w190],[1,2,9,17,8,51,14,5,10,40,27,11,35,4,49,118,116,120,138]),([w330,w8,w3,w14,w183,w190],[1,2,3,8,17,38,14,24,40,27,15,80,12,64,29,19,49,116,153,117,188])]
noncomputable def s18_G7x56 : List StP :=[([w532,w249,w0,w8,w14,w183],[0,1,2,34,26,12,24,10,17,30,3,9,14,6,35,50,62,16,15,4,5,118,153,116]),([w548,w0,w8,w3,w14,w183],[2,3,35,30,17,54,27,24,16,40,12,18,25,15,4,5,119,118,86,138]),([w549,w0,w8,w3,w14,w183],[2,3,35,54,27,17,16,13,15,18,7,65,12,25,5,119,118,139]),([w550,w141,w8,w3,w14,w183],[2,3,29,60,16,13,5,15,38,7,9,19,12,25,1,20,17,124,139,141,258]),([w551,w0,w8,w3,w14,w183],[2,3,35,4,23,30,17,24,10,6,11,29,25,13,15,5,119,118,130]),([w552,w0,w8,w3,w14,w183],[2,3,35,4,23,25,16,13,15,18,30,29,65,12,5,116,138,118,121]),([w553,w0,w8,w3,w14,w183],[1,2,5,6,9,33,15,54,11,7,10,30,14,4,121,122,149,92,116,139]),([w316,w9,w0,w8,w3,w14,w183],[0,5,12,21,51,54,10,30,15,16,7,24,19,1,2,4,38,138,116,118,124,145,149,285]),([w316,w5,w0,w8,w3,w14,w183],[0,5,12,6,24,54,1,2,11,35,7,19,18,4,10,30,38,116,138,118,121,145,285,149,92]),([w316,w15,w0,w8,w3,w14,w183],[0,5,6,12,24,54,1,10,7,16,35,39,2,4,30,285,161,138,118,145,119,149,177]),([w316,w0,w8,w7,w3,w14,w183],[5,6,12,24,54,2,30,15,7,11,18,1,39,4,10,116,138,285]),([w15,w8,w3,w14,w183,w190,w208],[0,3,10,30,24,14,17,27,40,1,15,16,80,35,12,2,7,49,116,117,124,154,153]),([w136,w8,w3,w14,w183,w315],[1,2,4,15,7,11,5,13,40,10,24,30,14,3,48,17,118,138,152]),([w0,w252,w8,w3,w14,w12,w183],[2,5,35,4,12,6,18,16,25,27,29,33,1,3,45,7,138,127,202,149,262,118,139,163,359]),([w0,w8,w3,w344,w10,w14,w183,w190],[1,8,17,40,14,27,9,50,18,24,2,3,43,54,49,25,171,116,121]),([w0,w8,w3,w14,w281,w190],[1,2,12,17,8,24,5,14,10,40,27,50,35,19,52,48,49,118,116,120]),([w554,w141,w8,w3,w14,w183],[2,5,29,6,60,38,1,80,30,40,16,27,9,13,3,35,41,124,138,116,139,86,102])]
noncomputable def s18_G7x57 : List StP :=[([w195,w0,w8,w3,w14,w119,w183],[0,3,30,5,9,7,10,15,27,19,18,25,12,13,2,66,17,14,124,149,139,141,257]),([w186,w146,w0,w8,w3,w14,w183],[0,2,4,12,27,1,25,18,13,33,16,14,35,5,255,211,92,116,149,119]),([w24,w118,w0,w8,w14,w183],[2,35,5,6,30,12,7,56,11,9,10,13,33,15,3,4,124,149,138,136,118,165,293]),([w24,w304,w0,w8,w3,w14,w183,w185],[0,54,12,10,21,15,23,33,40,2,3,34,4,19,46,7,30,154,296,122,116,119,233]),([w555,w0,w8,w3,w14,w183],[2,3,4,5,6,30,7,15,9,16,18,33,13,27,124,139,125]),([w445,w0,w8,w3,w14,w119,w183,w185],[80,29,10,21,15,7,18,40,9,2,3,35,4,5,44,46,27,233,154,116,221,163]),([w249,w9,w0,w8,w3,w14,w183,w190],[0,3,10,30,17,14,40,27,9,21,8,23,1,2,4,5,12,49,38,320,116,119,124]),([w249,w15,w0,w8,w3,w14,w183,w190],[0,1,10,3,17,14,40,27,65,39,2,80,4,5,12,30,49,322,116,252,119]),([w9,w0,w8,w3,w14,w183,w281],[54,12,51,27,5,10,30,15,16,23,24,19,1,2,17,38,119,116,159,286,118,145,149]),([w125,w8,w3,w14,w16,w12,w183],[0,2,5,6,1,30,12,10,27,16,25,50,33,8,3,4,42,59,7,149,127,179,138,233]),([w15,w0,w8,w3,w14,w183,w281],[0,54,27,12,24,5,1,10,16,35,19,39,2,17,30,119,116,161,121,118,145,149]),([w15,w0,w8,w3,w14,w183,w507],[0,4,5,6,12,24,27,1,10,35,16,14,39,2,3,54,30,25,116,138,287,118,149,98,285]),([w0,w8,w556,w3,w14,w183],[2,3,5,54,8,40,9,10,7,15,11,17,33,13,14,119,118,139]),([w0,w8,w3,w557,w14,w183,w190],[2,35,30,3,17,10,40,14,27,11,65,15,80,4,5,49,116,118,171,117,119]),([w0,w8,w3,w138,w14,w183,w190],[2,35,30,3,17,10,40,14,27,24,11,15,80,4,5,171,117,146,116,145,154]),([w0,w8,w3,w14,w119,w183,w496],[1,3,15,17,29,24,10,7,18,6,27,80,30,4,5,44,50,129,138,86,233]),([w0,w8,w3,w14,w558,w315],[1,2,5,29,8,23,17,13,11,40,24,7,21,16,15,3,48,118,138,87]),([w0,w8,w3,w14,w221,w315],[0,1,2,5,7,15,14,13,17,11,40,10,24,27,3,48,118,116,147,327,139,87]),([w0,w8,w3,w46,w12,w183],[0,4,5,10,30,6,23,12,16,15,18,27,25,59,3,45,60,138,124,149,127,154])]
noncomputable def s18_G7x58 : List StP :=[([w201,w0,w8,w3,w25,w14,w183],[1,2,8,9,5,18,14,27,25,19,15,11,3,28,4,17,116,129,275,121]),([w437,w24,w0,w8,w3,w14,w183],[1,10,11,5,12,7,8,14,25,15,33,3,29,19,62,149,129,116,118,119,141,249]),([w47,w0,w8,w3,w14,w183,w281],[1,12,24,15,5,54,10,23,19,18,30,2,17,7,58,149,118,121,286,145]),([w47,w0,w8,w3,w14,w183,w507],[1,15,5,12,24,10,6,4,23,19,18,30,2,3,32,29,54,25,149,138,287,98]),([w80,w0,w8,w3,w14,w183,w190],[3,35,30,10,17,14,24,40,27,21,16,23,9,33,15,2,4,5,49,116,188,117,153,190,119,138,149]),([w63,w0,w8,w3,w14,w183,w190],[3,30,16,17,23,13,40,27,15,9,12,1,2,5,29,49,64,116,124,117,138,145,153,102,171,188,261]),([w304,w0,w8,w3,w14,w12,w183,w185],[0,4,12,10,21,15,33,27,40,2,3,45,19,46,54,30,118,154,127,202,233,178]),([w209,w0,w8,w3,w14,w183,w190],[0,3,30,17,14,24,27,40,15,12,1,2,29,19,49,116,117,188,118,138,145,102,171]),([w0,w8,w22,w3,w14,w183,w190],[1,3,8,17,14,24,40,27,9,33,15,2,4,5,49,116,188,117,121,216,118,138,149]),([w0,w8,w559,w3,w14,w183,w190],[1,3,8,10,17,12,14,40,27,24,21,16,23,15,2,29,19,49,116,153,188,145,117,171]),([w0,w8,w3,w14,w260,w183,w256],[1,3,8,29,19,9,16,6,14,11,12,13,2,4,47,17,158,116,121,138,118]),([w0,w8,w3,w14,w442,w183],[1,2,3,4,5,7,15,11,12,25,10,17,19,65,27,139,127,118,119]),([w0,w8,w3,w14,w287,w183,w185],[2,80,27,10,33,21,15,40,11,9,1,4,46,17,154,118,202,372,233,119]),([w0,w8,w3,w14,w183,w443],[1,2,4,9,51,7,15,5,16,21,12,30,14,11,19,118,138,116,86]),([w0,w8,w3,w14,w183,w306],[1,2,9,33,5,6,8,10,4,23,11,13,15,27,29,19,116,118,120,86,138]),([w0,w8,w3,w14,w500,w190],[1,2,3,17,15,14,5,18,40,27,13,16,19,65,33,30,4,49,118,116,120]),([w0,w22,w3,w14,w183,w190],[0,1,2,3,38,17,18,40,14,24,27,16,43,33,15,4,5,49,116,120,188,216,121,259])]
noncomputable def s18_G7x59 : List StP :=[([w201,w95,w8,w3,w14,w185],[0,1,2,3,46,28,53,19,18,33,30,40,27,65,10,4,9,76,116,274,141,270]),([w560,w0,w8,w3,w14,w183],[2,35,9,7,14,33,5,30,16,18,25,15,19,13,27,17,124,116,141,119,138]),([w120,w8,w3,w14,w12,w183,w185],[2,53,10,12,30,15,4,76,11,33,29,8,1,3,31,5,45,54,27,149,118,127,155,154,115,148]),([w24,w0,w8,w25,w14,w183],[0,1,2,5,6,15,54,12,11,9,7,33,18,8,14,3,34,4,121,122,129,92,116,302]),([w0,w8,w3,w14,w318,w183],[0,1,2,3,4,19,8,27,25,11,12,6,54,16,15,9,158,138,118,88,370]),([w0,w8,w3,w14,w183,w561],[1,2,3,8,19,21,18,12,29,23,16,24,15,4,5,138,116,118]),([w0,w8,w3,w73,w183,w190],[1,2,3,14,8,17,29,18,40,12,27,24,10,81,5,49,116,129,117,149,121]),([w0,w8,w14,w562,w183,w256],[1,3,4,15,68,24,19,16,12,6,11,54,30,2,5,47,118,138,158])]
noncomputable def s18_G7x60 : List StP :=[([w186,w0,w8,w3,w14,w12,w190],[0,1,8,2,18,17,25,12,27,40,10,33,4,13,14,68,149,138,118,115,116,171]),([w120,w24,w0,w8,w14,w183,w315],[2,5,30,12,40,16,13,54,24,14,10,33,50,8,1,3,4,17,55,7,149,118,284,145]),([w563,w0,w8,w3,w14,w183],[1,2,3,19,21,15,4,9,7,16,18,12,30,13,29,139,118,158]),([w9,w0,w8,w3,w14,w183,w564],[3,4,23,17,10,13,30,21,8,16,15,9,29,6,1,2,5,38,138,116,124,86,153]),([w9,w0,w8,w3,w14,w183,w432],[3,54,27,40,13,10,30,15,16,23,9,1,2,5,38,119,116,124,323,145]),([w15,w0,w8,w3,w14,w183,w564],[3,4,27,17,24,1,10,6,16,80,14,35,39,2,5,30,124,116,129,138,350,153,98,102,177]),([w15,w0,w8,w3,w14,w183,w432],[3,54,27,40,24,1,10,16,80,35,39,2,5,30,119,129,116,145,102]),([w0,w357,w8,w3,w14,w12,w183],[0,2,21,35,4,12,25,10,30,16,27,40,50,33,1,3,45,7,282,202,149,138,115,255,119,233]),([w0,w565,w8,w3,w14,w183],[1,2,5,54,27,12,24,15,16,17,18,40,30,116,145,118]),([w0,w8,w215,w14,w183,w507],[0,1,2,8,48,45,12,24,10,21,23,3,9,11,40,15,27,54,25,118,153,116]),([w0,w8,w3,w14,w140,w183,w368],[0,1,2,3,8,5,18,12,6,4,16,24,29,25,14,149,116,145,120,287,241]),([w0,w8,w3,w14,w16,w119,w183,w315],[5,13,40,10,30,24,7,18,27,8,1,2,3,29,48,66,42,17,23,152,118,149,116,124,129,138])]
noncomputable def s18_G7x61 : List StP :=[([w380,w0,w8,w3,w14,w432],[2,3,5,54,27,40,15,9,16,17,18,7,19,13,1,20,124,116,119,121,87]),([w566,w0,w8,w3,w14,w183],[2,3,4,30,15,7,5,16,24,18,14,9,19,33,25,17,124,139,256,257]),([w550,w0,w8,w3,w14,w183],[2,3,29,15,23,5,9,16,7,18,25,19,12,13,1,20,17,124,139,141,88]),([w567,w0,w8,w3,w14,w183],[2,3,54,8,27,5,9,16,15,17,7,18,19,33,13,21,119,118,139]),([w195,w5,w8,w3,w14,w183],[0,3,7,1,5,2,30,15,14,24,11,19,12,35,9,38,25,27,10,17,116,141,124,139]),([w195,w15,w8,w3,w14,w183],[0,3,7,14,24,1,5,10,30,15,16,12,35,19,25,27,2,17,124,141,208]),([w195,w0,w8,w3,w14,w190],[0,2,3,17,30,5,14,9,10,40,27,15,12,11,19,25,20,52,49,116,124,280,86]),([w568,w0,w8,w3,w14,w73,w183],[1,2,5,6,8,9,18,29,33,11,35,10,3,54,149,129,127,116]),([w47,w24,w0,w8,w14,w183,w315],[1,15,5,10,12,40,13,54,24,23,18,19,33,30,2,3,4,17,7,58,149,118,284,145]),([w24,w0,w8,w3,w14,w183,w569],[0,2,19,21,30,54,12,15,7,11,33,16,18,14,1,3,34,4,5,10,163,118,138,119]),([w24,w8,w3,w14,w16,w183,w185],[0,2,53,30,15,12,7,11,10,76,60,33,16,8,3,34,5,46,54,27,149,118,145,122,139,163,233,88]),([w570,w0,w8,w3,w14,w183],[2,35,5,6,9,7,33,30,14,16,18,13,15,27,124,141,116,149,119]),([w5,w8,w3,w14,w12,w183,w185],[0,1,53,2,15,4,12,18,27,35,40,29,33,64,3,5,45,46,54,10,38,127,309,196,163,202,155,116,149,273]),([w147,w0,w8,w3,w14,w12,w183],[2,5,1,29,12,10,6,27,35,33,11,19,25,3,45,7,30,129,138,127,262,341,118,119,202]),([w382,w0,w8,w3,w14,w12,w183],[0,2,19,21,1,4,12,18,16,35,27,29,33,3,45,54,30,138,118,202,139,149,116,163,87,127]),([w15,w8,w3,w14,w12,w183,w185],[0,10,53,4,12,16,15,1,27,40,35,33,2,3,5,45,54,30,127,315,154,119,124,145,149,155,184,206,317]),([w571,w0,w8,w3,w14,w183],[1,2,80,5,14,8,40,27,18,33,16,25,9,13,124,145,141,243,138]),([w0,w8,w3,w14,w237,w183],[0,1,2,80,4,21,15,27,11,33,25,40,10,9,54,154,118,178,370,371,138,87]),([w0,w8,w3,w14,w345,w183,w185],[0,2,4,33,21,15,27,11,10,54,40,1,3,5,46,154,118,178,202,86,233]),([w0,w8,w3,w14,w12,w183,w212],[2,30,4,12,10,15,27,11,33,3,5,45,54,149,118,127,154,116]),([w0,w8,w3,w14,w12,w183,w208],[0,2,17,30,12,10,15,27,40,11,33,1,3,4,5,59,7,149,118,138,202,87,117,127,245,233])]
noncomputable def s18_G7x62 : List StP :=[([w335,w0,w8,w3,w14,w12,w183],[0,2,1,21,4,12,10,15,27,25,33,40,11,3,35,5,45,7,118,178,202,255,138,154,233]),([w479,w0,w8,w3,w14,w119,w183],[3,35,17,29,10,24,15,27,18,25,33,13,7,8,2,4,5,44,138,118,130,129]),([w437,w0,w8,w572,w3,w14,w183],[1,29,10,11,23,5,15,9,25,33,30,27,3,17,149,116,129,138]),([w186,w5,w0,w8,w3,w14,w12,w183],[0,1,2,4,12,25,18,35,27,29,5,45,10,30,38,13,14,11,138,118,149,262,139,142]),([w186,w15,w0,w8,w3,w14,w12,w183],[0,1,10,4,12,27,25,35,16,39,2,5,45,30,13,14,138,118,149,206,142,177,255]),([w24,w63,w0,w8,w3,w14,w183],[5,30,21,16,12,7,15,23,19,33,1,2,3,34,29,64,138,124,261,149,127,116,118,139,88,165]),([w24,w304,w0,w8,w3,w14,w183],[0,19,21,30,10,54,12,15,23,33,7,1,2,3,34,4,38,138,122,118,145,139,147,149,165]),([w24,w147,w0,w8,w3,w14,w183],[2,5,6,1,12,7,10,11,35,33,19,23,3,34,29,54,55,30,163,129,122,297,298,118,127]),([w24,w382,w0,w8,w3,w14,w183],[0,2,19,21,1,54,12,16,35,50,7,14,33,18,3,34,4,30,163,122,118,119,139,138,149,92]),([w573,w141,w8,w3,w14,w183],[2,5,6,29,60,38,35,9,8,16,13,15,1,3,36,124,138,116,139]),([w0,w506,w3,w14,w183,w469],[0,1,3,8,47,6,44,10,11,12,23,2,24,50,15,27,4,5,116,153]),([w0,w8,w3,w14,w73,w574,w183],[1,2,5,8,6,18,9,29,33,25,10,81,3,4,149,129,122,116]),([w0,w8,w3,w14,w253,w183,w315],[1,2,8,4,5,18,13,40,24,14,16,29,3,48,54,17,145,116,121,138,118]),([w0,w8,w3,w14,w183,w415],[1,2,80,8,17,24,14,10,40,27,11,12,15,4,5,49,116,118,117,120]),([w141,w8,w3,w14,w183,w315],[1,2,29,15,60,11,5,13,40,7,24,30,38,16,3,48,17,118,138,116])]
noncomputable def s18_D7 : BTree StP :=(BN (BN (BN (BN (BN (BN (BL s18_G7x0) (BL s18_G7x1)) (BN (BL s18_G7x2) (BL s18_G7x3))) (BN (BN (BL s18_G7x4) (BL s18_G7x5)) (BN (BL s18_G7x6) (BL s18_G7x7)))) (BN (BN (BN (BL s18_G7x8) (BL s18_G7x9)) (BN (BL s18_G7x10) (BL s18_G7x11))) (BN (BN (BL s18_G7x12) (BL s18_G7x13)) (BN (BL s18_G7x14) (BL s18_G7x15))))) (BN (BN (BN (BN (BL s18_G7x16) (BL s18_G7x17)) (BN (BL s18_G7x18) (BL s18_G7x19))) (BN (BN (BL s18_G7x20) (BL s18_G7x21)) (BN (BL s18_G7x22) (BL s18_G7x23)))) (BN (BN (BL s18_G7x24) (BN (BL s18_G7x25) (BL s18_G7x26))) (BN (BN (BL s18_G7x27) (BL s18_G7x28)) (BN (BL s18_G7x29) (BL s18_G7x30)))))) (BN (BN (BN (BN (BN (BL s18_G7x31) (BL s18_G7x32)) (BN (BL s18_G7x33) (BL s18_G7x34))) (BN (BN (BL s18_G7x35) (BL s18_G7x36)) (BN (BL s18_G7x37) (BL s18_G7x38)))) (BN (BN (BN (BL s18_G7x39) (BL s18_G7x40)) (BN (BL s18_G7x41) (BL s18_G7x42))) (BN (BN (BL s18_G7x43) (BL s18_G7x44)) (BN (BL s18_G7x45) (BL s18_G7x46))))) (BN (BN (BN (BN (BL s18_G7x47) (BL s18_G7x48)) (BN (BL s18_G7x49) (BL s18_G7x50))) (BN (BN (BL s18_G7x51) (BL s18_G7x52)) (BN (BL s18_G7x53) (BL s18_G7x54)))) (BN (BN (BN (BL s18_G7x55) (BL s18_G7x56)) (BN (BL s18_G7x57) (BL s18_G7x58))) (BN (BN (BL s18_G7x59) (BL s18_G7x60)) (BN (BL s18_G7x61) (BL s18_G7x62)))))))
set_option maxHeartbeats 0 in theorem s18_C7x0 : K true s18_T s18_t 6 s18_D6 s18_G7x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x1 : K true s18_T s18_t 6 s18_D6 s18_G7x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x2 : K true s18_T s18_t 6 s18_D6 s18_G7x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x3 : K true s18_T s18_t 6 s18_D6 s18_G7x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x4 : K true s18_T s18_t 6 s18_D6 s18_G7x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x5 : K true s18_T s18_t 6 s18_D6 s18_G7x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x6 : K true s18_T s18_t 6 s18_D6 s18_G7x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x7 : K true s18_T s18_t 6 s18_D6 s18_G7x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x8 : K true s18_T s18_t 6 s18_D6 s18_G7x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x9 : K true s18_T s18_t 6 s18_D6 s18_G7x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x10 : K true s18_T s18_t 6 s18_D6 s18_G7x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x11 : K true s18_T s18_t 6 s18_D6 s18_G7x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x12 : K true s18_T s18_t 6 s18_D6 s18_G7x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x13 : K true s18_T s18_t 6 s18_D6 s18_G7x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x14 : K true s18_T s18_t 6 s18_D6 s18_G7x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x15 : K true s18_T s18_t 6 s18_D6 s18_G7x15 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x16 : K true s18_T s18_t 6 s18_D6 s18_G7x16 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x17 : K true s18_T s18_t 6 s18_D6 s18_G7x17 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x18 : K true s18_T s18_t 6 s18_D6 s18_G7x18 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x19 : K true s18_T s18_t 6 s18_D6 s18_G7x19 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x20 : K true s18_T s18_t 6 s18_D6 s18_G7x20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x21 : K true s18_T s18_t 6 s18_D6 s18_G7x21 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x22 : K true s18_T s18_t 6 s18_D6 s18_G7x22 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x23 : K true s18_T s18_t 6 s18_D6 s18_G7x23 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x24 : K true s18_T s18_t 6 s18_D6 s18_G7x24 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x25 : K true s18_T s18_t 6 s18_D6 s18_G7x25 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x26 : K true s18_T s18_t 6 s18_D6 s18_G7x26 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x27 : K true s18_T s18_t 6 s18_D6 s18_G7x27 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x28 : K true s18_T s18_t 6 s18_D6 s18_G7x28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x29 : K true s18_T s18_t 6 s18_D6 s18_G7x29 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x30 : K true s18_T s18_t 6 s18_D6 s18_G7x30 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x31 : K true s18_T s18_t 6 s18_D6 s18_G7x31 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x32 : K true s18_T s18_t 6 s18_D6 s18_G7x32 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x33 : K true s18_T s18_t 6 s18_D6 s18_G7x33 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x34 : K true s18_T s18_t 6 s18_D6 s18_G7x34 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x35 : K true s18_T s18_t 6 s18_D6 s18_G7x35 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x36 : K true s18_T s18_t 6 s18_D6 s18_G7x36 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x37 : K true s18_T s18_t 6 s18_D6 s18_G7x37 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x38 : K true s18_T s18_t 6 s18_D6 s18_G7x38 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x39 : K true s18_T s18_t 6 s18_D6 s18_G7x39 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x40 : K true s18_T s18_t 6 s18_D6 s18_G7x40 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x41 : K true s18_T s18_t 6 s18_D6 s18_G7x41 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x42 : K true s18_T s18_t 6 s18_D6 s18_G7x42 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x43 : K true s18_T s18_t 6 s18_D6 s18_G7x43 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x44 : K true s18_T s18_t 6 s18_D6 s18_G7x44 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x45 : K true s18_T s18_t 6 s18_D6 s18_G7x45 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x46 : K true s18_T s18_t 6 s18_D6 s18_G7x46 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x47 : K true s18_T s18_t 6 s18_D6 s18_G7x47 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x48 : K true s18_T s18_t 6 s18_D6 s18_G7x48 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x49 : K true s18_T s18_t 6 s18_D6 s18_G7x49 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x50 : K true s18_T s18_t 6 s18_D6 s18_G7x50 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x51 : K true s18_T s18_t 6 s18_D6 s18_G7x51 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x52 : K true s18_T s18_t 6 s18_D6 s18_G7x52 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x53 : K true s18_T s18_t 6 s18_D6 s18_G7x53 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x54 : K true s18_T s18_t 6 s18_D6 s18_G7x54 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x55 : K true s18_T s18_t 6 s18_D6 s18_G7x55 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x56 : K true s18_T s18_t 6 s18_D6 s18_G7x56 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x57 : K true s18_T s18_t 6 s18_D6 s18_G7x57 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x58 : K true s18_T s18_t 6 s18_D6 s18_G7x58 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x59 : K true s18_T s18_t 6 s18_D6 s18_G7x59 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x60 : K true s18_T s18_t 6 s18_D6 s18_G7x60 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x61 : K true s18_T s18_t 6 s18_D6 s18_G7x61 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C7x62 : K true s18_T s18_t 6 s18_D6 s18_G7x62 = true := by decide +kernel
theorem s18_I7 : LevelNT true s18_T 7 s18_D7 := (LN (LN (LN (LN (LN (LN (LL s18_B s18_W s18_I6 s18_C7x0) (LL s18_B s18_W s18_I6 s18_C7x1)) (LN (LL s18_B s18_W s18_I6 s18_C7x2) (LL s18_B s18_W s18_I6 s18_C7x3))) (LN (LN (LL s18_B s18_W s18_I6 s18_C7x4) (LL s18_B s18_W s18_I6 s18_C7x5)) (LN (LL s18_B s18_W s18_I6 s18_C7x6) (LL s18_B s18_W s18_I6 s18_C7x7)))) (LN (LN (LN (LL s18_B s18_W s18_I6 s18_C7x8) (LL s18_B s18_W s18_I6 s18_C7x9)) (LN (LL s18_B s18_W s18_I6 s18_C7x10) (LL s18_B s18_W s18_I6 s18_C7x11))) (LN (LN (LL s18_B s18_W s18_I6 s18_C7x12) (LL s18_B s18_W s18_I6 s18_C7x13)) (LN (LL s18_B s18_W s18_I6 s18_C7x14) (LL s18_B s18_W s18_I6 s18_C7x15))))) (LN (LN (LN (LN (LL s18_B s18_W s18_I6 s18_C7x16) (LL s18_B s18_W s18_I6 s18_C7x17)) (LN (LL s18_B s18_W s18_I6 s18_C7x18) (LL s18_B s18_W s18_I6 s18_C7x19))) (LN (LN (LL s18_B s18_W s18_I6 s18_C7x20) (LL s18_B s18_W s18_I6 s18_C7x21)) (LN (LL s18_B s18_W s18_I6 s18_C7x22) (LL s18_B s18_W s18_I6 s18_C7x23)))) (LN (LN (LL s18_B s18_W s18_I6 s18_C7x24) (LN (LL s18_B s18_W s18_I6 s18_C7x25) (LL s18_B s18_W s18_I6 s18_C7x26))) (LN (LN (LL s18_B s18_W s18_I6 s18_C7x27) (LL s18_B s18_W s18_I6 s18_C7x28)) (LN (LL s18_B s18_W s18_I6 s18_C7x29) (LL s18_B s18_W s18_I6 s18_C7x30)))))) (LN (LN (LN (LN (LN (LL s18_B s18_W s18_I6 s18_C7x31) (LL s18_B s18_W s18_I6 s18_C7x32)) (LN (LL s18_B s18_W s18_I6 s18_C7x33) (LL s18_B s18_W s18_I6 s18_C7x34))) (LN (LN (LL s18_B s18_W s18_I6 s18_C7x35) (LL s18_B s18_W s18_I6 s18_C7x36)) (LN (LL s18_B s18_W s18_I6 s18_C7x37) (LL s18_B s18_W s18_I6 s18_C7x38)))) (LN (LN (LN (LL s18_B s18_W s18_I6 s18_C7x39) (LL s18_B s18_W s18_I6 s18_C7x40)) (LN (LL s18_B s18_W s18_I6 s18_C7x41) (LL s18_B s18_W s18_I6 s18_C7x42))) (LN (LN (LL s18_B s18_W s18_I6 s18_C7x43) (LL s18_B s18_W s18_I6 s18_C7x44)) (LN (LL s18_B s18_W s18_I6 s18_C7x45) (LL s18_B s18_W s18_I6 s18_C7x46))))) (LN (LN (LN (LN (LL s18_B s18_W s18_I6 s18_C7x47) (LL s18_B s18_W s18_I6 s18_C7x48)) (LN (LL s18_B s18_W s18_I6 s18_C7x49) (LL s18_B s18_W s18_I6 s18_C7x50))) (LN (LN (LL s18_B s18_W s18_I6 s18_C7x51) (LL s18_B s18_W s18_I6 s18_C7x52)) (LN (LL s18_B s18_W s18_I6 s18_C7x53) (LL s18_B s18_W s18_I6 s18_C7x54)))) (LN (LN (LN (LL s18_B s18_W s18_I6 s18_C7x55) (LL s18_B s18_W s18_I6 s18_C7x56)) (LN (LL s18_B s18_W s18_I6 s18_C7x57) (LL s18_B s18_W s18_I6 s18_C7x58))) (LN (LN (LL s18_B s18_W s18_I6 s18_C7x59) (LL s18_B s18_W s18_I6 s18_C7x60)) (LN (LL s18_B s18_W s18_I6 s18_C7x61) (LL s18_B s18_W s18_I6 s18_C7x62)))))))
noncomputable def s18_G8x0 : List StP :=[([w240,w29,w0,w8,w3,w14,w183],[0,1,2,29,17,13,8,6,7,50,16,24,25,15,27,3,26,4,32,5,10,118,132,130,98,116,114]),([w437,w0,w8,w3,w14,w119,w183],[0,1,3,8,5,9,29,10,27,18,12,25,15,7,13,44,19,16,14,129,114,98,138,141,137]),([w29,w0,w8,w3,w133,w14,w183],[0,5,2,29,3,35,17,16,33,7,6,24,8,50,15,27,1,4,32,9,41,10,138,86,146,102,192,116,118]),([w136,w8,w3,w14,w183],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,86,88,209])]
noncomputable def s18_G8x1 : List StP :=[([w316,w0,w8,w3,w14,w183,w315],[0,1,2,15,54,11,5,13,40,7,10,24,30,4,48,12,17,145,118,92,116,138,87,88]),([w80,w0,w8,w3,w133,w14,w183],[0,4,5,6,7,3,35,10,8,24,14,17,16,33,15,2,9,41,30,119,138,116,139,86,92,146]),([w0,w8,w18,w14,w183],[0,1,2,3,4,5,21,30,23,63,16,9,45,19,12,13,15,86,88,92,232])]
noncomputable def s18_G8x2 : List StP :=[([w380,w24,w0,w8,w3,w14,w183],[0,2,5,15,12,7,11,14,17,33,10,19,1,3,34,4,20,21,119,122,118,91,123,88,115]),([w240,w13,w0,w8,w3,w14,w183],[0,2,1,7,17,13,10,6,35,50,27,24,15,25,16,23,3,26,4,31,5,30,118,116,133,88,130]),([w201,w9,w0,w8,w3,w14,w183],[0,3,5,14,10,12,30,15,16,23,24,27,19,25,1,2,28,4,17,38,124,141,96,119,138,88,142]),([w201,w5,w0,w8,w3,w14,w183],[0,3,1,2,5,14,9,18,27,19,12,25,35,13,11,28,4,10,17,30,38,116,129,86,88,121,102,142]),([w201,w15,w0,w8,w3,w14,w183],[0,3,1,10,5,14,27,24,12,16,35,19,25,39,2,28,4,17,30,124,141,104,119,88,142]),([w201,w0,w8,w7,w3,w14,w183],[3,2,30,5,12,14,15,27,18,19,24,25,11,1,39,28,4,10,17,116,141,135,138,98,134]),([w419,w0,w8,w3,w14,w183,w256],[1,3,15,4,24,19,16,6,12,11,30,54,29,47,10,17,118,158,98,116,170,86,88]),([w9,w0,w8,w72,w3,w14,w183],[0,5,3,54,10,30,21,9,23,40,8,16,15,7,13,1,2,4,45,12,38,119,126,124,183,118,87,98]),([w5,w0,w8,w72,w3,w14,w183],[0,5,1,2,3,54,40,9,18,7,19,17,35,13,14,11,4,45,10,12,30,38,129,126,121,88,195,116,118,102]),([w15,w0,w8,w72,w3,w14,w183],[0,5,6,1,10,3,54,7,24,40,16,35,9,14,39,2,4,45,12,30,119,129,86,205,118,87]),([w0,w350,w8,w3,w14,w183],[0,2,3,5,6,7,14,9,16,30,18,12,8,13,27,1,102,88,113,141,87,92,98]),([w0,w8,w452,w3,w14,w183],[0,1,3,5,6,29,23,8,9,10,18,12,13,15,2,98,88,114,141,138,87,92,102]),([w0,w8,w7,w72,w3,w14,w183],[5,6,2,30,3,54,7,18,13,8,40,15,9,14,11,1,39,4,45,10,12,126,134,135,218,116,118,98]),([w0,w8,w130,w3,w14,w119,w183],[0,1,5,8,6,3,29,10,7,18,19,13,15,27,2,9,44,54,129,138,98,126,92,220])]
noncomputable def s18_G8x3 : List StP :=[([w240,w120,w0,w8,w3,w14,w183],[0,2,4,30,17,18,13,14,24,6,8,16,29,25,1,3,26,31,5,7,119,130,89,131,116,87]),([w240,w90,w0,w8,w3,w14,w183],[0,2,1,4,17,18,13,6,14,15,35,16,24,29,25,3,26,5,42,7,30,118,119,130,87]),([w201,w0,w8,w3,w133,w14,w183],[0,2,3,35,5,10,14,27,8,25,33,11,24,15,19,1,28,4,9,41,17,116,146,141,142,138,147,92]),([w186,w0,w8,w3,w14,w183],[0,1,2,4,12,24,27,8,25,10,11,15,14,5,116,115,92,142,86,118,98,102]),([w249,w0,w8,w3,w14,w183],[0,1,2,4,5,6,23,3,10,30,9,11,15,29,12,92,153,95,138,86,87,98,102]),([w0,w374,w8,w3,w14,w183],[0,2,3,4,17,40,35,10,14,13,7,11,8,33,25,24,1,102,87,111,130,88,98]),([w0,w397,w8,w3,w14,w183],[0,2,3,4,5,6,7,9,16,30,18,33,13,23,1,102,88,92,125,136,212,116,98]),([w0,w8,w3,w133,w14,w183],[0,2,4,5,6,10,3,35,14,7,24,17,8,11,33,15,1,9,41,86,92,111,88])]
noncomputable def s18_G8x4 : List StP :=[([w24,w0,w8,w3,w14,w183,w190],[0,1,2,15,11,12,17,14,40,10,30,33,23,3,5,54,49,56,27,120,118,153,88,122,91,117,116,92]),([w139,w0,w8,w14,w183],[1,2,3,4,5,6,7,15,9,10,11,12,30,13,14,86,87,88]),([w0,w162,w8,w3,w14,w183],[0,2,3,4,5,6,35,9,10,14,7,19,11,33,51,1,86,102,87,116,139,85,88]),([w0,w141,w8,w3,w14,w183],[0,2,3,5,6,29,23,9,16,18,12,13,1,86,102,88,116,139,85,87,92]),([w0,w8,w200,w3,w14,w183],[0,1,4,9,19,21,8,51,23,50,29,18,15,2,98,87,112,130,88,102]),([w0,w8,w85,w3,w14,w183],[0,1,3,4,5,6,7,8,9,10,13,15,27,2,98,88,92,125,137,215,102]),([w0,w8,w3,w14,w140,w183],[0,1,2,3,5,8,6,18,12,4,25,16,24,29,54,87,127,102,241,98,144]),([w141,w8,w3,w14,w183],[0,1,2,3,5,6,29,60,8,9,38,16,12,13,15,88,86,98,102,251])]
noncomputable def s18_G8x5 : List StP :=[([w240,w47,w0,w8,w3,w14,w183],[0,1,4,10,17,13,8,23,18,24,15,6,25,2,3,26,32,5,29,121,130,90,131,87,114]),([w240,w0,w27,w8,w3,w14,w183],[0,1,8,17,13,2,4,23,6,50,16,24,25,15,3,26,5,44,29,10,118,121,130,87]),([w187,w0,w8,w3,w14,w183,w185],[0,2,3,4,9,10,21,15,40,11,54,29,12,13,46,17,7,30,154,118,102,86,170,106]),([w80,w0,w8,w3,w14,w183],[0,3,35,4,5,6,7,30,9,10,16,33,14,51,15,2,86,98,119,138,190,88]),([w63,w0,w8,w3,w14,w183],[0,3,5,29,23,30,21,9,16,15,19,12,13,1,2,64,86,98,124,138,193,87,88,92]),([w304,w0,w8,w3,w14,w183],[0,3,4,19,21,30,23,9,10,15,29,12,13,1,2,38,86,98,96,138,87,88,92]),([w121,w0,w8,w3,w14,w183],[0,2,3,4,5,6,7,9,1,18,33,14,51,11,35,10,64,86,102,116,139,121,92,85,87,88]),([w147,w0,w8,w3,w14,w183],[0,2,3,5,29,23,6,9,10,1,19,11,35,12,13,30,86,102,116,139,129,85,87,92]),([w382,w0,w8,w3,w14,w183],[0,2,3,4,19,21,1,9,7,16,14,18,35,12,13,30,86,102,100,87,88,92]),([w0,w8,w22,w3,w14,w183],[0,1,3,4,5,8,21,23,9,29,19,33,51,15,2,86,98,87,216,88]),([w0,w8,w106,w3,w14,w183],[0,1,3,5,6,29,23,8,9,10,12,13,15,2,86,98,88,138,217,87,92]),([w0,w8,w3,w14,w575,w183],[0,2,5,6,3,35,4,7,16,30,18,12,25,24,23,15,1,9,54,92,116,127,138,139,85,98,102]),([w0,w8,w3,w14,w183,w569],[0,3,4,27,2,19,21,12,30,15,18,16,24,54,1,5,10,86,118,98,138,139,87,88,92]),([w0,w22,w3,w14,w183],[0,1,2,3,4,23,5,21,38,43,10,11,33,51,15,87,86,102,98,216])]
noncomputable def s18_G8x6 : List StP :=[([w240,w9,w0,w8,w3,w14,w183],[0,4,23,10,30,17,13,15,21,16,51,8,24,29,6,25,1,2,3,26,5,38,119,130,96,118,124,87,98]),([w240,w5,w0,w8,w3,w14,w183],[0,4,1,2,17,13,7,18,35,6,29,24,25,14,11,3,26,5,10,30,38,116,121,87,130,118,129,85]),([w240,w15,w0,w8,w3,w14,w183],[0,4,7,17,13,1,10,6,24,35,16,25,14,39,2,3,26,5,30,119,130,104,118,124,87]),([w240,w0,w8,w7,w3,w14,w183],[0,4,7,17,13,2,30,6,24,18,8,15,25,14,11,1,39,3,26,5,10,116,130,134,98,135]),([w78,w9,w0,w8,w3,w14,w183],[0,5,21,10,30,3,4,15,16,9,27,19,13,1,2,34,54,12,38,138,124,88,174,86,118]),([w78,w5,w0,w8,w3,w14,w183],[0,5,6,1,2,3,4,9,27,29,19,18,35,13,11,34,54,10,12,30,38,129,125,121,138,175,116,118,87,88,102,127]),([w78,w15,w0,w8,w3,w14,w183],[0,5,6,1,10,3,4,27,24,16,35,9,39,2,34,54,12,30,124,125,119,138,176,118,87,88,127,177]),([w78,w0,w8,w7,w3,w14,w183],[5,6,2,30,3,4,15,27,13,18,9,11,1,39,34,54,10,12,138,125,135,98,116,139]),([w137,w0,w8,w3,w14,w119,w183],[0,1,5,6,30,3,29,10,7,18,13,15,27,4,9,44,50,129,138,125,98,181,87]),([w0,w8,w215,w3,w14,w183,w190],[0,1,2,8,17,18,40,14,27,3,9,16,15,54,12,49,25,153,120,116,117,119,121,92]),([w0,w8,w3,w576,w14,w183],[0,2,35,4,5,23,3,10,17,40,11,8,29,33,15,65,1,9,41,86,92,111,88]),([w0,w8,w3,w138,w14,w183],[0,2,35,4,5,6,30,3,10,14,24,11,27,15,9,86,92,146,222]),([w0,w8,w3,w14,w16,w119,w183],[0,3,5,6,9,10,30,7,18,27,12,8,13,1,2,29,42,23,66,86,149,124,129,244,116,138,136,137,98,102])]
noncomputable def s18_G8x7 : List StP :=[([w95,w0,w8,w3,w14,w119,w183],[0,5,6,1,3,29,10,7,30,24,18,33,27,2,35,4,9,44,36,86,137,198,144,98,116,129,138]),([w95,w8,w3,w14,w183,w185],[0,2,4,14,1,53,3,15,10,40,24,30,11,29,33,5,9,36,46,102,145,86,101,155]),([w0,w8,w3,w534,w14,w183,w185],[0,2,3,4,21,15,9,10,33,18,40,29,54,16,13,1,5,46,7,154,118,102,235,89,148,155]),([w0,w8,w3,w14,w119,w183,w185],[0,3,29,10,9,21,15,7,18,40,27,12,13,1,2,4,5,44,46,86,118,114,129,138,233,102,154,137,155,98,148]),([w0,w8,w3,w14,w183,w190,w469],[0,1,3,8,24,10,11,17,14,40,27,12,15,2,29,19,49,116,118,117,188,138,153,98,90,120]),([w8,w3,w14,w16,w183,w185],[0,2,3,53,30,7,15,9,10,40,27,16,50,12,8,13,60,4,5,42,46,102,118,86,113,148,155])]
noncomputable def s18_G8x8 : List StP :=[([w413,w0,w3,w14,w119,w183],[0,1,3,8,5,21,29,9,27,10,16,18,11,12,7,13,15,2,4,19,86,114,129,98,88]),([w0,w8,w3,w128,w14,w183],[0,35,4,5,6,50,10,7,30,3,33,16,14,51,15,9,86,92,224,88]),([w0,w8,w3,w14,w494,w183],[0,1,3,5,6,10,11,8,12,29,7,24,15,4,86,118,114,87,92]),([w0,w8,w3,w14,w91,w183],[0,1,3,5,6,50,10,8,12,7,13,11,15,4,86,92,129,137,237]),([w0,w8,w3,w14,w96,w183],[0,1,2,3,5,6,8,18,12,29,16,27,13,15,4,86,87,129,247,138]),([w0,w8,w3,w14,w12,w183,w256],[0,1,8,19,16,4,12,27,11,6,33,15,2,3,5,45,47,54,138,118,115,92,127,116,87,88,98,91])]
noncomputable def s18_G8x9 : List StP :=[([w60,w0,w8,w3,w10,w14,w183],[0,1,5,21,15,50,9,54,18,23,24,19,30,11,43,4,10,12,121,92,122,147,169,87,88,98]),([w147,w0,w8,w3,w14,w119,w183],[0,3,5,6,9,29,10,1,7,18,19,35,12,13,27,2,44,30,23,129,86,98,138,201,137]),([w0,w8,w3,w163,w133,w14,w183],[0,2,5,6,3,35,54,10,8,33,18,17,24,16,14,15,1,4,9,41,119,146,92,138,126,116,139])]
noncomputable def s18_G8x10 : List StP :=[([w501,w0,w8,w3,w14,w183,w190],[0,2,3,10,12,30,17,40,14,15,27,24,11,1,4,5,49,116,117,118,113,119,120]),([w240,w0,w8,w3,w14,w16,w183],[0,2,17,13,7,30,18,16,24,25,8,6,27,23,1,3,26,4,5,42,116,136,130,131,88,102]),([w117,w0,w8,w3,w14,w183,w190],[0,2,35,9,10,17,14,12,6,8,23,11,27,40,13,15,1,3,4,5,36,49,117,93,120,171,172,116,153]),([w304,w0,w8,w3,w14,w183,w185],[0,3,4,23,9,10,21,15,40,29,12,13,2,19,46,30,154,86,102,118,155]),([w148,w0,w3,w14,w183],[0,1,2,3,4,5,6,7,10,12,24,30,11,35,14,86,87,210]),([w26,w0,w8,w3,w14,w183,w190],[0,2,1,9,17,18,14,40,27,30,12,16,13,3,35,4,5,41,49,117,145,124,120,118,153,105]),([w210,w0,w8,w3,w14,w183,w190],[0,2,3,1,17,18,14,40,24,27,12,16,35,4,5,30,49,153,116,117,102])]
noncomputable def s18_G8x11 : List StP :=[([w201,w100,w0,w8,w3,w14,w183],[0,1,3,50,5,30,14,12,18,27,15,19,25,13,11,2,28,4,37,9,17,129,141,94,140,142,138]),([w437,w0,w8,w3,w14,w183],[0,1,3,29,23,10,11,8,5,9,25,15,12,13,19,129,114,141,98,116,87,92,102]),([w29,w0,w8,w3,w14,w183,w185],[0,3,2,29,12,21,15,40,27,16,24,50,7,1,4,32,5,46,10,118,86,98,102,138,132,155]),([w63,w0,w8,w3,w14,w16,w183],[0,3,5,21,9,7,30,16,23,19,12,8,13,27,2,29,42,15,124,86,102,139,116,136]),([w0,w8,w3,w441,w14,w183],[0,2,3,5,6,54,27,9,10,8,11,33,13,1,102,87,88,126,228,116,98]),([w0,w8,w3,w109,w14,w183],[0,1,3,5,6,29,23,8,9,18,13,15,2,98,88,87,126,231,102]),([w0,w8,w3,w14,w235,w183],[0,1,2,12,24,17,8,4,10,40,25,11,29,15,54,118,87,115,86,98,102]),([w0,w8,w3,w14,w183,w577],[0,2,4,3,35,5,6,10,7,13,11,54,8,65,33,14,15,1,9,17,92,116,152,118,138,88,98,102,111])]
noncomputable def s18_G8x12 : List StP :=[([w240,w0,w8,w3,w14,w119,w183],[0,1,8,17,13,29,10,7,18,24,25,6,15,27,2,3,26,4,5,44,137,118,130,138,114,116,129,98]),([w78,w0,w8,w3,w14,w183,w185],[0,2,3,4,10,21,15,27,9,40,11,13,1,34,5,46,54,12,118,125,155,102,178,86,138,153,88,115]),([w0,w8,w3,w133,w14,w119,w183],[0,5,6,3,35,29,10,18,8,24,7,17,33,15,27,1,2,4,9,41,44,138,86,229,88,92,116,98,146])]
noncomputable def s18_G8x13 : List StP :=[([w380,w0,w8,w3,w14,w12,w183],[0,2,4,12,5,10,15,27,33,25,11,19,17,1,3,20,45,21,7,127,118,119,115,92,88,123]),([w420,w0,w8,w3,w14,w183],[0,1,4,9,50,16,23,51,8,17,29,21,18,25,15,5,121,112,130,118,92,98,116,88,102]),([w120,w8,w3,w14,w183,w185],[0,2,3,4,53,9,10,14,15,30,40,11,29,12,8,13,1,5,7,86,118,154,148,106,102,155]),([w137,w0,w8,w3,w14,w183],[0,1,4,5,6,50,10,7,3,30,13,15,11,27,9,92,129,125,98,181,86,87,102]),([w282,w0,w8,w3,w14,w183],[0,1,4,5,6,50,7,16,3,30,12,15,18,14,9,92,158,182,94,98,88,102]),([w5,w8,w3,w14,w16,w183],[0,3,5,6,30,2,1,7,9,38,27,19,35,12,8,13,60,11,4,42,10,64,86,116,102,139,197,88]),([w15,w8,w3,w14,w16,w183],[0,3,5,6,10,7,16,24,60,1,30,35,12,9,8,27,2,4,15,86,124,102,208,88]),([w0,w8,w3,w179,w14,w183],[0,4,5,6,2,3,35,7,30,14,9,17,18,33,51,11,15,1,10,12,86,92,116,139,85,88]),([w0,w8,w3,w14,w46,w183],[0,3,5,6,10,30,15,16,9,23,18,12,13,4,86,124,238,87,92]),([w0,w8,w3,w14,w16,w183],[2,3,5,6,9,7,16,30,18,27,12,8,13,23,1,4,42,86,102,113,88,87,92]),([w0,w8,w3,w14,w12,w183,w190],[0,1,2,8,17,18,12,40,27,16,33,15,3,4,5,14,68,118,115,120,149,153,171,88,117,127,116,138,87,92]),([w0,w8,w3,w14,w183,w190,w507],[0,1,2,8,18,12,24,17,40,14,27,16,15,3,4,5,49,116,118,120,171,138,153,92,117,91])]
noncomputable def s18_G8x14 : List StP :=[([w578,w0,w8,w3,w14,w183,w315],[2,4,1,11,23,5,13,40,24,7,10,30,35,9,48,17,145,116,152,92,102]),([w0,w8,w3,w14,w480,w183],[0,3,5,6,2,29,23,30,13,15,10,11,9,12,1,4,16,86,98,116,139,138,85,87,92,135]),([w0,w8,w3,w14,w183,w513],[0,2,35,4,9,51,23,15,10,21,11,29,12,6,8,5,86,118,93,92,88,155])]
noncomputable def s18_G8x15 : List StP :=[([w240,w0,w8,w14,w12,w183],[0,1,2,8,17,4,27,18,13,12,6,25,16,24,33,15,3,5,7,118,87,115,92,88]),([w146,w0,w8,w3,w14,w12,w183],[0,2,5,6,18,1,4,12,27,33,16,25,35,9,45,54,127,92,124,211,119,87,88,102]),([w0,w398,w8,w3,w14,w183],[0,2,3,5,54,27,6,35,10,12,24,17,11,15,1,102,87,122,116,139,85,98,146]),([w0,w8,w3,w14,w83,w183],[0,1,3,5,6,10,8,12,16,7,18,24,27,4,86,124,242,87,92])]
noncomputable def s18_G8x16 : List StP :=[([w5,w8,w3,w14,w183,w185],[0,3,4,1,53,2,15,9,7,40,18,29,14,35,12,64,13,5,46,10,38,86,102,100,155]),([w15,w8,w3,w14,w183,w185],[0,3,4,27,10,53,40,24,1,16,12,15,35,54,2,5,30,86,154,104,102,96,155]),([w0,w8,w72,w3,w14,w183,w185],[0,2,3,54,21,15,9,10,40,23,18,7,16,13,1,4,5,45,46,12,118,155,126,102,86,145]),([w0,w8,w3,w14,w73,w183],[0,1,2,3,5,6,8,18,12,29,24,10,11,4,86,129,240,87,92]),([w0,w8,w3,w14,w119,w183],[1,3,5,6,8,9,29,10,7,18,12,13,15,27,2,4,44,86,98,114,88,87,92]),([w0,w8,w3,w14,w183,w212],[0,2,3,4,30,23,15,10,9,11,13,29,12,5,86,118,89,154,87,92,102,148]),([w0,w8,w3,w14,w183,w208],[0,2,3,17,7,30,9,40,14,15,10,11,12,13,27,1,4,5,102,118,113,117,86,87,92,98,89,148])]
noncomputable def s18_G8x17 : List StP :=[([w413,w0,w8,w72,w3,w14,w183],[0,1,8,5,16,3,7,14,9,21,11,13,15,2,22,4,45,19,12,118,121,126,85,87]),([w201,w0,w6,w8,w3,w14,w183],[0,1,8,5,14,2,3,27,10,12,19,25,15,16,13,28,43,4,9,50,17,129,141,145,107,142,88]),([w77,w0,w8,w3,w133,w14,w183],[2,5,6,10,3,35,54,8,33,24,17,11,14,15,4,41,12,30,119,138,92,122,116,139,88]),([w187,w0,w8,w3,w14,w183],[0,2,3,17,30,15,4,10,9,40,11,54,29,12,13,5,52,7,154,118,102,86,89,170,87,92,98,148]),([w29,w95,w0,w8,w3,w14,w183],[0,5,21,2,29,1,3,7,33,16,24,30,19,50,27,35,4,32,9,36,10,86,132,144,191,116,118,98,102]),([w125,w0,w8,w3,w14,w183],[0,2,3,4,5,6,7,1,10,12,24,11,23,35,102,127,92,116,139,133,85,87,98,144]),([w422,w0,w8,w3,w14,w183],[0,2,3,4,5,6,7,1,16,13,18,30,33,14,24,35,102,145,152,101,92,88,98]),([w0,w8,w3,w10,w14,w183,w190],[0,1,8,17,14,40,27,9,50,24,18,11,15,2,3,43,4,5,49,117,112,188,120,140,171,116,121,153,92])]
noncomputable def s18_G8x18 : List StP :=[([w24,w0,w8,w3,w14,w183,w256],[0,1,15,54,12,19,16,6,7,11,33,30,14,2,3,34,4,5,47,166,118,122,145,138,158,88,116,98,165]),([w77,w0,w8,w3,w14,w183],[0,2,3,35,5,6,30,18,12,54,16,24,14,15,4,119,92,122,102,168,146,98,87]),([w4,w0,w8,w3,w14,w183,w190],[0,1,2,9,17,14,8,10,40,24,27,35,16,15,3,4,5,37,50,49,120,117,97,188,143,116,153,88,112]),([w41,w0,w8,w3,w14,w12,w183],[0,1,5,6,8,2,4,12,27,35,25,16,33,15,9,45,50,7,138,127,143,194,92,87,132]),([w349,w0,w8,w3,w14,w183,w315],[0,1,4,7,5,13,40,8,2,24,35,10,14,15,9,48,50,6,145,138,152,116,92,118]),([w268,w0,w8,w3,w14,w183,w190],[0,1,3,2,12,17,14,40,8,27,24,50,15,29,19,10,49,153,117,116,188,138,98,120])]
noncomputable def s18_G8x19 : List StP :=[([w413,w78,w0,w8,w3,w14,w183],[0,1,3,4,5,30,16,21,9,29,11,15,27,13,2,34,22,19,12,7,118,125,92,128,127]),([w201,w95,w0,w8,w3,w14,w183],[0,2,1,3,5,14,10,30,33,25,11,27,24,19,28,35,4,9,36,17,116,144,142,141]),([w194,w0,w8,w3,w14,w183],[0,2,3,17,7,40,14,12,10,1,24,11,35,27,30,102,103,117,153,87,92,98,204]),([w0,w8,w579,w3,w14,w183,w256],[1,4,15,27,3,19,16,6,11,12,54,30,2,9,47,17,158,138,116,98,221,92]),([w0,w8,w3,w14,w183,w416],[0,3,4,10,11,30,23,15,21,9,13,29,12,5,86,118,154,87,88,92,96])]
noncomputable def s18_G8x20 : List StP :=[([w413,w0,w8,w3,w14,w12,w183],[0,1,8,5,16,4,12,21,11,29,25,27,33,15,2,3,22,45,19,7,127,118,121,115,92,87,88]),([w420,w0,w8,w3,w10,w14,w183],[0,1,4,8,23,50,9,17,24,11,29,21,18,25,15,43,5,16,13,121,112,92,130,98,140]),([w24,w0,w8,w3,w14,w16,w183],[0,2,5,6,12,30,7,16,50,23,33,10,8,1,3,34,54,27,60,136,124,122,149,88,102,86,145,116,139,163]),([w78,w0,w8,w3,w14,w183,w256],[0,1,3,4,19,30,16,6,27,9,11,15,13,2,34,5,47,54,12,118,138,98,86,116,124,88]),([w0,w8,w3,w52,w14,w183],[0,1,4,5,50,10,21,8,23,65,19,29,16,24,15,3,86,92,227,88]),([w0,w8,w3,w133,w14,w183,w256],[0,4,3,35,19,16,14,8,24,11,6,7,33,15,1,2,5,9,41,47,138,116,92,86,118,85,98,146]),([w0,w8,w3,w14,w16,w183,w190],[0,2,3,17,30,16,13,23,40,18,27,9,12,8,1,5,7,49,14,60,116,88,117,113,86,102,120,136])]
noncomputable def s18_G8x21 : List StP :=[([w24,w0,w8,w3,w14,w119,w183],[0,1,5,6,15,10,12,7,18,30,33,2,3,29,54,61,62,137,122,88,138,129,164,86,98,165]),([w13,w0,w8,w3,w14,w183,w256],[0,3,1,7,19,16,15,24,12,6,23,11,27,2,4,31,5,47,30,118,86,88,98,138,85,133,166]),([w382,w0,w8,w3,w14,w183,w256],[0,3,4,1,9,19,7,6,16,11,14,35,12,13,2,47,21,30,158,116,86,118,138,98,166]),([w0,w8,w3,w14,w119,w183,w190],[0,1,3,8,17,24,10,27,40,12,18,15,2,5,29,49,14,67,118,117,114,129,149,153,138,116,120,137,188,86,88,98]),([w0,w8,w3,w14,w183,w499],[0,1,4,15,5,6,9,50,7,16,51,54,30,18,14,2,3,17,92,116,98,118,152,88,102,112]),([w0,w8,w14,w12,w183,w315],[0,1,2,8,5,12,4,13,18,40,68,16,24,33,15,45,48,54,17,92,118,115,138,87,88])]
noncomputable def s18_G8x22 : List StP :=[([w477,w0,w8,w3,w14,w183,w190],[0,1,3,10,8,11,12,17,40,14,9,27,13,15,2,4,5,49,116,118,117,114,121,120]),([w380,w8,w3,w14,w16,w183],[0,2,3,5,7,9,16,17,23,30,15,18,12,19,8,13,27,1,4,21,86,113,124,116,123,88]),([w100,w0,w8,w3,w14,w183,w190],[0,1,3,50,17,30,14,12,6,18,27,15,40,13,11,2,4,5,37,9,49,117,94,120,171,173,116,153,88,112]),([w4,w13,w0,w8,w3,w14,w183],[0,5,6,1,7,2,9,10,35,27,17,24,15,16,23,3,4,31,37,50,30,86,143,133,186,116]),([w0,w8,w72,w3,w14,w183,w256],[0,1,8,19,16,3,54,40,24,7,11,9,6,14,15,2,4,5,45,47,12,118,166,126,98,86,116,145]),([w0,w8,w3,w123,w10,w14,w183],[0,1,5,8,6,9,50,54,18,17,23,24,11,15,2,3,43,4,121,92,140,126,230,87,98]),([w0,w8,w3,w491,w14,w183,w315],[0,1,2,8,5,18,40,13,54,7,16,24,15,3,4,48,25,145,118,92,116,138,152,91]),([w0,w8,w3,w14,w183,w424],[0,1,3,4,10,11,23,15,13,19,9,12,30,27,5,86,118,90,158,87,92,98]),([w0,w8,w3,w14,w183,w469],[0,1,3,8,19,21,29,23,9,10,11,12,13,15,2,4,5,98,116,118,117,114,138,87,92,102,90])]
noncomputable def s18_G8x23 : List StP :=[([w47,w0,w3,w14,w183,w256],[0,1,3,15,4,23,24,19,6,10,16,12,18,11,30,2,5,29,86,118,158,88,108,98]),([w0,w8,w3,w14,w28,w183],[0,2,35,5,6,9,33,30,7,16,18,23,13,15,4,86,92,124,136,236]),([w0,w8,w3,w14,w16,w12,w183],[0,2,5,6,12,30,10,27,16,25,50,33,8,1,3,4,42,59,7,124,149,127,136,116,138,88,245,87,179,92,202,86,102]),([w0,w8,w3,w14,w119,w183,w315],[0,1,8,5,13,40,29,10,7,18,24,15,27,2,3,4,44,48,17,138,118,152,114,92,116,129,98]),([w0,w8,w3,w14,w183,w464],[0,1,3,4,50,16,23,15,13,6,29,12,30,18,24,5,86,118,94,92,88,166])]
noncomputable def s18_G8x24 : List StP :=[([w0,w8,w3,w14,w264,w183],[0,2,3,5,6,30,15,7,9,16,18,12,13,4,86,118,113,139,87,92]),([w0,w8,w3,w14,w20,w183],[0,1,2,5,6,9,33,8,10,27,11,13,4,86,87,243,124]),([w0,w8,w3,w14,w16,w183,w315],[0,2,5,13,7,30,16,40,24,23,8,18,27,1,3,4,48,42,17,116,152,118,136,92,179,124,138,139,102]),([w0,w8,w3,w14,w119,w12,w183],[0,1,5,8,6,10,12,29,18,25,27,33,15,2,3,4,45,44,7,138,88,127,87,248,92,86,98])]
noncomputable def s18_G8x25 : List StP :=[([w380,w78,w0,w8,w3,w14,w183],[0,2,3,4,5,10,15,9,17,27,11,19,13,1,34,20,12,21,7,124,125,118,123,88,92,115]),([w380,w95,w8,w3,w14,w183],[0,2,4,7,5,3,17,11,24,15,1,30,19,10,33,14,35,9,21,86,123,101]),([w422,w0,w8,w3,w14,w183,w315],[0,2,4,7,5,16,13,40,1,24,30,18,14,3,35,48,21,145,116,152,138,92,118]),([w0,w580,w8,w3,w14,w183,w315],[1,4,15,2,5,7,13,40,24,27,10,30,3,48,50,17,145,138,152,92,98]),([w0,w8,w3,w502,w14,w183],[0,1,2,4,5,8,23,18,12,40,25,16,29,33,15,3,92,88,115,86,138,98,102])]
noncomputable def s18_G8x26 : List StP :=[([w201,w0,w8,w3,w14,w185],[0,2,3,10,12,28,21,5,46,40,27,9,14,19,50,25,1,4,52,53,148,141,116,86,85]),([w95,w0,w8,w3,w14,w183,w190],[0,2,1,3,17,14,10,24,30,40,27,11,33,35,4,5,9,36,49,116,120,117,101,88,144]),([w194,w0,w8,w3,w14,w183,w190],[0,2,3,1,10,12,17,40,14,27,24,11,35,7,30,49,153,116,117,102,120,204]),([w26,w8,w3,w14,w183,w185],[0,2,4,27,9,53,40,18,1,13,15,30,54,10,12,16,3,35,5,86,155,105,154,102,93]),([w0,w8,w3,w18,w14,w183],[0,1,2,4,5,21,8,23,18,16,29,19,15,3,86,92,88,232]),([w0,w8,w3,w14,w212],[0,2,3,28,29,5,6,46,9,10,30,50,12,86,148]),([w0,w8,w10,w14,w12,w183],[0,1,5,30,4,9,50,12,21,68,24,19,33,63,25,11,15,2,43,54,59,92,127,138,140,87,250,86])]
noncomputable def s18_G8x27 : List StP :=[([w125,w0,w8,w3,w14,w12,w183],[0,2,5,6,10,12,4,1,27,33,11,25,3,35,45,7,92,127,138,202,203,144,87,116,133]),([w0,w126,w8,w3,w14,w12,w183],[0,1,5,8,6,2,4,12,27,25,16,33,15,3,45,50,54,138,127,129,92,213,121,87,98]),([w0,w8,w3,w50,w14,w183],[0,1,2,4,5,8,6,18,14,33,17,16,27,15,3,86,92,88,85]),([w0,w8,w3,w14,w42,w183],[0,1,2,5,9,33,6,8,10,4,19,18,16,24,15,29,87,127,98,239,102,143]),([w0,w8,w3,w14,w127,w183],[0,1,5,8,6,4,9,50,10,33,7,25,24,11,15,27,2,3,54,92,98,127,249,140,102])]
noncomputable def s18_G8x28 : List StP :=[([w120,w24,w0,w8,w3,w14,w183],[0,2,5,6,12,30,10,11,14,33,8,54,1,3,4,7,55,56,119,122,88,87,91,89]),([w0,w8,w3,w35,w14,w183],[0,1,2,4,5,6,7,8,18,12,16,23,15,3,92,88,127,102,138,85,98]),([w0,w8,w3,w14,w183,w404],[0,1,2,3,4,23,15,24,16,19,18,12,29,5,86,118,139,87,88,92,100])]
noncomputable def s18_G8x29 : List StP :=[([w380,w0,w8,w72,w3,w14,w183],[0,2,3,7,5,15,14,9,16,18,17,19,13,1,4,20,45,12,21,119,118,126,85,87]),([w479,w0,w8,w3,w133,w14,w183],[2,4,3,35,16,14,17,24,15,7,18,33,8,25,5,41,13,119,139,138,92,130,85,123]),([w316,w0,w8,w3,w14,w183],[0,1,2,5,6,12,24,15,54,16,7,18,30,4,145,118,92,91,86,98,102,87]),([w0,w6,w8,w3,w14,w183,w190],[0,1,8,17,14,40,27,2,3,10,12,16,13,15,43,4,5,9,50,49,117,145,129,120,118,153]),([w0,w506,w8,w3,w14,w183,w190],[0,1,3,8,17,14,24,40,27,2,12,50,15,4,5,10,49,153,117,121,98,120]),([w0,w8,w401,w3,w14,w183,w185],[0,2,4,27,9,21,15,40,10,11,12,54,1,3,46,17,154,102,155,118,221,92]),([w0,w8,w3,w56,w14,w183],[0,1,2,4,5,6,7,8,18,12,16,33,15,27,3,92,88,127,98,225,102])]
noncomputable def s18_G8x30 : List StP :=[([w47,w24,w0,w8,w3,w14,w183],[0,1,5,6,15,10,12,54,18,23,19,33,30,2,3,34,4,7,58,121,122,88,87,156]),([w24,w0,w8,w3,w14,w183,w185],[0,2,54,12,21,15,10,23,11,33,40,7,1,3,34,4,5,46,155,118,122,91,148,102,154,163,115]),([w4,w0,w8,w14,w12,w183],[0,1,5,6,2,4,27,9,10,35,12,24,30,33,25,16,15,3,50,54,138,127,87,143,189,92])]
noncomputable def s18_G8x31 : List StP :=[([w201,w0,w8,w3,w10,w14,w183],[0,1,8,5,14,9,50,27,25,18,24,19,15,11,2,3,28,43,4,17,140,141,112,142,92,116,147,121,138,87]),([w9,w0,w3,w10,w14,w183],[0,4,23,5,21,43,10,50,30,15,16,24,18,11,1,3,63,64,86,98,119,138,87,185]),([w41,w0,w8,w3,w14,w183],[0,1,4,5,6,9,33,7,2,8,35,16,24,15,27,50,98,127,92,132,194,143,87,102]),([w349,w0,w8,w3,w14,w183],[0,1,4,5,6,9,7,51,2,8,35,10,14,15,50,98,145,152,97,92,88,102]),([w95,w0,w8,w3,w14,w183,w256],[0,4,7,19,16,6,1,3,30,24,11,33,14,2,35,5,9,47,36,116,86,166,98,118,144]),([w15,w0,w3,w10,w14,w183],[0,4,5,21,23,1,43,50,24,10,35,16,7,6,18,11,2,3,30,86,121,177,207,87]),([w0,w8,w3,w10,w14,w16,w183],[0,5,21,50,9,7,30,23,24,19,27,18,8,11,1,2,3,43,4,42,86,233,136,179,234,140,102,116,121,124,98]),([w0,w8,w3,w10,w14,w183],[0,1,4,5,8,21,23,50,9,24,29,19,18,11,15,2,3,43,86,92,112,87,88])]
noncomputable def s18_G8x32 : List StP :=[([w419,w0,w8,w3,w14,w183],[0,1,3,19,21,10,11,15,4,9,54,30,12,13,29,158,118,98,170,90,87,92,102]),([w0,w8,w3,w542,w14,w183],[0,1,4,5,50,21,8,16,23,9,29,19,65,18,15,3,86,92,112,88]),([w0,w8,w3,w40,w14,w183],[0,1,4,5,6,50,10,8,23,9,24,29,11,15,3,86,92,140,223]),([w0,w8,w3,w10,w14,w183,w185],[0,4,23,50,9,21,15,40,24,29,18,11,1,2,3,43,5,46,86,112,233,155,178,102,118,121,154,98,140])]
noncomputable def s18_G8x33 : List StP :=[([w0,w8,w37,w3,w14,w183],[0,1,5,9,29,23,15,33,21,50,19,30,24,11,2,98,87,122,214,140,102])]
noncomputable def s18_G8x34 : List StP :=[([w121,w0,w8,w3,w10,w14,w183],[0,4,5,21,23,50,9,1,24,29,19,18,11,2,3,43,35,121,86,98,199,92,140]),([w13,w0,w8,w3,w10,w14,w183],[0,5,1,7,9,50,17,15,23,6,24,27,18,11,2,3,43,4,31,30,86,140,200,92,133,116,147,121,87,98]),([w0,w8,w3,w14,w183,w418],[0,1,3,4,10,11,23,15,13,6,9,29,12,40,5,86,118,154,87,88,92,104])]
noncomputable def s18_G8x35 : List StP :=[([w201,w4,w0,w8,w3,w14,w183],[0,1,2,9,5,14,8,10,19,27,24,35,15,25,16,3,28,4,37,50,17,143,142,141,97,116,138,112]),([w24,w0,w8,w10,w14,w183],[0,1,5,21,50,15,54,7,9,12,18,24,19,33,30,14,11,2,3,4,121,165,87,140,122,167,92]),([w60,w0,w8,w3,w14,w183],[0,1,5,6,9,50,10,33,15,54,23,30,24,11,4,121,92,122,98,169,140,102,87]),([w4,w0,w8,w3,w14,w16,w183],[0,5,6,2,9,7,30,16,24,23,27,10,8,1,3,4,37,50,42,86,136,187,143,102,116,124,163,88]),([w4,w0,w8,w3,w14,w183,w185],[0,4,7,21,15,2,9,24,10,40,14,16,1,3,5,37,50,46,86,155,97,102,163,143,118,154]),([w268,w0,w8,w3,w14,w183],[0,1,3,29,23,19,21,2,12,8,24,50,15,10,98,153,117,99,138,86,87,92,102])]
noncomputable def s18_G8x36 : List StP :=[([w120,w0,w8,w3,w14,w183,w315],[0,2,4,30,5,18,13,40,24,54,8,16,29,14,1,3,31,48,17,7,152,118,89,119,124,145,92,116,151]),([w47,w0,w8,w3,w14,w12,w183],[0,1,5,15,10,12,6,4,18,19,25,30,33,2,3,32,29,54,59,127,88,138,121,87,157,92,149]),([w282,w0,w8,w3,w14,w183,w256],[0,1,4,7,19,16,6,30,3,11,12,15,14,5,9,47,50,158,138,116,182,98,118,87]),([w90,w0,w8,w3,w14,w183,w315],[0,2,1,4,5,18,13,40,15,54,16,24,29,14,3,48,42,17,7,30,118,152,92,87,106]),([w0,w8,w3,w14,w16,w183,w256],[0,3,19,16,9,7,30,6,11,23,12,8,13,27,1,2,4,5,47,42,116,86,102,246,138,88,98,136,166]),([w0,w8,w3,w14,w183,w500],[0,1,2,3,4,15,7,5,24,16,18,14,19,33,30,13,17,116,87,152,139,102,88,98,118,101])]
noncomputable def s18_G8x37 : List StP :=[([w532,w0,w8,w3,w14,w183,w190],[0,1,2,12,8,24,10,17,40,14,27,50,35,16,15,3,7,49,25,116,118,120,115,121,117]),([w479,w0,w8,w3,w14,w183],[0,2,3,35,4,23,17,10,13,15,11,29,33,8,25,24,5,119,111,139,92,130,123,88,98,118,102]),([w195,w0,w8,w3,w14,w16,w183],[0,2,3,5,9,7,16,30,23,18,12,25,19,8,13,27,42,17,14,15,124,139,102,141,113]),([w24,w9,w0,w8,w3,w14,w183],[0,5,21,10,30,54,12,15,23,33,16,19,7,1,2,3,34,4,38,119,122,124,159,138,87,88,98]),([w24,w5,w0,w8,w3,w14,w183],[0,5,6,1,2,54,12,11,35,7,19,33,18,14,3,34,4,10,30,38,121,122,129,160,87,88,116,127]),([w24,w15,w0,w8,w3,w14,w183],[0,5,6,1,10,54,12,7,35,16,33,14,39,2,3,34,4,30,119,122,124,161,87,88,127]),([w24,w0,w8,w7,w3,w14,w183],[0,5,6,2,30,54,12,15,7,11,33,18,14,1,39,3,34,4,10,122,134,135,162,116,138,98]),([w118,w0,w8,w3,w14,w183],[0,2,35,4,5,6,7,30,18,9,16,13,23,15,3,92,124,125,102,138,110,86,98,180]),([w445,w0,w8,w3,w14,w183],[0,2,35,4,5,6,7,9,10,12,8,11,14,15,1,3,36,92,93,182,102,138,88,98]),([w249,w0,w8,w3,w14,w183,w190],[0,1,2,3,10,17,30,40,14,27,9,11,15,4,5,12,49,153,116,120,171,117,138,92]),([w9,w0,w8,w3,w14,w12,w183],[0,5,4,12,10,30,21,16,15,33,27,25,19,1,2,3,45,54,38,138,127,124,184,88,119,92]),([w5,w0,w8,w3,w14,w12,w183],[0,5,1,2,4,12,6,18,35,27,29,19,25,33,11,3,45,54,10,30,38,127,121,129,138,196,116,87,92,88]),([w15,w0,w8,w3,w14,w12,w183],[0,5,6,1,10,4,12,27,16,35,25,33,39,2,3,45,54,30,127,119,124,138,206,87,92,88,177]),([w0,w8,w7,w3,w14,w12,w183],[0,5,6,2,30,4,12,27,18,33,15,25,11,1,39,3,45,54,10,138,127,102,135,219,116,122]),([w0,w8,w3,w133,w14,w183,w190],[0,2,3,35,10,17,14,40,27,24,8,11,33,15,1,4,5,9,41,49,116,117,120,146,92,171,138,139]),([w0,w8,w3,w14,w12,w183],[1,2,5,8,6,18,4,12,27,25,16,33,15,3,45,54,92,88,127,115,87,98,102]),([w0,w8,w3,w14,w183,w190,w208],[0,2,3,30,10,12,17,40,14,9,15,27,11,13,1,7,49,116,118,117,102,89,120,148])]
noncomputable def s18_G8x38 : List StP :=[([w120,w0,w8,w3,w14,w12,w183],[0,2,5,10,12,30,6,4,11,25,33,29,8,1,3,31,45,54,27,127,88,149,87,92,119,150,115,151]),([w9,w0,w8,w3,w14,w183,w315],[0,4,5,13,10,30,7,15,16,40,51,23,24,1,2,3,48,17,38,138,152,96,118,124,92]),([w5,w0,w8,w3,w14,w183,w315],[0,4,1,2,5,13,7,11,40,35,29,19,24,18,14,3,48,10,17,30,38,116,152,121,138,87,92,118,129,139]),([w15,w0,w8,w3,w14,w183,w315],[0,4,7,5,13,40,1,10,24,16,35,14,39,2,3,48,17,30,152,104,138,119,124,145,118,92,177]),([w0,w8,w7,w3,w14,w183,w315],[0,4,7,5,13,40,2,30,15,18,24,14,11,1,39,3,48,10,17,138,116,152,98,135]),([w0,w8,w3,w581,w14,w183,w256],[0,1,3,8,19,16,6,4,9,11,54,12,13,15,2,5,29,47,118,158,116,98,235,90,138,166]),([w0,w8,w3,w14,w183,w281],[0,1,2,54,27,12,24,15,16,5,18,19,30,17,116,87,91,86,118,145,98,102,92]),([w0,w8,w3,w14,w183,w507],[0,1,2,8,5,6,18,4,12,24,23,16,29,15,3,54,25,92,116,118,138,86,115,98,102,91])]
noncomputable def s18_G8x39 : List StP :=[([w413,w24,w0,w8,w3,w14,w183],[0,1,5,16,12,7,21,8,14,11,15,33,2,3,34,22,4,19,121,122,118,91,87,88,127]),([w47,w0,w8,w3,w14,w183,w315],[0,1,15,4,10,5,13,18,23,24,19,54,40,30,2,3,32,29,48,17,152,118,90,121,138,129,145,92]),([w0,w27,w8,w3,w14,w183,w315],[0,1,8,5,13,40,2,4,11,54,23,24,16,15,3,44,29,48,10,17,118,152,92,87,108]),([w0,w8,w3,w25,w14,w183],[0,1,2,4,5,6,7,8,18,9,14,11,15,3,86,92,226,88]),([w0,w8,w3,w14,w183,w444],[0,1,2,4,9,51,7,15,5,16,14,10,30,11,19,116,87,152,98,118,88,102,97]),([w0,w3,w14,w119,w183,w256],[0,1,3,8,19,10,29,16,6,9,7,18,11,12,13,15,67,4,5,44,47,98,118,86,114,138,88])]
noncomputable def s18_G8x40 : List StP :=[([w47,w0,w8,w3,w14,w183,w190],[0,1,3,15,24,10,17,14,40,12,18,30,23,2,4,5,58,27,117,90,88,118,153,121,98,120]),([w0,w8,w3,w14,w183,w582],[0,1,2,3,4,23,15,24,16,19,12,40,29,10,30,11,5,86,87,118,88])]
noncomputable def s18_G8x41 : List StP :=[([w186,w0,w8,w3,w14,w12,w183],[0,1,2,8,18,25,4,12,27,16,15,33,5,45,13,14,92,118,149,115,138,127,142,116]),([w118,w0,w8,w3,w14,w16,w183],[0,2,5,6,9,7,30,16,27,8,18,13,23,3,35,4,42,124,102,116,139,125,136,179]),([w9,w0,w8,w3,w14,w183,w190],[0,3,10,30,12,17,14,40,27,15,24,21,16,23,1,2,4,5,49,38,117,96,124,116,119,138,153,98,120]),([w5,w0,w8,w3,w14,w183,w190],[0,3,1,2,17,14,9,18,40,27,12,35,13,11,4,5,10,30,49,38,116,117,129,88,100,121,102,120]),([w13,w0,w8,w3,w14,w183,w315],[0,2,1,7,5,13,15,18,27,40,10,24,16,23,3,4,31,48,17,30,118,116,92,152,103,87,138,147,88,133]),([w15,w0,w8,w3,w14,w183,w190],[0,3,1,10,17,14,24,27,40,12,16,35,39,2,4,5,30,49,117,104,124,116,119,153,120]),([w0,w8,w7,w3,w14,w183,w190],[0,3,2,30,12,17,14,40,27,18,15,24,11,1,39,4,5,10,49,116,117,102,135,138,139,134]),([w0,w8,w3,w14,w183,w564],[0,1,2,3,4,23,15,24,16,17,18,6,9,29,30,5,116,88,153,92,86,120,98,102]),([w0,w8,w3,w14,w183,w558],[0,1,2,3,29,23,15,24,16,17,12,50,21,30,5,116,88,117,98,153,87,92,102,99]),([w0,w8,w3,w14,w183,w221],[0,1,2,3,7,14,15,24,16,17,12,18,27,5,116,88,117,139,102,87,92,98,103]),([w0,w8,w3,w14,w183,w583],[1,2,3,4,23,15,24,16,21,18,12,40,29,5,86,88,116,153,87,92]),([w0,w8,w3,w14,w183,w584],[1,2,3,4,23,15,24,16,6,12,27,50,30,40,5,86,88,116,153,87,92]),([w0,w8,w3,w14,w183,w432],[0,1,2,3,54,27,15,24,16,40,18,9,30,5,116,88,87,86,145,98,102,110])]
noncomputable def s18_G8x42 : List StP :=[([w201,w117,w0,w8,w3,w14,w183],[0,2,35,9,5,10,14,12,8,23,11,27,25,15,19,13,1,3,28,4,36,17,124,141,93,142,116,138,88]),([w201,w26,w0,w8,w3,w14,w183],[0,2,1,9,5,18,14,27,30,12,16,25,19,13,3,28,35,4,41,17,124,141,105,142,88]),([w195,w0,w8,w3,w14,w183],[0,2,3,7,30,14,15,16,24,5,12,18,19,25,27,17,124,113,139,141,102,87,92,98]),([w445,w0,w8,w3,w14,w183,w185],[0,2,4,23,9,10,21,15,40,12,11,29,3,35,5,46,154,102,118,155,182,178]),([w0,w8,w3,w14,w12,w183,w185],[0,2,4,12,10,21,15,27,33,40,11,1,3,5,45,46,54,118,127,115,155,178,102,148,138,154,202,86,92])]
noncomputable def s18_G8x43 : List StP :=[([w120,w0,w8,w3,w14,w183,w190],[0,2,3,10,12,17,30,40,14,24,11,8,1,4,5,23,57,117,89,88,116,153,119,102,120]),([w24,w0,w8,w14,w183,w315],[0,1,2,15,54,5,40,11,23,12,13,10,24,33,7,30,3,4,17,118,145,87,88,110,92]),([w29,w0,w8,w3,w14,w183,w315],[0,1,2,29,5,13,8,11,7,40,24,16,15,27,3,4,32,48,10,17,118,138,92,152,116,85,87,88]),([w0,w8,w585,w3,w14,w16,w183],[0,2,5,6,9,7,30,18,16,27,8,40,13,23,1,3,42,54,124,102,136,116,139,86,92]),([w0,w8,w3,w14,w183,w376],[0,1,2,4,9,51,23,15,16,40,18,29,12,30,5,86,87,118,88,105])]
noncomputable def s18_D8 : BTree StP :=(BN (BN (BN (BN (BN (BL s18_G8x0) (BN (BL s18_G8x1) (BL s18_G8x2))) (BN (BN (BL s18_G8x3) (BL s18_G8x4)) (BN (BL s18_G8x5) (BL s18_G8x6)))) (BN (BL s18_G8x7) (BL s18_G8x8))) (BN (BN (BN (BN (BL s18_G8x9) (BL s18_G8x10)) (BN (BL s18_G8x11) (BL s18_G8x12))) (BN (BN (BL s18_G8x13) (BL s18_G8x14)) (BN (BL s18_G8x15) (BL s18_G8x16)))) (BN (BL s18_G8x17) (BN (BL s18_G8x18) (BL s18_G8x19))))) (BN (BN (BN (BN (BL s18_G8x20) (BL s18_G8x21)) (BN (BN (BL s18_G8x22) (BL s18_G8x23)) (BL s18_G8x24))) (BN (BN (BN (BL s18_G8x25) (BL s18_G8x26)) (BL s18_G8x27)) (BN (BL s18_G8x28) (BN (BL s18_G8x29) (BL s18_G8x30))))) (BN (BN (BN (BN (BL s18_G8x31) (BL s18_G8x32)) (BL s18_G8x33)) (BN (BL s18_G8x34) (BL s18_G8x35))) (BN (BN (BN (BL s18_G8x36) (BL s18_G8x37)) (BN (BL s18_G8x38) (BL s18_G8x39))) (BN (BN (BL s18_G8x40) (BL s18_G8x41)) (BN (BL s18_G8x42) (BL s18_G8x43)))))))
set_option maxHeartbeats 0 in theorem s18_C8x0 : K true s18_T s18_t 7 s18_D7 s18_G8x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x1 : K true s18_T s18_t 7 s18_D7 s18_G8x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x2 : K true s18_T s18_t 7 s18_D7 s18_G8x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x3 : K true s18_T s18_t 7 s18_D7 s18_G8x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x4 : K true s18_T s18_t 7 s18_D7 s18_G8x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x5 : K true s18_T s18_t 7 s18_D7 s18_G8x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x6 : K true s18_T s18_t 7 s18_D7 s18_G8x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x7 : K true s18_T s18_t 7 s18_D7 s18_G8x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x8 : K true s18_T s18_t 7 s18_D7 s18_G8x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x9 : K true s18_T s18_t 7 s18_D7 s18_G8x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x10 : K true s18_T s18_t 7 s18_D7 s18_G8x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x11 : K true s18_T s18_t 7 s18_D7 s18_G8x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x12 : K true s18_T s18_t 7 s18_D7 s18_G8x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x13 : K true s18_T s18_t 7 s18_D7 s18_G8x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x14 : K true s18_T s18_t 7 s18_D7 s18_G8x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x15 : K true s18_T s18_t 7 s18_D7 s18_G8x15 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x16 : K true s18_T s18_t 7 s18_D7 s18_G8x16 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x17 : K true s18_T s18_t 7 s18_D7 s18_G8x17 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x18 : K true s18_T s18_t 7 s18_D7 s18_G8x18 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x19 : K true s18_T s18_t 7 s18_D7 s18_G8x19 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x20 : K true s18_T s18_t 7 s18_D7 s18_G8x20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x21 : K true s18_T s18_t 7 s18_D7 s18_G8x21 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x22 : K true s18_T s18_t 7 s18_D7 s18_G8x22 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x23 : K true s18_T s18_t 7 s18_D7 s18_G8x23 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x24 : K true s18_T s18_t 7 s18_D7 s18_G8x24 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x25 : K true s18_T s18_t 7 s18_D7 s18_G8x25 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x26 : K true s18_T s18_t 7 s18_D7 s18_G8x26 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x27 : K true s18_T s18_t 7 s18_D7 s18_G8x27 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x28 : K true s18_T s18_t 7 s18_D7 s18_G8x28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x29 : K true s18_T s18_t 7 s18_D7 s18_G8x29 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x30 : K true s18_T s18_t 7 s18_D7 s18_G8x30 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x31 : K true s18_T s18_t 7 s18_D7 s18_G8x31 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x32 : K true s18_T s18_t 7 s18_D7 s18_G8x32 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x33 : K true s18_T s18_t 7 s18_D7 s18_G8x33 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x34 : K true s18_T s18_t 7 s18_D7 s18_G8x34 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x35 : K true s18_T s18_t 7 s18_D7 s18_G8x35 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x36 : K true s18_T s18_t 7 s18_D7 s18_G8x36 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x37 : K true s18_T s18_t 7 s18_D7 s18_G8x37 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x38 : K true s18_T s18_t 7 s18_D7 s18_G8x38 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x39 : K true s18_T s18_t 7 s18_D7 s18_G8x39 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x40 : K true s18_T s18_t 7 s18_D7 s18_G8x40 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x41 : K true s18_T s18_t 7 s18_D7 s18_G8x41 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x42 : K true s18_T s18_t 7 s18_D7 s18_G8x42 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C8x43 : K true s18_T s18_t 7 s18_D7 s18_G8x43 = true := by decide +kernel
theorem s18_I8 : LevelNT true s18_T 8 s18_D8 := (LN (LN (LN (LN (LN (LL s18_B s18_W s18_I7 s18_C8x0) (LN (LL s18_B s18_W s18_I7 s18_C8x1) (LL s18_B s18_W s18_I7 s18_C8x2))) (LN (LN (LL s18_B s18_W s18_I7 s18_C8x3) (LL s18_B s18_W s18_I7 s18_C8x4)) (LN (LL s18_B s18_W s18_I7 s18_C8x5) (LL s18_B s18_W s18_I7 s18_C8x6)))) (LN (LL s18_B s18_W s18_I7 s18_C8x7) (LL s18_B s18_W s18_I7 s18_C8x8))) (LN (LN (LN (LN (LL s18_B s18_W s18_I7 s18_C8x9) (LL s18_B s18_W s18_I7 s18_C8x10)) (LN (LL s18_B s18_W s18_I7 s18_C8x11) (LL s18_B s18_W s18_I7 s18_C8x12))) (LN (LN (LL s18_B s18_W s18_I7 s18_C8x13) (LL s18_B s18_W s18_I7 s18_C8x14)) (LN (LL s18_B s18_W s18_I7 s18_C8x15) (LL s18_B s18_W s18_I7 s18_C8x16)))) (LN (LL s18_B s18_W s18_I7 s18_C8x17) (LN (LL s18_B s18_W s18_I7 s18_C8x18) (LL s18_B s18_W s18_I7 s18_C8x19))))) (LN (LN (LN (LN (LL s18_B s18_W s18_I7 s18_C8x20) (LL s18_B s18_W s18_I7 s18_C8x21)) (LN (LN (LL s18_B s18_W s18_I7 s18_C8x22) (LL s18_B s18_W s18_I7 s18_C8x23)) (LL s18_B s18_W s18_I7 s18_C8x24))) (LN (LN (LN (LL s18_B s18_W s18_I7 s18_C8x25) (LL s18_B s18_W s18_I7 s18_C8x26)) (LL s18_B s18_W s18_I7 s18_C8x27)) (LN (LL s18_B s18_W s18_I7 s18_C8x28) (LN (LL s18_B s18_W s18_I7 s18_C8x29) (LL s18_B s18_W s18_I7 s18_C8x30))))) (LN (LN (LN (LN (LL s18_B s18_W s18_I7 s18_C8x31) (LL s18_B s18_W s18_I7 s18_C8x32)) (LL s18_B s18_W s18_I7 s18_C8x33)) (LN (LL s18_B s18_W s18_I7 s18_C8x34) (LL s18_B s18_W s18_I7 s18_C8x35))) (LN (LN (LN (LL s18_B s18_W s18_I7 s18_C8x36) (LL s18_B s18_W s18_I7 s18_C8x37)) (LN (LL s18_B s18_W s18_I7 s18_C8x38) (LL s18_B s18_W s18_I7 s18_C8x39))) (LN (LN (LL s18_B s18_W s18_I7 s18_C8x40) (LL s18_B s18_W s18_I7 s18_C8x41)) (LN (LL s18_B s18_W s18_I7 s18_C8x42) (LL s18_B s18_W s18_I7 s18_C8x43)))))))
noncomputable def s18_G9x0 : List StP :=[([w120,w0,w8,w3,w14,w183],[0,2,3,5,6,10,12,4,8,24,14,11,29,30,1,7,31,86,88,89,85,87]),([w90,w0,w8,w3,w14,w183],[0,2,3,5,6,18,1,4,15,33,9,16,14,29,13,7,30,42,86,88,106,87])]
noncomputable def s18_G9x1 : List StP :=[([w201,w0,w8,w3,w14,w183],[0,1,2,3,8,5,18,12,14,27,16,24,15,19,25,4,17,28,88,85,86,87]),([w47,w0,w8,w3,w14,w183],[0,1,3,5,6,15,4,9,10,23,19,18,12,30,13,2,29,32,86,88,90,87]),([w9,w0,w8,w3,w14,w183],[0,3,4,5,21,23,9,10,30,16,15,29,19,12,13,1,2,38,86,96,87,88]),([w5,w0,w8,w3,w14,w183],[0,3,4,5,6,9,7,1,2,29,19,18,35,12,13,14,11,10,30,38,86,100,87,88]),([w15,w0,w8,w3,w14,w183],[0,3,4,5,6,7,24,1,10,12,16,35,14,2,30,39,86,104,87,88]),([w0,w27,w8,w3,w14,w183],[0,1,3,5,6,8,2,4,23,9,16,12,13,11,15,29,10,44,86,88,108,87]),([w0,w8,w7,w3,w14,w183],[0,3,4,5,6,7,12,2,30,15,18,24,14,11,1,39,10,86,109,87,88]),([w0,w8,w72,w3,w14,w183],[0,1,2,5,8,6,18,3,7,14,9,40,16,13,15,4,12,45,87,88,110,86])]
noncomputable def s18_G9x2 : List StP :=[([w240,w0,w8,w3,w14,w183],[0,1,2,4,23,8,18,17,13,6,16,24,7,15,25,3,5,26,87,85,86,88]),([w78,w0,w8,w3,w14,w183],[0,1,2,5,6,10,3,30,4,9,27,11,15,13,34,12,7,88,87,92,95,86]),([w29,w0,w8,w3,w14,w183],[0,1,3,5,21,2,12,29,8,11,7,24,19,16,15,27,4,32,10,88,86,99,98,87]),([w13,w0,w8,w3,w14,w183],[0,2,3,5,6,10,12,1,7,15,24,17,23,11,27,4,31,30,88,86,103,102,87]),([w0,w8,w3,w133,w14,w183],[0,2,4,5,6,10,3,35,14,7,24,17,8,11,33,15,1,9,41,86,87,92,111,102,88])]
noncomputable def s18_G9x3 : List StP :=[([w413,w0,w8,w3,w14,w183],[0,1,3,4,7,8,5,9,21,16,11,12,13,14,15,2,19,22,86,85,87,88]),([w100,w0,w8,w3,w14,w183],[0,1,4,5,6,7,30,3,18,12,11,15,13,14,2,9,37,86,87,92,94,88]),([w95,w0,w8,w3,w14,w183],[0,2,4,5,6,7,1,3,10,24,30,11,33,14,35,9,36,87,86,101,102,88]),([w0,w6,w8,w3,w14,w183],[0,1,4,5,8,6,27,3,2,12,19,10,7,16,13,15,9,18,43,86,87,107,88]),([w0,w8,w3,w14,w16,w183],[0,2,3,5,6,9,7,16,30,18,27,12,8,13,23,1,4,42,86,88,102,113,87]),([w0,w8,w3,w14,w119,w183],[0,1,3,5,6,8,9,29,10,7,18,12,13,15,27,2,4,44,86,88,98,114,87]),([w0,w8,w3,w14,w183,w185],[0,2,3,4,23,9,10,21,15,40,11,29,12,13,1,5,46,86,85,102,87,88])]
noncomputable def s18_G9x4 : List StP :=[([w24,w0,w8,w3,w14,w183],[0,1,2,5,6,15,7,11,12,14,10,30,33,3,4,34,87,88,91,86]),([w0,w8,w3,w14,w183,w256],[0,1,3,4,15,27,24,19,16,6,12,11,7,30,2,5,47,86,85,98,87,88])]
noncomputable def s18_G9x5 : List StP :=[([w380,w0,w8,w3,w14,w183],[0,2,3,4,7,13,16,5,15,17,18,9,12,14,19,1,6,20,86,85,87,88]),([w117,w0,w8,w3,w14,w183],[0,2,4,5,6,7,10,9,8,12,11,15,13,14,35,1,3,36,86,87,92,93,88]),([w4,w0,w8,w3,w14,w183],[0,1,4,5,6,7,8,2,9,35,10,24,16,14,15,3,37,18,87,86,97,98,88]),([w26,w0,w8,w3,w14,w183],[0,2,4,5,6,27,9,1,18,12,30,16,40,7,13,3,35,41,86,87,105,88]),([w0,w8,w3,w10,w14,w183],[0,1,4,5,8,21,23,18,9,11,24,29,19,15,2,3,43,86,87,92,112,98,88]),([w0,w8,w3,w14,w12,w183],[0,1,2,5,8,6,18,4,12,27,25,16,33,15,3,45,7,92,87,88,115,86]),([w0,w8,w3,w14,w183,w315],[0,1,2,4,15,7,11,5,13,40,10,24,30,14,3,17,48,85,92,87,86,88]),([w0,w8,w3,w14,w183,w190],[0,1,2,3,8,17,18,12,40,14,27,16,24,15,4,5,49,85,88,86,87])]
noncomputable def s18_D9 : BTree StP :=(BN (BN (BN (BN (BN (BL s18_G9x0) (BL s18_G9x1)) (BL s18_G9x2)) (BL ([] : List StP))) (BL s18_G9x3)) (BN (BL s18_G9x4) (BL s18_G9x5)))
set_option maxHeartbeats 0 in theorem s18_C9x0 : K true s18_T s18_t 8 s18_D8 s18_G9x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C9x1 : K true s18_T s18_t 8 s18_D8 s18_G9x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C9x2 : K true s18_T s18_t 8 s18_D8 s18_G9x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C9x3 : K true s18_T s18_t 8 s18_D8 s18_G9x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C9x4 : K true s18_T s18_t 8 s18_D8 s18_G9x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C9x5 : K true s18_T s18_t 8 s18_D8 s18_G9x5 = true := by decide +kernel
theorem s18_I9 : LevelNT true s18_T 9 s18_D9 := (LN (LN (LN (LN (LN (LL s18_B s18_W s18_I8 s18_C9x0) (LL s18_B s18_W s18_I8 s18_C9x1)) (LL s18_B s18_W s18_I8 s18_C9x2)) levelEmpty) (LL s18_B s18_W s18_I8 s18_C9x3)) (LN (LL s18_B s18_W s18_I8 s18_C9x4) (LL s18_B s18_W s18_I8 s18_C9x5)))
noncomputable def s18_G10x0 : List StP :=[([w0,w8,w3,w14,w183],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,85])]
noncomputable def s18_D10 : BTree StP :=(BL s18_G10x0)
set_option maxHeartbeats 0 in theorem s18_C10x0 : K true s18_T s18_t 9 s18_D9 s18_G10x0 = true := by decide +kernel
theorem s18_I10 : LevelNT true s18_T 10 s18_D10 := (LL s18_B s18_W s18_I9 s18_C10x0)
theorem s18_L : LowN true s18_R s18_T 11 := lowSearchT s18_B s18_I10 48 (rfl)
def stop_T : Nat := 0xc07fc7705075c7c0c07fc7705075c7c
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,5,13),(4,0,16),(5,0,32)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,11,[5,3,1,2,4])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) stop_B s18_B s18_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def stop_t : Tabs := (1,17,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RL (2,0)) (RL (45,13))) (RL (24,56))) (RN (RL (3,35)) (RL (5,7)))) (RN (RN (RL (3,19)) (RL (59,51))) (RN (RL (6,7)) (RL (32,40))))) (RN (RN (RN (RL (3,7)) (RL (24,25))) (RN (RL (5,13)) (RL (16,20)))) (RN (RN (RL (44,60)) (RL (59,57))) (RN (RL (44,40)) (RL (34,35)))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D10 : BTree StP := BL []
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := levelEmpty
noncomputable def stop_G11x0 : List StP :=[([w0,w8,w3,w14,w183,w586],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18])]
noncomputable def stop_D11 : BTree StP :=(BL stop_G11x0)
set_option maxHeartbeats 0 in theorem stop_C11x0 : K true stop_T stop_t 10 stop_D10 stop_G11x0 = true := by decide +kernel
theorem stop_I11 : LevelNT true stop_T 11 stop_D11 := (LL stop_B stop_W stop_I10 stop_C11x0)
theorem stop_L : LowN true stop_R stop_T 12 := lowSearchT stop_B stop_I11 47 (rfl)

def target (x : Fin 6 → Bool) : Bool := (17579805032301765507 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 324290164296581945500902544958446674819
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  have heq : neg graphF = graph := by decide +kernel
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using heq
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨0, by omega⟩ ⟨2, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨2, by omega⟩ ⟨7, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨7, by omega⟩ ⟨47, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨2, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨7, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨47, by omega⟩ graphF = false := by decide +kernel
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList, List.map_ofFn]
  rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graphF = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]
  rfl
theorem countP_part {α : Type} (p : α → Bool) (l : List α) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases p x <;> simp <;> omega
theorem goal_eq (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates theInputs).getD C.output zero = graphF := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let r : Row := ⟨j, hj⟩
  exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have b := baseOK_ok stop_B
  have geq := goal_eq C legal computes
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [geq] at out
  unfold Repr at out
  rw [nrm_graphF] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u:=true) C.gates theInputs legal (by simp) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.ess a (List.mem_toFinset.mp ha)
      exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes (low : LowN true [0,1,2,3,4,5] stop_T 12) :
    ∀ k, k < 12 → ¬Live true graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 14 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hnot : 2 ≤ C.gates.countP isNot := two_drops_implies_two_nots
    (fun g hg => (legal g hg).1) hle01 hle12 hle23 hT0 hT1 hT2 hT3 (goal_eq C legal correct)
  have hpart := countP_part isNot C.gates
  obtain ⟨k, hk, run⟩ := physical_true C legal correct
  exact excludes stop_L k (by omega) run
end LB


namespace Main
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def tableWitness : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [11]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [14, 8]⟩, ⟨.or, [15, 9]⟩, ⟨.or, [14, 6]⟩, ⟨.not, [17]⟩, ⟨.or, [16, 18]⟩], 19⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 14 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_127894__k14

theorem PEqualNP.Outside.V_meta_127894__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17579805032301765507 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17579805032301765507 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127894__k14.Main.upper, PEqualNP.Outside.V_meta_127894__k14.LB.lower⟩
