import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127908__k13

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
def w9:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w10:=0x70707070707070707070707070707070
def w11:=0x50505050505050505050505050505050
def w12:=0x88888888888888888888888888888888
def w13:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w14:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w15:=0x22222222222222222222222222222222
def w16:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w17:=0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w18:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w19:=0xfafafafafafafafafafafafafafafafa
def w20:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w21:=0x32323232323232323232323232323232
def w22:=0x54545454545454545454545454545454
def w23:=0xcae0cae0cae0cae0cae0cae0cae0cae
def w24:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w25:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w26:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w27:=0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w28:=0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w29:=0xf3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0
def w30:=0xfc00fc00fc00fc00fc00fc00fc00fc00
def w31:=0x88aa88aa88aa88aa88aa88aa88aa88aa
def w32:=0xa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa
def w33:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w34:=0xeecceecceecceecceecceecceecceecc
def w35:=0xf000f000f000f000f000f000f000f00
def w36:=0x33003300330033003300330033003300
def w37:=0xfcccfcccfcccfcccfcccfcccfcccfccc
def w38:=0xf000f000f000f000f000f000f000f0
def w39:=0xf000f000f000f000f000f000f000f000
def w40:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w41:=0xffccffccffccffccffccffccffccffcc
def w42:=0x300030003000300030003000300030
def w43:=0xeeeeee00eeeeee00eeeeee00eeeeee00
def w44:=0xfff00000fff00000fff00000fff00000
def w45:=0xf0eefe00f0eefe00f0eefe00f0eefe
def w46:=0xeeee0000eeee0000eeee0000eeee0000
def w47:=0xff30ff30ff30ff30ff30ff30ff30ff30
def w48:=0xee0e0000ee0e0000ee0e0000ee0e0000
def w49:=0xee30ee30ee30ee30ee30ee30ee30ee30
def w50:=0xff0f0000ff0f0000ff0f0000ff0f0000
def w51:=0xeeeecccceeeecccceeeecccceeeecccc
def w52:=0xeef0eef0eef0eef0eef0eef0eef0eef0
def w53:=0xeefe00f0eefe00f0eefe00f0eefe00f0
def w54:=0xee20ee20ee20ee20ee20ee20ee20ee20
def w55:=0xe0e00000e0e00000e0e00000e0e0000
def w56:=0x1110ff301110ff301110ff301110ff30
def w57:=0xf0f00000f0f00000f0f00000f0f0000
def w58:=0xeeee0000eeee0000eeee0000eeee
def w59:=0xf000fe00f000fe00f000fe00f000fe
def w60:=0xff0fff00ff0fff00ff0fff00ff0fff00
def w61:=0xee00ee00ee00ee00ee00ee00ee00ee
def w62:=0xffff0000ffff0000ffff0000ffff0000
def w63:=0xe0eeee00e0eeee00e0eeee00e0eeee
def w64:=0xffffccccffffccccffffccccffffcccc
def w65:=0xff0eff00ff0eff00ff0eff00ff0eff00
def w66:=0xee00ee00ee00ee00ee00ee00ee00ee00
def w67:=0xfe003000fe003000fe003000fe0030
def w68:=0xffe0ffc0ffe0ffc0ffe0ffc0ffe0ffc0
def w69:=0xffeeff00ffeeff00ffeeff00ffeeff00
def w70:=0xeee0ee00eee0ee00eee0ee00eee0ee00
def w71:=0xffecffccffecffccffecffccffecffcc
def w72:=0xee0eee00ee0eee00ee0eee00ee0eee00
def w73:=0xffeeffccffeeffccffeeffccffeeffcc
def w74:=0xffe0ff00ffe0ff00ffe0ff00ffe0ff00
def w75:=0xe0e0eeeee0e0eeeee0e0eeeee0e0eeee
def w76:=0xe000e000e000e000e000e000e000e
def w77:=0xee0eee0eee0eee0eee0eee0eee0eee0e
def w78:=0xce00ce00ce00ce00ce00ce00ce00ce
def w79:=0x11ee11cc11ee11cc11ee11cc11ee11cc
def w80:=0xffe0ffeeffe0ffeeffe0ffeeffe0ffee
def w81:=0xffffff00ffffff00ffffff00ffffff00
def w82:=0x33303330333033303330333033303330
def w83:=0xeefe0030eefe0030eefe0030eefe0030
def w84:=0xfefe3030fefe3030fefe3030fefe3030
def w85:=0xe0eeeee0e0eeeee0e0eeeee0e0eeeee
def w86:=0xff0effeeff0effeeff0effeeff0effee
def w87:=0xfff1ffc0fff1ffc0fff1ffc0fff1ffc0
def w88:=0xfff0ff30fff0ff30fff0ff30fff0ff30
def w89:=0xffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe0
def w90:=0xf0f0fefef0f0fefef0f0fefef0f0fefe
def w91:=0xff00ffeeff00ffeeff00ffeeff00ffee
def w92:=0xf0f00030f0f00030f0f00030f0f00030
def w93:=0xee000000ee000000ee000000ee0000
def w94:=0xff00cc00ff00cc00ff00cc00ff00cc
def w95:=0xff000000ff000000ff000000ff0000
def w96:=0xe000ee00e000ee00e000ee00e000ee
def w97:=0xeeeeeecceeeeeecceeeeeecceeeeeecc
def w98:=0xefefef00efefef00efefef00efefef00
def w99:=0x32323230323232303232323032323230
def w100:=0xf1f1f100f1f1f100f1f1f100f1f1f100
def w101:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
def w102:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def w103:=0x1f1f00001f1f00001f1f00001f1f0000
def w104:=0x1f1f1f001f1f1f001f1f1f001f1f1f00
def w105:=0xe0e0e000e0e0e000e0e0e000e0e0e000
def w106:=0x33033300330333003303330033033300
def w107:=0xfefefe00fefefe00fefefe00fefefe00
def w108:=0xeeceeeceeeceeeceeeceeeceeeceeece
def w109:=0xfe00f000fe00f000fe00f000fe00f0
def w110:=0xe0f00030e0f00030e0f00030e0f00030
def w111:=0xcf00cc00cf00cc00cf00cc00cf00cc
def w112:=0x11ee110011ee110011ee110011ee1100
def w113:=0xeee0eee0eee0eee0eee0eee0eee0eee0
def w114:=0xe0e0e0c0e0e0e0c0e0e0e0c0e0e0e0c0
def w115:=0xef0fee00ef0fee00ef0fee00ef0fee00
def w116:=0xff1fff00ff1fff00ff1fff00ff1fff00
def w117:=0xfefefe30fefefe30fefefe30fefefe30
def w118:=0xff300000ff300000ff300000ff300000
def w119:=0x1010f0f01010f0f01010f0f01010f0f0
def w120:=0xf0f00000f0f00000f0f00000f0f00000
def w121:=0xddddddccddddddccddddddccddddddcc
def w122:=0xfef0ee00fef0ee00fef0ee00fef0ee00
def w123:=0x11f100c011f100c011f100c011f100c0
def w124:=0xfff1ff00fff1ff00fff1ff00fff1ff00
def w125:=0xf0f01010f0f01010f0f01010f0f01010
def w126:=0xfefef0f0fefef0f0fefef0f0fefef0f0
def w127:=0xe0e00000e0e00000e0e00000e0e00000
def w128:=0xfff0ff00fff0ff00fff0ff00fff0ff00
def w129:=0xff300000ff300000ff300000ff30
def w130:=0xfe30fe30fe30fe30fe30fe30fe30fe30
def w131:=0x10101030101010301010103010101030
def w132:=0xf1f10000f1f10000f1f10000f1f10000
def w133:=0xe0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c0
def w134:=0xfeeef0c0feeef0c0feeef0c0feeef0c0
def w135:=0xfff01110fff01110fff01110fff01110
def w136:=0xccfcccfcccfcccfcccfcccfcccfcccfc
def w137:=0xe00ee000e00ee000e00ee000e00ee
def w138:=0xeeeee000eeeee000eeeee000eeeee
def w139:=0xe0e0e000e0e0e000e0e0e000e0e0e00
def w140:=0x11f1000011f1000011f1000011f10000
def w141:=0xff0eff0eff0eff0eff0eff0eff0eff0e
def w142:=0xfff0ff10fff0ff10fff0ff10fff0ff10
def w143:=0xdddddd00dddddd00dddddd00dddddd00
def w144:=0xfe00fc00fe00fc00fe00fc00fe00fc
def w145:=0xe0effce0e0effce0e0effce0e0effce
def w146:=0xfff0ffc0fff0ffc0fff0ffc0fff0ffc0
def w147:=0xf1f1c0c0f1f1c0c0f1f1c0c0f1f1c0c0
def w148:=0xfffeff30fffeff30fffeff30fffeff30
def w149:=0xcfcfcccccfcfcccccfcfcccccfcfcccc
def w150:=0xffcfccccffcfccccffcfccccffcfcccc
def w151:=0xffcfffccffcfffccffcfffccffcfffcc
def w152:=0xf0f00000f0f00000f0f00000f0f0
def w153:=0xcfcfcf00cfcfcf00cfcfcf00cfcfcf00
def w154:=0xffcf0000ffcf0000ffcf0000ffcf0000
def w155:=0xffcfff00ffcfff00ffcfff00ffcfff00
def w156:=0xff003000ff003000ff003000ff0030
def w157:=0x33333300333333003333330033333300
def w158:=0xffceffceffceffceffceffceffceffce
def w159:=0xfffcffccfffcffccfffcffccfffcffcc
def w160:=0x33303300333033003330330033303300
def w161:=0xff33ff00ff33ff00ff33ff00ff33ff00
def w162:=0x33203320332033203320332033203320
def w163:=0xe0e0e0c0e0e0e0c0e0e0e0c0e0e0e0c
def w164:=0xee00eeeeee00eeeeee00eeeeee00eeee
def w165:=0xf0ff0000f0ff0000f0ff0000f0ff00
def w166:=0xeeee0e0eeeee0e0eeeee0e0eeeee0e0e
def w167:=0xffeeff0effeeff0effeeff0effeeff0e
def w168:=0x1100ffcc1100ffcc1100ffcc1100ffcc
def w169:=0xffcc0000ffcc0000ffcc0000ffcc
def w170:=0xfefefef0fefefef0fefefef0fefefef0
def w171:=0xff00f000ff00f000ff00f000ff00f0
def w172:=0x33223322332233223322332233223322
def w173:=0xddccddccddccddccddccddccddccddcc
def w174:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w175:=0xee00cc00ee00cc00ee00cc00ee00cc
def w176:=0xffff00f0ffff00f0ffff00f0ffff00f0
def w177:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w178:=0x3030ff303030ff303030ff303030ff30
def w179:=0xfff0ccc0fff0ccc0fff0ccc0fff0ccc0
def w180:=0xfefefefcfefefefcfefefefcfefefefc
def w181:=0xeeee00e0eeee00e0eeee00e0eeee00e0
def w182:=0xeeeee0e0eeeee0e0eeeee0e0eeeee0e0
def w183:=0x101010f0101010f0101010f0101010f0
def w184:=0xee00e000ee00e000ee00e000ee00e0
def w185:=0xff303030ff303030ff303030ff303030
def w186:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
def w187:=0xfcfcccccfcfcccccfcfcccccfcfccccc
def w188:=0xeeeeee00eeeeee00eeeeee00eeeeee
def w189:=0xfffcccccfffcccccfffcccccfffccccc
def w190:=0x33330030333300303333003033330030
def w191:=0x33333030333330303333303033333030
def w192:=0x55555500555555005555550055555500
def w193:=0x33332222333322223333222233332222
def w194:=0xffeeffe0ffeeffe0ffeeffe0ffeeffe0
def w195:=0xffff3030ffff3030ffff3030ffff3030
def w196:=0xffff0050ffff0050ffff0050ffff0050
def w197:=0xa0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0
def w198:=0x5f0f00005f0f00005f0f00005f0f0000
def w199:=0xfef0fef0fef0fef0fef0fef0fef0fef0
def w200:=0xff00fff0ff00fff0ff00fff0ff00fff0
def w201:=0xaaaaaafaaaaaaafaaaaaaafaaaaaaafa
def w202:=0xf0f000f0f0f000f0f0f000f0f0f000f0
def w203:=0xf0f0fff0f0f0fff0f0f0fff0f0f0fff0
def w204:=0xccccffccccccffccccccffccccccffcc
def w205:=0xf0fff000f0fff000f0fff000f0fff00
def w206:=0x3f0f33003f0f33003f0f33003f0f3300
def w207:=0x5f0f55005f0f55005f0f55005f0f5500
def w208:=0xf0f0f000f0f0f000f0f0f000f0f0f0
def w209:=0x10f010f010f010f010f010f010f010f0
def w210:=0x33222222332222223322222233222222
def w211:=0x3030000030300000303000003030
def w212:=0xffafffaaffafffaaffafffaaffafffaa
def w213:=0xcfcccfcccfcccfcccfcccfcccfcccfcc
def w214:=0xffccccccffccccccffccccccffcccccc
def w215:=0xffeeeeeeffeeeeeeffeeeeeeffeeeeee
def w216:=0xcfcf0000cfcf0000cfcf0000cfcf0000
def w217:=0xff0fcc0cff0fcc0cff0fcc0cff0fcc0c
def w218:=0x33330000333300003333000033330000
def w219:=0xddddccccddddccccddddccccddddcccc
def w220:=0xf0f0f000f0f0f000f0f0f000f0f0f00
def w221:=0x55055500550555005505550055055500
def w222:=0x33030000330300003303000033030000
def w223:=0xff0ff000ff0ff000ff0ff000ff0ff000
def w224:=0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def w225:=0x222222002222220022222200222222
def w226:=0xff222222ff222222ff222222ff222222
def w227:=0xfff00000fff00000fff00000fff0
def w228:=0xffaf0000ffaf0000ffaf0000ffaf0000
def w229:=0xc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0
def w230:=0x3f0f00003f0f00003f0f00003f0f0000
def w231:=0xff50ff50ff50ff50ff50ff50ff50ff50
def w232:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w233:=0xffaa0000ffaa0000ffaa0000ffaa
def w234:=0xff0faa0aff0faa0aff0faa0aff0faa0a
def w235:=0x55005500550055005500550055005500
def w236:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w237:=0xfffaffaafffaffaafffaffaafffaffaa
def w238:=0xccffccccccffccccccffccccccffcccc
def w239:=0xfff0aaa0fff0aaa0fff0aaa0fff0aaa0
def w240:=0xffffffccffffffccffffffccffffffcc
def w241:=0xffafff00ffafff00ffafff00ffafff00
def w242:=0xff000000ff000000ff000000ff00
def w243:=0xafaf0000afaf0000afaf0000afaf0000
def w244:=0xffff0000ffff0000ffff0000ffff00
def w245:=0xff000000ff000000ff000000ff000000
def w246:=0x55505500555055005550550055505500
def w247:=0xf3f03300f3f03300f3f03300f3f03300
def w248:=0xf5f05500f5f05500f5f05500f5f05500
def w249:=0x33f300f033f300f033f300f033f300f0
def w250:=0x11ff000011ff000011ff000011ff0000
def w251:=0xfff00000fff00000fff00000fff0000
def w252:=0xff30ff00ff30ff00ff30ff00ff30ff00
def w253:=0x55f500f055f500f055f500f055f500f0
def w254:=0xf0f0ff00f0f0ff00f0f0ff00f0f0ff00
def w255:=0xffeeccccffeeccccffeeccccffeecccc
def w256:=0xf0ff0000f0ff0000f0ff0000f0ff0000
def w257:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
def w258:=0xcf00cf00cf00cf00cf00cf00cf00cf00
def w259:=0x330000003300000033000000330000
def w260:=0xf0ff0f00f0ff0f00f0ff0f00f0ff0f0
def w261:=0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
def w262:=0xfffaff00fffaff00fffaff00fffaff00
def w263:=0xfffcff00fffcff00fffcff00fffcff00
def w264:=0xf0f0f000f0f0f000f0f0f000f0f0f000
def w265:=0xfff0ffa0fff0ffa0fff0ffa0fff0ffa0
def w266:=0xf0000000f0000000f0000000f0
def w267:=0x55550000555500005555000055550000
def w268:=0xff55ff00ff55ff00ff55ff00ff55ff00
def w269:=0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00
def w270:=0xaafaaafaaafaaafaaafaaafaaafaaafa
def w271:=0xf000f0f0f000f0f0f000f0f0f000f0f0
def w272:=0xf5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0
def w273:=0xccccfcfcccccfcfcccccfcfcccccfcfc
def w274:=0x55505550555055505550555055505550
def w275:=0xffcc0000ffcc0000ffcc0000ffcc0000
def w276:=0xfcfc0000fcfc0000fcfc0000fcfc
def w277:=0xffaaaaaaffaaaaaaffaaaaaaffaaaaaa
def w278:=0x500050005000500050005000500050
def w279:=0xff00aa00ff00aa00ff00aa00ff00aa
def w280:=0xfa00fa00fa00fa00fa00fa00fa00fa
def w281:=0xc0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0
def w282:=0xffaa0000ffaa0000ffaa0000ffaa0000
def w283:=0xf0000000f0000000f0000000f00000
def w284:=0xf00ff000f00ff000f00ff000f00ff00
def w285:=0xccff0000ccff0000ccff0000ccff0000
def w286:=0xfafa0000fafa0000fafa0000fafa0000
def w287:=0xfcfc0000fcfc0000fcfc0000fcfc0000
def w288:=0x30300000303000003030000030300000
def w289:=0xaaff0000aaff0000aaff0000aaff0000
def w290:=0xffff5050ffff5050ffff5050ffff5050
def w291:=0xfafa0000fafa0000fafa0000fafa
def w292:=0xa0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0
def w293:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def w294:=0xffff0f00ffff0f00ffff0f00ffff0f00
def w295:=0xffff3300ffff3300ffff3300ffff3300
def w296:=0xffff5500ffff5500ffff5500ffff5500
def w297:=0xfffff000fffff000fffff000fffff000
def w298:=0xffffffff00000000ffffffff00000000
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
def s2_T : Nat := 0xbcbcbcbcbcbcbcbcbcbcbcbcbcbcbcbc
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,6,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (2,0)) (RL (3,1))) (RL (5,1))) (RN (RN (RL (2,6)) (RL (4,6))) (RL (7,6)))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D0 : BTree StP := BL []
theorem s2_I0 : LevelNT true s2_T 0 s2_D0 := levelEmpty
noncomputable def s2_G1x0 : List StP :=[([w9,w3],[1,6]),([w10,w8],[1,6])]
noncomputable def s2_D1 : BTree StP :=(BL s2_G1x0)
set_option maxHeartbeats 0 in theorem s2_C1x0 : K true s2_T s2_t 0 s2_D0 s2_G1x0 = true := by decide +kernel
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := (LL s2_B s2_W s2_I0 s2_C1x0)
noncomputable def s2_G2x0 : List StP :=[([w5,w8,w3],[2,3,1]),([w11,w8,w3],[1,6,2]),([w12,w8,w3],[0,2,3,5,4]),([w13,w8,w3],[0,1,6,3,4])]
noncomputable def s2_D2 : BTree StP :=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := by decide +kernel
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
noncomputable def s2_G3x0 : List StP :=[([w0,w8,w3],[0,1,2,3,4,5,6])]
noncomputable def s2_D3 : BTree StP :=(BL s2_G3x0)
set_option maxHeartbeats 0 in theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := by decide +kernel
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0x28282828282828282828282828282828
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,6,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RL (3,1)) (RL (5,1))) (RL (5,4))) (RN (RN (RL (3,2)) (RL (5,7))) (RL (3,7)))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D0 : BTree StP := BL []
theorem s3_I0 : LevelNT true s3_T 0 s3_D0 := levelEmpty
noncomputable def s3_G1x0 : List StP :=[([w14,w15],[1,3]),([w12,w13],[1,6])]
noncomputable def s3_D1 : BTree StP :=(BL s3_G1x0)
set_option maxHeartbeats 0 in theorem s3_C1x0 : K true s3_T s3_t 0 s3_D0 s3_G1x0 = true := by decide +kernel
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := (LL s3_B s3_W s3_I0 s3_C1x0)
noncomputable def s3_G2x0 : List StP :=[([w14,w0,w8],[0,1,6,2,3]),([w15,w0,w3],[0,4,5,2,3]),([w12,w0,w3],[0,4,5,2,3]),([w13,w0,w8],[0,1,6,2,3])]
noncomputable def s3_D2 : BTree StP :=(BL s3_G2x0)
set_option maxHeartbeats 0 in theorem s3_C2x0 : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := by decide +kernel
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_C2x0)
noncomputable def s3_G3x0 : List StP :=[([w0,w8,w3],[0,1,2,3,4,5,6])]
noncomputable def s3_D3 : BTree StP :=(BL s3_G3x0)
set_option maxHeartbeats 0 in theorem s3_C3x0 : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := by decide +kernel
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LL s3_B s3_W s3_I2 s3_C3x0)
theorem s3_L : LowN true s3_R s3_T 4 := lowSearchT s3_B s3_I3 63 (rfl)
def s4_T : Nat := 0x2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := []
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  intro s hs; cases hs
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s4_t : Tabs := (0,5,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RL (2,0)) (RL (5,4))) (RL (2,6))) (RN (RL (5,7)) (RL (5,1)))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D0 : BTree StP := BL []
theorem s4_I0 : LevelNT true s4_T 0 s4_D0 := levelEmpty
noncomputable def s4_G1x0 : List StP :=[([w8,w16],[1,2]),([w17,w3],[1,5])]
noncomputable def s4_D1 : BTree StP :=(BL s4_G1x0)
set_option maxHeartbeats 0 in theorem s4_C1x0 : K true s4_T s4_t 0 s4_D0 s4_G1x0 = true := by decide +kernel
theorem s4_I1 : LevelNT true s4_T 1 s4_D1 := (LL s4_B s4_W s4_I0 s4_C1x0)
noncomputable def s4_G2x0 : List StP :=[([w15,w8,w3],[3,4,2]),([w11,w8,w3],[0,1,2,3,5]),([w13,w8,w3],[1,2,4]),([w8,w7,w3],[0,3,4,1,5])]
noncomputable def s4_D2 : BTree StP :=(BL s4_G2x0)
set_option maxHeartbeats 0 in theorem s4_C2x0 : K true s4_T s4_t 1 s4_D1 s4_G2x0 = true := by decide +kernel
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := (LL s4_B s4_W s4_I1 s4_C2x0)
noncomputable def s4_G3x0 : List StP :=[([w0,w8,w3],[0,1,2,3,4,5])]
noncomputable def s4_D3 : BTree StP :=(BL s4_G3x0)
set_option maxHeartbeats 0 in theorem s4_C3x0 : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := by decide +kernel
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LL s4_B s4_W s4_I2 s4_C3x0)
theorem s4_L : LowN true s4_R s4_T 4 := lowSearchT s4_B s4_I3 63 (rfl)
def s5_T : Nat := 0x6060606060606060606060606060606
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := []
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  intro s hs; cases hs
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s5_t : Tabs := (0,6,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RL (1,0)) (RL (2,0))) (RL (1,5))) (RN (RN (RL (1,3)) (RL (2,3))) (RL (2,6)))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D0 : BTree StP := BL []
theorem s5_I0 : LevelNT true s5_T 0 s5_D0 := levelEmpty
noncomputable def s5_G1x0 : List StP :=[([w14,w18],[1,6]),([w19,w20],[1,6])]
noncomputable def s5_D1 : BTree StP :=(BL s5_G1x0)
set_option maxHeartbeats 0 in theorem s5_C1x0 : K true s5_T s5_t 0 s5_D0 s5_G1x0 = true := by decide +kernel
theorem s5_I1 : LevelNT true s5_T 1 s5_D1 := (LL s5_B s5_W s5_I0 s5_C1x0)
noncomputable def s5_G2x0 : List StP :=[([w14,w8,w3],[0,2,5,3,4]),([w18,w0,w3],[0,1,6,3,4]),([w0,w3,w20],[0,1,6,3,4]),([w8,w3,w19],[0,2,5,3,4])]
noncomputable def s5_D2 : BTree StP :=(BL s5_G2x0)
set_option maxHeartbeats 0 in theorem s5_C2x0 : K true s5_T s5_t 1 s5_D1 s5_G2x0 = true := by decide +kernel
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := (LL s5_B s5_W s5_I1 s5_C2x0)
noncomputable def s5_G3x0 : List StP :=[([w0,w8,w3],[0,1,2,3,4,5,6])]
noncomputable def s5_D3 : BTree StP :=(BL s5_G3x0)
set_option maxHeartbeats 0 in theorem s5_C3x0 : K true s5_T s5_t 2 s5_D2 s5_G3x0 = true := by decide +kernel
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := (LL s5_B s5_W s5_I2 s5_C3x0)
theorem s5_L : LowN true s5_R s5_T 4 := lowSearchT s5_B s5_I3 63 (rfl)
def s6_T : Nat := 0x98989898989898989898989898989898
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  intro s hs; cases hs
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s6_t : Tabs := (0,5,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RL (3,1)) (RL (4,0))) (RL (3,2))) (RN (RL (4,6)) (RL (4,5)))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D0 : BTree StP := BL []
theorem s6_I0 : LevelNT true s6_T 0 s6_D0 := levelEmpty
noncomputable def s6_G1x0 : List StP :=[([w21,w0],[1,5]),([w22,w8],[1,2])]
noncomputable def s6_D1 : BTree StP :=(BL s6_G1x0)
set_option maxHeartbeats 0 in theorem s6_C1x0 : K true s6_T s6_t 0 s6_D0 s6_G1x0 = true := by decide +kernel
theorem s6_I1 : LevelNT true s6_T 1 s6_D1 := (LL s6_B s6_W s6_I0 s6_C1x0)
noncomputable def s6_G2x0 : List StP :=[([w4,w0,w8],[3,4,2]),([w11,w0,w8],[1,2,4]),([w0,w8,w19],[0,1,2,3,5]),([w0,w8,w20],[0,3,4,1,5])]
noncomputable def s6_D2 : BTree StP :=(BL s6_G2x0)
set_option maxHeartbeats 0 in theorem s6_C2x0 : K true s6_T s6_t 1 s6_D1 s6_G2x0 = true := by decide +kernel
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := (LL s6_B s6_W s6_I1 s6_C2x0)
noncomputable def s6_G3x0 : List StP :=[([w0,w8,w3],[0,1,2,3,4,5])]
noncomputable def s6_D3 : BTree StP :=(BL s6_G3x0)
set_option maxHeartbeats 0 in theorem s6_C3x0 : K true s6_T s6_t 2 s6_D2 s6_G3x0 = true := by decide +kernel
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := (LL s6_B s6_W s6_I2 s6_C3x0)
theorem s6_L : LowN true s6_R s6_T 4 := lowSearchT s6_B s6_I3 63 (rfl)
def s7_T : Nat := 0x6a406a406a406a406a406a406a406a4
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,1,9)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[2,1,3]),(0xcccccccccccccccccccccccccccccccc,4,[3,0,2]),(0x33333333333333333333333333333333,4,[0,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[3,1,0]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0,2,1])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s7_B s1_B s1_L rfl,mkSliceN (w:=2) s7_B s2_B s2_L rfl,mkSlice (w:=0) s7_B s3_B s3_L rfl,mkSlice (w:=0) s7_B s4_B s4_L rfl,mkSlice (w:=8) s7_B s5_B s5_L rfl,mkSlice (w:=0) s7_B s6_B s6_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (0,[])) (RL (4,[(1,1,2)]))) (RL (2,[(2,0,1)]))) (RN (RN (RL (4,[])) (RL (4,[(2,0,2),(2,1,2)]))) (RL (5,[(3,1,2)])))) (RN (RN (RN (RL (2,[])) (RL (3,[(3,0,2)]))) (RL (0,[(3,0,1)]))) (RN (RN (RL (1,[(3,0,1)])) (RL (3,[(3,0,2),(1,1,3)]))) (RL (2,[(0,0,2)]))))) (RN (RN (RN (RN (RL (1,[])) (RL (5,[(1,1,2)]))) (RL (4,[(2,0,2)]))) (RN (RN (RL (5,[])) (RL (0,[(3,0,1),(2,2,3)]))) (RL (1,[(0,0,1)])))) (RN (RN (RN (RL (3,[])) (RL (2,[(2,0,1),(2,0,2)]))) (RL (4,[(2,1,2)]))) (RN (RL (2,[(2,0,2)])) (RL (0,[(1,0,1)]))))))
def s7_t : Tabs := (23,16,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RN (RL (2,0)) (RL (7,15))) (RN (RL (5,13)) (RL (7,6)))) (RN (RN (RL (2,6)) (RL (5,1))) (RN (RL (9,11)) (RL (5,0))))) (RN (RN (RN (RL (2,3)) (RL (9,1))) (RN (RL (9,8)) (RL (10,14)))) (RN (RN (RL (9,13)) (RL (2,11))) (RN (RL (5,4)) (RL (5,3)))))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D1 : BTree StP := BL []
theorem s7_I1 : LevelNT true s7_T 1 s7_D1 := levelEmpty
noncomputable def s7_G2x0 : List StP :=[([w14,w23],[1,10,2,6])]
noncomputable def s7_D2 : BTree StP :=(BL s7_G2x0)
set_option maxHeartbeats 0 in theorem s7_C2x0 : K true s7_T s7_t 1 s7_D1 s7_G2x0 = true := by decide +kernel
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := (LL s7_B s7_W s7_I1 s7_C2x0)
noncomputable def s7_G3x0 : List StP :=[([w24,w14,w18],[0,1,12,11,15,10,7,36,37]),([w23,w0,w3],[0,1,5,2,11,6,4,38,39])]
noncomputable def s7_D3 : BTree StP :=(BL s7_G3x0)
set_option maxHeartbeats 0 in theorem s7_C3x0 : K true s7_T s7_t 2 s7_D2 s7_G3x0 = true := by decide +kernel
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := (LL s7_B s7_W s7_I2 s7_C3x0)
noncomputable def s7_G4x0 : List StP :=[([w24,w14,w8,w3],[0,1,8,10,3,12,13,6,7,11,26,35,17,36]),([w24,w18,w0,w3],[0,1,11,12,5,10,6,7,4,2,3,24,27,28,35]),([w24,w0,w3,w20],[1,3,16,12,5,10,6,7,2,11,33,35,23,30]),([w14,w18,w0,w25],[0,1,7,5,15,11,10,4,2,25,27,20,37]),([w18,w26,w0,w3],[1,11,7,2,8,5,10,4,3,12,27,31,28,30]),([w26,w0,w3,w20],[1,3,7,2,5,10,16,8,12,11,30,34,23,27])]
noncomputable def s7_D4 : BTree StP :=(BL s7_G4x0)
set_option maxHeartbeats 0 in theorem s7_C4x0 : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := by decide +kernel
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LL s7_B s7_W s7_I3 s7_C4x0)
noncomputable def s7_G5x0 : List StP :=[([w24,w0,w8,w3],[0,1,3,11,5,6,9,7,10,12,2,21,17,23,24]),([w14,w0,w8,w3,w25],[0,1,5,7,3,8,10,9,13,14,2,11,15,17,20,25,26,18,22]),([w18,w0,w3,w25],[0,2,5,8,1,11,7,10,6,4,3,19,20,27,28,29]),([w26,w0,w8,w3],[0,1,3,4,7,2,8,5,9,10,12,17,22,30,31]),([w0,w3,w20,w25],[0,2,5,10,6,3,1,7,8,14,16,11,18,20,32,33,34])]
noncomputable def s7_D5 : BTree StP :=(BL s7_G5x0)
set_option maxHeartbeats 0 in theorem s7_C5x0 : K true s7_T s7_t 4 s7_D4 s7_G5x0 = true := by decide +kernel
theorem s7_I5 : LevelNT true s7_T 5 s7_D5 := (LL s7_B s7_W s7_I4 s7_C5x0)
noncomputable def s7_G6x0 : List StP :=[([w0,w8,w3,w25],[0,1,2,3,4,5,6,7,8,9,10,17,18,19,20,21,22])]
noncomputable def s7_D6 : BTree StP :=(BL s7_G6x0)
set_option maxHeartbeats 0 in theorem s7_C6x0 : K true s7_T s7_t 5 s7_D5 s7_G6x0 = true := by decide +kernel
theorem s7_I6 : LevelNT true s7_T 6 s7_D6 := (LL s7_B s7_W s7_I5 s7_C6x0)
theorem s7_L : LowN true s7_R s7_T 7 := lowSearchT s7_B s7_I6 5 (rfl)
def s8_T : Nat := 0x1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := []
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  intro s hs; cases hs
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s8_t : Tabs := (0,7,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RL (1,0)) (RL (4,5))) (RN (RL (2,6)) (RL (4,0)))) (RN (RN (RL (1,5)) (RL (4,6))) (RL (2,0)))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D0 : BTree StP := BL []
theorem s8_I0 : LevelNT true s8_T 0 s8_D0 := levelEmpty
noncomputable def s8_G1x0 : List StP :=[([w7,w3],[1,5])]
noncomputable def s8_D1 : BTree StP :=(BL s8_G1x0)
set_option maxHeartbeats 0 in theorem s8_C1x0 : K true s8_T s8_t 0 s8_D0 s8_G1x0 = true := by decide +kernel
theorem s8_I1 : LevelNT true s8_T 1 s8_D1 := (LL s8_B s8_W s8_I0 s8_C1x0)
noncomputable def s8_G2x0 : List StP :=[([w15,w8,w3],[0,2,3]),([w5,w0,w3],[0,2,3]),([w0,w7,w3],[2,7,1]),([w8,w7,w3],[2,3,7,4]),([w7,w3],[1,5,2,7])]
noncomputable def s8_D2 : BTree StP :=(BL s8_G2x0)
set_option maxHeartbeats 0 in theorem s8_C2x0 : K true s8_T s8_t 1 s8_D1 s8_G2x0 = true := by decide +kernel
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := (LL s8_B s8_W s8_I1 s8_C2x0)
noncomputable def s8_G3x0 : List StP :=[([w0,w8,w3],[0,1,2,3,4,5,6])]
noncomputable def s8_D3 : BTree StP :=(BL s8_G3x0)
set_option maxHeartbeats 0 in theorem s8_C3x0 : K true s8_T s8_t 2 s8_D2 s8_G3x0 = true := by decide +kernel
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := (LL s8_B s8_W s8_I2 s8_C3x0)
theorem s8_L : LowN true s8_R s8_T 4 := lowSearchT s8_B s8_I3 63 (rfl)
def s9_T : Nat := 0x6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := []
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  intro s hs; cases hs
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s9_t : Tabs := (0,8,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RL (1,0)) (RL (6,2))) (RN (RL (3,7)) (RL (3,2)))) (RN (RN (RL (6,7)) (RL (6,4))) (RN (RL (5,7)) (RL (5,4))))),RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D0 : BTree StP := BL []
theorem s9_I0 : LevelNT true s9_T 0 s9_D0 := levelEmpty
noncomputable def s9_G1x0 : List StP :=[([w0,w6],[1,2])]
noncomputable def s9_D1 : BTree StP :=(BL s9_G1x0)
set_option maxHeartbeats 0 in theorem s9_C1x0 : K true s9_T s9_t 0 s9_D0 s9_G1x0 = true := by decide +kernel
theorem s9_I1 : LevelNT true s9_T 1 s9_D1 := (LL s9_B s9_W s9_I0 s9_C1x0)
noncomputable def s9_G2x0 : List StP :=[([w18,w0,w8],[0,1,7]),([w4,w0,w3],[0,1,8]),([w0,w6],[1,2,3,5]),([w0,w6,w8],[1,2,4]),([w0,w6,w3],[1,2,3])]
noncomputable def s9_D2 : BTree StP :=(BL s9_G2x0)
set_option maxHeartbeats 0 in theorem s9_C2x0 : K true s9_T s9_t 1 s9_D1 s9_G2x0 = true := by decide +kernel
theorem s9_I2 : LevelNT true s9_T 2 s9_D2 := (LL s9_B s9_W s9_I1 s9_C2x0)
noncomputable def s9_G3x0 : List StP :=[([w0,w8,w3],[0,1,2,3,4,5,6])]
noncomputable def s9_D3 : BTree StP :=(BL s9_G3x0)
set_option maxHeartbeats 0 in theorem s9_C3x0 : K true s9_T s9_t 2 s9_D2 s9_G3x0 = true := by decide +kernel
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := (LL s9_B s9_W s9_I2 s9_C3x0)
theorem s9_L : LowN true s9_R s9_T 4 := lowSearchT s9_B s9_I3 63 (rfl)
def s10_T : Nat := 0xacacacacacacacacacacacacacacacac
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := []
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  intro s hs; cases hs
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s10_t : Tabs := (0,4,s10_C.map (mkCut true s10_Z),(RN (RN (RL (2,0)) (RL (5,1))) (RN (RL (2,6)) (RL (3,1)))),RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D1 : BTree StP := BL []
theorem s10_I1 : LevelNT true s10_T 1 s10_D1 := levelEmpty
noncomputable def s10_G2x0 : List StP :=[([w0,w8,w3],[1,2,3,4])]
noncomputable def s10_D2 : BTree StP :=(BL s10_G2x0)
set_option maxHeartbeats 0 in theorem s10_C2x0 : K true s10_T s10_t 1 s10_D1 s10_G2x0 = true := by decide +kernel
theorem s10_I2 : LevelNT true s10_T 2 s10_D2 := (LL s10_B s10_W s10_I1 s10_C2x0)
theorem s10_L : LowN true s10_R s10_T 3 := lowSearchT s10_B s10_I2 63 (rfl)
def s11_T : Nat := 0x6ac06ac06ac06ac06ac06ac06ac06ac
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0x33333333333333333333333333333333,4,[0,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[1,0,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2]),(0xcccccccccccccccccccccccccccccccc,3,[3,2,0]),(0xff00ff00ff00ff00ff00ff00ff00ff,3,[0,1,2])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s11_B s8_B s8_L rfl,mkSlice (w:=0) s11_B s3_B s3_L rfl,mkSlice (w:=0) s11_B s9_B s9_L rfl,mkSlice (w:=8) s11_B s5_B s5_L rfl,mkSliceN (w:=2) s11_B s10_B s10_L rfl,mkSlice (w:=0) s11_B s10_B s10_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (0,[])) (RL (1,[(2,0,1),(2,0,2)]))) (RL (4,[]))) (RN (RN (RL (1,[(2,0,2)])) (RL (1,[(0,0,1),(0,0,2)]))) (RL (2,[(0,1,2)])))) (RN (RN (RN (RL (2,[])) (RL (1,[(0,0,1)]))) (RL (0,[(2,0,1)]))) (RN (RL (1,[(2,0,1)])) (RL (0,[(1,0,1)]))))) (RN (RN (RN (RN (RL (1,[])) (RL (3,[(2,0,2),(2,1,2)]))) (RL (5,[]))) (RN (RN (RL (2,[(2,1,2)])) (RL (3,[(1,0,2),(1,1,2)]))) (RL (1,[(0,0,2)])))) (RN (RN (RN (RL (3,[])) (RL (3,[(1,0,2)]))) (RL (3,[(2,1,2)]))) (RN (RL (3,[(2,0,2)])) (RL (3,[(1,1,2)]))))))
def s11_t : Tabs := (22,28,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RN (RN (RL (2,0)) (RL (10,8))) (RN (RL (5,1)) (RL (9,12)))) (RN (RN (RL (5,4)) (RL (5,12))) (RL (10,14)))) (RN (RN (RN (RL (9,13)) (RL (9,8))) (RN (RL (9,0)) (RL (7,11)))) (RN (RN (RL (5,13)) (RL (2,4))) (RL (7,15))))) (RN (RN (RN (RN (RL (2,6)) (RL (3,0))) (RN (RL (3,1)) (RL (7,13)))) (RN (RN (RL (10,11)) (RL (9,1))) (RL (5,0)))) (RN (RN (RN (RL (3,11)) (RL (5,15))) (RN (RL (7,6)) (RL (2,8)))) (RN (RN (RL (9,11)) (RL (2,1))) (RL (2,14)))))),RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D2 : BTree StP := BL []
theorem s11_I2 : LevelNT true s11_T 2 s11_D2 := levelEmpty
noncomputable def s11_G3x0 : List StP :=[([w24,w14,w18],[1,10,4,14,9,6]),([w27,w26,w8,w3],[1,2,4,5,7,14,12,11,49]),([w27,w26,w3,w20],[4,11,23,18,5,7,41,49]),([w26,w0,w28,w20],[1,8,23,4,5,41,50]),([w0,w28,w20,w25],[1,8,23,5,7,16,19,50])]
noncomputable def s11_D3 : BTree StP :=(BL s11_G3x0)
set_option maxHeartbeats 0 in theorem s11_C3x0 : K true s11_T s11_t 2 s11_D2 s11_G3x0 = true := by decide +kernel
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := (LL s11_B s11_W s11_I2 s11_C3x0)
noncomputable def s11_G4x0 : List StP :=[([w24,w0,w8,w3,w20],[4,11,7,6,2,22,1,23,9,5,33,43]),([w24,w0,w3,w20],[1,23,10,4,11,7,22,6,9,5,34,43,44,33]),([w27,w0,w8,w3,w25],[0,1,2,4,22,19,10,9,5,7,24,25,43,47]),([w26,w0,w8,w3,w20],[0,4,5,7,2,12,22,1,23,9,11,43,42]),([w26,w0,w3,w20],[0,1,23,8,4,5,7,22,9,11,41,43,42,44]),([w26,w0,w3,w20,w25],[0,1,23,8,5,13,4,9,21,19,41,44])]
noncomputable def s11_G4x1 : List StP :=[([w24,w14,w8,w3],[0,1,4,5,10,2,11,6,9,34,36,29,45]),([w26,w0,w8,w3,w28],[0,1,8,5,3,2,4,7,27,41,48]),([w0,w8,w3,w29,w25],[1,4,5,6,7,2,8,3,30,37]),([w0,w8,w3,w28,w25],[0,1,5,7,8,3,2,4,27,19,25,41,48]),([w0,w3,w30,w20,w25],[5,19,23,13,6,1,4,9,22,8,28])]
noncomputable def s11_G4x2 : List StP :=[([w24,w18,w0,w3],[0,1,10,9,4,7,11,3,6,23,5,34,39,33,40]),([w14,w18,w0,w25],[0,1,8,4,7,14,9,3,19,39,35,31,46]),([w18,w26,w0,w3],[1,9,8,4,5,7,3,23,11,39,41,42,40]),([w31,w0,w8,w3,w25],[1,2,4,9,10,5,7,20,15,11,29,38]),([w32,w0,w8,w3,w25],[1,2,7,9,10,16,4,5,15,11,29,38]),([w27,w0,w3,w20,w25],[0,4,23,22,19,1,24,10,5,7,43,47]),([w0,w8,w3,w33,w25],[1,4,5,6,7,2,10,9,30,37])]
noncomputable def s11_G4x3 : List StP :=[([w18,w26,w0,w3,w25],[1,9,8,3,5,23,4,21,19,40,41]),([w26,w0,w8,w34,w3],[2,9,5,12,4,1,7,15,8,6,26])]
noncomputable def s11_D4 : BTree StP :=(BN (BN (BL s11_G4x0) (BL s11_G4x1)) (BN (BL s11_G4x2) (BL s11_G4x3)))
set_option maxHeartbeats 0 in theorem s11_C4x0 : K true s11_T s11_t 3 s11_D3 s11_G4x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C4x1 : K true s11_T s11_t 3 s11_D3 s11_G4x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C4x2 : K true s11_T s11_t 3 s11_D3 s11_G4x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C4x3 : K true s11_T s11_t 3 s11_D3 s11_G4x3 = true := by decide +kernel
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := (LN (LN (LL s11_B s11_W s11_I3 s11_C4x0) (LL s11_B s11_W s11_I3 s11_C4x1)) (LN (LL s11_B s11_W s11_I3 s11_C4x2) (LL s11_B s11_W s11_I3 s11_C4x3)))
noncomputable def s11_G5x0 : List StP :=[([w14,w0,w8,w3,w25],[0,1,4,7,8,2,5,12,13,9,6,14,29,31,35,36,37,38]),([w0,w8,w3,w20,w25],[0,4,5,19,7,2,12,22,13,1,9,23,37,30,43,32,38]),([w0,w3,w20,w25],[0,4,5,19,1,23,8,7,22,13,9,31,43,37,44,30])]
noncomputable def s11_G5x1 : List StP :=[([w24,w0,w8,w3],[0,1,2,9,10,4,7,6,11,5,29,32,33,34]),([w18,w0,w3,w25],[0,4,5,6,7,1,9,8,3,2,31,30,39,40]),([w35,w0,w8,w3,w25],[0,1,5,6,8,2,7,9,15,4,3,16,38,31,29,30,32,37]),([w15,w0,w8,w3,w25],[0,2,3,4,7,12,1,6,17,10,5,18,37,29,30,31,32,38]),([w36,w0,w8,w3,w25],[0,2,3,5,6,1,4,19,10,15,7,8,20,37,30,29,31,32,38]),([w26,w0,w8,w3],[0,1,2,3,8,4,5,7,12,11,29,41,38,42,32]),([w26,w0,w8,w3,w25],[0,1,2,3,8,5,12,4,19,21,38,32,41,30,37])]
noncomputable def s11_D5 : BTree StP :=(BN (BL s11_G5x0) (BL s11_G5x1))
set_option maxHeartbeats 0 in theorem s11_C5x0 : K true s11_T s11_t 4 s11_D4 s11_G5x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s11_C5x1 : K true s11_T s11_t 4 s11_D4 s11_G5x1 = true := by decide +kernel
theorem s11_I5 : LevelNT true s11_T 5 s11_D5 := (LN (LL s11_B s11_W s11_I4 s11_C5x0) (LL s11_B s11_W s11_I4 s11_C5x1))
noncomputable def s11_G6x0 : List StP :=[([w0,w8,w3,w25],[0,1,2,3,4,5,6,7,8,29,30,31,32])]
noncomputable def s11_D6 : BTree StP :=(BL s11_G6x0)
set_option maxHeartbeats 0 in theorem s11_C6x0 : K true s11_T s11_t 5 s11_D5 s11_G6x0 = true := by decide +kernel
theorem s11_I6 : LevelNT true s11_T 6 s11_D6 := (LL s11_B s11_W s11_I5 s11_C6x0)
theorem s11_L : LowN true s11_R s11_T 7 := lowSearchT s11_B s11_I6 5 (rfl)
def s12_T : Nat := 0x3dc03dc03dc03dc03dc03dc03dc03dc
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0x55555555555555555555555555555555,4,[1,2,3]),(0x33333333333333333333333333333333,4,[3,0,2])]
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s12_B s1_B s1_L rfl,mkSlice (w:=0) s12_B s8_B s8_L rfl,mkSlice (w:=0) s12_B s1_B s1_L rfl,by simp⟩
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (2,[])) (RL (0,[(0,1,2)]))) (RL (1,[]))) (RN (RN (RL (0,[])) (RL (0,[(0,1,2),(1,0,3)]))) (RL (0,[(3,1,2)]))))
def s12_t : Tabs := (6,16,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RN (RL (2,0)) (RL (8,10))) (RN (RL (4,12)) (RL (9,11)))) (RN (RN (RL (4,0)) (RL (2,14))) (RN (RL (9,13)) (RL (6,10))))) (RN (RN (RN (RL (2,10)) (RL (9,1))) (RN (RL (7,5)) (RL (7,14)))) (RN (RN (RL (4,5)) (RL (8,12))) (RN (RL (3,11)) (RL (7,15)))))),RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D2 : BTree StP := BL []
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := levelEmpty
noncomputable def s12_G3x0 : List StP :=[([w0,w3,w37,w25],[1,2,3,4,6,16,5,22])]
noncomputable def s12_D3 : BTree StP :=(BL s12_G3x0)
set_option maxHeartbeats 0 in theorem s12_C3x0 : K true s12_T s12_t 2 s12_D2 s12_G3x0 = true := by decide +kernel
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := (LL s12_B s12_W s12_I2 s12_C3x0)
noncomputable def s12_G4x0 : List StP :=[([w38,w0,w8,w3,w25],[1,4,6,2,7,10,3,5,11,12,18,19]),([w35,w0,w8,w3,w25],[1,4,13,3,5,2,11,6,12,14,20,19]),([w0,w8,w39,w3,w25],[0,1,4,2,3,6,10,5,12,15,21,17,19]),([w0,w8,w3,w25,w40],[1,4,6,5,12,16,2,3,15,7,18,19])]
noncomputable def s12_D4 : BTree StP :=(BL s12_G4x0)
set_option maxHeartbeats 0 in theorem s12_C4x0 : K true s12_T s12_t 3 s12_D3 s12_G4x0 = true := by decide +kernel
theorem s12_I4 : LevelNT true s12_T 4 s12_D4 := (LL s12_B s12_W s12_I3 s12_C4x0)
noncomputable def s12_G5x0 : List StP :=[([w0,w8,w3,w25],[0,1,2,3,4,5,6,7,8,9,17,18,19])]
noncomputable def s12_D5 : BTree StP :=(BL s12_G5x0)
set_option maxHeartbeats 0 in theorem s12_C5x0 : K true s12_T s12_t 4 s12_D4 s12_G5x0 = true := by decide +kernel
theorem s12_I5 : LevelNT true s12_T 5 s12_D5 := (LL s12_B s12_W s12_I4 s12_C5x0)
theorem s12_L : LowN true s12_R s12_T 6 := lowSearchT s12_B s12_I5 5 (rfl)
def s13_T : Nat := 0xabecabecabecabecabecabecabecabec
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3]),(0x33333333333333333333333333333333,3,[0,3,2])]
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s13_B s1_B s1_L rfl,mkSlice (w:=0) s13_B s2_B s2_L rfl,mkSlice (w:=0) s13_B s10_B s10_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (1,[])) (RL (2,[]))) (RN (RL (0,[])) (RL (0,[(1,0,1)]))))
def s13_t : Tabs := (4,14,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RN (RL (2,0)) (RL (3,1))) (RN (RL (11,10)) (RL (11,1)))) (RN (RN (RL (5,1)) (RL (8,10))) (RL (9,1)))) (RN (RN (RN (RL (2,10)) (RL (6,14))) (RN (RL (8,12)) (RL (6,12)))) (RN (RN (RL (5,4)) (RL (13,12))) (RL (6,4))))),RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D2 : BTree StP := BL []
theorem s13_I2 : LevelNT true s13_T 2 s13_D2 := levelEmpty
noncomputable def s13_G3x0 : List StP :=[([w22,w8,w20,w25],[2,7,4,5,9,6]),([w0,w20,w25,w41],[3,11,4,5,7])]
noncomputable def s13_D3 : BTree StP :=(BL s13_G3x0)
set_option maxHeartbeats 0 in theorem s13_C3x0 : K true s13_T s13_t 2 s13_D2 s13_G3x0 = true := by decide +kernel
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := (LL s13_B s13_W s13_I2 s13_C3x0)
noncomputable def s13_G4x0 : List StP :=[([w36,w0,w8,w3,w25],[3,4,6,5,1,12,2,8,11,7,13]),([w0,w8,w3,w25,w41],[0,3,4,5,6,11,1,2,7,14]),([w0,w8,w20,w25],[0,2,7,4,5,3,6,8,1,17,18,15])]
noncomputable def s13_D4 : BTree StP :=(BL s13_G4x0)
set_option maxHeartbeats 0 in theorem s13_C4x0 : K true s13_T s13_t 3 s13_D3 s13_G4x0 = true := by decide +kernel
theorem s13_I4 : LevelNT true s13_T 4 s13_D4 := (LL s13_B s13_W s13_I3 s13_C4x0)
noncomputable def s13_G5x0 : List StP :=[([w0,w8,w3,w25],[0,1,2,3,4,5,6,7,8,9,10,11,15,16,17])]
noncomputable def s13_D5 : BTree StP :=(BL s13_G5x0)
set_option maxHeartbeats 0 in theorem s13_C5x0 : K true s13_T s13_t 4 s13_D4 s13_G5x0 = true := by decide +kernel
theorem s13_I5 : LevelNT true s13_T 5 s13_D5 := (LL s13_B s13_W s13_I4 s13_C5x0)
theorem s13_L : LowN true s13_R s13_T 6 := lowSearchT s13_B s13_I5 5 (rfl)
def s14_T : Nat := 0x7a807a807a807a807a807a807a807a8
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0xcccccccccccccccccccccccccccccccc,4,[0,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[3,0,1])]
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s14_B s8_B s8_L rfl,mkSlice (w:=2) s14_B s1_B s1_L rfl,mkSlice (w:=0) s14_B s9_B s9_L rfl,by simp⟩
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (1,[]))) (RL (2,[])))
def s14_t : Tabs := (3,10,s14_C.map (mkCut true s14_Z),(RN (RN (RN (RN (RL (3,1)) (RL (9,11))) (RL (10,14))) (RN (RL (3,11)) (RL (5,4)))) (RN (RN (RN (RL (3,2)) (RL (10,11))) (RL (8,0))) (RN (RL (5,1)) (RL (5,13))))),RE)
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s14_D4 : BTree StP := BL []
theorem s14_I4 : LevelNT true s14_T 4 s14_D4 := levelEmpty
noncomputable def s14_G5x0 : List StP :=[([w0,w8,w3,w25],[1,2,3,4,5,6,7,8,9,10,11,12,13])]
noncomputable def s14_D5 : BTree StP :=(BL s14_G5x0)
set_option maxHeartbeats 0 in theorem s14_C5x0 : K true s14_T s14_t 4 s14_D4 s14_G5x0 = true := by decide +kernel
theorem s14_I5 : LevelNT true s14_T 5 s14_D5 := (LL s14_B s14_W s14_I4 s14_C5x0)
theorem s14_L : LowN true s14_R s14_T 6 := lowSearchT s14_B s14_I5 5 (rfl)
def s15_T : Nat := 0x1eee30001eee30001eee30001eee30
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,0,4),(3,1,9),(4,1,17)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0x55555555555555555555555555555555,7,[1,2,3,4]),(0x33333333333333333333333333333333,7,[0,2,3,4]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[1,3,2,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,6,[4,1,0,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,6,[4,0,1,2]),(0x88888888888888888888888888888888,4,[3,2,4]),(0x44444444444444444444444444444444,4,[3,2,4]),(0x22222222222222222222222222222222,4,[2,3,4]),(0x50505050505050505050505050505050,4,[4,1,3]),(0x5050505050505050505050505050505,4,[1,3,4]),(0x3030303030303030303030303030303,4,[0,3,4]),(0xaa00aa00aa00aa00aa00aa00aa00aa,4,[4,1,2]),(0x550055005500550055005500550055,4,[4,2,1]),(0x330033003300330033003300330033,4,[2,0,4]),(0x55550000555500005555000055550000,4,[1,2,3]),(0x5555000055550000555500005555,4,[1,3,2]),(0x33330000333300003333000033330000,4,[0,2,3]),(0xf0f00000f0f00000f0f00000f0f0,4,[1,0,3]),(0xff000000ff000000ff000000ff0000,4,[0,1,2]),(0x30303030303030303030303030303030,3,[4,3,0]),(0x3333000033330000333300003333,3,[0,2,3])]
theorem s15_Y : ∀ s ∈ s15_Z, SliceN true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s15_B s7_B s7_L rfl,mkSlice (w:=0) s15_B s11_B s11_L rfl,mkSlice (w:=1) s15_B s12_B s12_L rfl,mkSliceN (w:=4) s15_B s13_B s13_L rfl,mkSlice (w:=0) s15_B s14_B s14_L rfl,mkSlice (w:=3) s15_B s1_B s1_L rfl,mkSlice (w:=2) s15_B s1_B s1_L rfl,mkSlice (w:=1) s15_B s8_B s8_L rfl,mkSliceN (w:=4) s15_B s2_B s2_L rfl,mkSlice (w:=0) s15_B s3_B s3_L rfl,mkSlice (w:=0) s15_B s3_B s3_L rfl,mkSlice (w:=1) s15_B s1_B s1_L rfl,mkSlice (w:=0) s15_B s4_B s4_L rfl,mkSlice (w:=0) s15_B s9_B s9_L rfl,mkSlice (w:=16) s15_B s5_B s5_L rfl,mkSlice (w:=0) s15_B s6_B s6_L rfl,mkSlice (w:=16) s15_B s5_B s5_L rfl,mkSliceN (w:=4) s15_B s1_B s1_L rfl,mkSlice (w:=16) s15_B s8_B s8_L rfl,mkSliceN (w:=4) s15_B s10_B s10_L rfl,mkSlice (w:=0) s15_B s10_B s10_L rfl,by simp⟩
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (16,[(2,0,2),(2,1,2)]))) (RL (20,[]))) (RN (RL (3,[(1,1,2)])) (RL (14,[(1,1,2)])))) (RN (RN (RL (0,[(3,1,2)])) (RL (1,[(1,1,2),(0,3,4)]))) (RN (RL (1,[(3,0,3),(2,1,2)])) (RL (0,[(1,0,2),(3,1,3)]))))) (RN (RN (RN (RN (RL (4,[])) (RL (10,[(0,0,1),(0,0,2)]))) (RL (7,[(1,0,1)]))) (RN (RL (12,[])) (RL (17,[(3,1,2)])))) (RN (RN (RL (1,[(1,0,1)])) (RL (3,[(1,1,2),(3,0,4)]))) (RN (RL (1,[(2,0,1)])) (RL (13,[(0,1,2)])))))) (RN (RN (RN (RN (RN (RL (16,[])) (RL (9,[(2,0,2)]))) (RL (0,[(3,0,3),(0,1,2)]))) (RN (RL (3,[(3,1,2)])) (RL (1,[(2,0,2),(3,1,3)])))) (RN (RN (RL (6,[])) (RL (16,[(2,0,2)]))) (RN (RL (17,[(3,0,1)])) (RL (1,[(3,1,3),(2,0,4)]))))) (RN (RN (RN (RN (RL (0,[(2,1,2)])) (RL (1,[(0,0,3),(1,1,2),(1,2,4)]))) (RL (1,[(1,0,2),(0,1,3)]))) (RN (RL (0,[(2,0,2)])) (RL (1,[(0,0,3),(2,1,2)])))) (RN (RN (RL (0,[(1,1,2)])) (RL (10,[(2,0,1)]))) (RN (RL (2,[(3,2,3)])) (RL (1,[(0,0,3),(1,1,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (9,[])) (RL (16,[(1,0,2)]))) (RL (0,[(3,0,2),(0,1,3)]))) (RN (RL (1,[(1,0,2),(2,1,3)])) (RL (1,[(2,0,2),(2,1,2)])))) (RN (RN (RL (1,[(3,1,3)])) (RL (0,[(1,0,3),(1,1,2)]))) (RN (RL (0,[(1,0,3),(2,1,2)])) (RL (2,[(0,2,3),(1,1,4)]))))) (RN (RN (RN (RN (RL (11,[])) (RL (1,[(1,1,2),(0,1,3)]))) (RL (1,[(0,0,3)]))) (RN (RL (16,[(1,1,2)])) (RL (7,[(2,0,1)])))) (RN (RN (RL (13,[])) (RL (1,[(2,0,3),(1,1,2)]))) (RN (RL (3,[(3,1,3)])) (RL (1,[(1,1,2),(0,0,4)])))))) (RN (RN (RN (RN (RN (RL (18,[])) (RL (9,[(0,0,2)]))) (RL (5,[(0,1,2)]))) (RN (RL (19,[])) (RL (18,[(2,0,1)])))) (RN (RN (RL (7,[])) (RL (0,[(2,0,3),(2,1,2)]))) (RN (RL (3,[(1,1,3)])) (RL (0,[(0,0,3),(1,1,2)]))))) (RN (RN (RN (RL (0,[(3,2,3)])) (RL (1,[(3,1,3),(1,2,4)]))) (RN (RL (5,[(3,0,1)])) (RL (15,[(1,1,2)])))) (RN (RN (RL (1,[(2,0,3)])) (RL (10,[(0,0,2)]))) (RN (RL (1,[(1,0,2),(3,1,3)])) (RL (10,[(2,0,1),(2,0,2)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (13,[(2,1,2)]))) (RL (5,[(1,0,1)]))) (RN (RL (2,[(2,2,3)])) (RL (9,[(2,0,1)])))) (RN (RN (RL (15,[])) (RL (1,[(1,0,3),(1,1,2)]))) (RN (RL (1,[(1,0,3),(2,1,2)])) (RL (0,[(3,0,1),(1,2,3)]))))) (RN (RN (RN (RN (RL (14,[])) (RL (9,[(0,0,1)]))) (RL (0,[(0,0,3)]))) (RN (RL (8,[])) (RL (14,[(2,1,2)])))) (RN (RN (RL (1,[(0,2,3)])) (RL (8,[(3,0,1)]))) (RN (RL (5,[(3,1,2)])) (RL (1,[(3,2,3),(2,0,4)])))))) (RN (RN (RN (RN (RN (RL (3,[])) (RL (6,[(3,0,1)]))) (RL (0,[(3,0,3),(1,1,2)]))) (RN (RL (11,[(3,1,2)])) (RL (11,[(1,0,1)])))) (RN (RN (RL (0,[(3,0,3)])) (RL (10,[(2,0,2)]))) (RN (RL (1,[(3,0,1),(3,2,3)])) (RL (1,[(0,0,3),(1,2,4)]))))) (RN (RN (RN (RN (RL (10,[])) (RL (9,[(0,0,1),(0,0,2)]))) (RL (6,[(0,1,2)]))) (RN (RL (0,[(3,0,3),(2,1,2)])) (RL (10,[(0,0,1)])))) (RN (RN (RL (1,[(1,1,2)])) (RL (0,[(1,0,2),(2,1,3)]))) (RN (RL (1,[(3,0,2),(3,1,3)])) (RL (1,[(2,0,1),(1,2,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (17,[])) (RL (5,[(3,0,1),(2,2,3)]))) (RL (2,[(0,2,3)]))) (RN (RL (18,[(1,0,1)])) (RL (0,[(2,0,2),(2,1,2)])))) (RN (RN (RL (5,[])) (RL (1,[(2,0,2),(2,0,3)]))) (RN (RL (15,[(3,1,2)])) (RL (5,[(0,1,2),(1,0,3)]))))) (RN (RN (RN (RN (RL (1,[(2,1,2)])) (RL (8,[(0,0,1)]))) (RL (2,[(1,2,3)]))) (RN (RL (1,[(2,0,2)])) (RL (0,[(0,0,3),(2,1,2)])))) (RN (RN (RL (0,[(1,0,2)])) (RL (3,[(1,1,2),(1,1,3)]))) (RN (RL (0,[(3,0,2),(3,1,3)])) (RL (1,[(0,0,3),(1,1,4)])))))) (RN (RN (RN (RN (RN (RL (2,[])) (RL (13,[(3,1,2)]))) (RL (1,[(3,0,2),(0,1,3)]))) (RN (RL (0,[(1,0,1),(2,2,3)])) (RL (12,[(2,0,1)])))) (RN (RN (RL (1,[(3,0,3)])) (RL (1,[(2,0,3),(2,1,2)]))) (RN (RL (17,[(1,0,1)])) (RL (0,[(1,0,2),(1,1,3)]))))) (RN (RN (RN (RL (1,[(3,2,3)])) (RL (1,[(1,0,2),(1,1,3)]))) (RN (RL (16,[(2,1,2)])) (RL (15,[(3,0,2)])))) (RN (RN (RL (0,[(2,0,3)])) (RL (8,[(3,0,2)]))) (RN (RL (6,[(3,1,2)])) (RL (1,[(2,0,2),(2,0,3),(2,1,2)])))))))))
def s15_t : Tabs := (142,92,s15_C.map (mkCut true s15_Z),(RN (RN (RN (RN (RN (RN (RN (RL (4,0)) (RL (15,27))) (RL (17,21))) (RN (RN (RL (18,2)) (RL (14,29))) (RL (9,3)))) (RN (RN (RN (RL (20,21)) (RL (18,24))) (RL (14,12))) (RN (RN (RL (13,29)) (RL (18,6))) (RL (17,23))))) (RN (RN (RN (RN (RL (5,21)) (RL (11,7))) (RL (9,0))) (RN (RN (RL (10,2)) (RL (13,28))) (RL (10,30)))) (RN (RN (RN (RL (17,1)) (RL (9,27))) (RL (4,1))) (RN (RL (5,1)) (RL (17,29)))))) (RN (RN (RN (RN (RN (RL (4,12)) (RL (18,27))) (RL (4,22))) (RN (RN (RL (4,28)) (RL (20,26))) (RL (10,24)))) (RN (RN (RN (RL (5,7)) (RL (10,27))) (RL (20,22))) (RN (RN (RL (14,30)) (RL (20,12))) (RL (19,3))))) (RN (RN (RN (RN (RL (9,8)) (RL (17,3))) (RL (4,21))) (RN (RN (RL (18,26)) (RL (4,30))) (RL (5,29)))) (RN (RN (RN (RL (20,16)) (RL (19,21))) (RL (13,21))) (RN (RL (14,8)) (RL (14,28))))))) (RN (RN (RN (RN (RN (RN (RL (4,6)) (RL (14,22))) (RL (15,31))) (RN (RN (RL (20,28)) (RL (5,22))) (RL (9,24)))) (RN (RN (RN (RL (10,8)) (RL (20,24))) (RL (4,8))) (RN (RN (RL (15,7)) (RL (13,8))) (RL (14,6))))) (RN (RN (RN (RN (RL (10,26)) (RL (17,24))) (RL (11,27))) (RN (RN (RL (13,1)) (RL (5,2))) (RL (9,25)))) (RN (RN (RN (RL (13,12)) (RL (15,23))) (RL (4,2))) (RN (RL (18,22)) (RL (10,3)))))) (RN (RN (RN (RN (RN (RL (19,27)) (RL (18,3))) (RL (5,0))) (RN (RN (RL (9,1)) (RL (20,6))) (RL (20,0)))) (RN (RN (RN (RL (18,16)) (RL (20,29))) (RL (4,16))) (RN (RN (RL (17,16)) (RL (9,12))) (RL (14,2))))) (RN (RN (RN (RN (RL (19,23)) (RL (13,7))) (RL (5,6))) (RN (RN (RL (11,3)) (RL (13,25))) (RL (17,25)))) (RN (RN (RN (RL (9,29)) (RL (11,31))) (RL (5,12))) (RN (RL (10,0)) (RL (14,26)))))))),RE)
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s15_D1 : BTree StP := BL []
theorem s15_I1 : LevelNT true s15_T 1 s15_D1 := levelEmpty
noncomputable def s15_G2x0 : List StP :=[([w42,w43,w44],[1,37,9,74]),([w45,w46,w47],[45,56,42,57]),([w48,w49,w46],[1,56,87]),([w49,w46,w50],[1,56,39,28]),([w51,w52,w53],[2,37,33,54,128])]
noncomputable def s15_D2 : BTree StP :=(BL s15_G2x0)
set_option maxHeartbeats 0 in theorem s15_C2x0 : K true s15_T s15_t 1 s15_D1 s15_G2x0 = true := by decide +kernel
theorem s15_I2 : LevelNT true s15_T 2 s15_D2 := (LL s15_B s15_W s15_I1 s15_C2x0)
noncomputable def s15_G3x0 : List StP :=[([w38,w54,w46,w47],[42,5,13,57,40,48,130]),([w55,w56,w7,w25],[42,56,1,29,54,28]),([w57,w56,w7,w25],[1,42,56,7,28,44,13])]
noncomputable def s15_G3x1 : List StP :=[([w58,w59,w7,w47],[42,29,57,5,39,35,55,7,56]),([w58,w45,w7,w47],[0,29,56,39,28,55]),([w58,w7,w60,w47],[1,42,29,57,5,55,7]),([w42,w61,w45,w62],[5,20,28,29,1,37,57,9,128]),([w63,w61,w38,w64],[1,40,29,37,71,20,49,52]),([w49,w7,w50,w62],[0,1,56,28,9,39,55]),([w46,w7,w65,w47],[1,56,42,57,39]),([w46,w7,w60,w47],[1,56,42,57,39])]
noncomputable def s15_G3x2 : List StP :=[([w58,w42,w61,w45],[39,20,29,28,1,5,37,128]),([w58,w42,w61,w50],[39,20,1,29,28,44,50]),([w42,w66,w48,w46],[0,39,37,56,1,54,33,224]),([w38,w66,w48,w51],[2,37,56,1,54,69,33,224]),([w45,w4,w46,w25],[0,45,39,20,7,28,56,1]),([w45,w7,w47,w62],[0,42,57,29,5,28,56,9])]
noncomputable def s15_G3x3 : List StP :=[([w58,w61,w59,w4],[3,39,29,5,37,28,57]),([w58,w61,w45,w4],[39,29,20,3,57,5,37,128]),([w42,w63,w61,w62],[1,5,29,37,57,20,66,52]),([w42,w43,w25,w50],[39,7,54,57,42,44,13]),([w61,w45,w4,w62],[3,57,29,5,20,9,128]),([w67,w43,w3,w62],[2,56,37,9,54,25]),([w4,w43,w25,w50],[1,3,56,39,28,44,54]),([w43,w3,w68,w62],[1,2,56,7,54,44,92,13])]
noncomputable def s15_G3x4 : List StP :=[([w58,w3,w47,w69],[3,40,70,7,14,28,112]),([w42,w45,w46,w25],[0,39,28,20,56,1]),([w38,w46,w51,w52],[0,2,6,37,69,56,1,39,229]),([w38,w43,w47,w62],[2,56,42,57,39,50]),([w70,w46,w3,w71],[1,54,13,46,37,49,92,47,208])]
noncomputable def s15_G3x5 : List StP :=[([w58,w61,w4,w60],[1,3,39,29,5,7,57]),([w58,w38,w46,w47],[0,42,40,56,57,48,5]),([w42,w63,w46,w25],[5,7,28,20,56,1,45,42]),([w42,w66,w46,w50],[0,39,28,37,56,44]),([w4,w66,w46,w65],[1,39,54,42,37,7,92,57]),([w4,w66,w46,w60],[1,39,54,42,37,7,92,57]),([w4,w72,w46,w25],[1,3,56,39,54,7,92]),([w46,w43,w73,w40],[1,33,71,128])]
noncomputable def s15_G3x6 : List StP :=[([w42,w43,w40,w62],[0,7,54,28,2,1,19,57,9]),([w4,w70,w46,w74],[1,54,13,42,37,7,92,47,208]),([w75,w46,w25,w47],[5,7,57,16,28,20])]
noncomputable def s15_G3x7 : List StP :=[([w76,w42,w77,w46],[39,13,57,165,199]),([w78,w38,w77,w46],[2,56,39,54,57]),([w38,w49,w46,w62],[0,2,56,57,39,28,9,229]),([w79,w46,w3,w69],[1,33,2,56,87]),([w4,w43,w74,w62],[1,3,57,7,54,44,92,13]),([w7,w47,w80,w62],[1,42,57,48,28,15])]
noncomputable def s15_G3x8 : List StP :=[([w4,w70,w46,w25],[1,3,7,54,13,37,92,88,208]),([w8,w46,w52,w53],[0,2,37,30,39,54,69,128]),([w66,w46,w3,w68],[1,54,13,2,37,7,92,88,33]),([w77,w51,w53,w25],[1,6,2,20,7,33,49])]
noncomputable def s15_G3x9 : List StP :=[([w42,w7,w44,w81],[0,1,7,74,9,5,37]),([w38,w66,w51,w53],[0,2,37,56,1,54,33,229]),([w4,w66,w46,w74],[1,54,13,42,37,7,92,88,33]),([w46,w7,w47,w74],[1,42,57,29,54,13,28]),([w43,w3,w41,w44],[0,1,2,49,9,54,19,88])]
noncomputable def s15_G3x10 : List StP :=[([w82,w43,w25,w44],[0,1,42,7,54,13,57,39]),([w77,w46,w83,w25],[20,7,33,56,54]),([w77,w46,w84,w25],[3,7,33,20,56,54]),([w70,w46,w3,w41],[1,2,49,54,13,37,92,88,208])]
noncomputable def s15_G3x11 : List StP :=[([w38,w49,w46],[0,2,56,39,13,57,165,229]),([w85,w46,w25,w47],[39,7,57,54,13,20]),([w4,w43,w25,w44],[0,1,3,7,9,54,19,88]),([w66,w51,w53,w3],[2,3,6,37,14,49,33,229]),([w7,w86,w47,w62],[1,56,42,57,39,50])]
noncomputable def s15_G3x12 : List StP :=[([w38,w8,w43,w44],[0,1,2,37,54,9,19,49,6]),([w38,w66,w46,w83],[2,39,37,33,56,54,69,229]),([w38,w66,w46,w84],[2,39,88,1,37,92,54,69,128]),([w38,w7,w87,w62],[1,40,7,54,69,5,28,15,9]),([w67,w66,w46,w3],[39,54,33,1,37,92,56,128]),([w46,w7,w74,w88],[1,42,29,54,13,48,20,28,128]),([w43,w41,w44,w40],[0,2,7,13,54,1,39,19,33])]
noncomputable def s15_D3 : BTree StP :=(BN (BN (BN (BL s15_G3x0) (BN (BN (BL s15_G3x1) (BL s15_G3x2)) (BL s15_G3x3))) (BN (BN (BL s15_G3x4) (BL s15_G3x5)) (BN (BL s15_G3x6) (BL s15_G3x7)))) (BN (BN (BL s15_G3x8) (BL s15_G3x9)) (BN (BN (BL s15_G3x10) (BL s15_G3x11)) (BL s15_G3x12))))
set_option maxHeartbeats 0 in theorem s15_C3x0 : K true s15_T s15_t 2 s15_D2 s15_G3x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C3x1 : K true s15_T s15_t 2 s15_D2 s15_G3x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C3x2 : K true s15_T s15_t 2 s15_D2 s15_G3x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C3x3 : K true s15_T s15_t 2 s15_D2 s15_G3x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C3x4 : K true s15_T s15_t 2 s15_D2 s15_G3x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C3x5 : K true s15_T s15_t 2 s15_D2 s15_G3x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C3x6 : K true s15_T s15_t 2 s15_D2 s15_G3x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C3x7 : K true s15_T s15_t 2 s15_D2 s15_G3x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C3x8 : K true s15_T s15_t 2 s15_D2 s15_G3x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C3x9 : K true s15_T s15_t 2 s15_D2 s15_G3x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C3x10 : K true s15_T s15_t 2 s15_D2 s15_G3x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C3x11 : K true s15_T s15_t 2 s15_D2 s15_G3x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C3x12 : K true s15_T s15_t 2 s15_D2 s15_G3x12 = true := by decide +kernel
theorem s15_I3 : LevelNT true s15_T 3 s15_D3 := (LN (LN (LN (LL s15_B s15_W s15_I2 s15_C3x0) (LN (LN (LL s15_B s15_W s15_I2 s15_C3x1) (LL s15_B s15_W s15_I2 s15_C3x2)) (LL s15_B s15_W s15_I2 s15_C3x3))) (LN (LN (LL s15_B s15_W s15_I2 s15_C3x4) (LL s15_B s15_W s15_I2 s15_C3x5)) (LN (LL s15_B s15_W s15_I2 s15_C3x6) (LL s15_B s15_W s15_I2 s15_C3x7)))) (LN (LN (LL s15_B s15_W s15_I2 s15_C3x8) (LL s15_B s15_W s15_I2 s15_C3x9)) (LN (LN (LL s15_B s15_W s15_I2 s15_C3x10) (LL s15_B s15_W s15_I2 s15_C3x11)) (LL s15_B s15_W s15_I2 s15_C3x12))))
noncomputable def s15_G4x0 : List StP :=[([w58,w61,w59,w8,w3],[0,3,39,29,40,5,6,23,139]),([w58,w61,w45,w8,w3],[0,39,29,40,21,3,5,37,28,128,112]),([w38,w57,w8,w66,w46],[2,39,53,37,23,28,1,44,69,139,150,199]),([w56,w7,w3,w25,w62],[0,3,56,40,7,13,33,28,1,5,90]),([w4,w7,w89,w62,w81],[1,7,57,15,28,40,69,48,5,54,91,95])]
noncomputable def s15_G4x1 : List StP :=[([w58,w61,w3,w90,w41],[3,39,49,29,40,28,1,5,7,92,150,222]),([w76,w38,w8,w77,w46],[0,2,39,17,1,37,20,21,69,103,232]),([w61,w75,w3,w41,w62],[1,3,5,49,7,28,29,40,16,25,150]),([w38,w8,w43,w25,w50],[0,2,39,7,54,56,1,42,44,6,13,23,128]),([w46,w43,w3,w25,w73],[0,1,33,56,3,49,54,47,71,128]),([w43,w3,w41,w40,w62],[0,2,7,54,28,72,25,23,1,42,19,97])]
noncomputable def s15_G4x2 : List StP :=[([w58,w46,w3,w25,w47],[0,57,3,40,39,7,28,1,2,5,20,92,130]),([w63,w38,w8,w46,w25],[0,40,5,7,1,20,23,28,45,2,42,225]),([w38,w7,w47,w62,w81],[0,40,7,57,56,28,42,5,54,47,9,131,130])]
noncomputable def s15_G4x3 : List StP :=[([w58,w61,w38,w45,w8],[0,39,40,21,29,5,28,1,37,128,139,199]),([w58,w61,w38,w57,w8],[39,40,21,1,29,28,44,5,50,32,139,150,199]),([w58,w61,w4,w3,w91],[39,20,3,7,14,1,87,40,5,57,219]),([w63,w61,w38,w8,w62],[0,1,40,5,37,20,23,29,32,52,103]),([w38,w54,w7,w47,w62],[0,42,5,13,57,28,2,40,7,165,131]),([w46,w7,w92,w25],[1,19,56,33,5,7,54,39,128,187])]
noncomputable def s15_G4x4 : List StP :=[([w42,w7,w40,w62,w81],[0,7,40,57,74,28,69,1,5,54,95]),([w93,w38,w8,w43,w62],[1,30,2,37,54,49,6,28,56,23,103]),([w38,w8,w66,w48,w46],[0,2,37,23,1,39,54,69,33,229,139]),([w94,w7,w3,w89,w62],[1,3,40,48,28,55,71,29,69,95])]
noncomputable def s15_G4x5 : List StP :=[([w58,w61,w38,w8,w90],[39,40,21,3,29,28,1,5,37,53,139,150,199]),([w58,w61,w38,w8,w50],[0,39,40,21,1,29,28,44,5,50,32,139,199]),([w38,w55,w8,w66,w46],[2,39,53,37,23,1,54,69,33,139,150,199]),([w56,w46,w7,w3,w25],[0,3,56,33,40,7,1,2,5,90,13,28]),([w4,w66,w46,w3,w69],[2,57,7,54,3,14,25,1,39,37,70,229])]
noncomputable def s15_G4x6 : List StP :=[([w42,w95,w7,w25,w50],[7,28,5,54,57,1,45,42,66,33,52]),([w78,w38,w77,w7,w62],[0,5,13,40,20,9,1,2,36,37,57]),([w96,w4,w7,w25,w62],[1,5,54,29,3,56,20,7,28,9]),([w63,w38,w7,w25,w64],[0,40,1,20,29,56,28,42,7,54,6,52,225]),([w63,w4,w7,w25,w62],[1,3,5,20,29,7,54,47,28,57,52,157]),([w61,w38,w0,w50,w64],[37,20,12,1,29,11,32,54,51,38,33]),([w61,w38,w7,w50,w64],[0,1,40,29,6,37,20,56,54,32,28,33,52]),([w61,w4,w7,w60,w62],[0,1,3,57,5,29,54,7,28]),([w38,w4,w43,w25,w62],[0,2,7,9,54,57,56,1,3,88,130]),([w97,w98,w3,w25,w62],[1,2,3,56,28,33,54,71,95])]
noncomputable def s15_G4x7 : List StP :=[([w99,w43,w3,w25,w62],[2,3,23,54,10,9,27,1,57]),([w0,w7,w60,w47,w62],[1,56,42,57,5,6,7,10,12]),([w8,w70,w46,w3,w74],[0,1,2,54,17,3,7,37,92,47,110,229]),([w8,w43,w69,w40,w62],[1,30,2,54,42,7,19,6,69,128]),([w7,w60,w47,w62],[0,1,56,42,57,5,7,28,54,9,131])]
noncomputable def s15_G4x8 : List StP :=[([w58,w42,w45,w7,w25],[0,39,20,28,56,29,1,5,54,128]),([w58,w42,w7,w25,w50],[0,39,20,28,56,1,29,42,44,7,54]),([w58,w4,w7,w25,w50],[1,3,20,29,57,44,39,7,54,28,56]),([w58,w4,w7,w25,w60],[0,1,39,5,54,28,56,3,44,7,57]),([w76,w42,w77,w7,w62],[0,5,13,9,1,36,37,57,165,199,202]),([w42,w38,w43,w25,w62],[0,7,9,54,1,2,57,56,128,130]),([w42,w46,w7,w25,w50],[0,5,7,20,57,1,56,45,42,44,39,54,95]),([w61,w4,w75,w25,w62],[1,5,7,53,57,29,42,20,150]),([w55,w46,w7,w25,w47],[0,1,42,29,5,57,39,48,20,54,16,33,150]),([w4,w46,w7,w25,w65],[0,1,5,7,54,57,56,45,3,39,33]),([w4,w46,w7,w25,w60],[0,1,5,7,54,57,56,45,3,44,39]),([w75,w7,w25,w47,w62],[0,5,1,42,29,28,57,20,7,54,16,52,150]),([w97,w3,w100,w25,w62],[1,2,49,18,54,25,9,15,90])]
noncomputable def s15_G4x9 : List StP :=[([w58,w61,w38,w4,w62],[0,3,40,20,9,57,37,5,90,128]),([w58,w61,w101,w3],[39,5,37,3,40,20,1,29,72,14,57,112]),([w58,w4,w3,w25,w69],[0,7,39,70,14,28,1,3,40,47,57,112,148]),([w42,w43,w3,w25,w62],[0,7,9,54,57,56,1,2,3,16,66,97]),([w46,w7,w3,w74,w71],[0,1,40,49,7,54,13,45,3,69,47,28,227])]
noncomputable def s15_G4x10 : List StP :=[([w82,w43,w3,w25,w62],[2,3,23,7,54,27,9,1,28,57]),([w46,w7,w3,w47,w69],[0,40,57,56,7,3,2,42,5,54,16,90,112]),([w7,w25,w50,w47,w62],[7,28,1,42,5,57,20,54,47,33,52,131]),([w7,w25,w60,w47,w62],[5,7,28,54,1,57,42,33,56,52,9])]
noncomputable def s15_G4x11 : List StP :=[([w42,w77,w46,w25,w62],[20,7,57,1,56,15,45,42,39,9,95]),([w102,w4,w43,w25,w62],[3,56,54,14,25,31,45,39,7,57]),([w57,w46,w7,w25,w47],[0,57,1,42,5,7,44,39,36,20,54,16,150]),([w4,w16,w43,w25,w62],[1,3,7,54,57,56,25,2,48,5,92,14]),([w4,w77,w46,w25,w62],[1,3,56,7,57,15,45,39,9,95]),([w8,w43,w3,w74,w62],[0,1,2,3,23,7,54,66,92,13,95])]
noncomputable def s15_G4x12 : List StP :=[([w58,w61,w57,w4,w25],[0,1,3,39,29,5,7,28,44,20,50,57,150]),([w58,w7,w3,w91,w47],[40,57,3,39,55,28,1,48,5,54,97,112,178]),([w38,w66,w46,w51,w3],[0,2,6,37,3,14,81,56,1,39,58,229]),([w103,w7,w25,w47,w62],[7,28,1,42,15,74,20,54]),([w8,w46,w43,w69,w40],[0,1,30,2,42,7,54,6,69,103,203])]
noncomputable def s15_G4x13 : List StP :=[([w45,w4,w7,w25,w62],[0,29,5,20,28,57,56,9,1,54,128]),([w104,w4,w7,w25,w62],[1,5,7,54,60,18,57,45,39,14,33]),([w4,w105,w43,w25,w62],[0,1,3,54,56,25,7,57,92,14,13,97]),([w106,w0,w60,w47,w62],[1,56,5,7,9,54,42]),([w46,w7,w69,w73,w40],[0,1,33,7,2,42,69,71,128,203]),([w97,w3,w107,w25,w62],[1,2,54,56,33,14,42,3,47,71,9,112])]
noncomputable def s15_G4x14 : List StP :=[([w61,w38,w45,w8,w62],[0,40,5,20,23,29,37,1,32,69,128]),([w61,w38,w77,w108,w62],[5,54,20,9,1,40,37,57,130]),([w109,w8,w43,w3,w62],[2,3,23,37,54,27,9,49,33,57]),([w57,w4,w66,w46,w25],[0,39,53,57,1,3,7,44,37,92,50,54,150]),([w110,w46,w7,w25],[1,20,33,5,7,54,56,42,39,128,187,163]),([w77,w108,w46,w3,w25],[1,3,56,39,54,2,7,57,130]),([w46,w51,w43,w3,w25],[1,3,56,33,2,7,54,71,97])]
noncomputable def s15_G4x15 : List StP :=[([w111,w38,w7,w25,w62],[5,7,28,1,57,54,71,42,49]),([w38,w8,w46,w52,w62],[2,37,69,23,28,1,39,84,9,128,165]),([w112,w8,w46,w3,w69],[1,30,2,7,23,3,55,37,49,54,6]),([w54,w46,w3,w25,w47],[0,5,57,13,3,7,1,2,40,92,54,112])]
noncomputable def s15_G4x16 : List StP :=[([w61,w38,w77,w62,w64],[20,9,1,37,15,29,40,5,51,128]),([w38,w8,w43,w40,w62],[0,2,7,54,42,28,56,1,19,6,69,23,95]),([w4,w75,w46,w25],[0,1,3,5,7,20,53,57,29,14,28,56,157,150]),([w75,w46,w3,w25,w41],[1,5,7,25,40,49,28,45,3,69,23,110,150])]
noncomputable def s15_G4x17 : List StP :=[([w58,w42,w38,w46,w25],[0,39,7,28,20,56,1,2,5,69,57,128]),([w61,w38,w8,w75,w62],[1,40,5,37,20,53,29,23,32,103,150]),([w61,w45,w8,w3,w62],[0,3,29,40,5,20,23,37,32,69,91,128]),([w55,w4,w66,w46,w25],[0,1,3,7,39,53,57,37,92,54,33,150]),([w4,w46,w43,w3,w25],[3,56,2,57,7,54,14,25,1,39]),([w8,w43,w3,w25,w50],[0,1,2,3,23,39,54,27,28,95]),([w66,w46,w3,w69,w73],[0,1,33,7,56,3,49,92,71,128]),([w7,w3,w91,w47,w62],[3,40,48,28,55,57,1,19,54,95,97])]
noncomputable def s15_G4x18 : List StP :=[([w58,w59,w4,w7,w25],[0,29,39,5,54,28,56,1,3,7,57]),([w58,w45,w4,w7,w25],[0,29,20,39,56,28,1,5,54,57,128]),([w93,w43,w3,w41,w62],[1,30,2,49,54,19,37,66,28,56,128]),([w38,w77,w46,w51,w25],[0,2,6,20,7,1,56,45,42,39,128,139]),([w38,w113,w7,w62,w64],[1,69,6,40,20,28,56,5,37,15,148]),([w114,w43,w3,w25,w62],[0,3,7,54,25,56,2,1,92,13,33,97]),([w66,w46,w51,w3,w69],[1,33,7,56,2,3,37,92,54,71,112])]
noncomputable def s15_G4x19 : List StP :=[([w58,w42,w61,w38,w62],[0,20,9,40,57,37,1,5,128,219]),([w58,w61,w57,w3,w41],[3,39,49,1,29,40,28,44,50,150,222]),([w58,w61,w4,w90,w25],[0,3,39,29,5,53,28,1,20,7,57,150]),([w42,w38,w66,w46,w62],[0,28,9,37,56,2,57,1,39,69,84,128,229]),([w42,w45,w7,w25,w62],[0,5,28,20,9,56,1,29,54,57,128]),([w42,w7,w25,w50,w81],[0,7,28,1,5,54,57,45,20,47,13,33,52]),([w42,w7,w25,w60,w62],[5,7,9,54,20,33,131]),([w63,w7,w3,w25,w64],[1,3,21,40,29,7,54,6,28,52,110]),([w4,w7,w115,w25,w62],[1,3,56,5,28,54,9,50,33,57]),([w4,w7,w25,w50,w81],[0,1,7,54,47,5,28,56,45,3,88,13,52]),([w4,w7,w25,w116,w62],[1,5,7,54,28,57,45,3,33,56,9,74]),([w8,w66,w46,w3,w65],[0,1,2,39,6,3,7,37,92,23,139]),([w8,w66,w46,w3,w60],[0,1,2,39,6,3,7,37,92,23,139]),([w8,w72,w46,w3,w25],[0,1,2,3,23,39,6,7,92,102]),([w77,w46,w51,w3,w25],[1,3,56,7,2,6,45,39,64,97,139]),([w46,w43,w97,w3,w25],[1,3,56,33,7,71,97])]
noncomputable def s15_G4x20 : List StP :=[([w58,w57,w7,w25,w47],[0,1,42,39,29,57,44,5,55,20,7,54,28,150]),([w58,w7,w90,w25,w47],[0,3,29,39,28,5,57,1,55,20,92,54,97,150]),([w38,w4,w66,w46,w62],[2,3,37,57,56,39,92,69,28,84,9,128]),([w4,w43,w25,w40,w62],[0,7,54,28,2,3,1,19,92,88,57,56])]
noncomputable def s15_G4x21 : List StP :=[([w38,w45,w8,w46,w25],[0,2,39,20,28,23,1,45,7,10,69,128]),([w38,w77,w108,w46,w25],[0,39,54,20,2,1,42,7,57,130,232]),([w55,w66,w46,w3,w41],[2,49,23,1,39,37,92,54,16,25,33,150,213]),([w4,w7,w25,w80,w62],[0,1,5,7,28,29,54,3,20,13,57]),([w43,w3,w25,w47,w62],[0,7,54,57,28,2,3,1,19,16,90,56,84])]
noncomputable def s15_G4x22 : List StP :=[([w58,w38,w4,w46,w25],[0,40,39,7,20,28,57,56,1,3,5,90]),([w42,w48,w46,w7,w25],[0,20,1,56,29,42,39,5,37,54,33,187]),([w38,w46,w7,w47,w62],[0,42,57,40,56,7,2,5,50,28]),([w45,w8,w46,w3,w25],[0,45,2,39,20,7,23,28,1,10,69,128]),([w43,w3,w117,w25,w62],[0,3,54,33,56,2,14,39,7,92,16,84,97])]
noncomputable def s15_G4x23 : List StP :=[([w58,w38,w7,w47,w62],[0,42,40,57,56,28,39,5,7,9,95]),([w38,w8,w75,w46,w25],[40,5,7,53,1,20,23,45,2,42,39,150]),([w38,w8,w66,w46,w50],[0,2,39,37,28,23,1,44,69,128,139,199]),([w38,w48,w51,w7,w25],[0,20,1,56,29,2,42,86,37,54,33,187,225]),([w38,w7,w118,w47,w62],[42,7,57,28,9,74,40,5,82,13,56]),([w57,w66,w46,w3,w41],[39,73,49,2,23,1,44,37,92,150,213]),([w119,w66,w46,w3,w41],[2,49,72,54,13,33,1,39,37,16,57,229]),([w4,w0,w72,w25,w62],[1,3,56,5,6,10,29,57,41])]
noncomputable def s15_G4x24 : List StP :=[([w58,w61,w8,w3,w60],[0,1,3,39,40,5,6,23,139]),([w42,w63,w7,w25,w62],[0,5,1,20,29,56,28,42,7,54,57,52]),([w42,w61,w7,w50,w62],[0,1,5,29,57,37,20,56,54,28,33,52]),([w42,w66,w7,w50,w62],[0,5,28,9,20,56,1,37,54,33,52]),([w42,w48,w7,w25,w62],[5,20,7,9,56,1,42,54,28,33,52]),([w38,w95,w7,w47,w62],[42,57,40,7,28,5,54,56,128]),([w38,w48,w7,w25,w64],[40,20,7,84,56,1,42,54,28,33,52]),([w4,w66,w7,w60,w62],[0,1,5,54,28,9,42,20,7,57,56,131]),([w4,w72,w7,w25,w62],[0,1,3,56,5,54,29,39,7,33,57]),([w82,w43,w25,w40,w62],[0,7,28,54,2,42,1,19,6,57,23]),([w7,w3,w47,w69,w62],[0,3,40,7,54,57,56,2,42,19,16,90,28]),([w7,w69,w73,w40,w62],[1,33,7,54,40,69,42,71,128])]
noncomputable def s15_G4x25 : List StP :=[([w58,w7,w120,w25,w47],[1,42,29,57,28,39,5,20,7,54,13,91,128,163]),([w38,w66,w46,w51],[0,1,37,33,56,2,6,71,39,69,128,229]),([w85,w4,w46,w25],[0,1,3,56,39,54,7,57,29,14,157,163]),([w85,w46,w3,w25,w41],[1,39,54,7,40,49,45,3,69,213,163]),([w4,w113,w46,w25],[1,3,5,7,54,69,57,40,14,13,148,130]),([w8,w66,w46,w3,w74],[0,1,2,54,17,3,7,37,92,88,33,110,112]),([w46,w7,w120,w25,w47],[0,57,1,42,7,54,13,36,5,20,28,91,128,163])]
noncomputable def s15_G4x26 : List StP :=[([w38,w8,w121,w40,w62],[39,17,37,21,69,74,1,2,42,9]),([w4,w7,w122,w25,w62],[1,3,54,28,57,13,9,44,48,85,18,119,202]),([w8,w66,w46,w53,w3],[0,2,37,33,23,3,39,92,54,57,89,103,112])]
noncomputable def s15_G4x27 : List StP :=[([w42,w77,w46,w25],[0,39,54,20,7,57,1,56,45,42,139,130,199]),([w38,w123,w7,w25,w62],[0,40,7,9,54,1,20,15,42,13,95]),([w38,w8,w7,w44,w81],[0,1,40,7,74,9,20,2,5,49,54,6]),([w38,w8,w7,w124,w62],[1,20,54,40,7,17,15,9,2,49,28,208]),([w38,w51,w7,w53,w25],[0,40,7,20,6,33,56,1,2,128,148,187]),([w4,w77,w46,w25],[0,1,3,56,39,54,7,57,14,130,139,199])]
noncomputable def s15_G4x28 : List StP :=[([w58,w7,w125,w25,w47],[3,29,39,28,54,13,57,5,20,7,128,163,178]),([w38,w8,w66,w46,w53],[0,2,37,23,39,33,1,54,57,89,128,139]),([w38,w8,w66,w46,w126],[2,39,64,37,23,1,3,54,58,57,128,139]),([w38,w7,w53,w25,w64],[40,7,84,20,56,1,54,33,187,148]),([w4,w7,w100,w25,w62],[1,20,18,54,14,25,57,36,7,15,9]),([w82,w113,w46,w25],[1,42,5,7,57,6,69,40,13,148,130])]
noncomputable def s15_G4x29 : List StP :=[([w58,w61,w38,w4],[0,3,39,20,40,5,37,57,219,128,130]),([w109,w8,w66,w46,w3],[2,39,6,33,3,37,49,92,58,57,139]),([w4,w127,w66,w46,w25],[0,1,3,7,54,57,13,39,37,92,88,115,163]),([w7,w41,w44,w40,w81],[0,40,7,74,1,69,9,36,5,49,33]),([w7,w41,w128,w40,w62],[40,7,28,54,13,74,1,49,95])]
noncomputable def s15_G4x30 : List StP :=[([w58,w61,w125,w3,w41],[3,39,49,40,29,1,5,7,90,163]),([w58,w46,w101,w3,w25],[20,1,40,56,39,29,72,2,5,7,28,57,128]),([w129,w38,w7,w47,w62],[42,57,7,28,40,5,13,56,131]),([w38,w7,w130,w62],[3,57,40,5,92,28,13,56,9,130]),([w131,w43,w3,w25,w62],[3,56,54,7,25,1,2,90,14,13,33,97]),([w97,w3,w68,w62,w81],[0,1,7,56,15,28,72,46,54,71,91,74,95]),([w7,w132,w25,w47,w62],[7,9,1,42,15,74,36,5,20])]
noncomputable def s15_G4x31 : List StP :=[([w58,w61,w120,w3,w41],[3,49,9,1,29,40,18,5,33,163]),([w42,w61,w77,w62],[5,54,20,9,1,37,57,40,15,29,199]),([w61,w85,w3,w41,w62],[1,3,49,9,7,54,44,19,29,40,163]),([w8,w43,w3,w25,w44],[0,1,2,3,7,54,9,27,19,71]),([w127,w66,w46,w3,w41],[0,2,49,1,54,13,39,37,92,88,33,163,213]),([w133,w66,w46,w3,w25],[0,54,1,2,13,3,7,81,37,92,33,232,229]),([w46,w7,w3,w134,w25],[1,20,33,56,7,14,42,5,128]),([w7,w3,w122,w41,w62],[1,3,49,54,28,13,9,44,40,20,69,85,202])]
noncomputable def s15_G4x32 : List StP :=[([w58,w82,w7,w25,w135],[42,21,29,39,28,1,5,13,128,148])]
noncomputable def s15_G4x33 : List StP :=[([w58,w61,w101,w3,w62],[20,9,3,1,40,29,33,18,5,57]),([w42,w7,w25,w44,w62],[0,7,9,1,20,13,57,42,44,5,95,119]),([w38,w4,w66,w46],[0,2,39,54,3,37,57,14,56,69,213,229]),([w85,w7,w25,w47,w62],[0,54,1,42,29,13,57,9,5,20,7,163]),([w4,w46,w7,w74],[0,1,3,57,7,54,29,47,14,13,28,157,208]),([w4,w7,w25,w44,w81],[0,1,7,9,54,13,57,3,44,5,88,74]),([w4,w7,w25,w124,w62],[1,7,54,13,9,15,3,28,57,74,208]),([w0,w8,w136,w44,w81],[7,1,46,43,74,9,86,5,37,21,10]),([w8,w70,w46,w3,w25],[0,1,2,3,7,54,17,37,92,88,102,229]),([w66,w46,w120,w3,w41],[54,9,1,2,49,18,37,92,85,33,103,163])]
noncomputable def s15_G4x34 : List StP :=[([w58,w4,w7,w25,w44],[1,3,20,29,57,39,5,7,28,91,128]),([w58,w4,w7,w25,w128],[1,54,28,13,9,91,3,29,7,33,208,128]),([w137,w4,w7,w25,w62],[1,54,3,29,13,7,9,44,20,28,185]),([w138,w4,w7,w25,w62],[1,3,13,20,29,44,39,5,7,57,91,157]),([w4,w70,w7,w25,w62],[0,1,3,54,13,28,57,45,44,48,7,202,119]),([w4,w46,w7,w25,w74],[0,1,7,54,13,57,45,3,88,28,208,128]),([w4,w46,w7,w25,w128],[0,1,7,54,13,57,91,45,3,88,28,208,128]),([w82,w7,w25,w135,w62],[42,29,13,21,28,57,9,5,91,128,148]),([w8,w77,w46,w53,w25],[0,2,20,7,30,23,1,39,54,139]),([w8,w77,w46,w126,w25],[2,3,7,30,21,39,64,1,54,139]),([w7,w25,w47,w128,w62],[7,28,54,13,1,42,33,95])]
noncomputable def s15_G4x35 : List StP :=[([w58,w42,w61,w38],[0,39,20,5,37,40,57,1,219,130,128]),([w42,w38,w66,w46],[0,39,54,2,37,57,56,1,69,229,130]),([w104,w97,w3,w25,w62],[1,2,54,7,72,56,25,15,39]),([w4,w7,w25,w86,w62],[0,1,7,9,54,29,20,3,44,5,55,57]),([w7,w53,w3,w25,w64],[40,20,7,84,6,33,56,1,187,148])]
noncomputable def s15_G4x36 : List StP :=[([w58,w38,w7,w47],[0,42,40,57,5,13,39,28,56,7,130,178]),([w58,w82,w7,w25,w44],[1,42,21,29,57,39,5,7,28,91,128]),([w138,w82,w0,w25,w62],[1,42,13,24,29,57,17,12,44,5,91]),([w138,w82,w7,w25,w62],[1,42,13,21,29,44,39,5,7,57,91,148]),([w38,w49,w7,w62],[0,40,5,28,57,13,9,56,130,202]),([w139,w4,w43,w25,w62],[3,56,54,25,14,31,39,7,33]),([w4,w7,w25,w135,w62],[3,29,13,20,28,57,9,5,91,128,148])]
noncomputable def s15_G4x37 : List StP :=[([w42,w140,w7,w25,w62],[7,9,1,20,15,56,42,5,57,208]),([w42,w0,w8,w44,w81],[0,7,1,10,74,9,20,21,46,5,54,51]),([w66,w46,w3,w84,w25],[0,33,2,39,25,3,7,14,37,54,88,115]),([w66,w46,w3,w126,w41],[2,49,72,39,25,33,1,37,54,88,57,112,128]),([w7,w141,w47,w62],[1,56,42,57,5,7,9,13,130,131])]
noncomputable def s15_G4x38 : List StP :=[([w58,w4,w7,w25,w135],[3,20,29,39,28,1,5,13,128,148]),([w58,w4,w7,w25,w142],[29,3,57,39,54,13,28,20,7,88,208,128]),([w38,w8,w143,w40,w62],[2,12,39,7,13,28,9,1]),([w144,w97,w3,w62,w81],[2,33,56,7,54,1,3,16,47,71,9,134,190]),([w82,w0,w41,w44,w81],[1,7,12,54,21,10,6,13,28,5,57]),([w7,w120,w130,w25,w62],[1,3,92,9,18,44,36,5,20,13,33,119])]
noncomputable def s15_G4x39 : List StP :=[([w61,w85,w4,w25,w62],[1,7,54,57,13,29,42,44,20,163]),([w38,w46,w7,w47],[0,42,57,40,56,7,5,13,2,39,130,187]),([w82,w7,w25,w44,w81],[0,1,7,54,28,57,13,42,44,5,9,74]),([w82,w7,w25,w128,w62],[1,7,28,54,13,42,33,74,95]),([w7,w47,w89,w62],[1,42,57,48,28,5,13,40,15,130])]
noncomputable def s15_G4x40 : List StP :=[([w58,w7,w3,w41,w128],[1,40,49,91,29,23,39,7,69,28,178]),([w137,w7,w3,w41,w62],[1,3,54,29,40,13,44,39,7,28,185]),([w145,w7,w3,w25,w62],[1,40,5,20,18,7,9,54,95]),([w4,w66,w46,w120,w25],[1,54,9,57,3,7,37,92,85,91,115,163]),([w70,w7,w3,w41,w62],[0,1,3,54,49,28,13,45,44,40,20,7,69,202]),([w46,w7,w3,w25,w68],[0,1,40,72,7,54,13,45,3,88,28,33,187,232]),([w46,w7,w3,w25,w146],[1,40,72,7,54,13,84,3,88,28,33,187,232]),([w46,w7,w3,w41,w74],[0,1,40,49,7,54,13,45,3,69,88,28,227]),([w46,w7,w3,w41,w128],[0,1,40,49,7,54,13,91,45,69,88,28,187])]
noncomputable def s15_G4x41 : List StP :=[([w58,w61,w4,w120,w25],[1,3,28,29,57,7,13,39,5,20,91,115,163]),([w38,w8,w113,w46],[1,40,5,17,37,69,23,229,148,232]),([w38,w46,w7,w83,w25],[0,40,20,33,7,56,39,5,54,69,128,187]),([w38,w46,w7,w84,w25],[0,40,20,33,7,56,3,39,5,54,90,88,128])]
noncomputable def s15_G4x42 : List StP :=[([w58,w8,w69,w40],[1,42,40,7,69,30,29,6,28,128,148,103]),([w67,w46,w7,w3,w25],[0,33,40,20,5,7,54,3,39,69,90,128])]
noncomputable def s15_G4x43 : List StP :=[([w58,w61,w4,w125,w25],[29,3,39,7,28,13,57,5,20,90,219,115]),([w58,w7,w3,w41,w142],[3,29,40,49,39,54,28,5,7,69,88,178]),([w38,w8,w46,w52],[0,2,39,17,37,69,23,1,213,229,234]),([w51,w7,w53,w3,w25],[0,20,6,33,40,7,56,1,2,90,97,148,187]),([w7,w3,w25,w87,w62],[0,1,7,54,13,9,15,2,3,69,28]),([w7,w3,w41,w44,w81],[0,1,40,7,18,9,49,44,5,54,88]),([w7,w3,w41,w124,w62],[1,40,49,7,54,9,13,15,3,28,208])]
noncomputable def s15_G4x44 : List StP :=[([w38,w7,w83,w25,w62],[40,5,7,9,20,33,56,54,69,187]),([w38,w7,w147,w25,w62],[0,40,7,9,54,1,20,15,42,64,13]),([w38,w7,w84,w25,w62],[40,5,7,9,88,1,3,20,54,56,95]),([w43,w41,w40,w62],[0,1,30,2,7,28,54,74,213,128])]
noncomputable def s15_G4x45 : List StP :=[([w67,w7,w3,w25,w62],[5,7,9,54,33,1,3,20,69,95]),([w8,w43,w25,w44,w40],[0,2,7,17,54,42,1,39,19,6,33]),([w127,w46,w7,w25,w47],[0,1,42,29,54,13,57,48,5,20,28,128,163]),([w46,w7,w3,w25,w148],[33,3,56,40,7,2,39,5,20,54,90,13,97])]
noncomputable def s15_D4 : BTree StP :=(BN (BN (BN (BN (BN (BL s15_G4x0) (BL s15_G4x1)) (BN (BN (BL s15_G4x2) (BL s15_G4x3)) (BN (BL s15_G4x4) (BL s15_G4x5)))) (BN (BN (BN (BL s15_G4x6) (BL s15_G4x7)) (BN (BL s15_G4x8) (BL s15_G4x9))) (BN (BN (BL s15_G4x10) (BL s15_G4x11)) (BN (BL s15_G4x12) (BL s15_G4x13))))) (BN (BN (BN (BL s15_G4x14) (BL s15_G4x15)) (BN (BL s15_G4x16) (BL s15_G4x17))) (BN (BN (BN (BL s15_G4x18) (BL s15_G4x19)) (BN (BL s15_G4x20) (BL s15_G4x21))) (BN (BL s15_G4x22) (BN (BL s15_G4x23) (BL s15_G4x24)))))) (BN (BN (BN (BN (BL s15_G4x25) (BN (BL s15_G4x26) (BL s15_G4x27))) (BN (BL s15_G4x28) (BL s15_G4x29))) (BN (BL s15_G4x30) (BL s15_G4x31))) (BN (BN (BN (BN (BL s15_G4x32) (BL s15_G4x33)) (BN (BL s15_G4x34) (BL s15_G4x35))) (BN (BN (BL s15_G4x36) (BL s15_G4x37)) (BN (BL s15_G4x38) (BL s15_G4x39)))) (BN (BN (BN (BL s15_G4x40) (BL s15_G4x41)) (BL s15_G4x42)) (BN (BN (BL s15_G4x43) (BL s15_G4x44)) (BL s15_G4x45))))))
set_option maxHeartbeats 0 in theorem s15_C4x0 : K true s15_T s15_t 3 s15_D3 s15_G4x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x1 : K true s15_T s15_t 3 s15_D3 s15_G4x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x2 : K true s15_T s15_t 3 s15_D3 s15_G4x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x3 : K true s15_T s15_t 3 s15_D3 s15_G4x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x4 : K true s15_T s15_t 3 s15_D3 s15_G4x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x5 : K true s15_T s15_t 3 s15_D3 s15_G4x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x6 : K true s15_T s15_t 3 s15_D3 s15_G4x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x7 : K true s15_T s15_t 3 s15_D3 s15_G4x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x8 : K true s15_T s15_t 3 s15_D3 s15_G4x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x9 : K true s15_T s15_t 3 s15_D3 s15_G4x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x10 : K true s15_T s15_t 3 s15_D3 s15_G4x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x11 : K true s15_T s15_t 3 s15_D3 s15_G4x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x12 : K true s15_T s15_t 3 s15_D3 s15_G4x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x13 : K true s15_T s15_t 3 s15_D3 s15_G4x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x14 : K true s15_T s15_t 3 s15_D3 s15_G4x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x15 : K true s15_T s15_t 3 s15_D3 s15_G4x15 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x16 : K true s15_T s15_t 3 s15_D3 s15_G4x16 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x17 : K true s15_T s15_t 3 s15_D3 s15_G4x17 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x18 : K true s15_T s15_t 3 s15_D3 s15_G4x18 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x19 : K true s15_T s15_t 3 s15_D3 s15_G4x19 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x20 : K true s15_T s15_t 3 s15_D3 s15_G4x20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x21 : K true s15_T s15_t 3 s15_D3 s15_G4x21 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x22 : K true s15_T s15_t 3 s15_D3 s15_G4x22 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x23 : K true s15_T s15_t 3 s15_D3 s15_G4x23 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x24 : K true s15_T s15_t 3 s15_D3 s15_G4x24 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x25 : K true s15_T s15_t 3 s15_D3 s15_G4x25 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x26 : K true s15_T s15_t 3 s15_D3 s15_G4x26 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x27 : K true s15_T s15_t 3 s15_D3 s15_G4x27 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x28 : K true s15_T s15_t 3 s15_D3 s15_G4x28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x29 : K true s15_T s15_t 3 s15_D3 s15_G4x29 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x30 : K true s15_T s15_t 3 s15_D3 s15_G4x30 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x31 : K true s15_T s15_t 3 s15_D3 s15_G4x31 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x32 : K true s15_T s15_t 3 s15_D3 s15_G4x32 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x33 : K true s15_T s15_t 3 s15_D3 s15_G4x33 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x34 : K true s15_T s15_t 3 s15_D3 s15_G4x34 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x35 : K true s15_T s15_t 3 s15_D3 s15_G4x35 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x36 : K true s15_T s15_t 3 s15_D3 s15_G4x36 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x37 : K true s15_T s15_t 3 s15_D3 s15_G4x37 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x38 : K true s15_T s15_t 3 s15_D3 s15_G4x38 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x39 : K true s15_T s15_t 3 s15_D3 s15_G4x39 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x40 : K true s15_T s15_t 3 s15_D3 s15_G4x40 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x41 : K true s15_T s15_t 3 s15_D3 s15_G4x41 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x42 : K true s15_T s15_t 3 s15_D3 s15_G4x42 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x43 : K true s15_T s15_t 3 s15_D3 s15_G4x43 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x44 : K true s15_T s15_t 3 s15_D3 s15_G4x44 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x45 : K true s15_T s15_t 3 s15_D3 s15_G4x45 = true := by decide +kernel
theorem s15_I4 : LevelNT true s15_T 4 s15_D4 := (LN (LN (LN (LN (LN (LL s15_B s15_W s15_I3 s15_C4x0) (LL s15_B s15_W s15_I3 s15_C4x1)) (LN (LN (LL s15_B s15_W s15_I3 s15_C4x2) (LL s15_B s15_W s15_I3 s15_C4x3)) (LN (LL s15_B s15_W s15_I3 s15_C4x4) (LL s15_B s15_W s15_I3 s15_C4x5)))) (LN (LN (LN (LL s15_B s15_W s15_I3 s15_C4x6) (LL s15_B s15_W s15_I3 s15_C4x7)) (LN (LL s15_B s15_W s15_I3 s15_C4x8) (LL s15_B s15_W s15_I3 s15_C4x9))) (LN (LN (LL s15_B s15_W s15_I3 s15_C4x10) (LL s15_B s15_W s15_I3 s15_C4x11)) (LN (LL s15_B s15_W s15_I3 s15_C4x12) (LL s15_B s15_W s15_I3 s15_C4x13))))) (LN (LN (LN (LL s15_B s15_W s15_I3 s15_C4x14) (LL s15_B s15_W s15_I3 s15_C4x15)) (LN (LL s15_B s15_W s15_I3 s15_C4x16) (LL s15_B s15_W s15_I3 s15_C4x17))) (LN (LN (LN (LL s15_B s15_W s15_I3 s15_C4x18) (LL s15_B s15_W s15_I3 s15_C4x19)) (LN (LL s15_B s15_W s15_I3 s15_C4x20) (LL s15_B s15_W s15_I3 s15_C4x21))) (LN (LL s15_B s15_W s15_I3 s15_C4x22) (LN (LL s15_B s15_W s15_I3 s15_C4x23) (LL s15_B s15_W s15_I3 s15_C4x24)))))) (LN (LN (LN (LN (LL s15_B s15_W s15_I3 s15_C4x25) (LN (LL s15_B s15_W s15_I3 s15_C4x26) (LL s15_B s15_W s15_I3 s15_C4x27))) (LN (LL s15_B s15_W s15_I3 s15_C4x28) (LL s15_B s15_W s15_I3 s15_C4x29))) (LN (LL s15_B s15_W s15_I3 s15_C4x30) (LL s15_B s15_W s15_I3 s15_C4x31))) (LN (LN (LN (LN (LL s15_B s15_W s15_I3 s15_C4x32) (LL s15_B s15_W s15_I3 s15_C4x33)) (LN (LL s15_B s15_W s15_I3 s15_C4x34) (LL s15_B s15_W s15_I3 s15_C4x35))) (LN (LN (LL s15_B s15_W s15_I3 s15_C4x36) (LL s15_B s15_W s15_I3 s15_C4x37)) (LN (LL s15_B s15_W s15_I3 s15_C4x38) (LL s15_B s15_W s15_I3 s15_C4x39)))) (LN (LN (LN (LL s15_B s15_W s15_I3 s15_C4x40) (LL s15_B s15_W s15_I3 s15_C4x41)) (LL s15_B s15_W s15_I3 s15_C4x42)) (LN (LN (LL s15_B s15_W s15_I3 s15_C4x43) (LL s15_B s15_W s15_I3 s15_C4x44)) (LL s15_B s15_W s15_I3 s15_C4x45))))))
noncomputable def s15_G5x0 : List StP :=[([w58,w61,w38,w8],[0,1,39,21,40,5,6,30,29,103,219,128,220]),([w58,w38,w8,w46,w3,w25],[0,40,39,7,20,28,23,14,1,2,3,5,22,140,112,128,148]),([w8,w66,w7,w3,w60,w62],[0,1,5,6,3,40,28,56,9,2,20,7,23,139,131]),([w8,w72,w7,w3,w25,w62],[0,1,3,23,5,6,40,29,2,39,7,33,95,97])]
noncomputable def s15_G5x1 : List StP :=[([w58,w95,w4,w7,w3,w25],[3,20,40,57,28,54,25,9,1,39,5,7,56,128,148,178,181]),([w96,w0,w8,w3,w25,w62],[1,11,5,6,10,7,29,3,56,20,9,97]),([w96,w8,w7,w3,w25,w62],[0,1,5,6,3,23,29,40,20,7,10,28,9,95,97]),([w63,w8,w7,w3,w25,w62],[0,1,3,5,21,29,40,7,54,47,28,12,52,110,97]),([w61,w0,w8,w3,w60,w62],[1,3,11,5,6,10,29,7,56,37,28,103]),([w61,w8,w7,w3,w60,w62],[0,1,3,5,6,29,40,7,56,37,10,28,23,139]),([w38,w0,w8,w118,w47,w62],[0,42,7,10,8,28,12,9,74,5,20,13,56,131,139]),([w38,w149,w7,w25,w62],[0,40,5,7,6,9,1,20,57,56,28,42,139,106,131]),([w38,w7,w25,w150,w62],[0,40,5,7,6,9,1,20,57,56,28,42,139,106,148]),([w0,w8,w72,w3,w25,w62],[0,1,2,3,4,5,6,9,36,40,7,10,33,139]),([w8,w46,w7,w3,w25,w65],[0,1,40,5,6,7,56,45,2,3,39,33,23,139,97,148]),([w8,w46,w7,w3,w25,w60],[0,1,40,5,6,7,56,45,2,3,44,39,23,139,97,148]),([w7,w3,w25,w47,w62,w81],[0,7,57,40,28,54,18,1,3,5,16,90,47,56,97,95,112,131])]
noncomputable def s15_G5x2 : List StP :=[([w111,w7,w3,w25,w62],[0,1,5,7,28,57,3,40,20,54,71,14,18,49,112,97,131]),([w38,w8,w46,w7,w25,w50],[0,40,5,20,7,23,1,45,2,42,44,39,50,54,95,139,187]),([w38,w46,w51,w7,w3,w25],[0,20,40,7,6,14,81,56,1,2,3,5,22,187,148,112,128]),([w55,w46,w7,w3,w25,w41],[0,40,49,1,23,7,5,45,3,39,54,16,69,25,33,150,110,213]),([w8,w43,w3,w25,w40,w62],[0,2,7,54,28,3,27,14,1,42,19,56,135,95]),([w7,w92,w25,w62],[0,1,5,20,18,7,9,54,33,128,95])]
noncomputable def s15_G5x3 : List StP :=[([w61,w8,w75,w3,w25,w62],[0,1,40,5,7,27,3,29,28,37,20,16,10,12,103]),([w38,w8,w121,w25,w62],[0,39,6,1,37,30,23,7,10,9,43,2,69,103]),([w38,w8,w43,w3,w25,w62],[0,2,7,54,9,27,56,1,3,61,23,140,95,103])]
noncomputable def s15_G5x4 : List StP :=[([w111,w38,w0,w8,w25,w62],[0,5,7,10,6,1,28,12,8,17,42,21]),([w61,w7,w101,w3,w62],[0,5,1,3,33,40,37,20,25,72,14,54,56,18,28,57,112,119]),([w45,w8,w7,w3,w25,w62],[0,29,5,20,40,28,23,9,1,2,54,69,128,95,97]),([w104,w0,w8,w3,w25,w62],[1,2,5,6,7,10,58,56,15,45,40,14,97]),([w104,w8,w7,w3,w25,w62],[0,1,5,58,18,6,7,40,15,45,2,39,22,14,97,102]),([w8,w7,w115,w3,w25,w62],[0,1,3,23,5,6,28,40,9,2,50,33,106,110]),([w7,w3,w25,w50,w41,w62],[1,7,28,40,49,23,5,45,3,54,69,33,52,106,97,112,128]),([w7,w3,w25,w60,w41,w62],[0,1,5,7,9,54,40,49,33,56,23,106,184]),([w7,w3,w25,w60,w151,w62],[0,1,5,7,9,54,86,49,57,56,131,139,184])]
noncomputable def s15_G5x5 : List StP :=[([w58,w59,w8,w7,w3,w25],[0,29,40,5,6,39,28,56,1,3,35,7,23,139,97,181]),([w58,w45,w8,w7,w3,w25],[0,29,20,40,23,39,28,5,1,35,54,69,128,97,112]),([w58,w8,w46,w3,w25,w69],[1,40,7,30,56,45,2,3,39,54,70,23,128,103,148]),([w61,w38,w57,w0,w8,w62],[11,37,20,23,1,5,53,29,32,54,33,139,119,133]),([w61,w38,w57,w8,w7,w62],[0,1,40,5,20,37,23,29,53,54,32,28,33,139,119,150]),([w61,w57,w7,w3,w41,w62],[0,3,49,7,1,5,23,29,40,54,16,25,28,33,150,119]),([w38,w8,w77,w46,w25,w62],[0,2,20,7,1,23,9,15,45,42,39,50,84,95,128,144,187]),([w102,w8,w43,w3,w25,w62],[0,2,3,23,54,14,27,1,45,39,7,90,95,97,102]),([w8,w43,w3,w25,w69,w62],[0,1,2,54,30,56,7,3,6,47,28,70,23,128,103])]
noncomputable def s15_G5x6 : List StP :=[([w58,w61,w3,w41],[0,1,3,39,49,5,7,30,40,29,112,103,128]),([w152,w46,w7,w3,w25,w41],[40,49,7,33,54,72,14,13,1,3,5,16,28,57,128]),([w63,w38,w0,w8,w25,w62],[11,5,28,12,20,23,1,29,42,7,54,52,103,225]),([w63,w38,w8,w7,w25,w62],[0,5,1,20,40,29,23,28,42,7,54,12,52,139,106]),([w93,w8,w43,w3,w25,w62],[0,1,2,30,3,7,54,19,37,6,28,56,128,103]),([w61,w38,w0,w8,w50,w62],[0,11,37,20,23,1,5,29,32,54,33,52,139,190,119]),([w61,w38,w8,w7,w50,w62],[0,40,20,37,23,1,5,29,54,32,28,33,52,139,119]),([w57,w46,w7,w3,w25,w41],[0,1,40,49,5,7,23,45,3,44,39,50,54,16,69,25,150,110,213]),([w119,w46,w7,w3,w25,w41],[0,40,49,7,72,14,54,13,33,1,3,5,16,28,57,227])]
noncomputable def s15_G5x7 : List StP :=[([w58,w61,w57,w8,w3,w25],[0,40,1,3,39,5,7,28,44,35,20,50,10,103,112,115]),([w58,w7,w3,w90,w25,w41],[0,39,40,49,29,23,28,5,1,3,35,54,16,69,14,25,150,222]),([w152,w61,w7,w3,w41,w62],[3,49,7,54,72,14,18,40,33,1,5,16,13,28,57,128]),([w57,w66,w7,w3,w41,w62],[0,3,28,49,1,5,23,9,40,20,7,54,16,69,25,33,150,119])]
noncomputable def s15_G5x8 : List StP :=[([w42,w0,w8,w25,w50,w81],[0,7,10,5,54,30,9,12,1,46,20,47,13,33,52,95,224]),([w42,w0,w8,w25,w60,w62],[0,5,6,7,9,10,12,46,20,33,57,30,131]),([w38,w0,w8,w153,w25,w62],[2,5,6,7,10,9,1,20,61,30,3,40]),([w38,w0,w8,w25,w154,w81],[2,7,1,8,54,10,28,39,40,20,51,47,13,56,144]),([w38,w0,w8,w25,w155,w62],[2,5,6,7,10,9,1,30,40,20,96]),([w95,w0,w8,w136,w25,w50],[7,54,30,9,46,1,5,20,21,86,10,66,52,84]),([w156,w4,w7,w3,w25,w62],[5,7,9,54,20,57,40,3,69,72,33,131,95]),([w4,w0,w8,w25,w50,w81],[0,7,1,10,54,47,23,5,6,45,46,3,88,13,52,95,224]),([w4,w0,w7,w25,w60,w62],[0,1,5,6,10,57,56,29,12,30,23,3,7,33]),([w4,w7,w3,w25,w91,w62],[0,7,9,54,40,57,20,25,1,3,5,55,69,95,131,97]),([w0,w8,w3,w89,w62,w81],[1,11,12,7,56,15,28,58,45,5,54,26,74,91,95]),([w8,w7,w3,w89,w62,w81],[0,1,56,40,7,54,58,66,28,45,48,5,10,23,91,15,74,106])]
noncomputable def s15_G5x9 : List StP :=[([w38,w157,w0,w8,w25,w50],[7,2,5,54,17,9,1,21,56,40,10,69,33,52,95,224]),([w95,w7,w3,w25,w47,w62],[0,7,57,28,40,54,3,1,19,5,20,16,14,18,97,95,131]),([w0,w8,w60,w47,w62],[0,1,4,42,8,5,7,10,6,28,12,9,131]),([w7,w3,w25,w141,w158,w62],[1,5,7,9,54,40,20,72,57,131,130,184]),([w7,w3,w25,w89,w62,w64],[0,1,7,28,40,6,71,58,15,45,3,29,5,128,106,157]),([w7,w3,w25,w69,w73,w62],[0,1,7,54,33,56,40,49,47,71,70,128,112,157]),([w7,w3,w25,w128,w159,w62],[1,7,54,28,13,45,44,86,49,30,74,106,158])]
noncomputable def s15_G5x10 : List StP :=[([w58,w38,w8,w7,w40,w62],[42,20,40,69,23,28,74,1,39,5,7,12,9,128,148]),([w58,w4,w7,w90,w25],[0,3,20,39,29,28,5,53,57,56,1,54,14,150,97,181]),([w58,w7,w101,w3,w25],[0,20,1,40,39,5,29,72,25,54,28,56,35,7,57,222,112,97]),([w58,w7,w3,w25,w47,w62],[0,57,3,40,28,9,18,1,39,5,20,7,97,95,112,119,131]),([w38,w0,w7,w25,w50,w64],[0,11,20,12,23,1,29,6,38,42,40,7,54,51,33,52,95]),([w38,w7,w40,w62,w64],[0,7,28,42,20,40,6,69,56,74,71,9,1,5,128,148,95]),([w160,w0,w3,w41,w128,w62],[1,2,7,54,28,13,18,45,44,49,21,10,69,31,12]),([w77,w108,w7,w3,w25,w62],[0,1,3,56,5,54,9,2,36,40,57,95]),([w46,w51,w7,w3,w25,w69],[0,1,33,56,40,7,2,3,54,6,66,71,128,112,157,148]),([w46,w51,w7,w3,w25,w81],[0,1,33,56,91,40,7,2,3,54,71,97,112]),([w46,w7,w101,w3,w25],[0,20,1,40,5,7,54,72,14,33,25,56,39,57,213,112]),([w46,w7,w3,w25,w47,w62],[0,57,3,40,7,18,1,2,5,20,50,90,28,97,131,95,112,119]),([w43,w97,w7,w3,w25,w62],[0,1,3,56,33,54,2,40,71,97,110]),([w7,w3,w25,w141,w62,w64],[1,7,9,40,6,20,56,15,3,29,5,128,157,148])]
noncomputable def s15_G5x11 : List StP :=[([w76,w38,w0,w8,w77,w62],[2,5,17,9,1,20,21,36,40,37,32,69,103,190]),([w42,w7,w3,w25,w62,w81],[0,7,9,57,40,54,56,1,5,20,16,66,18,97,95,112,184]),([w38,w15,w8,w40,w62,w81],[0,2,7,12,54,56,74,28,1,42,40,5,20,47,9,95,131,144]),([w38,w0,w8,w25,w50,w161],[2,7,5,54,10,17,9,1,40,20,47,33,52,95]),([w38,w8,w66,w46,w3,w62],[0,2,37,28,3,23,9,14,18,1,39,58,84,128,112,213,229]),([w38,w8,w7,w40,w62,w81],[0,40,7,54,56,74,28,1,2,42,5,20,6,47,23,9,106,103,131,128]),([w94,w102,w7,w3,w25,w62],[54,3,40,20,25,14,1,71,9,36,29,49,7,15,157,128]),([w94,w16,w7,w3,w25,w62],[0,54,3,40,1,7,25,28,71,45,29,20,49,14,15,95,119]),([w55,w4,w46,w7,w25],[0,3,56,1,5,7,53,29,14,57,39,54,33,157,150]),([w4,w43,w3,w25,w62],[0,3,56,7,9,54,25,2,57,1,97,130]),([w4,w7,w3,w25,w69,w62],[0,7,54,40,57,56,14,25,1,3,5,47,28,70,148,95,97,131]),([w162,w7,w3,w25,w89,w62],[1,5,7,28,6,40,58,13,45,21,57,106,133])]
noncomputable def s15_G5x12 : List StP :=[([w42,w95,w0,w8,w25,w50],[0,7,5,54,30,9,10,12,1,46,42,66,33,52]),([w61,w57,w4,w7,w25,w62],[0,1,5,57,53,29,3,7,37,20,54,28,33,131,150]),([w57,w0,w7,w25,w47,w62],[0,1,42,5,57,29,10,53,12,30,20,7,54,33,52,150]),([w4,w46,w7,w3,w25,w69],[0,40,57,7,56,54,14,25,1,3,5,47,112,148,187]),([w4,w46,w7,w3,w25,w81],[0,40,57,7,56,18,54,14,25,1,3,5,28,97,112,148,187]),([w4,w43,w7,w3,w25,w62],[0,3,56,54,40,57,25,1,2,5,7,187,131,97,102]),([w0,w8,w25,w50,w47,w62],[0,7,10,28,12,1,42,5,30,20,54,47,33,52,131]),([w0,w8,w25,w60,w47,w62],[0,5,7,10,6,1,9,12,30,42,36,33,57,56,52]),([w8,w143,w25,w40,w62],[0,2,39,7,28,12,6,1,30,74,10,13,37,228,189]),([w46,w97,w3,w25,w81],[0,1,33,56,91,2,7,54,25,3,71,28,128,194,227,232]),([w43,w97,w3,w25,w62],[0,1,3,56,54,33,2,25,7,71,128,95,134,110])]
noncomputable def s15_G5x13 : List StP :=[([w82,w7,w3,w25,w62,w81],[0,40,7,57,28,54,23,27,18,1,3,5,90,47,97,106,112,131]),([w77,w7,w3,w25,w62,w64],[1,3,56,40,6,9,15,36,29,5,7,84,128,157,95]),([w46,w7,w3,w25,w69,w73],[0,1,33,7,56,2,49,54,47,71,128,110,157]),([w46,w7,w3,w25,w69,w64],[1,33,40,7,84,56,3,54,6,66,71,157,128,148])]
noncomputable def s15_G5x14 : List StP :=[([w38,w46,w7,w3,w25,w64],[0,40,7,84,6,20,81,56,1,3,5,22,28,187,148]),([w163,w97,w3,w25,w62,w81],[0,1,2,54,56,18,25,9,15,3,7,90,47,71,33,97,134]),([w85,w7,w3,w25,w62,w64],[1,3,56,40,6,29,15,9,7,54,81,110,97]),([w57,w7,w25,w47,w62],[0,7,28,1,42,5,57,16,29,18,20,54,33,52,131,150,95,97]),([w0,w8,w136,w25,w50,w81],[7,1,46,54,30,5,66,56,45,86,20,10,13,52,84,95]),([w0,w8,w136,w25,w60,w62],[5,7,6,1,46,9,56,30,23,86,20,54,10,79,96]),([w8,w66,w46,w3,w69,w62],[1,2,30,7,23,3,18,37,92,54,28,70,84,128]),([w113,w7,w3,w25,w62,w64],[0,1,3,40,6,58,71,28,15,45,29,5,7,148,95]),([w51,w7,w3,w25,w69,w62],[1,6,33,56,40,7,2,3,54,66,71,128,157,148])]
noncomputable def s15_G5x15 : List StP :=[([w58,w4,w7,w3,w25,w91],[0,39,40,57,20,54,25,28,1,3,5,55,7,69,112,128,148,178,181]),([w42,w95,w7,w3,w25,w62],[7,9,57,40,54,20,1,3,5,16,69,56,97,95,119,184]),([w61,w38,w0,w3,w62,w64],[37,20,43,3,11,32,51,34,14,1,5,18,76]),([w61,w38,w7,w3,w62,w64],[3,40,6,37,20,14,81,56,18,1,5,32,22,28,76,128,148,185]),([w57,w4,w46,w7,w25],[0,3,56,1,57,5,7,53,29,14,44,39,54,157,150]),([w103,w4,w7,w25,w62],[0,1,3,56,7,28,15,5,57,53,29,14,54,157,150]),([w4,w106,w0,w25,w60,w62],[0,1,5,7,9,54,10,56,32,57,12,30,79,96]),([w4,w164,w7,w3,w25,w62],[3,54,20,40,57,28,25,9,1,19,5,7,148,178]),([w157,w0,w8,w3,w25,w50],[1,7,54,21,47,27,2,5,45,40,10,56,52,95,224]),([w7,w3,w25,w50,w64],[0,1,3,56,7,28,40,6,29,81,14,71,54,52,157,128])]
noncomputable def s15_G5x16 : List StP :=[([w58,w61,w38,w8,w3,w62],[0,40,20,9,3,37,14,18,1,5,49,32,128,112,219,221]),([w58,w61,w8,w3,w90,w25],[0,40,3,39,29,5,27,28,1,35,20,7,16,103,112,115]),([w38,w45,w8,w7,w25,w62],[0,5,40,28,20,23,9,29,1,2,54,69,128,95,106]),([w38,w95,w0,w8,w47,w62],[0,42,8,20,7,10,28,12,5,54,56,99]),([w38,w77,w108,w7,w25,w62],[0,5,54,20,9,1,40,2,42,36,57,95,133,134]),([w38,w46,w51,w7,w25,w62],[1,20,33,56,7,2,42,40,50,6,128]),([w4,w66,w46,w3,w25,w62],[0,2,57,3,7,28,14,9,18,1,39,37,50,70,84,97,112,128]),([w113,w7,w25,w40,w62,w64],[0,42,40,6,69,71,28,1,45,29,5,7,15,134,148])]
noncomputable def s15_G5x17 : List StP :=[([w58,w61,w4,w3,w25,w62],[0,3,28,40,57,7,14,9,18,1,39,5,37,20,112,148,128]),([w38,w8,w66,w46],[0,2,39,6,1,37,30,23,69,213,229]),([w103,w7,w3,w25,w41,w62],[1,7,28,40,49,23,15,45,3,5,54,69,25,150,119])]
noncomputable def s15_G5x18 : List StP :=[([w38,w102,w7,w25,w62,w64],[0,40,6,20,14,9,1,81,56,15,42,29,5,7,22,128,148]),([w38,w57,w8,w46,w7,w25],[0,40,5,20,7,53,23,1,45,2,42,44,39,50,54,139,150,187]),([w38,w0,w7,w40,w62,w64],[42,20,11,6,69,23,12,38,1,40,5,7,51,43,74,95]),([w38,w77,w7,w25,w62,w64],[0,40,6,20,9,1,56,15,42,36,29,5,7,84,128,95,148]),([w4,w0,w43,w3,w25,w62],[3,56,54,10,2,27,57,11,30,1,5,7,25,31,41,97]),([w54,w7,w3,w25,w47,w62],[0,5,57,3,13,28,1,2,40,7,54,112,131,95,133])]
noncomputable def s15_G5x19 : List StP :=[([w58,w8,w7,w3,w25,w50],[0,1,3,21,40,29,39,28,56,44,35,5,7,54,128,97,112]),([w58,w8,w7,w3,w25,w60],[0,1,40,5,6,39,28,56,3,44,35,7,23,139,97,181]),([w38,w15,w8,w25,w50,w81],[2,7,10,54,9,5,6,1,40,20,47,13,33,56,52,144]),([w38,w15,w8,w25,w60,w62],[5,6,2,7,10,9,40,20,33,131]),([w38,w8,w7,w25,w50,w81],[0,40,7,1,54,5,28,56,45,2,20,6,47,13,33,23,52,128]),([w38,w8,w7,w25,w60,w62],[0,5,6,7,9,40,1,2,20,33,56,23,106,131,139]),([w16,w7,w25,w40,w62,w64],[42,40,6,7,28,58,71,81,1,29,5,20,90,15,95])]
noncomputable def s15_G5x20 : List StP :=[([w58,w38,w45,w8,w7,w25],[0,40,20,39,23,28,29,5,1,35,54,69,128,139,140]),([w58,w38,w57,w8,w7,w25],[0,40,20,1,23,39,29,28,42,44,35,5,7,54,53,139,140,150]),([w76,w38,w8,w77,w7,w62],[0,5,17,40,1,9,2,36,37,20,21,69,103,131,134,202]),([w38,w165,w0,w8,w25,w50],[2,7,5,10,28,13,1,56,45,44,40,54,47,71,52,96]),([w38,w95,w8,w7,w25,w50],[0,40,7,5,54,9,1,20,2,42,49,6,28,33,56,52,128]),([w38,w57,w7,w25,w41,w62],[7,28,40,5,16,1,49,23,45,20,54,69,33,95,119,139]),([w38,w8,w48,w46,w7,w25],[0,40,20,23,1,29,5,2,42,39,37,54,33,187,139]),([w38,w7,w25,w50,w41,w62],[7,28,40,5,1,49,23,45,20,54,69,33,52,95,119,128,139]),([w38,w7,w25,w50,w150,w62],[7,28,40,20,56,1,5,45,42,6,57,52,106]),([w8,w121,w25,w40,w62],[0,39,6,1,30,69,7,10,28,12,74,13,2,37,103,158]),([w75,w7,w3,w25,w41,w62],[0,1,5,40,49,29,28,23,3,7,54,16,69,25,12,150,110]),([w166,w7,w3,w25,w41,w62],[1,54,30,49,40,72,14,13,3,5,7,128,103])]
noncomputable def s15_G5x21 : List StP :=[([w58,w38,w8,w7,w90,w25],[0,40,20,39,23,29,28,5,53,1,3,35,54,14,139,140,150]),([w58,w38,w8,w7,w25,w50],[0,40,20,1,23,39,29,28,42,44,35,5,7,54,95,139,140]),([w38,w55,w8,w46,w7,w25],[0,40,20,1,23,29,5,53,2,42,39,37,54,33,139,150,187]),([w38,w0,w8,w75,w25,w62],[11,5,28,53,12,20,23,1,29,42,7,54,103]),([w38,w8,w75,w7,w25,w62],[0,5,1,20,40,29,23,53,28,42,7,54,12,139,106,150]),([w38,w8,w66,w7,w50,w62],[0,40,5,28,20,23,9,1,2,37,54,69,33,52,119,128,139]),([w38,w8,w48,w7,w25,w62],[0,40,5,20,1,23,7,9,2,42,54,28,33,52,95,106]),([w0,w8,w3,w25,w80,w62],[1,11,5,7,6,10,28,29,12,3,20,69,13,97]),([w0,w75,w3,w25,w41,w62],[1,5,10,28,27,11,49,12,29,58,3,16,73,97]),([w8,w7,w3,w25,w80,w62],[0,1,5,40,7,28,6,29,20,58,3,10,13,97,112]),([w7,w3,w41,w40,w62,w81],[0,40,7,54,72,28,23,14,25,18,1,5,69,74,106,97])]
noncomputable def s15_G5x22 : List StP :=[([w58,w38,w4,w7,w25,w62],[0,40,20,57,28,56,9,1,3,39,5,7,128,178]),([w58,w57,w7,w3,w25,w41],[0,1,39,40,49,23,29,28,3,44,35,5,7,54,69,25,150,222]),([w58,w4,w46,w3,w25],[0,3,20,39,7,40,57,14,28,56,1,5,148,97,112,130]),([w38,w95,w4,w7,w25,w62],[0,40,7,9,57,54,20,1,3,5,88,56,157,128,119]),([w38,w57,w8,w66,w7,w62],[0,40,5,53,28,9,20,23,1,2,37,54,69,33,119,139,150]),([w8,w7,w3,w25,w50,w81],[0,1,40,7,54,47,5,23,27,28,45,2,3,13,52,128]),([w8,w7,w3,w25,w116,w62],[0,1,5,6,7,40,28,56,15,45,2,3,23,9,74,97,102]),([w8,w7,w3,w25,w167,w62],[1,54,30,20,40,7,17,2,3,5,49,28,70,128,148])]
noncomputable def s15_G5x23 : List StP :=[([w58,w57,w4,w7,w25],[0,3,20,1,39,29,28,57,5,53,56,44,7,54,150,97,181]),([w42,w0,w8,w40,w62,w81],[0,7,54,69,10,56,9,12,74,1,2,5,72,47,58,28,95,96]),([w95,w4,w16,w7,w25,w62],[1,7,57,28,15,3,40,54,58,19,5,53,14,56,157]),([w102,w4,w7,w25,w62,w81],[0,1,14,57,54,56,15,18,3,36,29,5,7,53,47,9,112,131]),([w131,w97,w3,w25,w62,w81],[0,7,33,54,56,18,1,2,3,16,90,47,71,28,95,97,110,112,134]),([w4,w16,w7,w25,w62,w81],[0,1,7,57,54,56,15,40,28,3,5,53,14,47,74,95,112]),([w66,w46,w3,w41],[0,1,39,54,30,49,2,72,23,37,213,112])]
noncomputable def s15_G5x24 : List StP :=[([w58,w82,w7,w25,w40,w62],[0,42,40,57,69,28,9,74,1,39,5,7,21,128,148,181]),([w58,w46,w51,w3,w25],[1,3,21,33,7,40,56,29,14,2,39,6,128,148]),([w42,w57,w7,w25,w62],[0,7,28,5,20,16,56,1,57,29,9,42,54,33,150,95,184,97,131]),([w42,w7,w25,w50,w62],[0,7,28,5,20,56,1,57,29,9,42,54,33,52,95,140,184]),([w38,w0,w8,w47,w62,w81],[0,7,10,56,30,54,6,23,74,42,5,20,47,8,139,131,95,96]),([w38,w8,w143,w25,w62],[0,2,39,6,7,10,9,1,37,30,23,12,74,228]),([w38,w7,w25,w50,w64],[0,7,28,40,20,56,1,6,29,71,84,42,54,33,52,128,106,95]),([w4,w7,w25,w50,w62],[0,1,3,56,7,28,5,57,29,14,54,33,52,157,95,125]),([w4,w7,w25,w60,w62],[0,1,5,7,9,54,57,56,29,3,33,131,157,140]),([w8,w105,w43,w3,w25,w62],[0,2,3,54,23,27,7,1,14,13,33,92,213,95,102]),([w8,w75,w46,w3,w25],[0,1,3,40,5,7,21,27,28,29,14,56,2,157,103,148,110])]
noncomputable def s15_G5x25 : List StP :=[([w82,w0,w41,w40,w62,w81],[0,7,12,28,69,54,74,10,30,1,5,51,72,47,58,96,208]),([w8,w16,w43,w3,w25,w62],[0,3,40,7,54,27,23,1,2,36,48,5,92,14,97,95,103]),([w8,w77,w46,w3,w25,w62],[0,1,2,3,23,7,9,15,45,39,50,84,95,102,187]),([w8,w46,w43,w3,w25,w69],[0,1,2,30,56,7,54,3,6,47,23,213,110])]
noncomputable def s15_G5x26 : List StP :=[([w55,w8,w66,w46,w3,w25],[0,2,3,7,1,39,27,37,54,16,14,33,213,110,112]),([w57,w4,w66,w7,w25,w62],[0,1,5,57,53,28,3,9,48,20,7,54,33,131,150]),([w168,w46,w7,w3,w25],[0,1,49,40,7,33,56,5,72,14,13,39,54,128,112,187]),([w82,w7,w25,w40,w62,w81],[0,7,28,40,54,57,74,1,42,5,6,47,23,131,158]),([w7,w3,w25,w118,w47,w62],[0,7,57,9,3,18,40,13,1,2,5,82,20,131,135])]
noncomputable def s15_G5x27 : List StP :=[([w169,w46,w7,w3,w25],[0,1,19,49,40,7,33,5,56,14,13,39,54,128,112,187]),([w42,w38,w46,w7,w25,w62],[0,7,40,20,57,56,1,5,50,69,28,187,128,144]),([w42,w38,w7,w25,w62,w81],[0,7,9,54,40,57,1,5,20,56,128,130,95]),([w0,w136,w25,w50,w41,w62],[1,7,28,46,21,23,5,10,30,45,20,54,79,52,84,99]),([w0,w136,w25,w50,w150,w62],[1,20,23,7,28,12,46,43,45,6,79]),([w8,w43,w3,w170,w25,w62],[0,2,3,54,23,14,27,33,1,39,7,92,57,128,103,134])]
noncomputable def s15_G5x28 : List StP :=[([w58,w42,w38,w7,w25,w62],[0,28,40,20,57,56,9,1,39,5,7,69,128,178]),([w57,w8,w66,w46,w3,w25],[0,2,39,1,3,7,27,28,44,37,50,14,213,110,112]),([w119,w8,w66,w46,w3,w25],[0,2,3,7,54,14,33,17,1,39,37,16,57,229,110,112,115]),([w4,w7,w25,w40,w62,w81],[0,7,40,28,54,57,18,1,3,5,90,47,88,56,95,131,130]),([w0,w8,w136,w40,w62,w81],[0,7,56,2,74,54,69,6,30,42,40,5,10,58,9,43,95])]
noncomputable def s15_G5x29 : List StP :=[([w58,w4,w7,w25,w40,w62],[0,3,40,57,69,28,9,18,1,39,5,20,7,128,148,181]),([w42,w38,w95,w7,w25,w62],[0,7,9,54,40,57,1,5,20,69,56,128,95,119,184]),([w38,w4,w46,w7,w25,w62],[0,40,20,57,7,56,1,3,5,50,14,28,157,128,95]),([w38,w4,w7,w25,w62,w81],[0,40,7,9,57,54,56,1,5,20,88,18,95,130,128,125]),([w38,w157,w0,w8,w40,w62],[7,54,17,69,74,21,56,1,2,40,10,95,103]),([w4,w75,w7,w25,w62],[0,1,3,5,20,29,28,57,53,56,15,7,54,150,157,178])]
noncomputable def s15_G5x30 : List StP :=[([w58,w4,w7,w125,w25],[0,3,20,29,39,57,28,54,13,5,7,88,163,97,178]),([w42,w61,w38,w7,w62],[0,5,54,37,20,40,57,56,1,69,28,139,185,130,192,128]),([w38,w8,w7,w52,w62],[0,5,17,28,40,20,69,9,23,1,2,103,119,128,230]),([w66,w46,w51,w3,w25],[0,1,2,6,3,7,71,33,14,81,39,37,128,112])]
noncomputable def s15_G5x31 : List StP :=[([w61,w171,w0,w8,w3,w62],[3,11,5,6,32,37,20,33,15,21,76,103]),([w61,w171,w8,w7,w3,w62],[3,5,33,6,40,15,37,20,49,32,28,57,76,139,128]),([w38,w7,w41,w40,w62],[40,5,7,17,28,69,49,9,23,1,42,106,103,128,119]),([w172,w0,w8,w3,w128,w62],[1,20,7,54,58,66,29,2,11,5,28,12,18,207]),([w0,w8,w173,w3,w128,w62],[1,20,54,58,66,28,10,18,45,2,5,7,41,95,207]),([w8,w66,w46,w3,w69],[0,1,2,30,7,54,23,3,27,14,70,39,37,213,229,112]),([w7,w25,w41,w44,w40,w62],[0,7,28,40,69,13,1,9,42,44,5,49,71,33,119,158])]
noncomputable def s15_G5x32 : List StP :=[([w61,w38,w0,w62,w64],[0,1,33,37,20,43,11,32,51,71,5,128,139,226]),([w61,w38,w7,w62,w64],[0,1,33,40,6,37,20,56,71,5,32,28,128,194,148,185]),([w61,w4,w7,w120,w25,w62],[0,1,54,57,3,29,7,13,44,5,37,20,28,18,185,115]),([w8,w7,w69,w40,w62],[0,1,30,42,54,40,7,69,6,74,2,148,103,233]),([w43,w3,w25,w41,w62],[0,1,7,9,54,30,23,2,25,3,66,213,128]),([w7,w3,w25,w41,w44,w62],[0,1,7,9,40,49,13,3,44,5,69,71,33,23,106,119]),([w7,w3,w25,w41,w128,w62],[0,1,7,54,28,13,40,45,44,49,33,18,106,103])]
noncomputable def s15_G5x33 : List StP :=[([w58,w46,w3,w25,w41],[0,1,39,7,40,49,30,23,29,72,14,28,3,5,128,112]),([w38,w0,w8,w44,w81],[0,1,2,7,20,54,21,6,74,10,9,11,29,43,5,99,144]),([w8,w7,w25,w135,w40,w62],[0,13,42,40,28,69,9,29,1,5,20,71,89,12,91,135,134,148]),([w7,w120,w25,w41,w40,w62],[0,7,28,40,54,13,69,9,1,42,5,49,33,119,95,158])]
noncomputable def s15_G5x34 : List StP :=[([w58,w61,w8,w3,w91],[0,1,39,21,40,29,3,7,27,30,5,87,128,103,177,219]),([w82,w7,w120,w25,w62],[0,1,42,7,9,23,57,54,13,29,18,28,5,148,163,231]),([w0,w8,w174,w44,w40,w81],[2,1,7,74,69,54,17,29,11,6,12,5,66,28,33]),([w0,w8,w174,w128,w40,w62],[2,54,17,1,69,29,11,42,48,20,7,10,28,12,95]),([w7,w3,w132,w25,w41,w62],[0,1,7,9,40,49,15,54,13,3,5,69,119,163]),([w7,w41,w40,w62,w81],[0,1,30,40,7,74,28,69,54,5,135,103,119])]
noncomputable def s15_G5x35 : List StP :=[([w58,w4,w7,w120,w25],[0,1,3,20,57,29,28,9,54,18,13,5,7,163,97,178]),([w4,w46,w7,w120,w25],[0,1,3,57,56,7,54,29,18,14,13,5,88,28,157,163,115]),([w4,w7,w132,w25,w62],[0,1,3,7,9,56,57,54,15,18,29,13,5,163,157]),([w8,w143,w3,w25,w40,w62],[0,2,39,7,6,10,28,14,13,12,1,37,74,18])]
noncomputable def s15_G5x36 : List StP :=[([w175,w46,w7,w3,w25],[1,33,3,54,20,71,40,7,14,25,2,49,157,194,128,187]),([w61,w38,w0,w8,w62,w176],[11,37,20,32,23,5,33,15,1,44,54,128]),([w61,w38,w0,w8,w62,w177],[11,37,20,32,5,64,23,3,14,33,1,54]),([w61,w38,w8,w7,w62,w176],[40,20,37,23,33,5,15,1,44,54,32,28,57,128,119,139]),([w61,w38,w8,w7,w62,w177],[3,30,40,5,20,23,37,14,1,54,32,64,28,119,128,139]),([w38,w0,w8,w113,w62],[1,11,12,5,17,20,28,69,23,15,103,134]),([w38,w8,w66,w46,w3],[0,2,39,6,37,3,23,14,1,58,213,229,112]),([w38,w8,w66,w46,w62],[0,2,1,37,30,23,28,9,39,69,84,128,213,103,229]),([w94,w46,w7,w3,w25],[1,33,3,40,7,54,84,71,20,25,49,28,128,157]),([w178,w7,w3,w25,w62],[3,56,40,5,7,57,28,13,14,25,1,130,97]),([w0,w8,w41,w44,w40,w81],[0,7,1,10,74,69,54,13,6,28,2,5,47,58,33]),([w0,w8,w41,w128,w40,w62],[0,7,54,28,10,13,74,1,69,2,21,51,72,95,208]),([w0,w7,w25,w179,w40,w62],[6,13,12,42,69,43,1,29,40,11,20,7,51,33,95]),([w75,w7,w3,w25,w62,w64],[1,3,21,81,40,29,28,15,5,7,6,56,110,97]),([w7,w25,w179,w40,w62],[7,6,13,28,40,42,69,1,9,29,74,20,33,128,148,134])]
noncomputable def s15_G5x37 : List StP :=[([w58,w38,w0,w8,w40],[39,35,5,17,42,20,69,23,11,28,12,1,99,178]),([w58,w38,w8,w7,w40],[42,20,69,40,5,17,39,28,23,1,35,7,103,178,128,148,181]),([w58,w7,w3,w25,w47],[0,57,3,40,39,5,54,28,13,1,20,7,130,135,112,178]),([w15,w8,w25,w44,w40,w81],[2,7,1,54,10,28,6,13,42,44,40,5,47,33,17,12,74,144]),([w15,w8,w25,w128,w40,w62],[54,17,2,7,28,10,12,42,40,33,95]),([w8,w7,w25,w44,w40,w81],[0,40,7,1,54,13,28,74,2,42,44,5,6,47,71,33,9]),([w8,w7,w25,w128,w40,w62],[0,54,17,7,28,40,1,2,42,33,74,106,158]),([w46,w7,w3,w25,w47],[0,57,3,40,5,7,54,14,13,1,2,39,20,130,187,112,165]),([w97,w3,w180,w25,w62,w81],[0,2,33,54,56,14,1,46,3,7,16,47,71,9,18,128,134,95,110])]
noncomputable def s15_G5x38 : List StP :=[([w38,w140,w8,w7,w25,w62],[0,1,20,40,7,9,15,23,2,42,5,54,6,119,139]),([w38,w8,w121,w3,w25,w62],[0,39,6,7,10,9,43,1,2,37,22,58]),([w109,w8,w46,w7,w3,w25],[0,33,40,5,6,7,20,1,2,3,39,49,14,57,139,97,128,148]),([w171,w8,w46,w7,w3,w25],[44,40,5,6,7,20,30,1,2,3,39,49,128,139,97,148]),([w127,w46,w7,w3,w25,w41],[0,40,49,1,7,54,13,45,3,5,69,88,28,33,163,213,110])]
noncomputable def s15_G5x39 : List StP :=[([w38,w0,w8,w181,w25,w62],[11,5,7,10,1,20,33,23,42,54,51,28,103,128]),([w38,w0,w8,w182,w25,w62],[11,5,7,10,64,1,20,33,23,42,54,14,103]),([w82,w0,w25,w41,w44,w62],[0,1,7,9,21,12,13,30,10,42,44,36,5,57,17,99,208]),([w8,w46,w7,w53,w3,w25],[0,20,33,40,23,7,5,1,2,39,54,90,57,89,187,97,112,148]),([w46,w7,w3,w84,w25],[0,3,33,20,40,7,5,14,25,56,39,54,88,148,112,216])]
noncomputable def s15_G5x40 : List StP :=[([w169,w102,w7,w3,w25,w62],[0,49,18,40,5,13,14,1,9,36,29,7,54,95,97]),([w169,w16,w7,w3,w25,w62],[49,18,40,5,13,7,1,72,28,45,29,54,14,95]),([w38,w8,w46,w7,w53,w25],[0,40,20,7,23,33,5,1,2,39,54,57,89,139,128,148,187]),([w38,w8,w46,w7,w126,w25],[0,40,20,7,23,33,5,14,64,1,2,3,39,54,57,139,187]),([w183,w8,w43,w3,w25,w62],[0,2,3,23,54,7,27,33,1,90,14,13,57,97,95,103]),([w8,w7,w53,w3,w25,w62],[0,5,20,33,40,7,9,23,1,2,54,57,89,187,95,148]),([w7,w3,w147,w25,w62],[0,1,3,40,7,9,54,56,81,15,58,29,13,95,112,157,148]),([w7,w3,w84,w25,w62],[0,3,40,5,7,9,33,20,25,56,54,88,131,112,95,157])]
noncomputable def s15_G5x41 : List StP :=[([w58,w8,w7,w120,w25,w40],[42,40,1,69,29,39,18,5,20,7,54,6,28,33,12,9,135,158,163]),([w58,w8,w7,w3,w25,w44],[0,1,3,21,40,29,39,18,5,7,13,71,28,33,12,9,135,112]),([w58,w8,w7,w3,w25,w128],[0,1,40,54,28,17,9,18,3,29,7,33,12,135,112,178,207]),([w137,w0,w8,w3,w25,w62],[1,11,7,54,10,17,29,3,44,37,20,28,185]),([w137,w8,w7,w3,w25,w62],[0,1,54,3,40,29,17,7,9,44,20,10,28,185,95]),([w138,w8,w7,w3,w25,w62],[0,1,3,13,21,29,40,44,39,5,7,71,43,18,110,97]),([w42,w0,w8,w25,w44,w62],[0,7,9,10,20,1,13,30,12,46,42,44,5,57,95,99]),([w184,w0,w8,w3,w25,w62],[1,11,5,6,10,7,33,3,20,58,28,97]),([w184,w8,w7,w3,w25,w62],[1,5,6,30,3,21,40,7,10,58,28,128,95]),([w4,w0,w8,w25,w44,w81],[0,7,1,10,54,30,13,9,17,12,46,3,44,5,88,74]),([w8,w7,w3,w100,w25,w62],[0,1,20,54,18,40,14,27,15,2,36,49,7,9,97,102]),([w7,w3,w25,w185,w62],[3,40,5,7,9,57,20,13,25,18,1,130,148,119])]
noncomputable def s15_G5x42 : List StP :=[([w58,w7,w186,w3,w25],[3,20,40,1,29,54,28,81,9,58,13,7,33,128,112]),([w85,w8,w46,w3,w25],[0,1,3,23,39,6,40,7,29,14,2,157,103,148,110,187]),([w0,w8,w136,w25,w44,w62],[0,20,7,9,46,1,43,21,13,30,44,86,5,10,33,95]),([w8,w7,w3,w122,w25,w62],[0,1,3,54,40,28,17,9,18,2,44,48,85,33,119,95,202]),([w46,w7,w186,w3,w25],[0,3,56,40,1,7,54,84,81,58,29,13,28,33,157,112,148,187]),([w7,w120,w25,w47,w62],[0,7,28,57,54,1,42,13,18,9,29,5,20,95,128,131,163])]
noncomputable def s15_G5x43 : List StP :=[([w129,w7,w3,w25,w47,w62],[0,7,57,28,3,18,13,40,5,14,33,56,131,95,128]),([w38,w0,w8,w46,w25,w176],[2,7,5,10,20,23,44,33,1,39,19,40,50,54,128]),([w38,w0,w8,w53,w25,w62],[2,5,7,9,10,20,56,1,40,54,51,33,89,96]),([w38,w8,w7,w53,w25,w62],[0,5,40,7,9,20,23,33,1,2,54,57,89,139,106,148]),([w38,w8,w7,w132,w25,w62],[0,1,20,40,7,9,15,23,2,42,5,54,6,61,95,139,163]),([w139,w8,w43,w3,w25,w62],[0,2,3,23,54,27,14,1,39,7,33,90,97,102,134]),([w66,w46,w3,w41,w62],[0,1,30,49,2,28,23,18,72,73,9,39,37,128,112,213])]
noncomputable def s15_G5x44 : List StP :=[([w38,w8,w77,w46,w25],[0,2,39,6,20,7,1,23,45,42,187,103,128,200]),([w0,w8,w70,w3,w25,w62],[1,2,3,54,28,17,45,44,40,48,20,7,10,33,12,73,158,202]),([w8,w127,w66,w46,w3,w25],[0,2,3,7,1,54,17,39,37,14,88,33,213,110,112,229]),([w8,w113,w46,w25,w40],[0,40,5,17,42,7,69,1,54,2,36,148,103,158,232]),([w7,w187,w25,w40,w62],[40,7,54,28,17,1,42,30,69,9,18,20,106,158])]
noncomputable def s15_G5x45 : List StP :=[([w58,w8,w7,w125,w25,w40],[3,69,29,40,39,28,54,17,1,35,5,20,7,135,158,163]),([w58,w8,w7,w3,w25,w135],[0,3,21,29,40,39,28,13,1,35,5,71,89,135,112,148]),([w58,w8,w7,w3,w25,w142],[0,29,3,40,54,39,17,28,1,35,20,7,88,135,112,178,207]),([w61,w7,w120,w3,w41,w62],[0,3,49,7,1,54,18,29,40,44,5,13,28,33,103,163]),([w61,w7,w186,w3,w25,w62],[54,1,40,3,29,7,13,81,37,20,41,28,33,18,185,134,128]),([w38,w7,w47,w62],[0,42,57,40,5,7,28,13,56,9,95,131,130,133,192]),([w82,w0,w8,w25,w44,w81],[0,7,1,12,54,30,13,28,17,74,46,42,44,5]),([w82,w0,w8,w25,w128,w62],[0,7,54,17,28,12,1,30,74,46,42,57,95,208]),([w82,w0,w7,w25,w44,w62],[0,1,42,13,57,24,29,17,12,30,74,44,5,7,96,119]),([w66,w7,w120,w3,w41,w62],[0,3,28,49,1,54,9,18,44,40,5,20,7,69,13,33,103,163])]
noncomputable def s15_G5x46 : List StP :=[([w58,w61,w8,w125,w3,w25],[0,40,3,39,29,7,28,17,1,35,5,20,64,219,112,115]),([w58,w7,w101,w3,w25,w62],[0,20,1,40,29,56,28,72,33,39,5,7,57,43,97]),([w188,w4,w3,w25,w62],[3,5,7,9,20,13,40,57,18,1,130,148,119]),([w38,w4,w66,w7,w62],[0,40,5,54,28,3,57,20,9,56,37,69,130,202,128]),([w85,w4,w7,w25,w62],[0,1,3,56,54,29,57,9,15,13,5,7,163,157,181]),([w4,w113,w7,w25,w62],[0,1,3,5,69,40,13,28,57,54,15,18,7,130,148,131]),([w82,w46,w7,w25,w40],[0,42,40,5,7,13,69,57,54,1,2,39,21,148,130,158]),([w8,w66,w46,w120,w3,w25],[0,2,54,9,1,3,7,18,37,92,6,85,33,84,213,110,229]),([w46,w51,w7,w25,w40],[1,42,33,69,6,71,40,7,2,5,20,128,148,194]),([w46,w7,w101,w3,w25,w62],[0,20,1,40,33,56,7,72,2,5,50,28,57,128,213]),([w7,w25,w40,w189,w62],[40,7,6,13,28,1,42,30,69,9,74,20,148,158,106,139])]
noncomputable def s15_G5x47 : List StP :=[([w4,w7,w25,w141,w62],[0,1,5,7,9,54,20,57,40,56,15,3,29,130,131,157,199]),([w4,w7,w25,w44,w62],[0,1,3,7,9,13,57,18,20,29,44,5,157,119,95,131,173]),([w4,w7,w25,w128,w62],[0,1,7,54,28,13,57,18,29,25,14,3,95,157,128,208]),([w8,w77,w46,w3,w25],[0,1,2,3,23,39,6,7,14,187,103,97,110]),([w8,w46,w43,w3,w25],[0,1,2,3,23,30,7,54,27,14,39,213,110])]
noncomputable def s15_G5x48 : List StP :=[([w42,w77,w7,w25,w62],[0,5,54,9,20,1,57,40,56,15,42,29,7,69,130,95,199]),([w38,w82,w7,w25,w62],[40,5,7,6,9,21,57,28,23,1,42,139,106,148,128]),([w38,w190,w7,w25,w62],[40,5,7,9,77,20,33,56,30,15,69,128,139,106]),([w38,w191,w7,w25,w62],[40,5,7,9,77,20,33,56,30,15,3,128,139,106]),([w38,w0,w8,w46,w53,w25],[2,7,20,23,10,5,33,1,39,40,54,89,30,227,96,103]),([w38,w8,w143,w3,w25,w62],[0,2,39,6,10,7,9,1,37,22,18]),([w102,w7,w25,w47,w62],[0,5,1,42,90,57,54,9,40,13,15,74,29,20,7,131,112,130]),([w4,w127,w46,w7,w25],[0,1,3,56,57,7,54,29,14,13,5,88,28,157,163,115]),([w4,w77,w7,w25,w62],[0,1,3,56,5,54,9,57,40,15,29,7,130,95,157,199]),([w0,w8,w25,w47,w128,w62],[0,7,54,17,10,28,12,1,42,33,95]),([w16,w7,w25,w47,w62],[0,5,1,42,7,28,57,54,40,13,15,74,20,90,130,95])]
noncomputable def s15_G5x49 : List StP :=[([w58,w82,w7,w25,w40],[0,42,69,39,5,40,13,28,57,54,1,7,21,130,135,181,148]),([w42,w38,w66,w7,w62],[0,5,54,28,9,40,57,20,56,1,37,69,130,202,128]),([w4,w66,w7,w120,w25,w62],[0,1,54,57,3,28,13,9,44,48,5,20,7,18,202,115]),([w4,w7,w25,w89,w62],[0,1,5,7,28,69,57,40,54,13,14,15,3,130,95,157]),([w8,w164,w46,w3,w25],[1,3,39,6,40,7,21,30,29,14,2,128,148]),([w8,w113,w46,w3,w25],[0,1,3,40,5,7,6,58,14,13,2,148,103,158,232]),([w7,w3,w130,w25,w62],[0,3,40,5,14,28,57,54,13,18,1,20,131,112,97,119])]
noncomputable def s15_G5x50 : List StP :=[([w58,w61,w8,w120,w3,w25],[0,40,1,3,28,7,17,9,18,29,5,20,33,12,112,115,219]),([w58,w4,w7,w25,w40],[0,3,69,39,5,40,13,28,57,54,1,20,7,130,181,128,148,158]),([w61,w38,w4,w7,w62],[0,3,57,40,5,54,37,20,14,56,28,130,185,128,192]),([w38,w4,w46,w7,w25],[0,40,5,7,54,20,57,14,56,1,3,39,130,187,157]),([w4,w46,w7,w25,w40],[0,3,40,5,7,13,69,57,54,14,1,39,20,148,130,158]),([w82,w113,w7,w25,w62],[0,1,42,5,69,40,13,28,57,54,15,74,7,130,148,131]),([w8,w66,w46,w3,w126,w25],[0,2,3,7,39,14,27,33,1,37,54,88,57,128,110,112]),([w114,w97,w3,w25,w62,w81],[0,1,7,54,56,25,28,15,46,2,3,47,71,33,74,128,95,112])]
noncomputable def s15_G5x51 : List StP :=[([w58,w42,w38,w7,w25],[0,39,5,54,28,20,40,57,56,1,7,69,130,178,128]),([w129,w38,w0,w8,w47,w62],[0,42,8,7,10,28,12,5,20,13,56,131]),([w42,w38,w46,w7,w25],[0,5,7,54,40,20,57,56,1,39,69,139,187,130,200]),([w42,w7,w25,w40,w62],[0,5,7,28,54,40,57,69,13,9,1,42,20,130,95,184,128]),([w38,w7,w25,w47,w62],[0,5,7,28,54,40,57,13,9,1,42,20,130,95,128]),([w82,w7,w25,w44,w62],[0,1,42,7,9,13,57,74,21,29,28,44,5,148,119,131,173])]
noncomputable def s15_G5x52 : List StP :=[([w61,w85,w8,w3,w25,w62],[0,1,40,7,54,17,3,29,9,44,37,20,10,43,103,185]),([w38,w8,w46,w7,w40],[0,42,20,40,5,17,69,7,23,1,2,39,148,187,103]),([w38,w8,w7,w25,w44,w62],[0,1,20,40,7,9,13,2,42,44,5,49,71,33,56,106,103,139]),([w46,w7,w3,w25,w41,w177],[44,40,49,7,30,23,14,1,3,39,5,54,72,25,128,112,213])]
noncomputable def s15_G5x53 : List StP :=[([w58,w8,w7,w25,w44,w40],[0,42,40,1,69,29,39,74,5,20,7,13,71,28,33,12,9,135,158]),([w58,w8,w3,w25,w69],[0,1,40,7,39,70,27,30,23,29,28,3,47,128,103,148,223]),([w61,w7,w3,w41,w62,w177],[3,49,7,5,72,14,40,25,33,1,44,54,28,57,112,119,128]),([w38,w192,w8,w40,w62],[0,2,12,39,7,59,37,69,23,74,28,6,9,1,103]),([w38,w8,w181,w7,w25,w62],[5,1,20,30,23,40,7,42,54,10,28,128,139]),([w38,w8,w182,w7,w25,w62],[5,1,20,30,23,40,7,42,54,10,14,64,128,139]),([w85,w0,w8,w25,w40,w62],[11,54,9,17,1,42,69,29,43,5,20,7,103,163]),([w85,w8,w7,w25,w40,w62],[54,1,42,69,29,40,17,39,5,20,7,43,135,95,148,163]),([w8,w70,w7,w3,w25,w62],[0,1,3,54,40,17,28,45,2,44,48,20,7,33,202,133]),([w8,w46,w7,w3,w25,w74],[0,1,40,54,7,17,45,2,3,88,28,33,158,187,148,207]),([w8,w46,w7,w3,w25,w128],[0,1,40,54,7,17,91,45,2,3,88,28,33,158,187,207])]
noncomputable def s15_G5x54 : List StP :=[([w58,w8,w46,w25,w40],[0,40,1,42,39,7,69,30,29,28,2,5,20,128,148]),([w38,w8,w43,w25,w62],[0,2,7,54,9,1,56,30,6,23,42,128,213]),([w8,w7,w3,w25,w135,w62],[0,3,29,13,21,40,28,9,1,5,71,89,12,91,135,112,148]),([w46,w7,w3,w126,w25,w41],[0,40,49,7,72,14,5,25,33,1,3,39,54,88,57,110,112,213])]
noncomputable def s15_G5x55 : List StP :=[([w58,w61,w3,w41,w62],[0,1,3,49,9,30,7,40,18,29,14,5,112,103,128]),([w58,w38,w4,w7,w25],[0,40,39,5,54,20,57,28,56,1,3,7,130,178,128]),([w58,w7,w125,w3,w25,w41],[0,39,40,49,29,54,28,13,1,3,35,5,7,69,88,163,222]),([w138,w0,w8,w25,w40,w62],[0,11,13,9,1,42,69,43,29,44,5,20,7,17,74,103]),([w138,w8,w7,w25,w40,w62],[0,13,1,42,69,29,40,44,39,5,20,7,71,43,74,135,95,148]),([w4,w7,w3,w25,w155,w62],[5,7,9,54,40,57,56,1,3,131,95]),([w8,w46,w7,w69,w40],[0,1,30,42,40,69,54,7,6,2,5,148,103,233])]
noncomputable def s15_G5x56 : List StP :=[([w61,w38,w8,w77,w62],[0,40,5,6,20,9,1,37,21,15,29,185,103,128,192]),([w38,w193,w0,w8,w40,w62],[5,17,28,2,42,20,21,69,74,1,11,7,95,103]),([w38,w8,w113,w7,w62],[0,1,5,69,17,40,20,28,23,15,37,12,103,202,134,148]),([w0,w8,w3,w41,w44,w81],[0,1,7,54,21,13,66,9,10,18,2,44,5,47,41]),([w0,w7,w3,w25,w179,w62],[1,3,11,6,20,29,13,12,2,44,40,7,51,72,33,95]),([w0,w7,w3,w41,w128,w62],[1,11,49,54,18,29,58,66,10,5,7,73,95,99]),([w8,w46,w7,w3,w74],[0,1,3,23,40,54,66,7,29,14,13,2,28,157,207,148,187]),([w8,w43,w25,w40,w62],[0,2,7,54,28,1,42,30,6,74,56,128,213]),([w7,w3,w25,w179,w62],[1,3,40,7,9,6,13,20,18,81,29,33,128,134,157]),([w7,w3,w25,w146,w62],[0,1,7,54,28,40,72,13,18,29,25,14,3,33,128,95,134]),([w7,w3,w41,w128,w62],[0,1,40,49,7,54,28,18,13,29,72,25,14,23,106,128,208])]
noncomputable def s15_G5x57 : List StP :=[([w58,w38,w8,w46,w25],[0,40,1,20,23,39,7,30,29,28,2,42,5,128,139,140,148]),([w38,w8,w46,w7,w25,w176],[40,20,44,30,23,7,1,2,39,19,5,50,54,128,139,187]),([w38,w8,w46,w7,w25,w177],[40,20,44,30,23,7,14,1,2,3,39,5,54,64,128,139,187]),([w85,w0,w3,w25,w41,w62],[1,54,10,9,11,49,43,29,58,17,3,44,73,163]),([w85,w7,w3,w25,w41,w62],[0,1,54,40,49,29,9,13,3,44,5,7,69,43,95,103]),([w8,w7,w3,w25,w44,w81],[0,1,40,7,54,9,13,18,27,2,3,44,5,47,71]),([w8,w7,w3,w25,w124,w62],[0,1,54,40,7,17,9,15,18,2,3,28,97,102]),([w182,w7,w3,w25,w41,w62],[1,5,30,49,40,7,72,25,3,54,14,128,112])]
noncomputable def s15_G5x58 : List StP :=[([w58,w93,w8,w3,w25],[1,40,3,21,7,30,27,39,29,28,5,70,128,148]),([w58,w61,w4,w3,w25],[0,5,7,3,39,40,57,28,1,20,130,112,177,148,219]),([w58,w7,w120,w3,w25,w41],[0,1,40,49,28,29,54,13,9,3,5,7,69,33,12,163,222]),([w8,w121,w3,w25,w40,w62],[0,39,6,7,10,28,12,14,41,13,1,2,37,69,58]),([w46,w7,w120,w3,w25,w41],[0,1,40,49,7,54,13,45,3,5,69,88,85,28,33,163,213,110]),([w46,w7,w25,w40,w64],[1,42,33,40,7,69,6,71,84,5,20,28,148,128]),([w7,w186,w25,w40,w62],[7,54,28,40,42,13,58,1,81,9,29,18,20,33,128,148,134])]
noncomputable def s15_G5x59 : List StP :=[([w58,w61,w38,w8,w3],[0,39,21,40,5,6,3,1,219,103,128,112,220]),([w58,w61,w38,w8,w62],[0,1,40,20,23,30,37,29,9,5,32,128,103,221,219]),([w58,w8,w7,w25,w135,w40],[0,42,69,40,39,28,29,13,1,35,5,20,71,89,135,148,158]),([w38,w46,w51,w7,w25],[0,1,20,33,56,7,40,6,71,2,42,5,139,128,148,187,194]),([w38,w46,w7,w25,w64],[0,1,20,33,40,7,84,56,6,71,42,5,28,128,139,148,187,199]),([w4,w66,w46,w3,w25],[0,39,54,2,57,3,7,14,1,37,213,112,229]),([w0,w8,w3,w25,w86,w62],[1,11,7,54,9,10,17,29,43,3,44,5,20,69,97]),([w0,w8,w3,w25,w194,w62],[1,11,5,7,6,10,33,58,56,2,3,13,28,96]),([w8,w7,w3,w25,w86,w62],[0,1,54,40,7,9,20,29,58,27,3,5,55,10,97,112]),([w8,w7,w3,w25,w194,w62],[1,5,30,58,40,7,56,3,48,10,6,13,28,128,112]),([w133,w46,w7,w3,w25],[0,3,56,1,54,81,40,7,29,58,14,13,2,28,33,157,112,148,187]),([w46,w7,w3,w25,w195],[3,44,20,40,7,33,5,14,25,56,39,54,128,148,110,115])]
noncomputable def s15_D5 : BTree StP :=(BN (BN (BN (BN (BN (BN (BL s15_G5x0) (BL s15_G5x1)) (BN (BL s15_G5x2) (BL s15_G5x3))) (BN (BN (BL s15_G5x4) (BL s15_G5x5)) (BN (BL s15_G5x6) (BL s15_G5x7)))) (BN (BN (BN (BL s15_G5x8) (BL s15_G5x9)) (BN (BL s15_G5x10) (BL s15_G5x11))) (BN (BN (BL s15_G5x12) (BL s15_G5x13)) (BN (BL s15_G5x14) (BL s15_G5x15))))) (BN (BN (BN (BN (BL s15_G5x16) (BL s15_G5x17)) (BN (BL s15_G5x18) (BL s15_G5x19))) (BN (BN (BL s15_G5x20) (BL s15_G5x21)) (BL s15_G5x22))) (BN (BN (BN (BL s15_G5x23) (BL s15_G5x24)) (BN (BL s15_G5x25) (BL s15_G5x26))) (BN (BN (BL s15_G5x27) (BL s15_G5x28)) (BL s15_G5x29))))) (BN (BN (BN (BN (BN (BL s15_G5x30) (BL s15_G5x31)) (BN (BL s15_G5x32) (BL s15_G5x33))) (BN (BN (BL s15_G5x34) (BL s15_G5x35)) (BN (BL s15_G5x36) (BL s15_G5x37)))) (BN (BN (BN (BL s15_G5x38) (BL s15_G5x39)) (BN (BL s15_G5x40) (BL s15_G5x41))) (BN (BN (BL s15_G5x42) (BL s15_G5x43)) (BN (BL s15_G5x44) (BL s15_G5x45))))) (BN (BN (BN (BN (BL s15_G5x46) (BL s15_G5x47)) (BN (BL s15_G5x48) (BL s15_G5x49))) (BN (BL s15_G5x50) (BL s15_G5x51))) (BN (BN (BN (BL s15_G5x52) (BL s15_G5x53)) (BN (BL s15_G5x54) (BL s15_G5x55))) (BN (BN (BL s15_G5x56) (BL s15_G5x57)) (BN (BL s15_G5x58) (BL s15_G5x59)))))))
set_option maxHeartbeats 0 in theorem s15_C5x0 : K true s15_T s15_t 4 s15_D4 s15_G5x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x1 : K true s15_T s15_t 4 s15_D4 s15_G5x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x2 : K true s15_T s15_t 4 s15_D4 s15_G5x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x3 : K true s15_T s15_t 4 s15_D4 s15_G5x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x4 : K true s15_T s15_t 4 s15_D4 s15_G5x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x5 : K true s15_T s15_t 4 s15_D4 s15_G5x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x6 : K true s15_T s15_t 4 s15_D4 s15_G5x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x7 : K true s15_T s15_t 4 s15_D4 s15_G5x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x8 : K true s15_T s15_t 4 s15_D4 s15_G5x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x9 : K true s15_T s15_t 4 s15_D4 s15_G5x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x10 : K true s15_T s15_t 4 s15_D4 s15_G5x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x11 : K true s15_T s15_t 4 s15_D4 s15_G5x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x12 : K true s15_T s15_t 4 s15_D4 s15_G5x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x13 : K true s15_T s15_t 4 s15_D4 s15_G5x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x14 : K true s15_T s15_t 4 s15_D4 s15_G5x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x15 : K true s15_T s15_t 4 s15_D4 s15_G5x15 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x16 : K true s15_T s15_t 4 s15_D4 s15_G5x16 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x17 : K true s15_T s15_t 4 s15_D4 s15_G5x17 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x18 : K true s15_T s15_t 4 s15_D4 s15_G5x18 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x19 : K true s15_T s15_t 4 s15_D4 s15_G5x19 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x20 : K true s15_T s15_t 4 s15_D4 s15_G5x20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x21 : K true s15_T s15_t 4 s15_D4 s15_G5x21 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x22 : K true s15_T s15_t 4 s15_D4 s15_G5x22 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x23 : K true s15_T s15_t 4 s15_D4 s15_G5x23 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x24 : K true s15_T s15_t 4 s15_D4 s15_G5x24 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x25 : K true s15_T s15_t 4 s15_D4 s15_G5x25 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x26 : K true s15_T s15_t 4 s15_D4 s15_G5x26 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x27 : K true s15_T s15_t 4 s15_D4 s15_G5x27 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x28 : K true s15_T s15_t 4 s15_D4 s15_G5x28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x29 : K true s15_T s15_t 4 s15_D4 s15_G5x29 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x30 : K true s15_T s15_t 4 s15_D4 s15_G5x30 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x31 : K true s15_T s15_t 4 s15_D4 s15_G5x31 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x32 : K true s15_T s15_t 4 s15_D4 s15_G5x32 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x33 : K true s15_T s15_t 4 s15_D4 s15_G5x33 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x34 : K true s15_T s15_t 4 s15_D4 s15_G5x34 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x35 : K true s15_T s15_t 4 s15_D4 s15_G5x35 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x36 : K true s15_T s15_t 4 s15_D4 s15_G5x36 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x37 : K true s15_T s15_t 4 s15_D4 s15_G5x37 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x38 : K true s15_T s15_t 4 s15_D4 s15_G5x38 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x39 : K true s15_T s15_t 4 s15_D4 s15_G5x39 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x40 : K true s15_T s15_t 4 s15_D4 s15_G5x40 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x41 : K true s15_T s15_t 4 s15_D4 s15_G5x41 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x42 : K true s15_T s15_t 4 s15_D4 s15_G5x42 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x43 : K true s15_T s15_t 4 s15_D4 s15_G5x43 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x44 : K true s15_T s15_t 4 s15_D4 s15_G5x44 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x45 : K true s15_T s15_t 4 s15_D4 s15_G5x45 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x46 : K true s15_T s15_t 4 s15_D4 s15_G5x46 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x47 : K true s15_T s15_t 4 s15_D4 s15_G5x47 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x48 : K true s15_T s15_t 4 s15_D4 s15_G5x48 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x49 : K true s15_T s15_t 4 s15_D4 s15_G5x49 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x50 : K true s15_T s15_t 4 s15_D4 s15_G5x50 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x51 : K true s15_T s15_t 4 s15_D4 s15_G5x51 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x52 : K true s15_T s15_t 4 s15_D4 s15_G5x52 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x53 : K true s15_T s15_t 4 s15_D4 s15_G5x53 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x54 : K true s15_T s15_t 4 s15_D4 s15_G5x54 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x55 : K true s15_T s15_t 4 s15_D4 s15_G5x55 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x56 : K true s15_T s15_t 4 s15_D4 s15_G5x56 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x57 : K true s15_T s15_t 4 s15_D4 s15_G5x57 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x58 : K true s15_T s15_t 4 s15_D4 s15_G5x58 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x59 : K true s15_T s15_t 4 s15_D4 s15_G5x59 = true := by decide +kernel
theorem s15_I5 : LevelNT true s15_T 5 s15_D5 := (LN (LN (LN (LN (LN (LN (LL s15_B s15_W s15_I4 s15_C5x0) (LL s15_B s15_W s15_I4 s15_C5x1)) (LN (LL s15_B s15_W s15_I4 s15_C5x2) (LL s15_B s15_W s15_I4 s15_C5x3))) (LN (LN (LL s15_B s15_W s15_I4 s15_C5x4) (LL s15_B s15_W s15_I4 s15_C5x5)) (LN (LL s15_B s15_W s15_I4 s15_C5x6) (LL s15_B s15_W s15_I4 s15_C5x7)))) (LN (LN (LN (LL s15_B s15_W s15_I4 s15_C5x8) (LL s15_B s15_W s15_I4 s15_C5x9)) (LN (LL s15_B s15_W s15_I4 s15_C5x10) (LL s15_B s15_W s15_I4 s15_C5x11))) (LN (LN (LL s15_B s15_W s15_I4 s15_C5x12) (LL s15_B s15_W s15_I4 s15_C5x13)) (LN (LL s15_B s15_W s15_I4 s15_C5x14) (LL s15_B s15_W s15_I4 s15_C5x15))))) (LN (LN (LN (LN (LL s15_B s15_W s15_I4 s15_C5x16) (LL s15_B s15_W s15_I4 s15_C5x17)) (LN (LL s15_B s15_W s15_I4 s15_C5x18) (LL s15_B s15_W s15_I4 s15_C5x19))) (LN (LN (LL s15_B s15_W s15_I4 s15_C5x20) (LL s15_B s15_W s15_I4 s15_C5x21)) (LL s15_B s15_W s15_I4 s15_C5x22))) (LN (LN (LN (LL s15_B s15_W s15_I4 s15_C5x23) (LL s15_B s15_W s15_I4 s15_C5x24)) (LN (LL s15_B s15_W s15_I4 s15_C5x25) (LL s15_B s15_W s15_I4 s15_C5x26))) (LN (LN (LL s15_B s15_W s15_I4 s15_C5x27) (LL s15_B s15_W s15_I4 s15_C5x28)) (LL s15_B s15_W s15_I4 s15_C5x29))))) (LN (LN (LN (LN (LN (LL s15_B s15_W s15_I4 s15_C5x30) (LL s15_B s15_W s15_I4 s15_C5x31)) (LN (LL s15_B s15_W s15_I4 s15_C5x32) (LL s15_B s15_W s15_I4 s15_C5x33))) (LN (LN (LL s15_B s15_W s15_I4 s15_C5x34) (LL s15_B s15_W s15_I4 s15_C5x35)) (LN (LL s15_B s15_W s15_I4 s15_C5x36) (LL s15_B s15_W s15_I4 s15_C5x37)))) (LN (LN (LN (LL s15_B s15_W s15_I4 s15_C5x38) (LL s15_B s15_W s15_I4 s15_C5x39)) (LN (LL s15_B s15_W s15_I4 s15_C5x40) (LL s15_B s15_W s15_I4 s15_C5x41))) (LN (LN (LL s15_B s15_W s15_I4 s15_C5x42) (LL s15_B s15_W s15_I4 s15_C5x43)) (LN (LL s15_B s15_W s15_I4 s15_C5x44) (LL s15_B s15_W s15_I4 s15_C5x45))))) (LN (LN (LN (LN (LL s15_B s15_W s15_I4 s15_C5x46) (LL s15_B s15_W s15_I4 s15_C5x47)) (LN (LL s15_B s15_W s15_I4 s15_C5x48) (LL s15_B s15_W s15_I4 s15_C5x49))) (LN (LL s15_B s15_W s15_I4 s15_C5x50) (LL s15_B s15_W s15_I4 s15_C5x51))) (LN (LN (LN (LL s15_B s15_W s15_I4 s15_C5x52) (LL s15_B s15_W s15_I4 s15_C5x53)) (LN (LL s15_B s15_W s15_I4 s15_C5x54) (LL s15_B s15_W s15_I4 s15_C5x55))) (LN (LN (LL s15_B s15_W s15_I4 s15_C5x56) (LL s15_B s15_W s15_I4 s15_C5x57)) (LN (LL s15_B s15_W s15_I4 s15_C5x58) (LL s15_B s15_W s15_I4 s15_C5x59)))))))
noncomputable def s15_G6x0 : List StP :=[([w58,w0,w3,w25,w41],[1,39,5,10,35,49,58,8,11,29,28,12,73,3,99,112]),([w58,w7,w3,w25,w41],[0,1,39,5,54,40,49,30,72,29,28,23,3,35,7,103,112,97]),([w188,w8,w3,w25,w62],[0,1,3,40,5,7,21,30,9,17,18,2,103,119,148,128]),([w38,w57,w0,w8,w25,w174,w62],[2,5,7,10,53,1,29,20,56,12,11,54,21,62,69,28,33,196,103]),([w38,w0,w8,w25,w50,w41,w62],[0,7,5,10,28,1,21,23,45,2,20,49,54,69,33,52,96,99,106,139,119]),([w38,w0,w8,w25,w50,w150,w62],[0,7,20,23,1,5,28,12,45,2,42,6,30,52,106,96,99]),([w38,w0,w8,w25,w196],[2,39,5,6,7,10,44,20,23,29,11,30,19,106,99]),([w38,w8,w66,w7,w62],[0,5,6,1,30,40,20,28,23,9,2,37,69,103,119,128,202]),([w57,w197,w0,w8,w25,w62],[2,20,7,23,1,5,53,12,28,29,11,26,10,9,54,33,106,134,99]),([w198,w197,w0,w8,w25,w62],[2,20,7,23,12,1,28,5,34,29,11,26,10,9,54,16,33,144,106,99]),([w8,w75,w7,w3,w25,w62],[0,1,3,5,21,40,29,28,27,15,56,7,54,12,125,110,153,103,209,178]),([w8,w166,w7,w3,w25,w62],[0,1,3,23,54,30,40,14,17,2,5,7,148,97,128,112,95,106]),([w8,w7,w199,w25,w62],[1,3,5,30,40,14,28,6,69,13,18,2,20,103,119,125,128]),([w46,w7,w3,w25,w41],[0,1,30,49,40,5,7,54,72,14,23,3,39,103,112,166])]
noncomputable def s15_G6x1 : List StP :=[([w61,w7,w3,w41,w62],[0,1,30,3,5,54,40,7,49,72,14,23,18,28,112,103]),([w38,w95,w4,w0,w8,w25,w62],[0,7,9,10,30,12,54,20,25,1,2,3,5,22,57,56,96,99,119]),([w38,w0,w8,w25,w50,w60,w62],[2,7,12,9,5,56,28,1,40,20,54,10,52,96,99]),([w38,w7,w25,w41,w62],[0,5,7,9,54,1,30,40,49,23,20,69,103,119,106,128]),([w102,w8,w7,w3,w25,w62,w81],[0,40,1,54,56,14,27,18,15,2,3,36,29,5,7,47,23,9,97,112,131,102]),([w82,w0,w8,w25,w40,w62,w81],[0,7,54,28,12,30,74,6,1,2,42,5,47,57,23,131,158,99,134]),([w0,w8,w75,w3,w25,w62],[0,1,3,11,5,28,24,12,27,29,15,56,7,54,134,153,99,110,209]),([w0,w8,w3,w25,w47,w62,w81],[0,7,10,30,54,28,12,18,1,3,5,16,14,47,31,56,95,131,96,112,97]),([w66,w7,w3,w41,w62],[0,1,5,54,28,30,3,49,40,72,73,23,9,18,20,7,103,112,128,119])]
noncomputable def s15_G6x2 : List StP :=[([w152,w172,w0,w8,w3,w25,w62],[20,7,58,2,54,33,17,30,14,12,1,11,5,16,28,95,96,126]),([w152,w8,w46,w7,w3,w25],[0,3,23,40,33,7,54,14,17,52,30,1,2,5,28,97,148,128,102,112,115,187]),([w111,w0,w8,w3,w25,w62],[0,1,5,7,10,6,8,3,28,12,20,17,14,41,18,21,131,112,157]),([w38,w57,w0,w8,w25,w41,w62],[0,7,5,53,10,28,1,21,23,45,2,20,49,54,69,33,96,106,139,119,150]),([w38,w0,w8,w25,w50,w174,w62],[2,5,7,10,1,20,29,56,12,11,54,21,62,69,28,33,52,196,103]),([w38,w0,w8,w200,w62],[2,42,8,20,7,54,17,23,12,9,11,106,96]),([w57,w172,w0,w8,w3,w25,w62],[20,7,23,1,2,5,27,29,12,11,54,16,69,28,33,110,112,113,115,153]),([w57,w0,w8,w173,w3,w25,w62],[20,28,23,1,5,10,27,9,2,7,54,16,69,41,33,150,115,95,153]),([w57,w8,w46,w7,w3,w25],[0,3,23,1,40,5,7,27,29,14,2,44,39,50,54,16,157,153,148,103,112,115]),([w119,w8,w46,w7,w3,w25],[0,3,23,40,33,7,54,14,17,30,1,2,5,16,28,148,187,126,112,115]),([w0,w8,w46,w25,w40],[2,5,7,6,1,8,42,69,11,10,13,20,96,103,211]),([w0,w8,w92,w25,w62],[0,1,5,6,20,7,10,23,8,9,43,18,119,95])]
noncomputable def s15_G6x3 : List StP :=[([w38,w201,w8,w25,w62],[2,39,6,7,10,9,45,20,30,23,12,69,106,99]),([w38,w8,w46,w7,w3,w25,w62],[0,40,20,7,23,14,1,2,3,5,50,22,28,187,157,112,125,95,97,148,201]),([w15,w8,w202,w25,w62],[1,5,6,20,23,2,7,9,10,33,18,12,30,40,119,95]),([w15,w8,w203,w25,w62],[1,42,5,53,56,2,7,28,30,12,10,29,69,13,40,119,102]),([w8,w7,w202,w25,w62],[1,5,20,30,18,40,7,6,9,21,2,103,97,95]),([w8,w7,w203,w25,w62],[1,42,23,5,30,40,7,28,53,13,2,103,97,125]),([w204,w7,w3,w25,w62],[1,40,5,49,18,7,9,77,30,103,97,95])]
noncomputable def s15_G6x4 : List StP :=[([w38,w0,w8,w7,w25,w50,w62],[0,20,11,5,1,23,29,2,42,40,7,54,33,52,95,139,96,99,106]),([w57,w0,w8,w202,w25,w62],[2,20,7,23,12,1,28,5,29,11,18,10,9,54,16,33,97,96,95,99]),([w205,w0,w8,w3,w25,w62],[1,2,5,6,7,56,9,10,18,11,29,12,23,33,97,110,99]),([w103,w8,w7,w3,w25,w62],[0,1,3,23,40,7,5,28,15,27,29,14,2,54,157,106,153,102,103,148]),([w4,w0,w8,w25,w40,w62,w81],[0,7,10,54,28,12,30,18,14,25,1,2,3,5,47,56,74,95,131,158]),([w206,w0,w8,w3,w25,w62],[1,2,5,7,21,56,9,12,54,27,11,58,29,33,99,171,95,103]),([w207,w0,w8,w3,w25,w62],[1,2,5,6,20,28,23,10,9,11,26,29,12,33,99,134,150,97,153]),([w0,w8,w3,w25,w50,w41,w62],[0,1,7,5,28,10,21,23,45,2,3,49,54,69,41,33,52,96,99,97,112,95]),([w0,w8,w3,w25,w60,w41,w62],[0,1,5,6,7,9,10,23,2,21,41,33,56,73,106,112,147]),([w0,w8,w3,w25,w60,w151,w62],[0,1,5,6,7,9,10,56,2,21,41,12,30,131,139,147,171])]
noncomputable def s15_G6x5 : List StP :=[([w58,w57,w0,w8,w3,w25],[3,39,35,24,1,5,27,28,12,29,11,56,44,54,99,182,97]),([w58,w57,w8,w7,w3,w25],[0,3,21,1,40,39,5,28,29,27,56,44,35,7,54,97,181,153,103,112]),([w152,w61,w0,w8,w3,w25,w62],[11,7,10,3,54,33,17,14,15,18,1,5,37,20,16,28,185,96]),([w152,w61,w8,w7,w3,w25,w62],[0,40,3,7,54,33,17,14,15,18,1,5,37,20,16,10,28,57,128,148,95,185]),([w38,w15,w8,w3,w25,w62,w81],[0,2,7,10,9,54,27,56,1,40,5,20,61,18,95,134,97,110,119]),([w38,w8,w7,w3,w25,w62,w81],[0,40,7,9,54,27,56,1,2,5,20,61,23,18,128,119,95,125,103]),([w208,w15,w8,w25,w62],[1,3,5,6,56,2,7,9,10,33,21,12,30,40,119,95]),([w208,w8,w7,w25,w62],[1,3,23,5,30,6,7,9,40,2,103,106,128]),([w95,w8,w16,w7,w3,w25,w62],[0,40,1,3,54,7,58,27,28,15,45,19,29,5,20,10,14,56,106,110,97,112,128]),([w57,w8,w66,w7,w3,w25,w62],[0,40,1,5,3,28,27,9,2,48,20,7,54,16,33,119,131,106,110,112]),([w209,w8,w7,w25,w62],[1,3,23,5,30,6,7,9,40,2,103,106,128]),([w210,w8,w3,w25,w62],[1,3,5,6,70,2,7,9,10,33,21,12,30,40,119,110]),([w0,w8,w16,w3,w25,w62,w81],[0,11,7,10,1,54,27,56,15,18,45,3,29,5,14,47,95,103,97])]
noncomputable def s15_G6x6 : List StP :=[([w211,w7,w3,w25,w62],[3,56,7,9,54,33,40,14,27,13,15,1,5,128,112,95]),([w58,w0,w8,w25,w40],[0,39,35,5,6,1,42,69,29,11,12,13,28,30,20,99,103,183]),([w58,w8,w7,w3,w25,w40,w62],[0,40,3,28,58,9,18,1,42,39,5,20,7,12,128,181,135,106,112,148]),([w58,w8,w7,w25,w40],[0,1,42,69,40,29,5,6,39,30,13,28,35,20,7,103,183,128,181]),([w0,w8,w3,w25,w60,w174,w62],[1,2,5,6,10,7,29,56,11,20,28,33,70,23,110,99,103,134]),([w0,w8,w3,w25,w60,w212,w62],[1,2,5,6,10,7,29,28,11,20,33,56,9,110,103,99,134]),([w8,w121,w3,w25,w62],[0,1,39,6,37,58,30,7,10,9,43,56,2,112,97,103]),([w213,w7,w3,w25,w62],[1,3,23,40,5,7,9,54,30,103,112,125,97]),([w149,w7,w3,w25,w62],[0,1,3,56,40,5,7,57,28,6,14,112,125,97,110]),([w3,w25,w214,w215,w62],[1,3,73,5,30,51,7,9,40,2,103,112,148,119])]
noncomputable def s15_G6x7 : List StP :=[([w61,w57,w0,w8,w3,w25,w62],[0,11,7,3,1,5,10,27,29,37,20,54,16,28,33,103,113,131,115]),([w61,w57,w8,w7,w3,w25,w62],[0,40,1,5,3,7,27,29,37,20,54,16,10,28,33,103,110,193,112]),([w38,w95,w0,w8,w136,w25,w62],[0,7,9,2,54,20,30,21,6,43,1,46,40,5,10,69,56,106,139,119,151]),([w38,w57,w0,w8,w7,w25,w62],[0,5,20,1,23,11,29,53,2,42,40,7,54,33,139,95,96,99,106]),([w38,w8,w46,w7,w25],[0,1,20,30,40,5,6,7,23,2,42,39,103,201,187]),([w55,w8,w46,w7,w3,w25],[0,3,23,40,1,5,7,27,29,14,2,39,54,16,33,157,148,153,103,112,115])]
noncomputable def s15_G6x8 : List StP :=[([w42,w0,w8,w25,w50,w62],[0,7,5,20,23,10,28,12,1,30,29,8,9,46,42,54,33,52,106,95,140,147]),([w38,w0,w8,w216,w25,w62],[0,2,7,1,20,23,8,5,28,12,16,11,10,9,42,54,106,144,96,99]),([w38,w0,w8,w25,w217,w62],[2,5,6,7,20,23,12,28,1,29,11,9,42,33,106,99,95,103]),([w38,w0,w8,w25,w154,w62],[0,2,7,1,20,23,8,5,28,12,11,10,9,42,54,106,144,96,99]),([w38,w7,w3,w25,w62,w64],[0,7,9,40,6,20,56,27,71,1,3,5,22,128,106,139,95]),([w4,w0,w8,w25,w50,w62],[0,3,4,7,1,10,5,30,28,12,29,14,8,46,54,33,52,157,95,98]),([w4,w0,w8,w25,w60,w62],[0,5,6,7,9,10,1,56,30,12,23,29,8,46,3,33,57,96,131,171,140])]
noncomputable def s15_G6x9 : List StP :=[([w42,w95,w0,w8,w3,w25,w62],[0,7,9,10,30,12,54,20,1,2,3,5,16,69,31,56,95,96,97,119,147]),([w38,w218,w0,w8,w25,w50],[0,7,2,5,20,6,9,1,23,10,59,11,56,29,28,42,33,12,52,77,106,96,95]),([w95,w4,w0,w7,w3,w25,w62],[11,57,10,3,54,20,27,12,30,1,19,40,5,7,25,31,56,95,204,112,128]),([w0,w8,w3,w25,w128,w159,w62],[0,1,7,54,28,10,13,43,45,2,44,21,30,74,106,158,96])]
noncomputable def s15_G6x10 : List StP :=[([w42,w57,w0,w8,w25,w62],[0,7,5,53,20,23,10,28,12,30,1,29,8,9,46,42,54,33,106,147,95,97,131]),([w38,w0,w8,w25,w50,w64],[0,7,20,23,12,1,28,5,6,43,59,29,9,2,42,54,33,52,106,99,95]),([w38,w0,w8,w40,w62,w81],[0,2,7,12,54,56,74,28,6,23,11,9,1,42,5,20,47,99,96,95,103,106]),([w4,w7,w3,w25,w62,w81],[0,7,9,40,57,54,56,18,25,1,3,5,47,97,95,102,112,131,119,148,125]),([w46,w51,w7,w3,w25,w62],[0,1,3,56,33,40,7,14,2,50,6,157,112,148,128,115,194])]
noncomputable def s15_G6x11 : List StP :=[([w58,w4,w7,w3,w25,w62],[0,3,20,40,57,28,9,56,1,39,5,7,97,112,95,130,125,178,181]),([w38,w0,w8,w40,w62,w176],[2,7,20,23,9,12,5,74,10,11,28,42,19,54,33,106,96,95]),([w57,w0,w8,w25,w47,w62],[0,7,10,28,12,1,42,5,30,53,29,8,18,20,54,33,52,131,150,95,97]),([w4,w46,w7,w3,w25,w62],[0,3,56,40,57,7,14,1,5,50,28,148,112,130,95,125])]
noncomputable def s15_G6x12 : List StP :=[([w102,w7,w3,w25,w62,w64],[0,3,56,40,6,1,14,9,27,15,71,36,29,5,7,112,148,119]),([w4,w7,w3,w25,w62,w195],[0,3,7,9,20,57,5,25,56,40,54,33,82,131,95,112,119,111]),([w0,w8,w3,w25,w217,w62],[1,2,3,4,5,6,7,12,28,29,11,14,33,157,99,95,103]),([w0,w8,w3,w25,w155,w62],[0,1,2,5,6,7,9,10,8,56,23,11,12,3,96,110,171]),([w0,w7,w3,w25,w40,w62,w64],[0,11,6,12,3,71,26,43,27,1,42,40,5,20,7,51,158,175,95]),([w16,w7,w3,w25,w62,w64],[0,3,56,40,6,1,7,28,81,15,58,71,45,29,5,14,106,112,128,110]),([w46,w7,w3,w25,w62,w64],[1,3,56,33,7,40,14,2,51,6,28,128,148,115]),([w7,w3,w25,w40,w62,w64],[0,7,28,40,6,3,71,58,14,81,18,1,42,5,20,128,148,158])]
noncomputable def s15_G6x13 : List StP :=[([w42,w38,w95,w0,w8,w25,w62],[0,7,9,10,54,12,30,1,2,5,20,69,57,56,95,96,99,119,147]),([w38,w157,w0,w8,w3,w25,w62],[0,7,54,2,9,21,27,56,1,40,10,60,58,140,139,95,103]),([w0,w8,w136,w25,w50,w62],[0,20,23,7,1,46,5,30,28,29,11,43,8,9,54,10,79,52,106,95,99,96,151])]
noncomputable def s15_G6x14 : List StP :=[([w95,w4,w7,w3,w25,w62],[0,7,9,40,57,3,54,20,25,1,19,5,56,148,95,97,130,102,131,128,125]),([w95,w0,w8,w136,w3,w25,w62],[7,30,9,2,20,54,58,27,43,1,46,40,5,10,56,99,96,95,119,151]),([w156,w4,w0,w8,w3,w25,w62],[0,5,6,7,9,20,10,30,12,3,69,31,41,33,131,95]),([w57,w4,w7,w25,w62],[0,3,56,7,28,1,5,53,57,29,14,54,33,125,97,157,150,131,95]),([w192,w8,w25,w40,w62],[0,2,39,7,28,12,6,1,69,30,74,10,13,37,103,99,135,158]),([w0,w8,w3,w25,w50,w64],[0,1,3,4,7,6,12,28,5,43,34,29,14,17,2,54,52,157,99,110])]
noncomputable def s15_G6x15 : List StP :=[([w38,w57,w15,w8,w25,w62],[0,2,7,5,53,20,23,12,28,1,29,10,9,42,40,54,33,134,106,195]),([w38,w57,w8,w7,w25,w62],[0,40,7,5,20,53,28,23,1,29,9,2,42,54,33,106,125,128,95,103]),([w38,w0,w8,w219,w25,w62],[5,6,7,1,20,23,8,12,43,2,42,28,103,198,95,96,199]),([w57,w192,w8,w3,w25,w62],[2,37,7,12,23,1,28,39,27,14,26,10,54,16,33,197,97,99,102]),([w220,w192,w8,w3,w25,w62],[2,39,6,7,26,10,23,9,1,56,12,33,97,99,102]),([w221,w0,w8,w3,w25,w60,w62],[1,2,5,6,10,56,23,9,36,40,20,7,33,134,103,99]),([w8,w46,w7,w25,w40],[0,1,42,30,40,5,69,6,7,13,2,39,20,103,217,148])]
noncomputable def s15_G6x16 : List StP :=[([w152,w7,w3,w25,w41,w62],[0,7,9,40,49,54,33,72,13,14,30,23,15,1,3,5,16,128,106,112,95,119]),([w38,w222,w0,w8,w25,w62],[7,2,5,6,20,28,1,8,23,10,56,11,9,43,42,54,33,12,139,96,140,98]),([w57,w7,w3,w25,w41,w62],[0,7,28,40,49,1,5,23,25,29,72,14,3,54,16,33,184,97,112,119,110,106,150]),([w7,w101,w3,w25,w62],[0,5,20,7,9,40,1,54,72,33,14,25,56,57,119,95,112,97,134])]
noncomputable def s15_G6x17 : List StP :=[([w38,w0,w8,w149,w25,w62],[0,5,6,7,1,20,23,8,12,28,9,2,42,106,139,96,99]),([w38,w0,w8,w25,w150,w62],[0,5,6,7,1,20,23,8,12,28,9,2,42,106,139,96,99]),([w38,w0,w8,w40,w62,w64],[0,7,42,20,23,69,6,28,12,59,43,74,9,1,2,5,51,106,96,95,103]),([w15,w8,w3,w25,w200,w62],[54,33,17,2,7,9,3,12,30,10,25,58,1,40,20,95,97,145,119]),([w0,w8,w7,w3,w25,w200,w62],[54,33,3,17,26,11,15,1,2,40,20,7,16,57,128,148,95,103]),([w8,w7,w3,w25,w200,w62],[54,33,3,40,7,9,17,58,25,30,15,1,2,20,128,106,148,95,103]),([w7,w3,w37,w25,w62],[1,40,5,20,7,6,9,30,72,14,56,103,106,97])]
noncomputable def s15_G6x18 : List StP :=[([w58,w0,w8,w3,w90,w25],[3,39,35,24,29,5,27,28,12,11,56,1,54,16,99,182,97]),([w58,w8,w7,w3,w90,w25],[0,3,21,40,29,39,5,28,27,56,1,35,54,16,14,97,153,181,103,112]),([w152,w0,w7,w3,w25,w41,w62],[11,49,10,54,58,33,41,17,30,1,3,40,5,7,16,13,73,128,186,103]),([w38,w15,w8,w25,w50,w62],[0,2,7,20,23,12,28,5,1,29,10,9,42,40,54,33,52,144,106,103,145]),([w38,w193,w0,w8,w25,w62],[0,5,6,28,1,20,23,2,33,10,30,9,42,11,7,144,103,95,140]),([w38,w0,w8,w25,w50,w62],[2,7,20,23,12,28,5,1,29,11,10,9,42,54,33,52,96,106,99,95]),([w38,w0,w8,w25,w50,w81],[0,2,7,10,54,1,5,56,6,9,23,11,29,28,12,20,47,13,33,52,99,95,96]),([w38,w0,w8,w25,w223,w62],[2,5,64,7,20,23,41,28,1,29,11,12,9,42,33,106,99,95]),([w38,w0,w8,w25,w60,w62],[0,2,5,6,7,9,10,1,56,23,11,29,12,20,33,99,134,139,106]),([w38,w8,w7,w25,w50,w62],[0,40,7,20,5,28,23,1,29,9,2,42,54,33,52,106,128,103,95,148,125]),([w57,w0,w7,w3,w25,w41,w62],[0,11,49,10,1,5,23,29,27,3,40,7,54,16,69,33,73,150,205,99,119]),([w15,w8,w25,w224,w62],[1,3,5,64,2,7,9,21,30,10,29,20,13,12,74,40,119,110]),([w106,w0,w8,w3,w25,w60,w62],[0,1,5,7,6,9,2,56,23,54,40,21,10,30,139,140,99,151,171]),([w8,w7,w25,w224,w62],[1,3,5,21,30,40,7,9,64,13,74,2,103,119,125,128])]
noncomputable def s15_G6x19 : List StP :=[([w225,w3,w25,w214,w62],[1,3,5,51,73,7,9,2,10,33,20,12,30,40,119,110]),([w61,w38,w0,w8,w62],[0,1,8,11,5,6,37,20,32,23,103,185,191,192,96]),([w61,w38,w8,w7,w62],[0,1,30,5,6,40,20,37,23,32,28,103,191,185,125]),([w38,w95,w0,w8,w25,w50],[0,2,7,5,54,9,12,20,1,21,6,11,29,10,28,42,33,56,52,99,96,144]),([w15,w8,w3,w25,w40,w62,w81],[0,2,7,12,54,28,18,14,25,1,3,40,5,10,47,56,74,95,131,97,110]),([w193,w0,w8,w25,w40,w62],[0,5,28,6,1,42,2,33,69,74,30,10,13,9,11,20,7,203,103,135,119,158]),([w0,w8,w219,w25,w40,w62],[5,7,6,1,8,42,69,12,13,43,74,2,20,28,103,96,175]),([w8,w143,w3,w25,w62],[0,1,2,39,6,37,7,10,9,18,30,12,23,97,102,133]),([w8,w16,w7,w3,w25,w62,w81],[0,40,1,7,54,56,27,28,15,45,3,29,5,10,14,47,23,74,97,103,106,102,112]),([w8,w46,w7,w3,w25,w69,w62],[0,1,30,40,56,7,2,3,50,54,23,103,157,128,97,112,148,210]),([w8,w7,w3,w25,w40,w62,w81],[0,40,7,54,28,27,18,14,1,2,3,5,47,56,74,128,106,119,131,103]),([w8,w3,w25,w226,w62],[1,2,3,5,7,70,17,9,10,33,50,21,12,30,40,119,110])]
noncomputable def s15_G6x20 : List StP :=[([w152,w0,w8,w7,w25,w40,w62],[3,54,11,33,26,17,15,74,1,2,40,5,20,7,57,128,148,95]),([w227,w0,w8,w7,w25,w40,w62],[42,11,13,33,69,15,17,74,1,2,40,5,7,57,56,52,128,148,134]),([w38,w0,w8,w25,w228],[2,5,6,7,1,20,23,8,10,28,11,12,42,106,103]),([w57,w0,w229,w8,w25,w62],[2,20,7,23,1,5,12,28,27,29,11,16,58,10,9,54,33,106,99,95]),([w4,w7,w3,w25,w47,w62],[5,7,9,57,54,3,13,28,18,40,20,95,131,112,122,97,148]),([w230,w0,w229,w8,w25,w62],[2,20,7,23,12,1,28,5,27,29,11,58,10,9,54,53,33,106,99,95]),([w0,w8,w3,w41,w40,w62,w81],[0,7,54,58,10,18,23,66,9,41,1,2,5,69,72,47,26,28,73,74,106,97])]
noncomputable def s15_G6x21 : List StP :=[([w152,w15,w8,w25,w40,w62],[2,7,3,54,17,12,28,33,74,14,30,10,58,1,40,5,20,95,145,106]),([w152,w8,w7,w25,w40,w62],[3,40,7,54,28,17,33,74,58,14,30,15,1,2,5,20,128,148,95]),([w227,w15,w8,w25,w40,w62],[2,7,28,42,12,13,74,33,17,30,10,69,1,40,5,56,52,189,145,128,140]),([w227,w8,w7,w25,w40,w62],[42,40,7,28,13,33,74,69,17,30,15,1,2,5,56,52,128,148,134]),([w38,w192,w8,w25,w62],[0,2,39,6,7,10,9,1,37,30,23,12,69,103,99,139,140]),([w38,w0,w8,w231,w62],[2,42,8,5,6,20,7,23,12,28,11,106,103]),([w15,w8,w3,w25,w60,w62],[0,1,5,6,2,7,9,10,56,23,29,12,3,40,33,134,110,171,95]),([w0,w8,w153,w3,w25,w62],[0,1,2,3,4,5,6,7,8,9,10,11,12,131,95,103,96]),([w0,w8,w7,w3,w25,w60,w62],[0,1,5,6,56,11,29,23,2,3,40,7,33,139,110,99,97,134]),([w0,w8,w3,w25,w50,w81],[0,1,2,7,54,47,23,12,5,27,9,11,29,10,28,3,13,52,99,110,96]),([w8,w7,w3,w25,w50,w62],[0,1,3,23,40,7,5,28,29,14,2,54,33,52,157,106,103,95,112,148,125]),([w8,w7,w3,w25,w60,w62],[0,1,5,6,7,9,40,56,23,29,2,3,33,125,171,103,110,128,112])]
noncomputable def s15_G6x22 : List StP :=[([w15,w3,w25,w214,w62],[1,2,3,5,51,7,73,9,10,33,20,12,30,40,119,110]),([w0,w8,w3,w174,w40,w62,w81],[2,7,18,12,54,26,56,27,11,14,1,48,5,69,66,28,70,74,95,110,103]),([w7,w3,w25,w214,w62],[1,3,23,40,5,7,30,6,9,2,103,112,148,106]),([w7,w25,w41,w40,w62],[0,5,7,28,1,30,54,40,69,13,42,49,103,119,128,184])]
noncomputable def s15_G6x23 : List StP :=[([w58,w38,w0,w8,w25],[0,39,35,5,6,1,20,23,8,11,29,28,12,42,99,103,178,179]),([w58,w38,w8,w7,w25],[0,1,20,40,5,6,30,39,23,29,28,42,35,7,103,180,128,178]),([w42,w38,w0,w8,w25,w62,w81],[0,7,54,10,9,30,12,1,2,5,20,57,56,95,99,119,139]),([w57,w4,w0,w7,w25,w62],[0,3,56,1,5,10,53,57,12,29,30,7,54,33,204,150]),([w0,w8,w136,w3,w25,w62,w81],[0,7,30,2,9,54,56,27,23,43,1,46,40,5,20,10,66,99,95,112,106,151]),([w8,w66,w46,w3,w25],[0,1,2,39,6,3,7,30,14,37,213,166])]
noncomputable def s15_G6x24 : List StP :=[([w169,w7,w3,w25,w62],[0,1,49,18,7,9,40,5,33,13,54,128,112,95,110]),([w38,w4,w0,w8,w25,w62,w81],[0,7,10,30,9,54,56,25,12,1,2,5,20,57,61,18,95,119,139,99,98]),([w82,w0,w8,w3,w25,w62,w81],[0,7,30,12,54,23,27,18,28,1,2,3,5,14,47,57,106,131,112,96,113]),([w157,w0,w8,w3,w25,w40,w62],[0,7,54,17,2,58,28,18,14,25,1,40,21,10,69,135,158,95,103]),([w0,w8,w3,w25,w118,w47,w62],[0,7,10,30,3,9,12,18,13,28,1,5,20,31,131,135,96,112])]
noncomputable def s15_G6x25 : List StP :=[([w58,w38,w8,w7,w3,w25,w62],[0,40,20,28,23,9,1,3,39,5,7,22,12,128,178,140,112,125]),([w42,w0,w8,w3,w25,w62,w81],[0,7,10,30,9,54,56,27,1,2,5,20,31,66,12,18,95,96,97,112,106,147]),([w38,w0,w8,w46,w25],[0,2,5,6,7,1,20,23,8,10,11,42,103,187,200,96,201]),([w38,w0,w7,w3,w25,w62,w64],[0,11,6,12,20,34,23,43,1,3,40,5,7,51,22,106,143,139,97,110]),([w4,w0,w7,w3,w25,w62,w81],[0,11,57,10,54,56,18,27,30,1,3,40,5,7,47,25,31,12,95,102,112,134]),([w160,w0,w8,w3,w25,w128,w62],[0,1,7,54,17,28,2,18,45,44,40,21,10,12,30,106,158,96])]
noncomputable def s15_G6x26 : List StP :=[([w38,w95,w15,w8,w3,w25,w62],[2,7,9,12,54,20,25,1,3,40,5,21,22,56,144,195,119,145]),([w38,w95,w8,w7,w3,w25,w62],[0,40,7,9,54,20,27,1,2,3,5,49,22,56,128,157,119,95,148,125]),([w38,w0,w8,w136,w25,w62,w81],[0,7,2,9,54,56,30,6,23,43,1,46,40,5,20,10,106,139,95,119]),([w38,w0,w8,w3,w25,w161,w62],[2,7,54,10,9,17,25,1,40,20,56,61,18,96,95,97,103]),([w38,w0,w8,w20,w25,w62,w81],[7,2,9,54,41,6,56,30,23,1,40,5,20,10,18,96,106,95,139]),([w232,w0,w8,w3,w25,w62,w81],[2,7,30,10,9,54,27,56,1,40,5,20,23,96,99,106,112,113]),([w95,w0,w8,w16,w3,w25,w62],[11,7,12,1,3,54,27,26,28,15,45,19,29,5,20,14,56,157,99]),([w95,w0,w8,w3,w25,w47,w62],[0,7,10,30,28,12,54,3,1,19,5,20,16,14,31,18,96,97,95,131])]
noncomputable def s15_G6x27 : List StP :=[([w58,w61,w8,w3,w25],[0,1,40,5,6,3,39,30,29,28,35,20,103,176,128]),([w233,w57,w0,w8,w3,w25],[2,39,19,24,1,5,17,7,10,27,29,11,28,56,12,44,54,188,97,99]),([w57,w0,w8,w136,w25,w62],[0,20,23,7,1,46,5,30,53,28,29,11,16,8,9,43,54,10,79,106,150,151]),([w97,w3,w25,w62,w81],[0,1,2,7,33,54,56,18,28,25,3,47,71,128,95,112,134]),([w7,w120,w3,w25,w62,w64],[0,3,7,9,56,1,40,6,18,29,71,54,64,81,33,157,128,112,111]),([w7,w186,w3,w25,w62,w64],[3,7,9,56,6,1,81,58,29,71,40,54,33,86,128,112,106])]
noncomputable def s15_G6x28 : List StP :=[([w58,w7,w3,w25,w64],[0,1,3,21,40,29,6,28,33,27,71,9,5,7,128,112,124]),([w38,w0,w8,w25,w234,w62],[2,5,28,38,20,21,12,9,1,11,10,56,42,29,50,144,103,139,95,106]),([w38,w0,w8,w25,w228,w62],[2,7,1,20,23,8,28,12,11,10,42,5,106,103]),([w235,w0,w8,w3,w128,w62],[0,1,2,54,27,20,28,10,18,9,26,11,13,29,56,12,3,7,95,99,208,207]),([w46,w7,w3,w25,w64],[0,1,3,56,33,40,7,84,6,81,71,5,28,112,148,128,115])]
noncomputable def s15_G6x29 : List StP :=[([w61,w38,w0,w8,w3,w62],[0,11,5,6,37,20,32,3,23,14,18,1,22,76,103,185,96,190]),([w61,w38,w8,w7,w3,w62],[0,5,6,3,40,20,37,23,14,18,1,32,22,28,76,103,185,112,125,191]),([w38,w0,w8,w40,w62,w236],[0,2,12,42,20,28,5,21,69,59,9,11,56,74,1,7,50,6,103,95,96,106]),([w38,w0,w7,w25,w62,w64],[0,1,20,33,11,6,12,23,71,43,42,40,5,7,51,128,139,95,198]),([w4,w7,w120,w25,w62],[0,1,3,7,9,56,57,54,18,29,13,44,5,95,97,157,163,111]),([w0,w8,w120,w25,w174,w40,w62],[0,2,54,17,7,1,10,29,69,43,42,11,48,5,20,28,33,12,103,133]),([w0,w8,w3,w25,w174,w128,w62],[0,1,2,54,17,10,7,29,44,11,20,28,33,18,95,99,103]),([w0,w8,w25,w41,w44,w40,w62],[0,7,10,28,13,1,69,17,9,2,42,44,5,21,72,33,119,158,96]),([w0,w7,w120,w3,w25,w41,w62],[0,11,49,10,1,54,29,58,17,3,44,40,5,7,13,33,73,163,133,95,99,119]),([w7,w120,w3,w25,w41,w62],[0,7,9,40,49,1,54,13,72,29,23,3,44,5,33,106,119,97,112,95,163,111])]
noncomputable def s15_G6x30 : List StP :=[([w58,w4,w7,w3,w25],[0,3,20,39,5,54,28,40,57,1,7,112,97,130,178,181]),([w94,w7,w3,w25,w62],[0,1,7,9,54,33,3,40,71,20,25,49,128,112,95,137]),([w4,w0,w8,w3,w25,w155,w62],[0,5,6,7,9,10,56,30,1,2,3,31,12,131,95,112]),([w4,w46,w7,w3,w25],[0,3,56,40,57,5,7,54,14,1,39,112,148,130,115,187]),([w0,w8,w3,w25,w41,w44,w62],[0,1,7,9,10,21,13,17,2,3,44,5,49,69,41,33,23,106,119,96,112]),([w0,w8,w3,w25,w41,w128,w62],[0,1,7,54,28,10,13,27,45,2,21,41,33,18,106,99,96,112]),([w0,w8,w3,w25,w128,w237,w62],[1,2,54,17,10,7,29,9,44,11,20,28,33,74,95,103]),([w0,w8,w25,w174,w44,w40,w62],[0,2,7,13,1,69,17,29,11,43,42,44,48,5,20,10,28,33,12,103,133]),([w7,w3,w25,w41,w62,w81],[0,1,7,30,9,40,54,23,25,5,49,66,56,128,103,119,106,184])]
noncomputable def s15_G6x31 : List StP :=[([w38,w0,w8,w3,w25,w50,w81],[2,7,10,54,9,5,27,56,1,40,20,47,13,61,95,96,97]),([w38,w0,w8,w128,w62],[1,2,20,7,54,17,23,74,10,9,11,29,28,12,106,95,96,99]),([w57,w7,w3,w25,w62,w64],[0,3,56,7,28,1,40,27,29,14,5,6,53,33,128,157,106,112]),([w36,w0,w8,w3,w128,w62],[1,7,54,17,2,21,28,18,26,12,29,11,25,43,14,23,3,10,106,99,207]),([w82,w7,w3,w25,w62],[0,3,23,40,5,7,57,6,28,14,1,112,125,119,97,148,122]),([w191,w7,w3,w25,w62],[0,3,23,40,5,7,9,33,77,30,15,97,112,125]),([w0,w8,w120,w25,w41,w40,w62],[0,7,54,10,28,13,1,69,9,2,42,5,21,51,72,33,106,119,158,163]),([w238,w7,w3,w25,w62],[1,3,23,40,7,9,54,33,27,71,128,112,95])]
noncomputable def s15_G6x32 : List StP :=[([w0,w8,w25,w239,w40,w62],[2,5,28,17,42,69,1,11,9,12,54,10,74,29,21,203,103,158,96,106]),([w0,w8,w41,w40,w62,w81],[0,1,8,7,54,69,10,74,28,6,58,2,5,72,47,119,99,103]),([w8,w113,w7,w25,w40,w62],[0,5,42,40,69,17,1,28,54,15,74,45,29,7,12,103,125,134,148,128,215]),([w7,w3,w25,w62,w240],[1,7,33,49,18,9,54,40,25,71,3,5,128,112,95,93])]
noncomputable def s15_G6x33 : List StP :=[([w61,w4,w7,w3,w25,w62],[0,5,54,40,57,7,3,14,18,1,37,20,28,130,112,95,148,97,115,128,185,125,137]),([w38,w0,w8,w7,w25,w62,w176],[0,20,11,5,33,23,15,1,2,44,40,7,54,57,74,128,95,139,106]),([w38,w0,w8,w7,w25,w62,w177],[0,5,20,11,64,33,23,15,1,2,3,40,7,54,57,128,139,95,96,106]),([w15,w8,w25,w40,w62,w81],[0,1,2,7,54,28,12,33,74,6,10,30,42,40,5,47,56,133,135,131]),([w0,w8,w3,w25,w241,w62],[1,2,7,54,8,56,10,27,28,23,11,14,12,3,5,47,9,103,134,157,112]),([w0,w7,w3,w25,w41,w62,w177],[11,49,10,5,58,33,27,41,30,1,3,44,40,7,54,73,128,112,212,119]),([w8,w7,w25,w40,w62,w81],[0,1,30,40,7,54,28,74,6,2,42,5,47,56,128,103,119,131]),([w7,w3,w25,w41,w62,w177],[0,7,9,40,49,5,33,72,25,30,23,15,1,3,44,54,128,106,112,119,95,111])]
noncomputable def s15_G6x34 : List StP :=[([w242,w4,w7,w3,w25,w62],[0,7,9,40,57,5,56,18,13,1,3,19,54,130,97,95,131,125]),([w42,w7,w3,w25,w62],[0,5,7,9,54,20,57,40,72,56,1,3,112,95,119,97,122]),([w61,w0,w3,w25,w62,w64],[0,1,7,33,3,12,11,10,51,71,18,14,63,43,5,37,20,128,112]),([w61,w7,w3,w25,w62,w64],[0,1,33,40,6,3,7,71,18,14,27,5,37,20,10,28,128,194,106,148,137]),([w38,w15,w8,w40,w62],[5,17,2,7,12,42,20,23,9,69,28,74,1,40,95,106,134]),([w38,w0,w243,w8,w25,w62],[2,7,1,20,23,8,53,28,12,11,10,42,5,106,103]),([w38,w8,w7,w40,w62],[0,5,17,7,40,42,20,69,28,23,9,74,1,2,106,125,103,95,148]),([w192,w8,w3,w25,w40,w62],[0,2,39,7,6,12,26,28,18,14,13,10,1,37,69,197,103,135,158]),([w0,w8,w25,w179,w40,w62],[0,7,6,13,12,42,69,1,9,43,29,28,74,20,33,99,96,173,95,103])]
noncomputable def s15_G6x35 : List StP :=[([w244,w0,w8,w3,w62],[1,8,2,3,4,19,7,78,12,9,11,97,99,96]),([w15,w8,w25,w44,w40,w62],[0,2,7,42,13,28,1,43,74,17,9,10,12,29,69,44,40,5,20,33,203,134,173,103,144]),([w0,w8,w7,w25,w44,w40,w62],[0,42,11,13,1,69,29,17,74,2,44,40,5,20,7,33,148,158,134,99,119]),([w0,w8,w25,w44,w40,w81],[0,2,7,1,54,13,74,10,6,28,17,11,12,29,9,43,42,44,5,47,33,99,96]),([w0,w8,w25,w128,w40,w62],[0,2,7,54,17,28,10,1,74,12,11,29,42,33,99,95,158,106,96]),([w0,w8,w174,w40,w62,w81],[0,1,8,2,7,74,54,69,12,11,6,48,5,66,28,133,103,99,119]),([w8,w16,w7,w25,w40,w62],[0,5,42,40,58,17,1,7,28,54,15,74,29,20,10,14,106,103,125,112,133,128,148]),([w8,w46,w7,w25,w40,w62],[0,1,42,30,40,7,69,74,2,5,20,50,28,148,103,217,121]),([w8,w7,w25,w44,w40,w62],[0,42,40,7,13,28,1,74,69,9,17,29,2,44,5,20,33,148,173,103,134]),([w46,w51,w7,w3,w25],[0,1,3,56,33,40,7,6,14,81,71,2,5,112,148,194,115,124]),([w7,w3,w25,w41,w40,w62],[0,5,7,28,40,54,72,14,13,1,3,49,69,119,103,184,128,95])]
noncomputable def s15_G6x36 : List StP :=[([w58,w61,w8,w3,w25,w62],[0,1,40,3,28,7,30,18,29,14,9,39,5,37,20,10,12,128,103,177]),([w58,w8,w7,w3,w25,w91],[0,1,40,29,20,39,54,58,27,30,28,3,35,5,55,7,128,103,97,178,181]),([w93,w8,w7,w3,w25,w62],[0,1,30,3,40,54,21,7,27,18,14,2,5,28,56,157,103,148,97,112]),([w38,w8,w46,w7,w3,w25],[0,40,5,6,7,20,23,14,1,2,3,39,22,187,103,201,110,112]),([w85,w0,w8,w3,w25,w62],[0,1,3,4,11,54,9,43,29,17,15,5,7,106,110,99,160,95]),([w85,w8,w7,w3,w25,w62],[0,1,3,23,54,40,29,9,17,15,5,7,43,106,160,110,103,181]),([w8,w46,w7,w3,w126,w25],[0,3,21,40,33,7,5,14,27,30,56,1,2,39,54,64,148,168,216,103,112])]
noncomputable def s15_G6x37 : List StP :=[([w4,w216,w7,w3,w25,w62],[0,3,56,7,9,57,5,40,28,25,1,54,81,131,95,112,97,119,111]),([w4,w7,w3,w245,w25,w62],[0,7,9,40,57,3,5,20,13,1,54,47,56,130,148,95,97,112,131,125]),([w172,w0,w8,w120,w3,w25,w62],[0,20,7,2,1,54,58,17,29,43,44,11,5,28,33,12,133,115,95,160]),([w246,w0,w8,w3,w25,w128,w62],[1,2,54,10,17,28,18,27,45,40,20,7,33,95,103,96,207]),([w0,w8,w136,w25,w40,w62],[0,5,7,2,69,30,9,6,13,11,28,58,8,43,1,46,42,20,10,83,106,158,119,151]),([w0,w8,w173,w120,w3,w25,w62],[0,20,28,10,1,54,58,17,9,2,44,5,7,41,33,163,119,95,160]),([w0,w8,w3,w247,w25,w62],[1,2,7,54,21,17,18,28,43,29,11,25,12,24,14,33,99,106,95,103])]
noncomputable def s15_G6x38 : List StP :=[([w38,w0,w8,w77,w25,w62],[0,2,5,6,9,20,1,23,11,15,43,42,36,29,7,10,95,103,96,99,106]),([w38,w0,w8,w46,w25,w62],[0,2,7,1,20,23,8,10,11,42,5,50,51,28,12,96,103,201,95,200,187]),([w38,w0,w136,w25,w41,w62],[0,5,7,9,54,2,10,21,30,4,11,6,8,43,1,46,20,49,69,106,139,119]),([w0,w8,w3,w248,w25,w62],[1,2,20,54,28,27,18,10,9,11,29,24,13,12,33,99,95,163,97,160])]
noncomputable def s15_G6x39 : List StP :=[([w38,w0,w8,w25,w161,w62],[0,2,7,54,17,1,10,33,9,56,11,30,20,74,140,144,96,103,95,98]),([w4,w0,w8,w25,w44,w62],[0,3,7,9,10,1,13,30,24,18,17,12,29,8,46,44,5,57,157,119,95,96,131,204,173]),([w4,w0,w8,w25,w128,w62],[0,7,54,17,1,10,30,18,28,12,29,25,14,8,46,3,106,96,95,99]),([w82,w0,w7,w25,w40,w62],[0,5,42,11,12,17,69,57,30,54,74,1,40,7,21,134,130,96,128,119]),([w0,w8,w3,w25,w185,w62],[0,3,5,7,10,30,24,17,9,12,25,8,18,1,2,31,131,96,119,130,95]),([w0,w7,w3,w25,w47,w62],[0,5,57,3,11,10,6,12,30,41,13,18,1,40,20,7,95,112,97,130]),([w8,w7,w3,w132,w25,w62],[0,1,3,23,40,7,9,54,15,17,18,29,2,5,157,148,160,119,102]),([w7,w3,w25,w47,w62],[0,5,7,57,28,3,40,54,14,13,18,1,20,95,131,130,122,97,112,133,137])]
noncomputable def s15_G6x40 : List StP :=[([w58,w0,w8,w3,w25,w40],[0,39,35,5,6,3,26,28,12,11,13,1,42,20,182,99,183]),([w58,w8,w7,w3,w25,w40],[0,40,5,3,39,17,58,28,54,1,42,35,20,7,103,181,183,128,112,148]),([w38,w95,w15,w8,w25,w62],[1,2,7,9,12,33,54,20,21,6,10,30,42,40,5,56,144,119,195,145]),([w38,w95,w8,w7,w25,w62],[0,1,30,40,7,9,54,20,21,6,2,42,5,56,128,103,119,95,148,125]),([w82,w0,w25,w41,w40,w62],[0,5,7,28,6,10,12,30,69,13,58,8,1,42,21,72,57,119,158,147,99]),([w0,w8,w120,w25,w47,w62],[0,7,10,1,42,54,17,30,28,12,18,8,29,9,5,20,57,106,95,99,131]),([w0,w8,w20,w25,w128,w62],[7,54,17,1,46,30,18,28,41,29,11,14,8,43,3,10,33,106,96,208]),([w8,w66,w46,w3,w25,w62],[0,1,2,3,7,28,30,18,14,9,39,37,50,70,84,128,213,97,103,110]),([w7,w186,w3,w25,w62],[0,3,7,9,54,56,40,1,81,58,29,13,33,95,128,112,134,157])]
noncomputable def s15_G6x41 : List StP :=[([w58,w38,w8,w7,w25,w62],[0,1,20,40,30,23,28,29,9,42,39,5,7,12,128,140,103,178]),([w38,w249,w0,w8,w25,w62],[2,5,6,7,9,10,20,33,56,21,11,15,43,1,74,140,96,95,103,98]),([w250,w8,w7,w3,w25,w62],[1,3,30,40,7,9,54,21,18,27,2,5,128,110,148]),([w0,w8,w113,w3,w25,w62],[0,1,3,11,5,28,17,12,26,54,15,18,45,29,7,103,134,96,97,158]),([w0,w8,w182,w3,w25,w62],[0,1,3,4,11,5,7,8,10,27,54,14,97,134,103,168]),([w8,w46,w7,w120,w3,w25],[0,3,23,1,40,54,7,17,18,29,14,2,5,64,28,33,85,157,160,148,103,112,115,187])]
noncomputable def s15_G6x42 : List StP :=[([w58,w8,w46,w3,w25],[0,1,3,40,21,39,7,30,29,56,14,28,2,5,97,148,103,124]),([w129,w0,w8,w3,w25,w47,w62],[0,7,10,30,28,12,3,18,13,5,14,31,33,56,131,95,96,99]),([w93,w8,w46,w7,w3,w25],[0,1,30,40,3,21,54,27,7,14,2,5,55,56,157,103,148,112,115]),([w38,w102,w8,w7,w25,w62],[0,5,6,40,20,14,9,1,23,15,2,42,29,7,22,103,106,125,112,128,105]),([w38,w0,w8,w25,w47,w62],[0,5,7,10,6,28,12,30,13,8,9,1,42,20,57,119,95,96,99]),([w95,w8,w46,w7,w3,w25],[0,1,30,3,40,54,21,7,27,14,2,5,55,28,56,157,103,148,112,115]),([w171,w15,w8,w3,w25,w62],[5,6,33,2,7,9,10,20,21,30,12,1,3,40,195,134,97,95]),([w171,w8,w7,w3,w25,w62],[0,5,33,6,7,9,40,20,21,30,15,1,2,3,128,97,125,103,102,112]),([w251,w8,w7,w3,w25,w62],[1,3,23,30,40,7,9,25,27,2,5,128,110,95]),([w0,w8,w77,w3,w25,w62],[1,2,3,4,5,6,9,11,15,43,36,29,7,10,95,103,96,97,106]),([w0,w8,w46,w3,w25,w69],[1,2,7,8,56,54,10,27,23,11,14,3,5,47,103,96,210,110]),([w0,w8,w46,w3,w25,w81],[1,2,7,8,56,54,10,18,27,11,14,23,3,5,97,103,96,110]),([w0,w8,w43,w3,w25,w62],[0,1,2,3,4,54,8,27,11,7,5,10,103,102,95,96,97]),([w0,w8,w3,w25,w252,w62],[1,2,7,54,17,10,28,18,8,11,14,25,12,3,33,106,110,96]),([w0,w8,w187,w25,w40,w62],[0,7,54,17,1,42,8,69,43,9,28,18,2,20,106,158]),([w8,w66,w7,w120,w3,w25,w62],[0,40,1,54,3,28,17,9,18,2,44,48,5,20,7,33,202,119,95,112,148]),([w8,w43,w3,w25,w62],[0,1,2,3,23,7,54,30,9,27,97,103,93])]
noncomputable def s15_G6x43 : List StP :=[([w42,w0,w8,w25,w40,w62],[0,5,7,6,10,28,12,30,69,9,13,58,8,1,2,42,20,106,95,119,96,99,147]),([w61,w0,w8,w120,w3,w25,w62],[0,11,7,3,1,54,10,17,29,18,44,5,37,20,28,33,185,103,113,115]),([w61,w8,w7,w120,w3,w25,w62],[0,40,1,54,3,7,17,29,18,44,5,37,20,10,28,33,185,103,95,112,115]),([w38,w253,w0,w8,w25,w62],[2,5,7,38,9,10,20,23,30,11,12,15,1,74,198,103,95,106,139]),([w4,w0,w7,w25,w40,w62],[5,3,11,10,17,69,57,12,30,54,18,1,40,20,7,134,130,95,128,204]),([w82,w0,w8,w25,w44,w62],[0,42,7,1,12,13,30,24,28,74,17,8,29,9,46,44,5,57,96,173,131]),([w157,w0,w8,w25,w40,w62],[0,7,54,17,1,69,74,2,33,28,11,30,21,10,135,158,99,103,133]),([w0,w8,w3,w254,w25,w62],[1,2,7,25,17,56,10,18,28,29,11,14,12,23,33,97,110,99]),([w0,w3,w25,w255,w62],[1,2,3,56,7,51,33,34,12,11,10,14,71,112,96,133]),([w8,w7,w3,w256,w25,w62],[1,3,30,40,7,9,54,21,18,6,2,5,128,110,148])]
noncomputable def s15_G6x44 : List StP :=[([w58,w95,w8,w7,w3,w25],[0,1,3,21,40,30,54,28,27,29,9,39,5,7,56,12,128,97,103,178,181]),([w38,w157,w0,w8,w25,w62],[0,7,54,17,1,21,56,2,33,9,11,30,10,69,140,139,95,99,103]),([w38,w0,w8,w46,w3,w25],[2,5,6,7,10,20,23,14,11,1,3,22,96,187,103,110]),([w94,w0,w7,w3,w25,w62],[1,54,33,3,11,20,10,17,43,25,40,49,7,128,112,102,95]),([w257,w7,w3,w25,w62,w64],[3,56,7,28,6,1,27,40,29,14,71,5,33,128,112,106]),([w82,w7,w25,w40,w62],[0,5,7,28,42,40,13,69,57,54,74,1,21,125,130,148,158,122,128,131,133]),([w0,w8,w25,w161,w40,w62],[2,7,54,17,1,28,10,33,74,11,30,42,56,135,96,158,133,99,103]),([w0,w8,w25,w40,w189,w62],[0,7,6,13,1,42,8,69,43,9,28,74,2,20,158,96,99,106,139,173])]
noncomputable def s15_G6x45 : List StP :=[([w58,w0,w8,w125,w3,w25],[3,24,39,35,11,29,54,28,17,12,1,5,64,178,99,102]),([w58,w8,w7,w125,w3,w25],[0,3,21,40,29,39,54,28,17,1,35,5,7,64,178,97,160,103,112]),([w38,w0,w8,w47,w62],[0,42,8,5,17,20,7,10,23,28,12,9,95,106,131]),([w102,w4,w7,w25,w62],[0,3,56,5,54,14,1,9,57,40,31,15,29,7,112,125,130,148]),([w4,w258,w7,w3,w25,w62],[5,7,9,54,57,3,40,18,1,20,72,131,112,95,122,97,148]),([w4,w16,w7,w25,w62],[0,1,3,5,58,54,40,7,57,28,56,15,14,95,112,130])]
noncomputable def s15_G6x46 : List StP :=[([w38,w4,w7,w25,w62],[0,40,5,7,9,54,20,57,56,1,3,95,130,128,105,122]),([w4,w66,w7,w3,w25,w62],[0,5,54,40,57,28,3,9,18,1,48,20,7,130,112,95,148,97,115,128,202,125])]
noncomputable def s15_G6x47 : List StP :=[([w58,w0,w8,w120,w3,w25],[3,11,28,24,1,54,43,17,9,29,18,12,5,33,178,99,102]),([w58,w8,w7,w120,w3,w25],[0,3,21,1,40,28,54,9,29,17,18,5,7,33,12,178,97,160,103,112]),([w38,w218,w0,w8,w25,w176],[7,9,2,20,10,5,23,33,30,6,59,11,56,1,54,12,74,106,99,95]),([w4,w7,w25,w40,w62],[0,5,7,28,40,3,13,69,57,54,14,18,1,20,125,130,95,131,128,148,119,133,122]),([w7,w3,w187,w25,w62],[0,1,3,23,40,7,9,54,30,81,13,112,106,97,110])]
noncomputable def s15_G6x48 : List StP :=[([w58,w38,w0,w8,w3,w25],[0,39,35,5,6,20,28,12,23,11,1,3,22,178,99,103]),([w58,w38,w8,w7,w3,w25],[0,40,5,6,39,20,28,23,1,3,35,7,22,178,103,128,180,112]),([w42,w38,w7,w25,w62],[0,5,7,9,54,40,20,57,56,1,69,95,130,128,105]),([w259,w38,w0,w8,w25,w62],[7,9,2,1,54,33,17,20,23,10,11,30,42,5,56,12,96,139,99,95,98]),([w38,w82,w0,w8,w25,w62],[0,5,6,7,21,30,12,28,4,8,9,1,2,42,20,32,57,106,139,96,99]),([w38,w190,w0,w8,w25,w62],[0,5,6,7,9,10,20,33,30,23,56,2,69,106,99,139]),([w38,w191,w0,w8,w25,w62],[0,5,6,7,9,10,20,33,30,23,56,2,3,106,99,139]),([w178,w0,w8,w3,w25,w62],[0,3,4,5,7,10,30,17,28,12,14,41,25,8,1,131,97,119,130,95]),([w82,w0,w8,w120,w25,w62],[0,42,7,4,30,54,17,1,12,28,8,18,29,9,46,5,57,106,163,96,99])]
noncomputable def s15_G6x49 : List StP :=[([w38,w15,w8,w25,w62,w81],[0,1,2,7,54,10,33,9,56,6,23,12,30,40,5,20,74,140,133,95]),([w38,w192,w8,w3,w25,w62],[0,2,39,6,7,10,9,37,23,12,1,22,26,103,99,139,140,197]),([w38,w0,w8,w7,w40,w62],[0,5,17,42,20,69,23,11,74,1,2,40,7,134,103,106,96,99]),([w38,w0,w8,w25,w44,w62],[0,2,7,9,1,20,13,43,10,21,17,11,29,42,44,5,33,56,96,99,144,106,139]),([w38,w0,w8,w25,w128,w62],[2,7,54,17,10,1,28,29,11,12,9,44,20,33,74,99,106,95]),([w38,w8,w7,w25,w62,w81],[0,1,30,40,7,54,9,56,6,23,2,5,20,74,128,103,119,95])]
noncomputable def s15_G6x50 : List StP :=[([w61,w0,w8,w3,w25,w62,w177],[0,11,7,10,3,5,27,33,14,15,1,44,37,20,54,28,97,103]),([w61,w8,w7,w3,w25,w62,w177],[0,40,3,5,33,7,27,14,15,1,44,37,20,54,10,28,57,128,103,95,112,115]),([w95,w15,w8,w25,w40,w62],[1,2,7,28,12,33,54,42,6,10,69,30,19,40,5,20,74,203,195,103,145]),([w95,w8,w7,w25,w40,w62],[1,30,40,7,28,54,42,69,6,2,19,5,20,74,128,148,133]),([w171,w0,w8,w7,w3,w25,w62],[0,5,33,6,20,11,15,21,1,2,3,40,7,57,128,139,134,96,97]),([w8,w77,w7,w3,w25,w62],[0,1,3,23,5,6,40,9,15,2,36,29,7,103,106,97,110,112]),([w8,w46,w7,w3,w25,w69],[0,1,30,40,56,7,54,27,23,14,2,3,5,47,103,210,148,187,112]),([w8,w46,w7,w3,w25,w81],[0,1,30,56,40,18,7,54,27,23,14,2,3,5,28,97,103,112,115,148,187]),([w8,w43,w7,w3,w25,w62],[0,1,3,23,54,30,40,27,2,5,7,103,97,95,131,112])]
noncomputable def s15_G6x51 : List StP :=[([w38,w8,w77,w7,w25,w62],[0,5,6,40,20,9,1,23,15,2,42,36,29,7,103,106,128,105,125]),([w38,w8,w46,w7,w25,w62],[0,1,20,30,40,23,7,2,42,5,50,28,103,201,187,128,148,105]),([w38,w7,w3,w25,w41,w62],[0,5,7,9,54,40,49,23,1,20,72,60,106,103,119,128]),([w260,w0,w8,w25,w62],[1,2,3,44,80,7,24,8,28,10,11,56,12,97,99,96]),([w8,w164,w7,w3,w25,w62],[0,1,3,54,21,40,30,28,27,29,18,9,5,7,12,128,103,214,95,131]),([w8,w113,w7,w3,w25,w62],[0,1,3,5,40,58,17,28,54,15,18,45,29,7,12,103,125,102,148,134,215]),([w8,w182,w7,w3,w25,w62],[0,1,3,23,5,30,40,7,27,54,10,14,97,134,103,125,168,128])]
noncomputable def s15_G6x52 : List StP :=[([w58,w8,w7,w25,w40,w62],[0,1,42,40,69,30,28,29,74,9,39,5,20,7,12,128,135,103,181]),([w95,w0,w8,w17,w3,w25,w62],[29,7,30,2,3,54,20,6,28,43,19,11,5,21,14,56,110,99,103]),([w21,w0,w8,w3,w25,w62,w81],[29,14,30,10,56,54,6,23,2,3,5,7,47,18,112,115,206,103]),([w0,w8,w17,w3,w25,w62,w81],[29,7,30,2,56,54,6,23,41,3,11,5,14,47,18,97,103,113,106]),([w7,w3,w25,w62,w195],[0,3,7,9,33,20,5,40,25,56,15,44,54,128,95,131,110,94])]
noncomputable def s15_G6x53 : List StP :=[([w38,w15,w8,w25,w40,w62],[0,5,6,2,7,28,12,10,13,9,40,95,119,195,144,145]),([w38,w0,w8,w219,w3,w25,w62],[5,6,7,12,20,21,43,14,1,2,3,22,28,95,96,102,103,115]),([w38,w8,w7,w25,w40,w62],[0,5,40,7,6,28,13,9,2,106,103,128,148,125,119]),([w172,w0,w8,w3,w25,w62,w177],[20,7,58,2,5,27,33,30,14,1,44,11,54,28,97,112,115,168]),([w0,w8,w16,w25,w40,w62],[11,5,7,6,12,42,26,1,28,13,10,15,74,29,20,14,106,103,96,99]),([w0,w8,w3,w25,w179,w62],[0,1,3,7,6,12,13,9,26,43,20,27,29,18,33,157,99,95,103]),([w0,w8,w3,w25,w146,w62],[0,1,7,54,10,17,58,28,12,18,29,25,41,14,26,3,33,106,99,95]),([w0,w8,w3,w41,w128,w62],[0,1,7,54,21,10,18,66,28,13,26,29,41,14,23,2,49,106,99,96,207,208]),([w0,w7,w25,w40,w62,w64],[0,1,42,33,11,6,69,12,71,43,74,40,5,20,7,51,128,158,175]),([w7,w25,w40,w62,w64],[0,7,28,1,42,33,74,40,6,71,69,5,20,128,148,158,121])]
noncomputable def s15_G6x54 : List StP :=[([w38,w0,w8,w41,w40,w62],[0,5,17,7,21,69,10,28,4,58,9,1,2,42,20,49,72,119,106,99,103,95,96,147]),([w38,w7,w25,w62,w64],[0,7,9,1,20,33,56,40,6,71,42,5,128,106,139,105]),([w95,w7,w3,w25,w41,w62],[0,1,7,9,30,40,54,49,72,25,3,5,23,119,128,103,106,184]),([w15,w8,w3,w25,w128,w62],[0,1,54,17,2,7,10,28,18,29,25,14,12,3,40,33,106,110,119]),([w0,w8,w7,w3,w25,w128,w62],[0,1,54,17,18,11,29,2,3,44,40,7,33,207,95,119,96,99,112]),([w0,w8,w261,w25,w40,w62],[2,5,7,6,42,26,1,9,11,12,13,28,10,18,29,20,106,96,103]),([w0,w8,w3,w25,w69,w62],[1,2,7,54,8,56,10,27,23,11,14,3,5,47,28,96,103,210,110]),([w0,w8,w3,w25,w44,w81],[0,1,2,7,54,18,10,27,13,9,17,11,29,43,3,44,5,47,99,96,110]),([w0,w8,w3,w25,w128,w62],[1,2,7,54,17,10,28,18,29,11,25,14,12,3,33,106,110,96]),([w0,w8,w3,w25,w262,w62],[1,2,7,54,17,8,56,10,9,18,11,25,12,4,3,28,110,95,103,97,112]),([w0,w8,w3,w25,w263,w62],[1,2,7,54,8,23,28,10,27,13,18,11,14,4,43,3,96,106,110]),([w8,w7,w3,w25,w141,w62],[0,1,5,6,7,9,40,20,23,15,2,3,29,103,218,148,97,125,112]),([w8,w7,w3,w25,w69,w62],[0,1,54,30,56,40,7,27,23,14,2,3,5,47,28,70,103,210,148,95,128,97,112]),([w8,w7,w3,w25,w44,w62],[0,1,3,40,7,9,13,21,18,17,29,2,44,5,33,157,125,97,112,106,110]),([w8,w7,w3,w25,w128,w62],[0,1,54,40,7,18,28,17,29,25,14,2,3,33,106,103,110,128,207,112])]
noncomputable def s15_G6x55 : List StP :=[([w38,w0,w8,w174,w40,w62],[2,5,17,20,69,7,12,11,4,1,42,48,21,62,28,133,103,95,99,119]),([w193,w0,w8,w3,w25,w40,w62],[0,5,28,6,2,3,9,10,13,18,1,42,11,20,7,26,131,135,158,103]),([w192,w8,w120,w3,w25,w62],[2,37,7,9,18,12,1,54,6,43,10,24,13,39,64,33,197,97,99,102]),([w192,w8,w264,w3,w25,w62],[2,37,7,54,27,18,9,10,1,43,24,13,33,97,99,102]),([w0,w8,w186,w25,w40,w62],[0,7,54,10,17,42,26,1,9,43,27,29,12,28,18,20,33,106,99,95]),([w0,w8,w3,w25,w265,w62],[1,2,5,7,6,10,26,28,18,13,11,14,12,3,29,106,110,99]),([w8,w127,w46,w7,w3,w25],[0,3,23,40,1,54,7,17,29,14,2,5,64,28,33,157,148,160,103,112,115,187]),([w8,w46,w7,w3,w25,w40],[0,40,5,3,7,17,58,14,54,1,2,42,39,20,148,103,217,112]),([w8,w46,w7,w3,w25,w177],[0,3,21,44,40,30,5,7,14,27,56,1,2,39,54,97,148,168,103,112,115,128])]
noncomputable def s15_G6x56 : List StP :=[([w58,w7,w3,w25,w41,w62],[0,1,40,49,28,30,23,29,72,9,3,39,5,7,12,128,112,106,184]),([w38,w15,w8,w25,w62,w176],[2,7,9,20,23,10,5,33,30,12,1,44,40,54,74,140,95,195]),([w38,w15,w8,w25,w62,w177],[2,7,9,5,64,10,20,23,33,30,12,1,3,40,54,134,106,195]),([w38,w193,w0,w8,w3,w25,w62],[0,5,6,28,2,10,20,9,21,1,3,11,7,22,95,96,97,103,110]),([w38,w8,w66,w7,w3,w62],[0,5,6,40,28,20,3,9,23,18,1,2,37,22,58,103,202,128,112,119,125]),([w38,w8,w7,w25,w62,w176],[0,40,7,9,20,23,5,33,30,15,1,2,44,54,74,128,106,95,103]),([w38,w8,w7,w25,w62,w177],[0,40,7,9,5,20,64,23,33,30,15,1,2,3,54,128,106,95,103]),([w102,w7,w3,w25,w41,w62],[0,5,54,40,49,14,1,9,72,23,15,3,36,29,7,112,103,184,97,119]),([w15,w8,w120,w25,w40,w62],[0,2,7,42,54,17,28,1,43,18,9,10,12,29,69,40,5,20,33,95,106,145,103]),([w0,w8,w113,w25,w40,w62],[0,11,5,28,17,42,12,69,1,54,15,74,45,29,7,103,134,96,99,158]),([w0,w8,w7,w120,w25,w40,w62],[0,42,54,1,11,69,17,29,18,2,40,5,20,7,33,148,158,134,99,119,163]),([w0,w8,w264,w25,w40,w62],[2,7,54,17,42,28,1,41,18,12,69,14,25,11,29,20,33,106,96,95]),([w0,w8,w3,w25,w89,w62],[0,1,11,5,7,6,12,58,28,13,10,14,26,15,3,29,106,103,96,97]),([w0,w8,w3,w174,w128,w62],[0,1,2,20,54,17,7,18,10,29,26,11,47,14,56,12,48,28,95,110,207,208]),([w8,w7,w120,w25,w40,w62],[0,42,40,7,54,28,17,1,18,69,9,29,2,5,20,33,106,148,103,95,119]),([w8,w7,w3,w25,w91,w62],[0,1,54,40,7,9,20,30,58,27,29,3,5,55,10,128,103,97,95,131]),([w8,w7,w3,w25,w89,w62],[0,1,5,40,7,58,28,17,54,14,15,3,29,10,106,103,97,110,112]),([w16,w7,w3,w25,w41,w62],[0,5,54,40,49,7,1,28,72,23,15,45,3,29,14,112,106,103,97]),([w46,w7,w3,w25,w41,w62],[0,1,30,49,40,7,23,72,14,3,5,50,28,112,103,128,106,184,110])]
noncomputable def s15_D6 : BTree StP :=(BN (BN (BN (BN (BN (BN (BL s15_G6x0) (BL s15_G6x1)) (BN (BL s15_G6x2) (BL s15_G6x3))) (BN (BN (BL s15_G6x4) (BL s15_G6x5)) (BN (BL s15_G6x6) (BL s15_G6x7)))) (BN (BN (BN (BL s15_G6x8) (BL s15_G6x9)) (BL s15_G6x10)) (BN (BN (BL s15_G6x11) (BL s15_G6x12)) (BN (BL s15_G6x13) (BL s15_G6x14))))) (BN (BN (BN (BN (BL s15_G6x15) (BL s15_G6x16)) (BN (BL s15_G6x17) (BL s15_G6x18))) (BN (BN (BL s15_G6x19) (BL s15_G6x20)) (BN (BL s15_G6x21) (BL s15_G6x22)))) (BN (BN (BL s15_G6x23) (BL s15_G6x24)) (BN (BN (BL s15_G6x25) (BL s15_G6x26)) (BL s15_G6x27))))) (BN (BN (BN (BN (BN (BL s15_G6x28) (BL s15_G6x29)) (BN (BL s15_G6x30) (BL s15_G6x31))) (BN (BN (BL s15_G6x32) (BL s15_G6x33)) (BN (BL s15_G6x34) (BL s15_G6x35)))) (BN (BN (BN (BL s15_G6x36) (BL s15_G6x37)) (BN (BL s15_G6x38) (BL s15_G6x39))) (BN (BN (BL s15_G6x40) (BL s15_G6x41)) (BN (BL s15_G6x42) (BL s15_G6x43))))) (BN (BN (BN (BL s15_G6x44) (BL s15_G6x45)) (BN (BL s15_G6x46) (BN (BL s15_G6x47) (BL s15_G6x48)))) (BN (BN (BN (BL s15_G6x49) (BL s15_G6x50)) (BN (BL s15_G6x51) (BL s15_G6x52))) (BN (BN (BL s15_G6x53) (BL s15_G6x54)) (BN (BL s15_G6x55) (BL s15_G6x56)))))))
set_option maxHeartbeats 0 in theorem s15_C6x0 : K true s15_T s15_t 5 s15_D5 s15_G6x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x1 : K true s15_T s15_t 5 s15_D5 s15_G6x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x2 : K true s15_T s15_t 5 s15_D5 s15_G6x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x3 : K true s15_T s15_t 5 s15_D5 s15_G6x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x4 : K true s15_T s15_t 5 s15_D5 s15_G6x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x5 : K true s15_T s15_t 5 s15_D5 s15_G6x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x6 : K true s15_T s15_t 5 s15_D5 s15_G6x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x7 : K true s15_T s15_t 5 s15_D5 s15_G6x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x8 : K true s15_T s15_t 5 s15_D5 s15_G6x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x9 : K true s15_T s15_t 5 s15_D5 s15_G6x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x10 : K true s15_T s15_t 5 s15_D5 s15_G6x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x11 : K true s15_T s15_t 5 s15_D5 s15_G6x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x12 : K true s15_T s15_t 5 s15_D5 s15_G6x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x13 : K true s15_T s15_t 5 s15_D5 s15_G6x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x14 : K true s15_T s15_t 5 s15_D5 s15_G6x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x15 : K true s15_T s15_t 5 s15_D5 s15_G6x15 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x16 : K true s15_T s15_t 5 s15_D5 s15_G6x16 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x17 : K true s15_T s15_t 5 s15_D5 s15_G6x17 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x18 : K true s15_T s15_t 5 s15_D5 s15_G6x18 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x19 : K true s15_T s15_t 5 s15_D5 s15_G6x19 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x20 : K true s15_T s15_t 5 s15_D5 s15_G6x20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x21 : K true s15_T s15_t 5 s15_D5 s15_G6x21 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x22 : K true s15_T s15_t 5 s15_D5 s15_G6x22 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x23 : K true s15_T s15_t 5 s15_D5 s15_G6x23 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x24 : K true s15_T s15_t 5 s15_D5 s15_G6x24 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x25 : K true s15_T s15_t 5 s15_D5 s15_G6x25 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x26 : K true s15_T s15_t 5 s15_D5 s15_G6x26 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x27 : K true s15_T s15_t 5 s15_D5 s15_G6x27 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x28 : K true s15_T s15_t 5 s15_D5 s15_G6x28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x29 : K true s15_T s15_t 5 s15_D5 s15_G6x29 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x30 : K true s15_T s15_t 5 s15_D5 s15_G6x30 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x31 : K true s15_T s15_t 5 s15_D5 s15_G6x31 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x32 : K true s15_T s15_t 5 s15_D5 s15_G6x32 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x33 : K true s15_T s15_t 5 s15_D5 s15_G6x33 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x34 : K true s15_T s15_t 5 s15_D5 s15_G6x34 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x35 : K true s15_T s15_t 5 s15_D5 s15_G6x35 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x36 : K true s15_T s15_t 5 s15_D5 s15_G6x36 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x37 : K true s15_T s15_t 5 s15_D5 s15_G6x37 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x38 : K true s15_T s15_t 5 s15_D5 s15_G6x38 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x39 : K true s15_T s15_t 5 s15_D5 s15_G6x39 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x40 : K true s15_T s15_t 5 s15_D5 s15_G6x40 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x41 : K true s15_T s15_t 5 s15_D5 s15_G6x41 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x42 : K true s15_T s15_t 5 s15_D5 s15_G6x42 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x43 : K true s15_T s15_t 5 s15_D5 s15_G6x43 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x44 : K true s15_T s15_t 5 s15_D5 s15_G6x44 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x45 : K true s15_T s15_t 5 s15_D5 s15_G6x45 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x46 : K true s15_T s15_t 5 s15_D5 s15_G6x46 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x47 : K true s15_T s15_t 5 s15_D5 s15_G6x47 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x48 : K true s15_T s15_t 5 s15_D5 s15_G6x48 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x49 : K true s15_T s15_t 5 s15_D5 s15_G6x49 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x50 : K true s15_T s15_t 5 s15_D5 s15_G6x50 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x51 : K true s15_T s15_t 5 s15_D5 s15_G6x51 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x52 : K true s15_T s15_t 5 s15_D5 s15_G6x52 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x53 : K true s15_T s15_t 5 s15_D5 s15_G6x53 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x54 : K true s15_T s15_t 5 s15_D5 s15_G6x54 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x55 : K true s15_T s15_t 5 s15_D5 s15_G6x55 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C6x56 : K true s15_T s15_t 5 s15_D5 s15_G6x56 = true := by decide +kernel
theorem s15_I6 : LevelNT true s15_T 6 s15_D6 := (LN (LN (LN (LN (LN (LN (LL s15_B s15_W s15_I5 s15_C6x0) (LL s15_B s15_W s15_I5 s15_C6x1)) (LN (LL s15_B s15_W s15_I5 s15_C6x2) (LL s15_B s15_W s15_I5 s15_C6x3))) (LN (LN (LL s15_B s15_W s15_I5 s15_C6x4) (LL s15_B s15_W s15_I5 s15_C6x5)) (LN (LL s15_B s15_W s15_I5 s15_C6x6) (LL s15_B s15_W s15_I5 s15_C6x7)))) (LN (LN (LN (LL s15_B s15_W s15_I5 s15_C6x8) (LL s15_B s15_W s15_I5 s15_C6x9)) (LL s15_B s15_W s15_I5 s15_C6x10)) (LN (LN (LL s15_B s15_W s15_I5 s15_C6x11) (LL s15_B s15_W s15_I5 s15_C6x12)) (LN (LL s15_B s15_W s15_I5 s15_C6x13) (LL s15_B s15_W s15_I5 s15_C6x14))))) (LN (LN (LN (LN (LL s15_B s15_W s15_I5 s15_C6x15) (LL s15_B s15_W s15_I5 s15_C6x16)) (LN (LL s15_B s15_W s15_I5 s15_C6x17) (LL s15_B s15_W s15_I5 s15_C6x18))) (LN (LN (LL s15_B s15_W s15_I5 s15_C6x19) (LL s15_B s15_W s15_I5 s15_C6x20)) (LN (LL s15_B s15_W s15_I5 s15_C6x21) (LL s15_B s15_W s15_I5 s15_C6x22)))) (LN (LN (LL s15_B s15_W s15_I5 s15_C6x23) (LL s15_B s15_W s15_I5 s15_C6x24)) (LN (LN (LL s15_B s15_W s15_I5 s15_C6x25) (LL s15_B s15_W s15_I5 s15_C6x26)) (LL s15_B s15_W s15_I5 s15_C6x27))))) (LN (LN (LN (LN (LN (LL s15_B s15_W s15_I5 s15_C6x28) (LL s15_B s15_W s15_I5 s15_C6x29)) (LN (LL s15_B s15_W s15_I5 s15_C6x30) (LL s15_B s15_W s15_I5 s15_C6x31))) (LN (LN (LL s15_B s15_W s15_I5 s15_C6x32) (LL s15_B s15_W s15_I5 s15_C6x33)) (LN (LL s15_B s15_W s15_I5 s15_C6x34) (LL s15_B s15_W s15_I5 s15_C6x35)))) (LN (LN (LN (LL s15_B s15_W s15_I5 s15_C6x36) (LL s15_B s15_W s15_I5 s15_C6x37)) (LN (LL s15_B s15_W s15_I5 s15_C6x38) (LL s15_B s15_W s15_I5 s15_C6x39))) (LN (LN (LL s15_B s15_W s15_I5 s15_C6x40) (LL s15_B s15_W s15_I5 s15_C6x41)) (LN (LL s15_B s15_W s15_I5 s15_C6x42) (LL s15_B s15_W s15_I5 s15_C6x43))))) (LN (LN (LN (LL s15_B s15_W s15_I5 s15_C6x44) (LL s15_B s15_W s15_I5 s15_C6x45)) (LN (LL s15_B s15_W s15_I5 s15_C6x46) (LN (LL s15_B s15_W s15_I5 s15_C6x47) (LL s15_B s15_W s15_I5 s15_C6x48)))) (LN (LN (LN (LL s15_B s15_W s15_I5 s15_C6x49) (LL s15_B s15_W s15_I5 s15_C6x50)) (LN (LL s15_B s15_W s15_I5 s15_C6x51) (LL s15_B s15_W s15_I5 s15_C6x52))) (LN (LN (LL s15_B s15_W s15_I5 s15_C6x53) (LL s15_B s15_W s15_I5 s15_C6x54)) (LN (LL s15_B s15_W s15_I5 s15_C6x55) (LL s15_B s15_W s15_I5 s15_C6x56)))))))
noncomputable def s15_G7x0 : List StP :=[([w266,w38,w0,w8,w25,w62],[0,2,7,16,10,9,17,20,33,23,30,11,12,1,5,18,52,106,99,95,105]),([w152,w38,w0,w8,w25,w62],[0,2,7,20,33,16,10,17,9,23,14,30,11,12,1,3,5,22,52,106,99,95,101]),([w38,w11,w0,w8,w25,w62],[0,2,5,27,29,20,7,10,23,28,8,11,12,1,3,36,14,60,106,103,99,93]),([w38,w267,w0,w8,w25,w62],[0,2,1,20,23,12,7,30,5,38,29,11,10,42,39,6,28,103,95,96,99,105,141,139]),([w38,w0,w8,w19,w25,w62],[2,5,6,20,23,14,10,9,29,8,11,12,1,3,7,103,95,96,106,139]),([w8,w66,w7,w3,w25,w62],[0,1,5,6,40,3,30,28,9,18,2,48,20,7,103,119,128,97,106,93,94,125])]
noncomputable def s15_G7x1 : List StP :=[([w152,w0,w8,w120,w25,w62],[2,3,7,4,43,9,1,33,6,13,30,29,11,18,10,14,44,16,106,99,93]),([w61,w0,w8,w3,w25,w62],[0,1,11,5,6,7,10,8,3,14,18,37,20,28,103,136,96,95,97,137]),([w61,w8,w7,w3,w25,w62],[0,1,5,6,30,40,3,7,14,18,37,20,10,28,103,136,97,106,93,125]),([w57,w36,w0,w8,w3,w25,w62],[0,7,1,5,2,21,28,12,4,25,27,29,11,58,14,3,54,16,32,10,33,99,151,111,152,103,153]),([w0,w8,w3,w25,w268,w62],[1,2,5,6,7,10,23,30,18,29,11,14,12,3,28,67,102,103,96,112,115,100])]
noncomputable def s15_G7x2 : List StP :=[([w38,w0,w8,w3,w25,w62,w176],[0,2,7,9,10,5,20,23,11,12,54,22,33,18,106,99,95,96,98]),([w4,w0,w8,w3,w25,w47,w62],[0,5,7,6,3,10,30,9,12,13,28,8,18,20,31,41,95,131,119,96,97,98])]
noncomputable def s15_G7x3 : List StP :=[([w242,w15,w8,w3,w25,w62],[0,1,2,7,9,10,5,23,17,18,33,12,30,56,3,19,40,54,119,102,95,129]),([w242,w8,w7,w3,w25,w62],[0,1,40,7,9,5,56,30,17,18,23,2,3,19,54,103,97,106,94,125]),([w57,w235,w0,w8,w3,w25,w62],[0,2,1,5,20,28,27,10,4,9,12,11,26,29,3,37,7,54,16,33,99,134,150,154,153]),([w15,w8,w39,w3,w25,w62],[5,6,2,7,1,20,23,14,41,12,25,28,33,30,42,3,40,95,119,97,110,104]),([w11,w0,w8,w25,w40,w62],[2,5,27,3,7,26,12,29,28,8,11,10,13,18,1,20,14,103,134,96,106,158]),([w267,w0,w8,w25,w40,w62],[0,2,1,42,5,7,12,30,18,26,38,29,11,10,13,39,20,6,28,103,96,119,121]),([w269,w8,w3,w25,w62,w81],[0,1,2,8,7,56,54,10,27,9,18,12,23,3,47,17,97,99,102,95,134,100]),([w0,w8,w204,w3,w25,w62],[0,1,5,6,7,21,56,8,9,10,58,41,2,119,112,97]),([w0,w8,w202,w25,w62],[0,1,2,5,6,20,7,23,8,9,10,11,18,12,95,97,101,103,106]),([w0,w8,w203,w25,w62],[0,1,2,42,4,5,7,17,8,28,12,11,16,10,96,103,97,98,101,102]),([w8,w7,w39,w3,w25,w62],[0,5,40,7,1,20,27,30,9,23,14,54,2,42,3,103,106,104,97,128])]
noncomputable def s15_G7x4 : List StP :=[([w266,w0,w8,w3,w25,w62],[2,7,20,6,33,10,25,18,9,30,11,21,13,12,1,3,5,97,95,99,93,100]),([w152,w15,w8,w3,w25,w62],[0,3,23,7,2,12,9,6,33,13,14,30,20,10,1,40,5,16,95,97,119]),([w152,w0,w8,w3,w25,w62],[2,3,4,7,12,9,6,33,13,14,30,11,10,1,5,16,106,99,95]),([w152,w8,w7,w3,w25,w62],[0,3,23,40,7,6,33,9,13,14,30,15,1,2,5,16,97,106,126,95,103,94,128]),([w242,w57,w0,w8,w3,w25,w62],[0,2,7,1,28,23,12,18,5,10,29,11,14,4,3,19,25,13,33,52,97,96,102,99]),([w227,w0,w8,w3,w25,w62],[2,3,4,7,33,9,12,13,17,30,11,10,1,5,52,99,96,97,98]),([w38,w0,w270,w8,w25,w62],[2,5,6,20,23,10,9,29,8,11,12,1,45,7,26,103,95,106,139]),([w35,w15,w8,w3,w25,w62],[5,6,2,7,9,10,1,3,33,58,12,30,18,40,20,22,133,119,134,97,110,121]),([w35,w8,w7,w3,w25,w62],[0,5,6,7,9,40,1,3,30,58,18,2,20,22,103,119,125,122,97,128]),([w57,w15,w8,w3,w25,w62],[0,3,56,2,7,12,28,1,5,27,29,21,10,14,40,54,16,33,134,97,111,110,119]),([w57,w8,w7,w3,w25,w62],[0,3,23,40,7,1,5,28,27,29,14,2,54,16,33,125,97,110,111,153,103,106]),([w0,w8,w271,w3,w25,w62],[2,3,4,7,54,27,10,33,14,28,30,11,13,12,1,99,106,95]),([w0,w8,w272,w25,w62],[1,2,42,4,5,14,17,8,28,12,11,54,10,96,103,101,100,99,98,121]),([w8,w46,w7,w3,w25],[0,1,3,23,30,40,5,6,7,14,2,39,167,100,103])]
noncomputable def s15_G7x5 : List StP :=[([w211,w0,w8,w3,w25,w62],[0,3,4,7,10,6,33,13,14,43,28,30,27,1,2,5,95,99,97]),([w38,w15,w8,w25,w62],[0,5,6,1,20,23,2,7,9,10,33,12,30,42,40,95,119,104,105,121]),([w38,w0,w8,w3,w25,w62,w81],[0,2,7,54,10,9,27,56,23,11,12,1,5,20,61,18,99,95,103,119,133,98,96,101]),([w38,w0,w8,w25,w62],[0,2,5,6,7,9,10,1,20,23,8,11,12,42,95,99,104,98,103]),([w38,w8,w7,w25,w62],[0,5,6,7,9,40,1,20,30,23,2,42,104,103,106,105,122]),([w208,w0,w8,w25,w62],[0,1,2,3,4,5,6,7,8,9,10,11,12,95,99,96,101,103]),([w197,w0,w8,w25,w62],[0,1,2,5,6,20,7,23,8,9,10,11,26,12,95,99,112,101,106,100,105]),([w0,w8,w273,w3,w25,w62],[3,7,54,33,27,56,2,30,14,28,11,21,41,13,10,96,112,106]),([w0,w8,w213,w3,w25,w62],[0,1,3,4,5,6,7,8,9,10,2,119,112,96]),([w0,w8,w149,w3,w25,w62],[0,1,3,4,5,6,7,8,12,28,14,2,112,96,97,98,99,111]),([w0,w8,w3,w25,w231,w62],[0,2,29,5,6,7,3,28,12,8,11,10,14,58,18,1,20,134,103,106,112,98])]
noncomputable def s15_G7x6 : List StP :=[([w21,w0,w8,w3,w25,w62],[0,3,4,29,5,6,14,30,10,12,9,2,7,95,115,96,103,93,98,100]),([w172,w0,w8,w3,w25,w62],[0,1,5,6,20,7,58,2,33,12,14,56,30,11,28,133,115,93,100]),([w193,w0,w8,w3,w25,w62],[0,1,3,5,6,28,56,2,33,10,21,30,9,11,7,110,115,99,93,100]),([w0,w8,w17,w3,w25,w62],[0,3,29,5,6,7,30,56,2,28,21,41,43,11,14,134,106,103,93,100]),([w0,w8,w173,w3,w25,w62],[0,1,5,6,20,28,58,8,10,41,56,9,2,7,119,112,99,120,100]),([w0,w8,w219,w3,w25,w62],[0,1,3,4,5,6,7,8,12,14,43,2,28,102,115,96,103,112,93,100]),([w0,w8,w29,w25,w62],[1,2,42,4,5,6,7,8,28,12,11,31,122,96,103,101,113])]
noncomputable def s15_G7x7 : List StP :=[([w152,w0,w8,w7,w3,w25,w62],[0,3,4,11,6,33,13,15,30,1,2,40,5,7,16,102,106,126,96,99,103,113]),([w57,w0,w8,w7,w3,w25,w62],[0,3,4,1,5,11,27,29,2,40,7,54,16,33,110,134,153,113,111,99,103]),([w274,w0,w8,w25,w40,w62],[2,5,6,42,26,12,28,29,8,11,10,13,18,1,36,20,7,103,134,96,158,165]),([w0,w8,w120,w3,w25,w128,w62],[2,7,1,54,17,9,18,10,43,28,11,29,3,44,25,106,110,99,96]),([w0,w8,w120,w3,w25,w62,w81],[0,2,7,1,56,9,43,18,54,10,6,11,29,23,3,25,64,13,33,97,110,99,96]),([w0,w8,w264,w3,w25,w62,w81],[0,2,7,1,54,56,27,9,41,18,12,11,29,23,20,47,13,33,97,99,102,96,95])]
noncomputable def s15_G7x8 : List StP :=[([w38,w218,w0,w8,w3,w25,w62],[0,7,9,2,6,20,10,56,34,21,11,17,1,3,35,5,22,12,96,106,97,103,98,138,112]),([w95,w4,w0,w8,w3,w25,w62],[0,7,9,10,30,3,54,24,12,25,6,8,1,2,19,5,31,56,96,119,95,108,102,103,97,99,112,131,98]),([w95,w0,w8,w3,w62,w81],[1,8,2,7,12,9,3,24,54,27,56,23,11,18,19,47,97,96,93]),([w0,w8,w3,w25,w275,w62],[1,2,3,4,7,8,5,9,10,11,13,54,12,71,119,110,96,93,100,101]),([w0,w8,w3,w25,w40,w62,w64],[0,7,3,6,12,28,26,59,43,14,27,18,1,2,42,5,20,51,99,96,122,175,158,103]),([w0,w8,w25,w40,w62,w236],[0,2,1,42,8,69,5,28,12,38,11,10,13,9,74,20,7,50,6,103,96,99,174,158,121])]
noncomputable def s15_G7x9 : List StP :=[([w152,w0,w8,w3,w25,w174,w62],[0,2,20,7,10,6,33,26,13,30,14,17,11,12,4,1,3,48,5,16,28,99,95,126,127,96,112]),([w38,w57,w0,w8,w25,w62],[0,2,7,5,53,20,23,12,28,1,29,11,10,9,42,54,33,99,95,98,106,96,103]),([w38,w0,w8,w25,w174,w62],[0,2,5,6,1,8,10,7,20,17,4,11,12,21,62,26,28,103,133,95,99,119,139]),([w57,w0,w8,w3,w25,w174,w62],[0,2,1,5,20,7,10,27,4,29,12,11,26,14,3,48,54,16,28,33,110,153,134,133,150,155]),([w0,w8,w101,w3,w25,w62],[0,5,20,7,10,58,6,1,14,41,25,28,33,12,56,30,119,95,96,97])]
noncomputable def s15_G7x10 : List StP :=[([w169,w0,w8,w3,w25,w62],[0,1,7,21,10,56,9,43,5,8,26,13,54,119,102,98,95]),([w38,w0,w8,w25,w41,w62],[0,5,6,7,9,1,8,10,21,4,2,20,49,58,119,99,103,133,106,98]),([w38,w0,w8,w25,w62,w236],[0,2,1,20,8,21,5,28,12,38,11,10,56,9,42,7,50,6,103,99,95,142,139,105]),([w218,w0,w3,w25,w62,w64],[1,3,56,7,9,33,2,6,12,10,34,11,17,43,35,51,97,96,99,93]),([w0,w229,w8,w25,w62],[0,1,2,5,6,20,7,58,8,9,10,11,56,12,104,95,99,101,103]),([w0,w8,w3,w37,w25,w62],[0,1,5,6,20,7,58,8,41,14,28,56,2,119,112,106]),([w0,w8,w3,w25,w200,w62],[0,2,7,54,33,17,9,3,12,26,30,11,25,10,1,20,96,99,95,97,98])]
noncomputable def s15_G7x11 : List StP :=[([w152,w0,w8,w3,w25,w41,w62],[0,7,21,10,6,33,13,9,26,30,41,14,23,1,2,3,5,49,16,97,106,99,112,95,119,126,113]),([w38,w0,w8,w25,w50,w62],[0,2,7,20,23,12,28,5,1,29,11,10,9,42,54,33,52,95,99,96,106,103,98,144]),([w57,w0,w8,w3,w25,w41,w62],[0,7,1,5,21,10,28,27,4,29,58,41,14,2,3,49,54,16,33,147,111,99,110,112,119,156,153,106]),([w15,w8,w25,w40,w62],[0,5,6,1,42,2,7,28,30,12,10,29,58,13,18,40,20,119,121,122,134,104]),([w0,w8,w7,w25,w40,w62],[0,5,1,42,8,26,6,11,13,18,2,40,20,7,103,122,121,134,96,99]),([w0,w8,w25,w224,w62],[0,1,2,3,5,7,24,64,8,9,10,11,13,12,74,96,103,101,110,99,98]),([w0,w8,w25,w40,w62],[2,5,7,28,6,1,8,42,69,12,11,10,13,74,20,96,103,122,98,99,101]),([w8,w7,w25,w40,w62],[0,5,1,42,30,40,7,28,6,69,13,74,2,20,122,103,125,104,121])]
noncomputable def s15_G7x12 : List StP :=[([w276,w0,w8,w3,w25,w62],[2,3,4,7,33,13,12,9,14,30,11,41,54,1,5,16,106,99,96,94]),([w0,w8,w3,w25,w40,w62,w81],[0,2,7,54,12,28,18,27,14,11,10,1,3,5,47,56,74,99,96,103,119,133,134]),([w0,w8,w25,w174,w40,w62],[0,2,5,17,1,8,7,10,69,12,11,54,42,48,20,28,103,133,165,158,99,134]),([w8,w3,w25,w277,w62],[0,1,2,3,4,5,7,17,8,9,10,11,50,12,96,103,101,100,99,112,115])]
noncomputable def s15_G7x13 : List StP :=[([w152,w0,w8,w25,w40,w62],[0,2,7,3,16,17,12,28,33,18,26,14,30,11,10,1,5,20,99,96,95,106]),([w227,w0,w8,w25,w40,w62],[0,2,7,28,42,12,13,18,33,26,17,30,11,10,1,5,56,52,99,96,134,135]),([w15,w8,w3,w245,w25,w62],[0,1,2,7,3,5,17,9,21,10,33,20,12,30,40,54,47,56,119,110,95,134,93,94]),([w192,w8,w3,w25,w62],[0,1,2,39,6,37,7,10,9,18,30,24,12,97,103,100,112,99]),([w0,w8,w216,w3,w25,w62],[0,1,2,3,4,7,8,5,28,12,11,10,14,25,54,96,110,111,99]),([w0,w8,w3,w25,w50,w62],[0,1,2,3,4,7,5,12,28,29,11,10,14,54,33,52,96,110,99,106,112,98,101]),([w0,w8,w3,w25,w60,w62],[0,1,2,5,6,7,9,10,56,23,11,29,12,3,33,96,99,134,98,112,171,101]),([w8,w7,w3,w245,w25,w62],[0,1,40,7,3,5,21,30,9,17,2,54,47,56,103,119,148,108,97,106,100,128,125])]
noncomputable def s15_G7x14 : List StP :=[([w38,w0,w8,w7,w25,w62],[0,5,6,1,20,8,23,11,2,42,40,7,103,106,104,105,95,99,101]),([w0,w8,w3,w25,w214,w62],[0,1,3,4,5,6,7,8,9,2,119,112,96,93,100]),([w0,w8,w25,w41,w40,w62],[0,5,7,6,1,8,28,10,69,58,13,2,42,21,72,119,99,103,133,96,147]),([w0,w7,w3,w25,w41,w62],[0,1,5,6,10,8,49,11,58,41,23,3,40,7,73,103,113,93,95,99,102]),([w0,w3,w25,w214,w62],[0,1,2,3,4,5,51,7,8,9,10,11,12,96,103,113,101,119]),([w7,w3,w25,w41,w62],[0,1,5,7,9,54,30,49,40,72,23,3,103,112,119,93,94])]
noncomputable def s15_G7x15 : List StP :=[([w278,w38,w0,w8,w25,w62],[0,2,5,6,10,7,20,23,29,28,8,11,12,1,36,26,9,106,103,99]),([w279,w0,w8,w3,w25,w62],[1,2,5,6,7,9,8,3,12,21,11,10,20,103,110,97,112]),([w57,w4,w0,w8,w25,w62],[0,3,4,7,5,53,10,28,12,1,30,29,14,8,46,54,33,97,150,96,95,98,111,131]),([w4,w0,w8,w3,w25,w62,w195],[0,3,7,24,9,5,10,30,12,25,56,8,54,31,33,43,95,131,111,119]),([w0,w8,w46,w3,w25],[0,1,2,3,4,5,6,7,8,10,11,14,166,96,167,103,100]),([w0,w8,w3,w20,w25,w62,w81],[0,7,2,30,54,56,27,9,23,41,11,18,8,43,1,46,3,5,10,47,97,96,103,106,112,113,102])]
noncomputable def s15_G7x16 : List StP :=[([w58,w0,w8,w3,w25],[0,1,3,24,39,35,5,6,8,11,29,28,12,123,99,100,124]),([w58,w8,w7,w3,w25],[0,1,3,21,40,29,5,6,39,30,28,35,7,123,100,97,103,124]),([w38,w95,w0,w8,w3,w25,w62],[0,2,7,9,12,54,20,27,21,11,10,1,3,5,22,56,96,99,103,119,133,95,98,101]),([w38,w0,w8,w3,w25,w62,w64],[0,7,9,12,6,20,23,43,34,17,1,2,3,5,51,22,106,99,143,139,103,98]),([w280,w0,w8,w3,w25,w62],[2,29,5,6,7,9,10,21,8,11,12,23,1,3,95,103,115,112,98,101]),([w4,w0,w8,w3,w25,w62,w81],[0,7,54,56,10,30,9,18,27,12,25,23,8,1,2,3,5,47,31,97,95,96,103,112,102,106,119,131,98])]
noncomputable def s15_G7x17 : List StP :=[([w0,w281,w8,w3,w25,w62],[2,3,4,7,54,27,10,33,14,28,11,13,12,15,1,97,95,96]),([w0,w8,w120,w3,w25,w62,w64],[0,3,7,4,9,12,1,6,43,59,18,29,2,54,51,27,33,64,157,99,102,111]),([w0,w8,w186,w3,w25,w62,w64],[0,3,7,4,9,12,6,1,34,43,58,29,17,54,10,51,33,157,99,102,96])]
noncomputable def s15_G7x18 : List StP :=[([w38,w0,w8,w3,w25,w174,w62],[0,2,5,6,10,7,20,14,17,4,11,12,1,21,22,26,28,62,95,103,133,99,119,139,110]),([w38,w0,w8,w25,w62,w64],[0,7,9,1,20,23,8,12,6,59,43,2,42,5,51,99,106,104,143,103,139]),([w57,w0,w8,w3,w25,w62,w64],[0,3,4,7,1,28,12,27,43,29,14,34,2,5,6,53,33,63,157,99,102,106]),([w0,w8,w120,w3,w25,w41,w62],[0,7,9,10,21,1,54,17,26,13,41,29,23,2,3,44,5,49,33,106,99,110,112,119,170,160,96,111]),([w0,w8,w3,w25,w174,w62,w81],[0,1,2,8,7,54,10,56,27,11,14,12,4,5,20,47,28,23,70,133,103,99,95,112,115,134])]
noncomputable def s15_G7x19 : List StP :=[([w38,w0,w8,w3,w25,w50,w62],[0,2,7,5,20,12,9,23,28,11,10,1,3,54,22,106,96,95,99,98]),([w38,w0,w8,w3,w25,w41,w62],[0,5,6,7,9,10,21,41,4,1,2,20,49,60,58,106,119,99,103,113,133,96,98]),([w218,w0,w8,w39,w3,w25,w62],[7,1,20,2,6,9,34,33,23,41,14,56,11,10,17,30,42,3,35,5,12,106,96,99,161,97,103,112,104]),([w192,w8,w3,w25,w62,w81],[0,1,2,10,30,7,54,56,27,9,18,12,23,39,37,47,97,99,102,93]),([w0,w8,w120,w3,w25,w174,w62],[0,2,1,54,20,7,17,10,29,43,26,11,14,56,3,44,48,5,28,33,95,160,110,133,163,169]),([w0,w8,w3,w25,w41,w62,w81],[0,1,7,8,54,10,9,23,27,41,4,2,5,21,66,56,73,119,97,112,103,113,96,102,106,147])]
noncomputable def s15_G7x20 : List StP :=[([w95,w0,w8,w3,w25,w174,w62],[1,2,8,7,54,20,10,27,12,26,11,14,3,48,5,55,28,56,99,110,103,133]),([w0,w8,w3,w25,w62,w240],[0,1,7,8,21,54,10,56,27,9,43,58,17,2,3,5,112,99,95,96,93,100]),([w0,w7,w3,w25,w62,w64],[0,1,3,56,33,11,6,12,34,71,43,40,5,7,51,102,112,93,128,95]),([w7,w3,w25,w62,w64],[0,1,3,56,7,9,33,40,6,27,71,5,128,112,93,94])]
noncomputable def s15_G7x21 : List StP :=[([w4,w0,w8,w258,w3,w25,w62],[0,5,6,7,9,10,30,3,12,8,18,1,2,20,31,95,131,122,96,97]),([w0,w8,w3,w25,w282,w62],[0,1,2,3,4,7,8,17,12,11,10,14,5,28,68,133,96,115,100,112,94]),([w0,w8,w3,w25,w174,w40,w62],[0,2,5,17,7,10,26,12,14,11,54,1,3,48,20,28,69,103,134,133,165,99,158,110]),([w0,w8,w3,w25,w41,w62,w177],[0,7,9,10,21,5,33,27,26,30,41,23,1,2,3,44,49,54,97,99,147,112,95,119,168,113]),([w0,w8,w25,w40,w62,w81],[0,2,7,1,8,54,28,12,74,6,11,10,42,5,47,56,99,96,103,133,119,121])]
noncomputable def s15_G7x22 : List StP :=[([w242,w95,w0,w8,w3,w62],[0,1,2,7,9,8,12,3,24,19,23,18,11,10,4,55,5,54,97,96]),([w38,w0,w8,w40,w62],[0,2,5,17,7,12,42,20,23,26,28,11,9,18,1,95,96,106,98,101]),([w95,w0,w8,w3,w25,w41,w62],[0,1,7,8,9,10,54,21,27,26,41,2,3,5,49,23,119,99,103,96,133,106,147]),([w4,w7,w3,w25,w62],[0,3,56,5,7,9,54,40,57,1,112,95,125,93,94]),([w0,w8,w3,w25,w174,w62,w177],[0,2,5,33,20,7,10,27,26,30,14,11,56,12,1,3,44,48,54,28,99,134,168,172,96,112,133]),([w0,w8,w3,w25,w41,w40,w62],[0,5,7,6,10,28,58,14,41,13,26,1,2,3,21,69,72,119,147,99,103,113,133,96]),([w0,w8,w25,w44,w40,w62],[0,2,7,42,13,28,1,43,74,69,17,9,11,12,29,10,44,5,20,33,96,99,134,173,103])]
noncomputable def s15_G7x23 : List StP :=[([w283,w0,w8,w3,w25,w62],[0,2,7,9,1,3,4,54,27,43,10,11,29,13,5,33,18,106,110,96]),([w38,w0,w8,w120,w25,w62],[0,2,7,9,1,20,54,17,23,43,10,11,29,42,44,5,33,61,106,95,99,98,101]),([w95,w15,w8,w3,w25,w62],[0,1,2,7,9,12,3,33,54,21,27,20,10,30,19,40,5,56,110,119,108,95,97,134,145]),([w95,w0,w8,w3,w25,w62],[1,2,7,9,8,3,12,54,24,27,11,10,19,5,56,99,110,96,108]),([w95,w8,w7,w3,w25,w62],[0,1,30,40,7,9,3,54,21,27,2,19,5,56,97,103,108,148,128,106,125,110]),([w11,w0,w8,w3,w25,w62,w81],[0,2,29,7,54,10,56,27,18,8,28,11,12,23,1,3,36,5,14,47,103,102,134,106,97,112]),([w235,w0,w8,w120,w3,w25,w62],[0,2,1,54,20,28,10,6,9,43,26,11,13,29,56,3,44,5,37,7,33,95,99,163,164,96,160]),([w0,w8,w202,w3,w25,w62],[0,2,5,6,20,7,9,18,10,11,21,12,1,106,95,99,96,101])]
noncomputable def s15_G7x24 : List StP :=[([w58,w0,w8,w3,w25,w62],[0,1,3,11,28,12,24,8,29,23,9,39,5,7,99,97,102,95,96,94,124]),([w58,w8,w7,w3,w25,w62],[0,1,3,21,40,30,28,29,23,9,39,5,7,12,97,100,103,123,106,93,125]),([w38,w267,w0,w8,w3,w25,w62],[0,2,5,7,20,12,38,23,14,11,10,1,3,39,6,22,28,95,96,103,102,141,112,98]),([w102,w8,w7,w3,w25,w62],[0,3,23,5,6,40,1,14,9,15,2,36,29,7,125,103,149,100,97,93,148]),([w284,w0,w8,w120,w3,w25,w62],[0,2,7,9,1,54,17,18,10,43,11,29,3,44,5,33,106,110,99,96]),([w36,w0,w8,w120,w3,w25,w62],[0,7,9,2,21,1,54,17,43,26,11,12,29,23,3,44,5,32,10,33,106,99,159,96,103,160]),([w82,w0,w8,w25,w40,w62],[0,5,7,6,28,42,26,12,30,13,8,18,1,2,21,57,96,119,158,134,122,98,99,103,131]),([w0,w8,w3,w25,w47,w62],[0,5,7,10,30,6,3,28,12,13,14,41,8,18,1,20,112,119,95,122,131,96,97])]
noncomputable def s15_G7x25 : List StP :=[([w38,w95,w0,w8,w25,w62],[0,2,7,9,1,8,12,54,20,21,6,11,10,42,5,56,99,103,133,119,95,96,98,101]),([w0,w8,w285,w3,w25,w62],[1,2,3,4,7,8,9,12,54,11,10,25,5,99,110,96,108]),([w0,w8,w186,w3,w25,w62],[0,3,7,54,10,27,4,9,43,1,58,29,13,33,106,95,99,96])]
noncomputable def s15_G7x26 : List StP :=[([w242,w0,w8,w120,w3,w25,w62],[0,2,7,9,1,56,10,13,18,43,17,11,29,23,3,44,5,54,33,97,96,102,99,95]),([w15,w8,w120,w3,w25,w62],[0,3,2,7,9,23,1,54,17,43,10,18,29,20,44,40,5,33,106,110,119]),([w0,w8,w7,w120,w3,w25,w62],[0,3,4,1,54,11,17,29,18,2,44,40,5,7,33,95,160,110,106,113,99,103,115]),([w0,w8,w120,w3,w25,w62],[0,2,3,7,9,4,1,54,17,43,10,18,11,29,44,5,33,106,110,96,99]),([w0,w8,w264,w3,w25,w62],[0,2,20,7,54,27,18,9,1,41,12,11,29,21,13,33,106,99,95,96]),([w0,w8,w3,w286,w25,w62],[0,1,2,3,4,7,8,9,6,43,10,11,17,5,95,96,115,112,99,100]),([w8,w7,w120,w3,w25,w62],[0,3,23,40,7,9,1,54,17,18,29,2,44,5,33,106,97,110,160,111,103])]
noncomputable def s15_G7x27 : List StP :=[([w38,w15,w8,w3,w25,w62],[0,5,6,2,7,9,10,20,23,12,1,3,40,22,95,106,119,97,110,134]),([w38,w0,w8,w3,w25,w62],[2,5,6,7,9,10,20,23,11,12,1,3,22,106,95,99,98,96]),([w38,w8,w7,w3,w25,w62],[0,5,6,7,9,40,20,23,1,2,3,22,106,103,104,95,97,122]),([w208,w0,w8,w3,w25,w62],[2,3,4,5,6,7,9,10,11,12,1,106,96,95]),([w95,w11,w0,w8,w3,w25,w62],[0,2,3,54,29,7,12,24,27,28,8,11,10,1,19,36,5,14,56,103,96,146,99,110,112]),([w171,w0,w8,w3,w25,w62],[0,2,5,6,7,33,9,10,20,21,30,11,12,1,3,99,134,98,97,112,101]),([w251,w0,w8,w3,w25,w62],[0,1,2,3,4,7,8,9,12,25,27,11,10,5,99,110,96]),([w197,w0,w8,w3,w25,w62],[0,2,5,6,20,7,9,10,26,23,11,12,1,106,95,99,96,101]),([w0,w243,w8,w3,w25,w62],[0,1,2,3,4,7,8,27,28,12,11,10,14,5,134,96,103,106,112,100]),([w0,w8,w16,w3,w25,w62],[0,3,11,5,6,7,10,4,1,58,28,12,15,45,29,14,106,95,103,96,97,94]),([w0,w8,w46,w3,w25,w62],[0,1,2,3,4,7,8,10,11,14,5,50,51,28,12,110,96,167,103,166,100]),([w0,w8,w3,w287,w25,w62],[0,1,2,3,4,7,8,9,54,43,10,11,13,5,106,110,96,99]),([w0,w8,w3,w25,w161,w62],[0,1,2,7,54,17,10,33,56,9,18,11,25,30,3,97,96,110,112,95,99,93,100])]
noncomputable def s15_G7x28 : List StP :=[([w283,w38,w0,w8,w25,w62],[0,2,7,9,54,17,10,1,20,23,43,11,29,42,44,5,33,106,95,99,96]),([w38,w0,w8,w3,w25,w62,w236],[0,2,5,28,20,12,38,21,9,11,10,56,1,3,7,50,6,22,95,99,142,139,103,110,98]),([w4,w0,w8,w25,w40,w62],[0,5,7,6,3,10,26,30,9,12,13,28,8,18,1,2,20,119,96,95,122,134,99,103,158,131,98]),([w218,w0,w8,w25,w40,w62],[0,7,28,1,42,2,6,33,59,18,26,11,30,10,35,5,20,12,96,119,122,162,103,158,104]),([w0,w8,w261,w3,w25,w62],[0,2,3,5,6,7,9,4,1,11,10,26,12,29,106,110,99]),([w0,w8,w3,w256,w25,w62],[0,1,2,3,7,8,9,54,12,24,18,6,11,10,5,99,110,96])]
noncomputable def s15_G7x29 : List StP :=[([w242,w0,w8,w3,w20,w25,w62],[7,9,2,30,5,56,23,17,41,13,11,18,8,43,1,46,3,19,54,10,97,96,119,106,132,103,112]),([w259,w0,w8,w3,w25,w62],[0,1,7,9,2,3,4,54,33,27,10,11,17,30,5,56,12,96,112,97]),([w288,w0,w8,w3,w25,w62],[0,3,7,4,9,2,1,54,27,8,10,18,11,13,12,5,33,43,95,96,106,99]),([w4,w0,w8,w120,w25,w62],[0,3,7,4,30,54,9,10,1,17,12,18,29,8,46,44,5,57,106,95,97,96,111]),([w82,w0,w8,w3,w25,w62],[0,3,4,5,6,7,30,12,28,14,8,1,2,57,112,96,98,122,97,119]),([w191,w0,w8,w3,w25,w62],[0,3,4,5,6,7,33,30,9,10,2,97,112,98])]
noncomputable def s15_G7x30 : List StP :=[([w38,w4,w0,w8,w25,w62],[0,5,6,7,9,10,20,30,23,12,8,1,2,3,22,57,95,106,119,122,99]),([w38,w218,w0,w8,w25,w62],[0,7,9,1,20,2,6,33,23,10,56,59,11,30,42,35,5,12,99,106,139,96,138,103,140,104]),([w94,w0,w8,w3,w25,w62],[0,1,7,54,10,17,8,9,43,3,20,25,21,99,112,108,102,95,96])]
noncomputable def s15_G7x31 : List StP :=[([w42,w38,w0,w8,w25,w62],[0,5,6,7,9,10,20,23,30,12,8,1,2,26,57,95,106,119,99]),([w0,w8,w136,w3,w25,w62],[0,5,20,7,30,58,6,9,2,54,11,56,8,43,1,46,10,106,112,119,101])]
noncomputable def s15_G7x32 : List StP :=[([w4,w0,w8,w3,w245,w25,w62],[0,7,3,5,10,30,24,17,9,12,8,1,2,54,47,31,56,119,96,95,112,130,102,106,131,98]),([w0,w8,w120,w20,w25,w62],[0,3,7,9,46,54,17,56,30,1,43,11,21,18,29,41,8,5,10,33,106,96,95,163])]
noncomputable def s15_G7x33 : List StP :=[([w38,w0,w8,w136,w25,w62],[0,5,7,6,9,20,23,2,30,54,11,8,43,1,46,10,58,106,95,119,139,99,103,98]),([w38,w0,w8,w20,w25,w62],[0,5,7,6,9,2,20,23,30,41,54,11,8,43,1,3,10,106,96,98,95,139,119]),([w232,w0,w8,w3,w25,w62],[0,2,5,6,7,30,9,10,20,11,56,8,43,1,3,106,113,112,96,98,97,119,101]),([w0,w8,w238,w3,w25,w62],[0,1,3,4,7,54,27,8,9,12,17,43,2,99,112,95,96]),([w0,w8,w3,w187,w25,w62],[0,1,3,4,7,54,27,8,9,43,13,2,106,112,96,97])]
noncomputable def s15_G7x34 : List StP :=[([w242,w4,w0,w8,w3,w25,w62],[0,7,9,10,30,5,56,17,12,18,23,8,1,2,3,19,54,31,97,119,95,96,130,102,112,131,98]),([w42,w0,w8,w3,w25,w62],[0,5,6,7,9,10,20,30,58,12,41,56,8,1,2,3,95,106,119,96,97,122]),([w4,w0,w7,w3,w25,w62],[0,3,56,5,6,10,11,57,12,30,1,40,7,31,95,112,93,130,102]),([w157,w0,w8,w3,w25,w62],[0,1,7,54,21,27,56,2,33,9,11,58,30,17,10,97,112,99,93,100])]
noncomputable def s15_G7x35 : List StP :=[([w38,w0,w8,w25,w62,w81],[0,2,7,1,8,54,10,9,56,6,23,11,12,5,20,18,99,103,133,119,95,101,105]),([w257,w0,w8,w3,w25,w62,w64],[0,3,4,7,1,6,12,28,34,43,29,14,17,2,5,51,33,157,99,102,95]),([w0,w289,w8,w3,w25,w62],[1,2,3,4,7,8,9,12,6,11,10,27,5,99,110,96,100]),([w0,w8,w3,w25,w62,w290],[2,3,29,7,30,24,9,27,10,11,56,12,5,97,134,99])]
noncomputable def s15_G7x36 : List StP :=[([w152,w57,w0,w8,w25,w62],[0,2,3,4,7,12,28,1,16,33,30,52,29,11,10,14,53,5,6,96,97,99]),([w291,w0,w8,w3,w25,w62],[2,3,4,29,14,30,28,12,6,11,10,17,5,95,97,96]),([w38,w0,w8,w7,w3,w25,w62],[0,5,6,11,20,23,1,2,3,40,7,22,95,103,106,105,96,97,99,110,98,101]),([w95,w0,w8,w25,w40,w62],[0,2,7,28,1,8,12,54,42,26,6,11,10,19,5,20,18,96,99,103,133]),([w57,w0,w8,w3,w25,w62,w81],[0,2,7,1,56,12,28,18,25,27,29,11,10,14,23,3,5,54,16,47,33,97,110,99,96]),([w220,w0,w8,w3,w25,w62,w81],[0,2,7,1,54,10,56,27,9,18,11,29,12,23,3,5,47,33,97,96,102,99,95,134]),([w15,w8,w3,w25,w40,w62],[0,5,6,2,7,3,12,28,14,13,10,58,18,1,42,40,20,134,119,122,95,97,110,145]),([w292,w0,w8,w3,w25,w62],[2,3,4,5,6,7,10,30,14,28,11,12,15,1,102,106,96]),([w0,w8,w7,w3,w25,w40,w62],[0,5,3,11,17,26,54,18,1,2,42,40,20,7,134,103,122,113,96,121,97,99,110]),([w0,w8,w3,w19,w25,w62,w81],[0,2,29,14,54,10,56,6,23,8,9,11,18,25,12,1,45,3,5,7,47,103,102,95,131,97,112]),([w8,w16,w7,w3,w25,w62],[0,3,5,6,23,40,1,7,28,58,15,45,29,10,14,106,100,103,97,93,94]),([w8,w46,w7,w3,w25,w62],[0,1,3,23,30,40,7,14,2,5,50,28,103,167,148,97,100,106,125,93]),([w8,w7,w3,w25,w40,w62],[0,5,40,7,3,17,28,58,14,54,18,1,2,42,20,125,122,103,148,97,106,134])]
noncomputable def s15_G7x37 : List StP :=[([w15,w8,w3,w25,w62,w177],[0,3,2,7,9,21,5,10,27,33,56,30,12,1,44,40,54,134,97,119]),([w0,w8,w7,w3,w25,w62,w177],[0,3,24,5,33,11,27,15,30,56,1,2,44,40,7,54,102,168,134,97,113,96,99,103,115]),([w0,w8,w293,w3,w25,w62],[2,5,6,20,7,1,26,11,14,10,28,30,23,12,29,133,106,96,97]),([w0,w8,w3,w25,w62,w176],[2,20,7,33,23,9,5,10,30,11,12,18,1,44,54,97,99,95,96,102,101]),([w0,w8,w3,w25,w62,w195],[0,3,7,10,33,9,43,24,5,30,25,56,1,44,54,97,95,99,102,111]),([w0,w3,w25,w41,w62,w64],[1,7,9,8,21,12,10,51,26,59,41,63,73,43,3,5,49,71,99,112,101]),([w8,w7,w3,w25,w62,w177],[0,3,21,40,7,9,5,33,27,30,56,15,1,2,44,54,97,125,168,102,103,94,128])]
noncomputable def s15_G7x38 : List StP :=[([w38,w0,w8,w25,w40,w62],[0,2,5,7,6,28,12,10,13,9,11,95,96,119,99,103,101,98,106,133]),([w0,w8,w25,w40,w62,w64],[0,7,28,1,42,8,69,6,12,59,43,74,2,5,20,51,99,122,96,175,103,158])]
noncomputable def s15_G7x39 : List StP :=[([w15,w8,w3,w25,w62,w81],[0,1,2,7,54,10,33,56,27,9,18,12,30,23,3,40,5,47,97,102,119,107,95,134]),([w0,w8,w7,w3,w25,w62,w81],[0,1,8,56,54,11,18,27,23,2,3,40,5,7,47,102,103,97,95,96,113,134]),([w0,w8,w120,w25,w62,w177],[0,2,3,7,9,24,44,33,65,1,10,30,18,43,11,29,5,54,96,97,99]),([w0,w8,w3,w245,w62,w81],[0,1,2,7,8,12,56,3,24,47,23,9,66,11,18,5,54,99,97,96]),([w0,w8,w3,w25,w44,w62],[0,1,2,3,7,9,13,24,43,18,10,17,11,29,44,5,33,96,110,99,173,112,98]),([w0,w8,w3,w25,w128,w62],[0,1,2,7,54,17,10,28,18,29,11,25,14,12,3,33,95,96,99,106,112,98]),([w0,w8,w3,w25,w62,w294],[1,2,3,4,7,8,54,12,9,6,14,11,10,5,99,96,97]),([w0,w8,w3,w25,w62,w295],[1,2,7,21,56,8,54,12,9,11,58,25,5,99,97,102,95,96,93,100]),([w0,w8,w3,w25,w62,w296],[1,2,20,28,23,8,6,12,11,26,10,27,9,5,7,75,99,97,102,95,96,100]),([w0,w8,w3,w25,w62,w297],[1,2,20,7,23,8,9,12,25,27,11,18,10,5,99,97,95,96,102]),([w0,w8,w3,w25,w62,w81],[1,2,7,8,56,54,10,27,9,18,11,12,23,3,5,47,97,99,102,95,96,93,100]),([w8,w7,w3,w25,w62,w81],[0,1,30,40,7,56,54,9,27,18,23,2,3,5,47,97,103,108,102,106,100,125])]
noncomputable def s15_G7x40 : List StP :=[([w233,w0,w8,w3,w25,w62],[0,1,2,20,7,23,9,17,10,8,29,11,26,12,5,133,97,95,96]),([w38,w0,w8,w25,w62,w176],[0,2,7,9,20,23,10,5,33,30,11,12,1,44,54,18,99,95,106,103]),([w38,w0,w8,w25,w62,w177],[0,2,7,9,5,27,10,20,23,33,30,11,12,1,3,54,99,95,106,96,103]),([w95,w0,w8,w7,w3,w25,w62],[0,1,8,3,54,24,11,27,2,19,40,5,7,56,110,103,113,108,99,95,96,134]),([w4,w0,w8,w216,w3,w25,w62],[0,3,4,7,5,10,30,9,12,28,25,8,1,2,54,31,95,131,97,119,98]),([w0,w229,w8,w3,w25,w62],[0,2,5,6,20,7,58,9,10,11,56,12,1,106,95,99,96,101]),([w0,w8,w120,w25,w40,w62],[0,2,7,42,54,17,28,1,43,18,26,9,11,12,29,10,5,20,33,96,95,99,106,103,119,133]),([w0,w8,w3,w25,w40,w62,w236],[0,2,3,5,28,12,26,59,9,11,54,10,18,1,42,20,7,50,6,103,96,174,158,110,134])]
noncomputable def s15_D7 : BTree StP :=(BN (BN (BN (BN (BN (BN (BL s15_G7x0) (BL s15_G7x1)) (BN (BL s15_G7x2) (BL s15_G7x3))) (BN (BN (BL s15_G7x4) (BL s15_G7x5)) (BN (BL s15_G7x6) (BL s15_G7x7)))) (BL s15_G7x8)) (BN (BN (BN (BL s15_G7x9) (BN (BL s15_G7x10) (BL s15_G7x11))) (BN (BL s15_G7x12) (BN (BL s15_G7x13) (BL s15_G7x14)))) (BN (BL s15_G7x15) (BN (BL s15_G7x16) (BL s15_G7x17))))) (BN (BN (BN (BN (BL s15_G7x18) (BL s15_G7x19)) (BN (BN (BL s15_G7x20) (BL s15_G7x21)) (BL s15_G7x22))) (BN (BN (BL s15_G7x23) (BL s15_G7x24)) (BN (BN (BL s15_G7x25) (BL s15_G7x26)) (BN (BL s15_G7x27) (BL s15_G7x28))))) (BN (BN (BN (BN (BL s15_G7x29) (BL s15_G7x30)) (BL s15_G7x31)) (BN (BL s15_G7x32) (BN (BL s15_G7x33) (BL s15_G7x34)))) (BN (BN (BN (BL s15_G7x35) (BL s15_G7x36)) (BL s15_G7x37)) (BN (BN (BL s15_G7x38) (BL s15_G7x39)) (BL s15_G7x40))))))
set_option maxHeartbeats 0 in theorem s15_C7x0 : K true s15_T s15_t 6 s15_D6 s15_G7x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C7x1 : K true s15_T s15_t 6 s15_D6 s15_G7x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C7x2 : K true s15_T s15_t 6 s15_D6 s15_G7x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C7x3 : K true s15_T s15_t 6 s15_D6 s15_G7x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C7x4 : K true s15_T s15_t 6 s15_D6 s15_G7x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C7x5 : K true s15_T s15_t 6 s15_D6 s15_G7x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C7x6 : K true s15_T s15_t 6 s15_D6 s15_G7x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C7x7 : K true s15_T s15_t 6 s15_D6 s15_G7x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C7x8 : K true s15_T s15_t 6 s15_D6 s15_G7x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C7x9 : K true s15_T s15_t 6 s15_D6 s15_G7x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C7x10 : K true s15_T s15_t 6 s15_D6 s15_G7x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C7x11 : K true s15_T s15_t 6 s15_D6 s15_G7x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C7x12 : K true s15_T s15_t 6 s15_D6 s15_G7x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C7x13 : K true s15_T s15_t 6 s15_D6 s15_G7x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C7x14 : K true s15_T s15_t 6 s15_D6 s15_G7x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C7x15 : K true s15_T s15_t 6 s15_D6 s15_G7x15 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C7x16 : K true s15_T s15_t 6 s15_D6 s15_G7x16 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C7x17 : K true s15_T s15_t 6 s15_D6 s15_G7x17 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C7x18 : K true s15_T s15_t 6 s15_D6 s15_G7x18 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C7x19 : K true s15_T s15_t 6 s15_D6 s15_G7x19 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C7x20 : K true s15_T s15_t 6 s15_D6 s15_G7x20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C7x21 : K true s15_T s15_t 6 s15_D6 s15_G7x21 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C7x22 : K true s15_T s15_t 6 s15_D6 s15_G7x22 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C7x23 : K true s15_T s15_t 6 s15_D6 s15_G7x23 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C7x24 : K true s15_T s15_t 6 s15_D6 s15_G7x24 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C7x25 : K true s15_T s15_t 6 s15_D6 s15_G7x25 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C7x26 : K true s15_T s15_t 6 s15_D6 s15_G7x26 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C7x27 : K true s15_T s15_t 6 s15_D6 s15_G7x27 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C7x28 : K true s15_T s15_t 6 s15_D6 s15_G7x28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C7x29 : K true s15_T s15_t 6 s15_D6 s15_G7x29 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C7x30 : K true s15_T s15_t 6 s15_D6 s15_G7x30 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C7x31 : K true s15_T s15_t 6 s15_D6 s15_G7x31 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C7x32 : K true s15_T s15_t 6 s15_D6 s15_G7x32 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C7x33 : K true s15_T s15_t 6 s15_D6 s15_G7x33 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C7x34 : K true s15_T s15_t 6 s15_D6 s15_G7x34 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C7x35 : K true s15_T s15_t 6 s15_D6 s15_G7x35 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C7x36 : K true s15_T s15_t 6 s15_D6 s15_G7x36 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C7x37 : K true s15_T s15_t 6 s15_D6 s15_G7x37 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C7x38 : K true s15_T s15_t 6 s15_D6 s15_G7x38 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C7x39 : K true s15_T s15_t 6 s15_D6 s15_G7x39 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C7x40 : K true s15_T s15_t 6 s15_D6 s15_G7x40 = true := by decide +kernel
theorem s15_I7 : LevelNT true s15_T 7 s15_D7 := (LN (LN (LN (LN (LN (LN (LL s15_B s15_W s15_I6 s15_C7x0) (LL s15_B s15_W s15_I6 s15_C7x1)) (LN (LL s15_B s15_W s15_I6 s15_C7x2) (LL s15_B s15_W s15_I6 s15_C7x3))) (LN (LN (LL s15_B s15_W s15_I6 s15_C7x4) (LL s15_B s15_W s15_I6 s15_C7x5)) (LN (LL s15_B s15_W s15_I6 s15_C7x6) (LL s15_B s15_W s15_I6 s15_C7x7)))) (LL s15_B s15_W s15_I6 s15_C7x8)) (LN (LN (LN (LL s15_B s15_W s15_I6 s15_C7x9) (LN (LL s15_B s15_W s15_I6 s15_C7x10) (LL s15_B s15_W s15_I6 s15_C7x11))) (LN (LL s15_B s15_W s15_I6 s15_C7x12) (LN (LL s15_B s15_W s15_I6 s15_C7x13) (LL s15_B s15_W s15_I6 s15_C7x14)))) (LN (LL s15_B s15_W s15_I6 s15_C7x15) (LN (LL s15_B s15_W s15_I6 s15_C7x16) (LL s15_B s15_W s15_I6 s15_C7x17))))) (LN (LN (LN (LN (LL s15_B s15_W s15_I6 s15_C7x18) (LL s15_B s15_W s15_I6 s15_C7x19)) (LN (LN (LL s15_B s15_W s15_I6 s15_C7x20) (LL s15_B s15_W s15_I6 s15_C7x21)) (LL s15_B s15_W s15_I6 s15_C7x22))) (LN (LN (LL s15_B s15_W s15_I6 s15_C7x23) (LL s15_B s15_W s15_I6 s15_C7x24)) (LN (LN (LL s15_B s15_W s15_I6 s15_C7x25) (LL s15_B s15_W s15_I6 s15_C7x26)) (LN (LL s15_B s15_W s15_I6 s15_C7x27) (LL s15_B s15_W s15_I6 s15_C7x28))))) (LN (LN (LN (LN (LL s15_B s15_W s15_I6 s15_C7x29) (LL s15_B s15_W s15_I6 s15_C7x30)) (LL s15_B s15_W s15_I6 s15_C7x31)) (LN (LL s15_B s15_W s15_I6 s15_C7x32) (LN (LL s15_B s15_W s15_I6 s15_C7x33) (LL s15_B s15_W s15_I6 s15_C7x34)))) (LN (LN (LN (LL s15_B s15_W s15_I6 s15_C7x35) (LL s15_B s15_W s15_I6 s15_C7x36)) (LL s15_B s15_W s15_I6 s15_C7x37)) (LN (LN (LL s15_B s15_W s15_I6 s15_C7x38) (LL s15_B s15_W s15_I6 s15_C7x39)) (LL s15_B s15_W s15_I6 s15_C7x40))))))
noncomputable def s15_G8x0 : List StP :=[([w242,w0,w8,w3,w25,w62],[0,1,2,7,9,10,5,4,17,18,8,11,12,3,6,19,101,97,102,103,93,94,98,100]),([w15,w8,w3,w25,w62],[0,1,3,5,6,23,7,9,2,10,8,29,20,12,11,93,94]),([w0,w8,w7,w3,w25,w62],[0,1,3,4,5,8,6,11,2,7,40,100,94,93,103,98,101]),([w0,w8,w39,w3,w25,w62],[0,2,5,7,6,1,20,23,8,14,41,25,28,12,11,3,42,101,95,106,99,103,98,93,94,100]),([w8,w7,w3,w25,w62],[0,1,3,23,5,30,6,7,9,40,2,94,100,93])]
noncomputable def s15_G8x1 : List StP :=[([w152,w0,w8,w3,w25,w62],[0,2,3,4,7,12,9,6,8,13,14,15,11,10,1,5,16,95,96,97,98,99,93,94,100,101]),([w38,w0,w8,w25,w62],[0,2,5,6,7,9,10,1,20,8,23,11,12,3,104,105,101]),([w35,w0,w8,w3,w25,w62],[0,2,5,6,7,9,10,1,3,8,26,11,12,18,20,22,98,99,101,96,109,103,94,100]),([w57,w0,w8,w3,w25,w62],[0,2,3,4,7,12,9,1,5,27,28,11,10,29,16,6,8,98,110,111,93,100,101]),([w36,w0,w8,w3,w25,w62],[0,1,5,7,6,9,2,21,8,26,25,12,11,23,3,10,32,101,94,99,103,113,93,98,100]),([w235,w0,w8,w3,w25,w62],[0,1,2,5,6,10,28,20,8,26,11,12,4,9,3,7,37,100,101,99,112,115,93,94,98]),([w0,w8,w3,w19,w25,w62],[0,2,3,5,6,23,10,14,29,9,8,11,20,12,1,7,45,98,93,96,103,117,112,100,101])]
noncomputable def s15_G8x2 : List StP :=[([w11,w0,w8,w3,w25,w62],[0,2,3,4,5,6,10,7,29,27,28,8,11,12,1,14,36,100,106,98,112,103,93,94,101]),([w267,w0,w8,w3,w25,w62],[0,1,2,3,23,7,12,30,5,38,29,11,20,10,14,6,28,39,100,96,102,93,103,116,112,98,101]),([w0,w8,w3,w245,w25,w62],[0,1,2,7,3,5,24,17,8,9,10,11,12,6,23,47,101,96,110,103,118,93,99,94,98,100]),([w0,w8,w3,w25,w174,w62],[0,1,2,5,6,8,20,7,10,26,17,11,14,12,4,3,28,48,100,103,112,115,93,94,98]),([w0,w8,w3,w25,w41,w62],[0,1,5,6,7,8,9,21,10,26,41,23,2,3,49,112,119,94,120,98,100,101]),([w0,w8,w3,w25,w62,w236],[0,1,2,3,4,8,12,28,5,38,11,10,9,7,6,50,100,97,99,93,112,110,94,98,101]),([w0,w8,w25,w40,w62],[0,2,5,7,28,6,1,8,42,26,12,11,10,13,18,20,121,122,98,101])]
noncomputable def s15_G8x3 : List StP :=[([w38,w0,w8,w3,w25,w62],[0,2,5,6,7,9,10,4,20,11,12,21,1,3,22,95,98,101,104,105,100,106]),([w95,w0,w8,w3,w25,w62],[0,1,2,7,9,8,3,12,6,24,25,11,10,19,5,23,96,99,107,108,101,98,100]),([w0,w8,w120,w3,w25,w62],[0,2,3,7,9,4,1,6,13,43,10,18,11,29,5,33,44,95,96,106,98,93,94,100,101,110]),([w0,w8,w3,w25,w62,w64],[0,1,3,4,7,8,9,12,6,34,17,43,2,5,51,99,94,102,112,93,98,100,101])]
noncomputable def s15_G8x4 : List StP :=[([w4,w0,w8,w3,w25,w62],[0,3,4,5,6,7,9,10,8,12,30,1,2,31,95,94,98,112,93,100,101]),([w218,w0,w8,w3,w25,w62],[0,1,3,7,4,9,2,33,6,10,18,34,11,17,30,5,12,35,96,94,97,114,112,98,100,101]),([w0,w8,w3,w20,w25,w62],[0,3,5,7,6,4,9,2,30,20,13,11,41,8,43,1,10,46,98,94,96,112,113,93,100,101]),([w0,w8,w3,w25,w40,w62],[0,2,5,7,6,3,12,28,26,14,13,11,10,18,1,42,20,98,96,121,122,101,100]),([w0,w8,w3,w25,w62,w177],[0,2,3,7,9,24,5,10,27,33,30,11,12,23,1,44,6,98,97,99,102,93,94,100,101]),([w0,w8,w3,w25,w62,w81],[0,1,2,7,8,23,6,10,25,9,18,11,12,4,3,5,47,97,102,101,93,99,94,98,100])]
noncomputable def s15_D8 : BTree StP :=(BN (BN (BN (BN (BL s15_G8x0) (BL s15_G8x1)) (BL ([] : List StP))) (BL s15_G8x2)) (BN (BL s15_G8x3) (BL s15_G8x4)))
set_option maxHeartbeats 0 in theorem s15_C8x0 : K true s15_T s15_t 7 s15_D7 s15_G8x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C8x1 : K true s15_T s15_t 7 s15_D7 s15_G8x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C8x2 : K true s15_T s15_t 7 s15_D7 s15_G8x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C8x3 : K true s15_T s15_t 7 s15_D7 s15_G8x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C8x4 : K true s15_T s15_t 7 s15_D7 s15_G8x4 = true := by decide +kernel
theorem s15_I8 : LevelNT true s15_T 8 s15_D8 := (LN (LN (LN (LN (LL s15_B s15_W s15_I7 s15_C8x0) (LL s15_B s15_W s15_I7 s15_C8x1)) levelEmpty) (LL s15_B s15_W s15_I7 s15_C8x2)) (LN (LL s15_B s15_W s15_I7 s15_C8x3) (LL s15_B s15_W s15_I7 s15_C8x4)))
noncomputable def s15_G9x0 : List StP :=[([w0,w8,w3,w25,w62],[0,1,2,3,4,5,6,7,8,9,10,11,12,93,94])]
noncomputable def s15_D9 : BTree StP :=(BL s15_G9x0)
set_option maxHeartbeats 0 in theorem s15_C9x0 : K true s15_T s15_t 8 s15_D8 s15_G9x0 = true := by decide +kernel
theorem s15_I9 : LevelNT true s15_T 9 s15_D9 := (LL s15_B s15_W s15_I8 s15_C9x0)
theorem s15_L : LowN true s15_R s15_T 10 := lowSearchT s15_B s15_I9 48 (rfl)
def stop_T : Nat := 0x3ccffcc12b8bab803ccffcc12b8bab8
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,11,27),(5,2,34)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,10,[0,5,2,1,3])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) stop_B s15_B s15_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def stop_t : Tabs := (1,14,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RL (3,1)) (RL (54,52))) (RN (RL (9,1)) (RL (21,53)))) (RN (RN (RL (4,0)) (RL (28,29))) (RL (11,27)))) (RN (RN (RN (RL (3,2)) (RL (57,61))) (RN (RL (54,62)) (RL (12,14)))) (RN (RN (RL (4,36)) (RL (42,10))) (RL (44,60))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D9 : BTree StP := BL []
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := levelEmpty
noncomputable def stop_G10x0 : List StP :=[([w0,w8,w3,w25,w62,w298],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15])]
noncomputable def stop_D10 : BTree StP :=(BL stop_G10x0)
set_option maxHeartbeats 0 in theorem stop_C10x0 : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := by decide +kernel
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_C10x0)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 47 (rfl)

def target (x : Fin 6 → Bool) : Bool := (18172869144394286407 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 335230266191654472640326088116647970119
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  have heq : neg graphF = graph := by decide +kernel
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using heq
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨0, by omega⟩ ⟨4, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨4, by omega⟩ ⟨6, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨6, by omega⟩ ⟨7, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨4, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨6, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨7, by omega⟩ graphF = false := by decide +kernel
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
theorem excludes (low : LowN true [0,1,2,3,4,5] stop_T 11) :
    ∀ k, k < 11 → ¬Live true graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 13 ≤ t := by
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

def tableWitness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [12, 4]⟩, ⟨.and, [13, 7]⟩, ⟨.and, [11, 7]⟩, ⟨.not, [15]⟩, ⟨.and, [10, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 13 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_127908__k13

theorem PEqualNP.Outside.V_meta_127908__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18172869144394286407 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18172869144394286407 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127908__k13.Main.upper, PEqualNP.Outside.V_meta_127908__k13.LB.lower⟩
