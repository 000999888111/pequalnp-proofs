import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129298__k13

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

namespace Transfer
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem simplify_const (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (b : Bool)
    (hand : op = GateOp.and → b = false) (hor : op = GateOp.or → b = true)
    (hc : Sum.inl b ∈ ins) : ∃ c, (simplify op m ins).2 = Sum.inl c := by
  rcases hop with rfl | rfl | rfl
  · have := hand rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpAnd]
  · have := hor rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨d, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem elimStep_none (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (c : Bool) (hc : acc.1.getD k (Sum.inl false) = Sum.inl c) :
    (elimStep n acc g).2.length = acc.2.length := by
  have hnone : (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
    apply simplify_count
    · exact hg.1.1
    · simpa using hg.1.2
    · intro h; simpa using hg.2 h
    · exact ⟨c, List.mem_map.2 ⟨k, hk, hc⟩⟩
  show (acc.2 ++ (simplify g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
  rw [hnone]; simp

def fixBit (g : Gate) : Bool :=
  match g.op with
  | GateOp.or => true
  | _ => false

theorem elimStep_const (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (hc : acc.1.getD k (Sum.inl false) = Sum.inl (fixBit g)) :
    ∃ c, (elimStep n acc g).1.getD acc.1.length (Sum.inl false) = Sum.inl c := by
  have e : (elimStep n acc g).1.getD acc.1.length (Sum.inl false)
      = (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2 := getD_snoc_eq _ _ _
  rw [e]
  apply simplify_const _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h => by simpa using hg.2 h)
    (fixBit g)
  · intro h; simp [fixBit, h]
  · intro h; simp [fixBit, h]
  · exact List.mem_map.2 ⟨k, hk, hc⟩

theorem suppsFrom_append {n : ℕ} (pre post : List Gate) (L : List (Finset (Fin n))) :
    suppsFrom (pre ++ post) L = suppsFrom post (suppsFrom pre L) := by
  simp [suppsFrom, List.foldl_append]

theorem length_suppsFrom {n : ℕ} (gs : List Gate) : ∀ L : List (Finset (Fin n)),
    (suppsFrom gs L).length = L.length + gs.length := by
  induction gs with
  | nil => intro L; rfl
  | cons g gs ih =>
    intro L
    have h : suppsFrom (g :: gs) L = suppsFrom gs (L ++ [gateSupp L g]) := rfl
    rw [h, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem supp_noreadD (n : ℕ) (D : ℕ → Prop) (gs : List Gate) :
    ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, ∀ a ∈ g.inputs, ¬ D a) → (∀ j : ℕ, ¬ D j → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, ¬ D j → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (hno g List.mem_cons_self a ha) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem two_saved (n : ℕ) (gs : List Gate) (hnok : ∀ g ∈ gs, NOk g) (o : ℕ)
    (hdep : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅)
    (hout : ∀ b c, (elim n gs (initStats n b, [])).1.getD o (Sum.inl false) ≠ Sum.inl c) :
    ∃ b, (elim n gs (initStats n b, [])).2.length + 2 ≤ gs.length := by
  have hon : o ≠ n := by
    intro e
    apply hout false false
    rw [e, elim_getD n n _ gs _ (by simp [initStats])]
    exact initStats_last n false
  by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
  swap
  · exfalso
    push Not at hread
    exact supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) o hon hdep
  obtain ⟨g, hg, hng⟩ := hread
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hg
  have hgn : NOk g := hnok g hg
  have hpren : ∀ g' ∈ pre, NOk g' := fun g' h => hnok g' (List.mem_append_left _ h)
  have hpostn : ∀ g' ∈ post, NOk g' :=
    fun g' h => hnok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hsplit : ∀ b, elim n (pre ++ g :: post) (initStats n b, [])
      = elim n post (elimStep n (elim n pre (initStats n b, [])) g) :=
    fun b => by rw [elim_append, elim_cons]
  have hAn : ∀ b, (elim n pre (initStats n b, [])).1.getD n (Sum.inl false) = Sum.inl b := by
    intro b
    rw [elim_getD n n _ pre _ (by simp [initStats])]
    exact initStats_last n b
  have hAl : ∀ b, (elim n pre (initStats n b, [])).1.length = n + 1 + pre.length := by
    intro b
    rw [elim_fst_len]
    simp [initStats]
  have hA2 : ∀ b, (elim n pre (initStats n b, [])).2.length ≤ 0 + pre.length :=
    fun b => elim_len n pre (initStats n b, [])
  have hB2 := fun b => elimStep_none n (elim n pre (initStats n b, [])) g hgn n hng b (hAn b)
  have hBl : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.length
      = n + 1 + pre.length + 1 := by
    intro b
    simp [elimStep, hAl b]
  have hBn : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.getD n (Sum.inl false)
      = Sum.inl b := by
    intro b
    show ((elim n pre (initStats n b, [])).1 ++ [_]).getD n _ = _
    rw [getD_snoc_ne _ _ _ _ (by rw [hAl b]; omega)]
    exact hAn b
  have hF := fun b => elim_len n post (elimStep n (elim n pre (initStats n b, [])) g)
  have hlen : (pre ++ g :: post).length = pre.length + post.length + 1 := by
    simp only [List.length_append, List.length_cons]; omega
  by_cases h1 : ∃ g' ∈ pre, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 : (elim n pre (initStats n false, [])).2.length + 1 ≤ 0 + pre.length :=
      elim_len_lt n n pre (initStats n false, []) hpren (by simp [initStats])
        ⟨false, initStats_last n false⟩ h1
    have := hF false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  by_cases h2 : ∃ g' ∈ post, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 := elim_len_lt n n post (elimStep n (elim n pre (initStats n false, [])) g) hpostn
      (by rw [hBl]; omega) ⟨false, hBn false⟩ h2
    have := hA2 false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  obtain ⟨c, hc⟩ := elimStep_const n (elim n pre (initStats n (fixBit g), [])) g hgn n hng
    (hAn (fixBit g))
  rw [hAl (fixBit g)] at hc
  refine ⟨fixBit g, ?_⟩
  by_cases h3 : ∃ g' ∈ post, (n + 1 + pre.length) ∈ g'.inputs
  · have a1 := elim_len_lt n (n + 1 + pre.length) post
      (elimStep n (elim n pre (initStats n (fixBit g), [])) g) hpostn
      (by rw [hBl]; omega) ⟨c, hc⟩ h3
    have := hA2 (fixBit g)
    have := hB2 (fixBit g)
    rw [hsplit, hlen]
    omega
  · exfalso
    have hom : o ≠ n + 1 + pre.length := by
      intro e
      apply hout (fixBit g) c
      rw [hsplit, e, elim_getD n _ _ post _ (by rw [hBl]; omega)]
      exact hc
    push Not at h1 h2 h3
    have hs : suppsFrom (pre ++ g :: post) (inputSupps (n + 1))
        = suppsFrom post (suppsFrom pre (inputSupps (n + 1))
          ++ [gateSupp (suppsFrom pre (inputSupps (n + 1))) g]) := by
      rw [suppsFrom_append]; rfl
    rw [hs] at hdep
    have hL := supp_noread n pre (inputSupps (n + 1)) h1 (inputSupps_noread n)
    have hLl : (suppsFrom pre (inputSupps (n + 1))).length = n + 1 + pre.length := by
      rw [length_suppsFrom]
      simp [inputSupps]
    refine supp_noreadD n (fun j => j = n ∨ j = n + 1 + pre.length) post _ ?_ ?_ o
      (by simp [hon, hom]) hdep
    · intro g' hg' a ha hD
      rcases hD with rfl | rfl
      · exact h2 g' hg' ha
      · exact h3 g' hg' ha
    · intro j hj
      have hj' : j ≠ n ∧ j ≠ n + 1 + pre.length := by
        constructor
        · exact fun e => hj (Or.inl e)
        · exact fun e => hj (Or.inr e)
      rw [getD_snoc_ne _ _ _ _ (by rw [hLl]; exact hj'.2)]
      exact hL j hj'.1

theorem gate_elim_two (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∀ b : Bool, ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hl : gs.length = C.gates.length := by simp [hgs]
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  have hinv : ∀ (b : Bool) (y : Fin n → Bool),
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool)))
        (elim n gs (initStats n b, [])) := by
    intro b y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ (b : Bool) (y : Fin n → Bool),
      statVal (wiresFrom (elim n gs (initStats n b, [])).2 (List.ofFn y))
        ((elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false)) = f (Fin.snoc y b) := by
    intro b y
    rw [((hinv b y).2 C.output).2, hevg]
  have hout : ∀ b c,
      (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) ≠ Sum.inl c := by
    intro b c hst
    obtain ⟨y, y', hne⟩ := hnc b
    apply hne
    rw [← hval b y, ← hval b y', hst]; rfl
  have hsupp : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD C.output ∅ := by
    by_contra hns
    obtain ⟨x, hx⟩ := hdep
    apply hx
    have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hevg, ← hevg]
    exact hag
  obtain ⟨b, hb⟩ := two_saved n gs hnok C.output hsupp hout
  cases hst : (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) with
  | inl c => exact absurd hst (hout b c)
  | inr j =>
    refine ⟨b, (elim n gs (initStats n b, [])).2.length, by omega,
      ⟨(elim n gs (initStats n b, [])).2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval b y
    rw [hst] at this
    exact this

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

end Transfer


namespace Cof0
abbrev RE {α : Type} : RTree α := RTree.empty
abbrev RL {α : Type} := @RTree.leaf α
abbrev RN {α : Type} := @RTree.node α
abbrev BL {α : Type} := @BTree.leaf α
abbrev BN {α : Type} := @BTree.node α
abbrev LL {u R T E t k next xs} := @levelLeaf u R T E t k next xs
abbrev LN {u T k l r} := @levelNode u T k l r
abbrev K := levelOKP
def w0:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w1:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w2:=0xcccccccccccccccccccccccccccccccc
def w3:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w4:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w5:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w6:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w7:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w8:=0xfafafafafafafafafafafafafafafafa
def w9:=0xffccffccffccffccffccffccffccffcc
def w10:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w11:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def w12:=0x33223322332233223322332233223322
def w13:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w14:=0x22222222222222222222222222222222
def w15:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w16:=0x44444444444444444444444444444444
def w17:=0xfefefefefefefefefefefefefefefefe
def w18:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w19:=0x30303030303030303030303030303030
def w20:=0x50505050505050505050505050505050
def w21:=0xffeeffeeffeeffeeffeeffeeffeeffee
def w22:=0xfffafffafffafffafffafffafffafffa
def w23:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w24:=0x88888888888888888888888888888888
def w25:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w26:=0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w27:=0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
def w28:=0xcc88cc88cc88cc88cc88cc88cc88cc88
def w29:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def w30:=0x54545454545454545454545454545454
def w31:=0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
def w32:=0xbabababababababababababababababa
def w33:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def w34:=0x32323232323232323232323232323232
def w35:=0xee00ee00ee00ee00ee00ee00ee00ee
def w36:=0xfa00fa00fa00fa00fa00fa00fa00fa
def w37:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w38:=0x33303330333033303330333033303330
def w39:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w40:=0xf000f000f000f000f000f000f000f0
def w41:=0xfffcfffcfffcfffcfffcfffcfffcfffc
def w42:=0x55445544554455445544554455445544
def w43:=0x55505550555055505550555055505550
def w44:=0xcceecceecceecceecceecceecceeccee
def w45:=0xf0faf0faf0faf0faf0faf0faf0faf0fa
def w46:=0xff0aff0aff0aff0aff0aff0aff0aff0a
def w47:=0xff22ff22ff22ff22ff22ff22ff22ff22
def w48:=0xff44ff44ff44ff44ff44ff44ff44ff44
def w49:=0xff50ff50ff50ff50ff50ff50ff50ff50
def w50:=0x440044004400440044004400440044
def w51:=0x500050005000500050005000500050
def w52:=0xffaeffaeffaeffaeffaeffaeffaeffae
def w53:=0xffbaffbaffbaffbaffbaffbaffbaffba
def w54:=0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
def w55:=0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c
def w56:=0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c
def w57:=0xafaeafaeafaeafaeafaeafaeafaeafae
def w58:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w59:=0xbbbabbbabbbabbbabbbabbbabbbabbba
def w60:=0xccdcccdcccdcccdcccdcccdcccdcccdc
def w61:=0xcececececececececececececececece
def w62:=0xf0f4f0f4f0f4f0f4f0f4f0f4f0f4f0f4
def w63:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w64:=0xfc54fc54fc54fc54fc54fc54fc54fc54
def w65:=0xff88ff88ff88ff88ff88ff88ff88ff88
def w66:=0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
def w67:=0xae00ae00ae00ae00ae00ae00ae00ae
def w68:=0xba00ba00ba00ba00ba00ba00ba00ba
def w69:=0x3f2a3f2a3f2a3f2a3f2a3f2a3f2a3f2a
def w70:=0xecececececececececececececececec
def w71:=0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w72:=0xfcfefcfefcfefcfefcfefcfefcfefcfe
def w73:=0xff0cff0cff0cff0cff0cff0cff0cff0c
def w74:=0xff30ff30ff30ff30ff30ff30ff30ff30
def w75:=0xfffefffefffefffefffefffefffefffe
def w76:=0x2020202020202020202020202020202
def w77:=0xcae0cae0cae0cae0cae0cae0cae0cae
def w78:=0xf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e
def w79:=0xf5a0f5a0f5a0f5a0f5a0f5a0f5a0f5a
def w80:=0x30ba30ba30ba30ba30ba30ba30ba30ba
def w81:=0x33323332333233323332333233323332
def w82:=0x33663366336633663366336633663366
def w83:=0x4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e
def w84:=0x72727272727272727272727272727272
def w85:=0x888a888a888a888a888a888a888a888a
def w86:=0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a
def w87:=0xa0a2a0a2a0a2a0a2a0a2a0a2a0a2a0a2
def w88:=0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w89:=0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w90:=0xaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
def w91:=0xaafaaafaaafaaafaaafaaafaaafaaafa
def w92:=0xc0eac0eac0eac0eac0eac0eac0eac0ea
def w93:=0xcc44cc44cc44cc44cc44cc44cc44cc44
def w94:=0xcc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8c
def w95:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def w96:=0xccfcccfcccfcccfcccfcccfcccfcccfc
def w97:=0xcf8acf8acf8acf8acf8acf8acf8acf8a
def w98:=0xcfcecfcecfcecfcecfcecfcecfcecfce
def w99:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w100:=0xf050f050f050f050f050f050f050f050
def w101:=0xf0b0f0b0f0b0f0b0f0b0f0b0f0b0f0b0
def w102:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
def w103:=0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def w104:=0xf3a2f3a2f3a2f3a2f3a2f3a2f3a2f3a2
def w105:=0xf3f2f3f2f3f2f3f2f3f2f3f2f3f2f3f2
def w106:=0xfcdcfcdcfcdcfcdcfcdcfcdcfcdcfcdc
def w107:=0xfcf4fcf4fcf4fcf4fcf4fcf4fcf4fcf4
def w108:=0xff02ff02ff02ff02ff02ff02ff02ff02
def w109:=0xa000a000a000a000a000a000a000a
def w110:=0xc000c000c000c000c000c000c000c
def w111:=0x220022002200220022002200220022
def w112:=0x300030003000300030003000300030
def w113:=0x3c003c003c003c003c003c003c003c
def w114:=0x540054005400540054005400540054
def w115:=0xdc00dc00dc00dc00dc00dc00dc00dc
def w116:=0xea00ea00ea00ea00ea00ea00ea00ea
def w117:=0xec00ec00ec00ec00ec00ec00ec00ec
def w118:=0xf400f400f400f400f400f400f400f4
def w119:=0xf800f800f800f800f800f800f800f8
def w120:=0xfe00fe00fe00fe00fe00fe00fe00fe
def w121:=0x3020302030203020302030203020302
def w122:=0x4040404040404040404040404040404
def w123:=0xc0e0c0e0c0e0c0e0c0e0c0e0c0e0c0e
def w124:=0x10101010101010101010101010101010
def w125:=0x30323032303230323032303230323032
def w126:=0x5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e
def w127:=0x76767676767676767676767676767676
def w128:=0xaa88aa88aa88aa88aa88aa88aa88aa88
def w129:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w130:=0xaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaae
def w131:=0xaabaaabaaabaaabaaabaaabaaabaaaba
def w132:=0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def w133:=0xccceccceccceccceccceccceccceccce
def w134:=0xccfeccfeccfeccfeccfeccfeccfeccfe
def w135:=0xddd0ddd0ddd0ddd0ddd0ddd0ddd0ddd0
def w136:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w137:=0xf0f2f0f2f0f2f0f2f0f2f0f2f0f2f0f2
def w138:=0xf0fef0fef0fef0fef0fef0fef0fef0fe
def w139:=0xf5c4f5c4f5c4f5c4f5c4f5c4f5c4f5c4
def w140:=0xfca8fca8fca8fca8fca8fca8fca8fca8
def w141:=0xff54ff54ff54ff54ff54ff54ff54ff54
def w142:=0xffdcffdcffdcffdcffdcffdcffdcffdc
def w143:=0xffeaffeaffeaffeaffeaffeaffeaffea
def w144:=0xfff4fff4fff4fff4fff4fff4fff4fff4
def w145:=0xe000e000e000e000e000e000e000e
def w146:=0x320032003200320032003200320032
def w147:=0x4e004e004e004e004e004e004e004e
def w148:=0x720072007200720072007200720072
def w149:=0x8a008a008a008a008a008a008a008a
def w150:=0xa200a200a200a200a200a200a200a2
def w151:=0xce00ce00ce00ce00ce00ce00ce00ce
def w152:=0xf200f200f200f200f200f200f200f2
def w153:=0x5040504050405040504050405040504
def w154:=0xa0e0a0e0a0e0a0e0a0e0a0e0a0e0a0e
def w155:=0xace0ace0ace0ace0ace0ace0ace0ace
def w156:=0xb0a0b0a0b0a0b0a0b0a0b0a0b0a0b0a
def w157:=0xc8c0c8c0c8c0c8c0c8c0c8c0c8c0c8c
def w158:=0xf020f020f020f020f020f020f020f02
def w159:=0xf040f040f040f040f040f040f040f04
def w160:=0xf080f080f080f080f080f080f080f08
def w161:=0xf3c0f3c0f3c0f3c0f3c0f3c0f3c0f3c
def w162:=0xf4e0f4e0f4e0f4e0f4e0f4e0f4e0f4e
def w163:=0x11101110111011101110111011101110
def w164:=0x1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e
def w165:=0x22322232223222322232223222322232
def w166:=0x22f222f222f222f222f222f222f222f2
def w167:=0x23222322232223222322232223222322
def w168:=0x30b030b030b030b030b030b030b030b0
def w169:=0x33023302330233023302330233023302
def w170:=0x33103310331033103310331033103310
def w171:=0x33203320332033203320332033203320
def w172:=0x333c333c333c333c333c333c333c333c
def w173:=0x33723372337233723372337233723372
def w174:=0x36363636363636363636363636363636
def w175:=0x3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e
def w176:=0x3f3c3f3c3f3c3f3c3f3c3f3c3f3c3f3c
def w177:=0x44544454445444544454445444544454
def w178:=0x44f444f444f444f444f444f444f444f4
def w179:=0x4f4e4f4e4f4e4f4e4f4e4f4e4f4e4f4e
def w180:=0x50545054505450545054505450545054
def w181:=0x50dc50dc50dc50dc50dc50dc50dc50dc
def w182:=0x55045504550455045504550455045504
def w183:=0x55105510551055105510551055105510
def w184:=0x55405540554055405540554055405540
def w185:=0x55545554555455545554555455545554
def w186:=0x555a555a555a555a555a555a555a555a
def w187:=0x55665566556655665566556655665566
def w188:=0x56565656565656565656565656565656
def w189:=0x5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c
def w190:=0x5f4c5f4c5f4c5f4c5f4c5f4c5f4c5f4c
def w191:=0x5f4e5f4e5f4e5f4e5f4e5f4e5f4e5f4e
def w192:=0x73727372737273727372737273727372
def w193:=0x74747474747474747474747474747474
def w194:=0x77707770777077707770777077707770
def w195:=0x77727772777277727772777277727772
def w196:=0x82828282828282828282828282828282
def w197:=0x88f888f888f888f888f888f888f888f8
def w198:=0xa0eca0eca0eca0eca0eca0eca0eca0ec
def w199:=0xaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8a
def w200:=0xaaa2aaa2aaa2aaa2aaa2aaa2aaa2aaa2
def w201:=0xaafeaafeaafeaafeaafeaafeaafeaafe
def w202:=0xaf8caf8caf8caf8caf8caf8caf8caf8c
def w203:=0xbbb0bbb0bbb0bbb0bbb0bbb0bbb0bbb0
def w204:=0xbebebebebebebebebebebebebebebebe
def w205:=0xc2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2
def w206:=0xc382c382c382c382c382c382c382c382
def w207:=0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w208:=0xccc4ccc4ccc4ccc4ccc4ccc4ccc4ccc4
def w209:=0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0
def w210:=0xdddcdddcdddcdddcdddcdddcdddcdddc
def w211:=0xee0eee0eee0eee0eee0eee0eee0eee0e
def w212:=0xee44ee44ee44ee44ee44ee44ee44ee44
def w213:=0xeee0eee0eee0eee0eee0eee0eee0eee0
def w214:=0xeefeeefeeefeeefeeefeeefeeefeeefe
def w215:=0xf0d0f0d0f0d0f0d0f0d0f0d0f0d0f0d0
def w216:=0xf5f4f5f4f5f4f5f4f5f4f5f4f5f4f5f4
def w217:=0xfa32fa32fa32fa32fa32fa32fa32fa32
def w218:=0xfa50fa50fa50fa50fa50fa50fa50fa50
def w219:=0xfac8fac8fac8fac8fac8fac8fac8fac8
def w220:=0xfafefafefafefafefafefafefafefafe
def w221:=0xfc0cfc0cfc0cfc0cfc0cfc0cfc0cfc0c
def w222:=0xfc30fc30fc30fc30fc30fc30fc30fc30
def w223:=0xfcecfcecfcecfcecfcecfcecfcecfcec
def w224:=0xfcf8fcf8fcf8fcf8fcf8fcf8fcf8fcf8
def w225:=0xff0eff0eff0eff0eff0eff0eff0eff0e
def w226:=0xff32ff32ff32ff32ff32ff32ff32ff32
def w227:=0xff3cff3cff3cff3cff3cff3cff3cff3c
def w228:=0xff4eff4eff4eff4eff4eff4eff4eff4e
def w229:=0xff72ff72ff72ff72ff72ff72ff72ff72
def w230:=0xff82ff82ff82ff82ff82ff82ff82ff82
def w231:=0xff8aff8aff8aff8aff8aff8aff8aff8a
def w232:=0xffa2ffa2ffa2ffa2ffa2ffa2ffa2ffa2
def w233:=0xffceffceffceffceffceffceffceffce
def w234:=0xffecffecffecffecffecffecffecffec
def w235:=0xfff2fff2fff2fff2fff2fff2fff2fff2
def w236:=0xfff8fff8fff8fff8fff8fff8fff8fff8
def w237:=0xffff0000ffff0000ffff0000ffff0000
def s1_T : Nat := 0x7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,9,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RN (RL (1,0)) (RL (6,0))) (RL (4,0))) (RN (RL (6,7)) (RL (3,0)))) (RN (RN (RL (2,0)) (RL (3,7))) (RN (RL (5,7)) (RL (5,0))))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D1 : BTree StP := BL []
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := levelEmpty
noncomputable def s1_G2x0:=[([w3,w61,w1],[2,3,5,6,1]),([w86,w2,w1],[1,3,2,6,5]),([w3,w2,w63],[2,4,3,5,1]),([w3,w2,w209],[1,3,2,6,4])]
noncomputable def s1_G2x1:=[([w56,w3,w1],[1,4,2,6,5]),([w31,w2,w1],[1,3,5,6]),([w3,w58,w2],[1,6,4,2,3]),([w25,w2,w8],[2,4,8]),([w88,w2,w1],[1,3,2,4]),([w3,w2,w27],[1,3,5,4,2]),([w3,w26,w1],[1,3,2,4]),([w3,w13,w5],[1,3,9]),([w3,w207,w1],[1,3,2,4]),([w32,w2,w1],[1,3,2,4]),([w24,w7,w1],[5,6,7])]
noncomputable def s1_D2:=(BN (BL s1_G2x0) (BL s1_G2x1))
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C2x1 : K true s1_T s1_t 1 s1_D1 s1_G2x1 = true := rfl
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LN (LL s1_B s1_W s1_I1 s1_C2x0) (LL s1_B s1_W s1_I1 s1_C2x1))
noncomputable def s1_G3x0:=[([w25,w3,w2,w1],[2,4,3,6,5,1,0]),([w15,w3,w2,w1],[2,4,1,6,3,5,8,0]),([w20,w3,w2,w1],[2,4,3,5,1,6,8,0]),([w3,w2,w1,w8],[2,4,3,6,1,5,0]),([w19,w3,w2,w1],[1,3,4,5,2,6,9,0]),([w3,w2,w1,w5],[1,3,4,6,2,5,0]),([w3,w13,w2,w1],[1,3,4,6,5,2,0]),([w18,w3,w2,w1],[1,3,2,6,5,4,9,0]),([w24,w3,w2,w1],[5,6,3,4,2,1,0]),([w3,w2,w7,w1],[5,6,3,4,1,2,0]),([w14,w3,w2,w1],[5,6,1,4,2,3,7,0]),([w16,w3,w2,w1],[5,6,3,2,1,4,7,0])]
noncomputable def s1_D3:=(BL s1_G3x0)
set_option maxHeartbeats 0 in theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
noncomputable def s1_G4x0:=[([w3,w2,w1],[1,3,2,4,5,6,0])]
noncomputable def s1_D4:=(BL s1_G4x0)
theorem s1_C4x0 : K true s1_T s1_t 3 s1_D3 s1_G4x0 = true := rfl
theorem s1_I4 : LevelNT true s1_T 4 s1_D4 := (LL s1_B s1_W s1_I3 s1_C4x0)
theorem s1_L : LowN true s1_R s1_T 5 := lowSearchT s1_B s1_I4 63 (rfl)
def s2_T : Nat := 0x3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,7,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (1,0)) (RL (3,6))) (RN (RL (5,6)) (RL (3,7)))) (RN (RN (RL (2,0)) (RL (5,7))) (RL (4,0)))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D0 : BTree StP := BL []
theorem s2_I0 : LevelNT true s2_T 0 s2_D0 := levelEmpty
noncomputable def s2_G1x0:=[([w61,w1],[1,3]),([w2,w63],[1,3,2])]
noncomputable def s2_D1:=(BL s2_G1x0)
theorem s2_C1x0 : K true s2_T s2_t 0 s2_D0 s2_G1x0 = true := rfl
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := (LL s2_B s2_W s2_I0 s2_C1x0)
noncomputable def s2_G2x0:=[([w15,w2,w1],[2,3,1,5,0]),([w2,w1,w8],[2,3,4]),([w2,w7,w1],[4,5,2]),([w14,w2,w1],[4,5,3,1,0])]
noncomputable def s2_D2:=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
noncomputable def s2_G3x0:=[([w3,w2,w1],[1,2,6,4,7,0])]
noncomputable def s2_D3:=(BL s2_G3x0)
theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0x1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,9,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RN (RL (1,0)) (RL (2,6))) (RL (3,5))) (RN (RL (4,5)) (RL (4,6)))) (RN (RN (RL (4,0)) (RL (3,6))) (RN (RL (2,0)) (RL (1,5))))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D0 : BTree StP := BL []
theorem s3_I0 : LevelNT true s3_T 0 s3_D0 := levelEmpty
noncomputable def s3_G1x0:=[([w7,w1],[1,3])]
noncomputable def s3_D1:=(BL s3_G1x0)
theorem s3_C1x0 : K true s3_T s3_t 0 s3_D0 s3_G1x0 = true := rfl
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := (LL s3_B s3_W s3_I0 s3_C1x0)
noncomputable def s3_G2x0:=[([w7,w1],[1,3,2,5]),([w2,w7,w1],[2,6,4]),([w3,w7,w1],[2,5,1]),([w14,w2,w1],[6,2,1,3,0]),([w16,w3,w1],[4,7,1,3,0])]
noncomputable def s3_D2:=(BL s3_G2x0)
set_option maxHeartbeats 0 in theorem s3_C2x0 : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := rfl
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_C2x0)
noncomputable def s3_G3x0:=[([w3,w2,w1],[1,4,2,3,7,8,9,0])]
noncomputable def s3_D3:=(BL s3_G3x0)
theorem s3_C3x0 : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := rfl
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LL s3_B s3_W s3_I2 s3_C3x0)
theorem s3_L : LowN true s3_R s3_T 4 := lowSearchT s3_B s3_I3 63 (rfl)
def s4_T : Nat := 0x37e037e037e037e037e037e037e037e
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,5,[0,1,2]),(0x33333333333333333333333333333333,4,[0,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3]),(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s4_B s1_B s1_L rfl,mkSlice (w:=0) s4_B s2_B s2_L rfl,mkSlice (w:=0) s4_B s2_B s2_L rfl,mkSlice (w:=0) s4_B s3_B s3_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (1,[(2,0,2),(1,3,1)]))) (RL (2,[(2,0,1)]))) (RN (RN (RL (1,[(2,0,2)])) (RL (0,[(3,0,1),(3,3,2)]))) (RL (0,[(3,1,2)])))) (RN (RN (RN (RL (0,[])) (RL (2,[(2,0,1),(1,3,2)]))) (RL (0,[(2,0,1)]))) (RN (RL (0,[(1,0,1)])) (RL (0,[(0,0,2)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (0,[(3,1,2),(3,3,0)]))) (RL (0,[(2,1,2),(1,3,0)]))) (RN (RL (3,[(2,0,1)])) (RL (0,[(1,1,2),(0,1,2)])))) (RN (RN (RN (RL (1,[(1,0,2)])) (RL (0,[(3,0,2),(3,3,1)]))) (RL (0,[(3,0,2)]))) (RN (RL (1,[(1,0,1)])) (RL (0,[(3,0,1),(1,3,2)])))))) (RN (RN (RN (RN (RN (RL (3,[])) (RL (2,[(2,0,2),(1,3,1)]))) (RL (1,[(2,0,1)]))) (RN (RN (RL (0,[(1,1,2)])) (RL (0,[(2,0,1),(1,3,2)]))) (RL (0,[(3,1,2),(1,3,0)])))) (RN (RN (RN (RL (2,[(1,0,2)])) (RL (1,[(2,0,1),(1,3,2)]))) (RL (0,[(2,0,2)]))) (RN (RL (0,[(1,0,2)])) (RL (0,[(0,0,1)]))))) (RN (RN (RN (RN (RL (3,[(1,0,1)])) (RL (0,[(2,1,2),(3,3,0)]))) (RL (0,[(3,0,1)]))) (RN (RL (3,[(3,0,1)])) (RL (0,[(0,1,2)])))) (RN (RN (RN (RL (2,[(2,0,2)])) (RL (0,[(2,0,2),(1,3,1)]))) (RL (0,[(2,1,2)]))) (RN (RL (2,[(1,0,1)])) (RL (0,[(3,0,2),(1,3,1)])))))))
def s4_t : Tabs := (42,35,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RN (RN (RN (RL (3,11)) (RL (1,7))) (RL (6,10))) (RN (RL (5,12)) (RL (6,12)))) (RN (RN (RL (4,12)) (RL (5,0))) (RN (RL (8,0)) (RL (2,14))))) (RN (RN (RN (RN (RL (6,7)) (RL (3,15))) (RL (9,12))) (RN (RL (9,10)) (RL (1,13)))) (RN (RN (RL (8,12)) (RL (2,10))) (RN (RL (9,11)) (RL (5,15)))))) (RN (RN (RN (RN (RN (RL (5,7)) (RL (8,14))) (RL (5,13))) (RN (RL (8,10)) (RL (4,14)))) (RN (RN (RL (2,0)) (RL (8,15))) (RN (RL (6,14)) (RL (3,10))))) (RN (RN (RN (RL (3,7)) (RL (3,0))) (RN (RL (4,0)) (RL (9,0)))) (RN (RN (RL (1,0)) (RL (6,0))) (RN (RL (9,13)) (RL (1,11))))))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D1 : BTree StP := BL []
theorem s4_I1 : LevelNT true s4_T 1 s4_D1 := levelEmpty
noncomputable def s4_G2x0:=[([w13,w64,w4],[6,2,8,14,39]),([w55,w5,w230],[8,1,6]),([w206,w5,w0],[3,6,22,1,39]),([w23,w11,w28],[4,8,6,1]),([w113,w5,w4],[8,3,6,2,39]),([w23,w12,w29],[2,8,6,9])]
noncomputable def s4_D2:=(BL s4_G2x0)
set_option maxHeartbeats 0 in theorem s4_C2x0 : K true s4_T s4_t 1 s4_D1 s4_G2x0 = true := rfl
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := (LL s4_B s4_W s4_I1 s4_C2x0)
noncomputable def s4_G3x0:=[([w35,w2,w1,w66],[8,11,9,2,5,3,12,4]),([w78,w28,w1,w0],[11,3,1,9,4]),([w2,w1,w46,w48],[11,2,8,12,3,1,4]),([w3,w13,w5,w108],[3,1,2,6,20,8,24,17,10,39]),([w186,w2,w1,w0],[3,6,30,5,2,9,10,37]),([w172,w3,w1,w0],[2,10,8,5,3,9,17,7])]
noncomputable def s4_G3x1:=[([w38,w3,w27,w0],[8,2,5,1,3,39,36]),([w28,w98,w1,w0],[4,1,9,12,2]),([w23,w12,w3,w1],[2,10,6,3,4,7,1]),([w55,w5,w0,w4],[2,24,22,6,1,8,5,0]),([w23,w2,w29,w4],[11,9,12,2,8,3,0]),([w6,w55,w5,w0],[8,5,13,3,2,1,6,39])]
noncomputable def s4_G3x2:=[([w11,w24,w5,w0],[4,1,9,6,11,15,36]),([w3,w205,w5,w0],[6,3,1,2,20,5,17,10,39,36]),([w38,w130,w1,w0],[2,10,8,1,5,3]),([w30,w2,w1,w108],[3,5,1,20,2,37]),([w119,w2,w1,w4],[6,2,1,8,3,37]),([w126,w2,w5,w0],[3,1,13,38,11]),([w11,w28,w5,w0],[4,1,9,6,36,11,0]),([w55,w204,w5,w0],[1,13,3,11,36,39]),([w38,w31,w1,w0],[2,8,11,1,5,3,46]),([w127,w1,w5,w0],[3,9,13,36,19])]
noncomputable def s4_G3x3:=[([w12,w25,w5,w0],[2,18,1,6,7,16,38]),([w12,w29,w5,w0],[2,9,1,6,38,7,0]),([w2,w1,w0,w228],[11,2,12,1,17,3,9,38]),([w23,w13,w5,w4],[8,3,1,2,6,22,0]),([w113,w3,w5,w0],[8,17,3,13,2,6,1,39,0]),([w40,w3,w5,w47],[3,2,4,6,12,22,8,10,39,38]),([w188,w2,w1,w0],[3,5,1,11,2,37]),([w23,w28,w1,w4],[1,4,6,2,9,8,11,3,0])]
noncomputable def s4_G3x4:=[([w37,w3,w26,w0],[8,4,1,2,10,5,39]),([w6,w19,w107,w0],[8,5,2,3,9,17,6,11,39]),([w42,w2,w137,w0],[3,7,4,14,2,10,1]),([w3,w5,w66,w9],[8,10,4,2,12,11,3,39]),([w23,w12,w1,w4],[6,9,4,2,11,8,3,0]),([w176,w3,w5,w0],[8,2,1,24,10,17,3,5,39]),([w117,w2,w1,w4],[1,4,11,8,3,9,2]),([w37,w32,w2,w0],[4,1,8,9,3,14,38,47]),([w37,w131,w2,w0],[4,7,8,1,3,14,2,10])]
noncomputable def s4_G3x5:=[([w23,w11,w3,w2],[4,1,5,3,2,10,8]),([w3,w13,w72,w0],[3,1,2,6,8,5,24,17,10,39]),([w43,w133,w1,w0],[3,5,1,8,2,11,37]),([w191,w2,w1,w0],[3,1,11,2,12,9,17,38]),([w179,w2,w1,w0],[3,1,9,11,2,36]),([w39,w3,w5,w46],[3,4,2,12,6,22,8,10,39,36]),([w162,w2,w1,w0],[3,1,9,11,2,36]),([w3,w13,w64,w0],[8,2,6,5,3,17,1,39,0]),([w23,w3,w5,w54],[8,3,2,13,6]),([w6,w18,w106,w0],[8,23,4,3,1,5,2,7,39]),([w6,w13,w64,w0],[2,5,6,8,3,17,11,39,0]),([w6,w13,w72,w0],[2,5,3,8,1,22,17,6,11,39])]
noncomputable def s4_G3x6:=[([w3,w5,w65,w10],[8,6,2,4,10,11,3,39]),([w147,w2,w1,w0],[11,12,2,3,7,1,36]),([w23,w11,w2,w4],[1,11,2,3,4,5,8,37,0]),([w3,w5,w0,w227],[8,24,10,3,1,5,2,17,39])]
noncomputable def s4_G3x7:=[([w84,w1,w17,w0],[9,1,4,3,11,22,6,10,36]),([w3,w135,w5,w0],[3,18,8,5,6,10]),([w56,w57,w1,w0],[4,1,5,12,6]),([w6,w13,w5,w4],[1,5,2,6,22,14,11,39,36,0])]
noncomputable def s4_G3x8:=[([w35,w28,w1,w21],[4,12,11,3,26,36]),([w2,w29,w0,w75],[11,2,3,6,9,1,21,13]),([w68,w2,w1,w53],[6,2,4,1,9,17,14,40]),([w79,w3,w2,w0],[4,7,1,6,2,17,10]),([w127,w1,w8,w0],[3,9,13,37,22]),([w35,w28,w1,w4],[1,4,12,6,3]),([w69,w5,w0,w4],[6,11,2,1,14,39,36]),([w85,w5,w0,w10],[8,6,11,3,9,1,41]),([w161,w3,w2,w0],[4,1,8,27,3,14,36,37]),([w36,w2,w29,w4],[6,2,9,17,3,37,40,38])]
noncomputable def s4_G3x9:=[([w2,w1,w0,w229],[6,4,7,11,1]),([w33,w3,w26,w0],[4,1,3,2,5,7,38]),([w35,w12,w1,w4],[6,9,4,12,2,11,5]),([w12,w27,w0,w4],[6,7,2,9,1,17,36]),([w11,w2,w49,w4],[6,11,1,4,3,5,37,38]),([w12,w1,w0,w52],[4,2,11,9,1,6,3,14,36]),([w79,w2,w0,w4],[6,11,4,1,9,3,17,38]),([w187,w2,w1,w0],[3,9,1,10,4,7,37])]
noncomputable def s4_G3x10:=[([w33,w32,w2,w0],[4,1,3,9,7,38]),([w2,w1,w47,w49],[6,4,7,11,8,3,9]),([w12,w62,w0,w4],[6,2,11,4,9,1,14,36]),([w6,w60,w1,w4],[2,6,4,1,9,17,14,38]),([w175,w3,w5,w0],[2,1,13,3,36,11,22])]
noncomputable def s4_G3x11:=[([w24,w134,w1,w0],[7,4,1,13,20]),([w164,w3,w2,w0],[4,1,3,2,5,17,11,37,36]),([w68,w2,w1,w4],[2,6,1,4,14,17,37]),([w87,w5,w0,w9],[8,12,11,3,1,5,42]),([w120,w2,w1,w4],[2,4,9,13,3,11,40]),([w67,w2,w1,w52],[11,4,2,5,1,9,14,17,40]),([w82,w3,w1,w0],[2,10,7,4,9,26,1])]
noncomputable def s4_G3x12:=[([w36,w11,w2,w4],[6,1,11,4,2,5,3,13,37]),([w167,w57,w1,w0],[4,1,5,2,11,6,3,36]),([w34,w31,w1,w0],[2,6,11,1,5,3,36]),([w12,w31,w1,w0],[2,4,6,11,1,14,3,36]),([w55,w196,w5,w0],[13,1,3,2,6,36,0]),([w2,w29,w105,w0],[6,1,9,2,4]),([w6,w94,w1,w4],[2,6,4,12,36])]
noncomputable def s4_G3x13:=[([w34,w3,w27,w0],[2,5,1,6,3,4,36]),([w12,w3,w27,w0],[2,7,4,3,15,1,17,36]),([w81,w2,w29,w0],[7,3,9,1,2]),([w69,w3,w5,w0],[2,6,15,1,14,3,36]),([w36,w2,w1,w65],[1,6,4,3,13,7,36]),([w148,w2,w1,w0],[6,4,7,3,11,9,38]),([w83,w2,w17,w0],[1,9,2,11,22,12,7,36]),([w11,w26,w0,w4],[6,11,4,1,18,5,38]),([w79,w2,w0,w22],[6,11,3,1,9,29,38]),([w11,w60,w0,w4],[6,11,4,1,9,14,38]),([w12,w3,w62,w0],[2,10,6,3,1,14,4])]
noncomputable def s4_G3x14:=[([w126,w2,w7,w0],[3,7,1,5,22]),([w25,w2,w138,w0],[11,2,5,3,21,9,7,38]),([w174,w3,w1,w0],[2,10,11,3,4,5,1]),([w5,w4,w54],[8,3,6,11,2,39,62,0]),([w2,w1,w64,w4],[2,4,1,8,9,5,20,0]),([w11,w2,w0,w53],[6,11,4,1,9,14,36]),([w3,w5,w4,w54],[6,2,10,39,11,22,8]),([w58,w59,w2,w0],[6,9,17,2,3]),([w156,w59,w2,w0],[6,1,17,2,4,7,9,36])]
noncomputable def s4_G3x15:=[([w3,w139,w5,w0],[3,1,8,17,12,10]),([w82,w1,w0,w21],[4,3,11,12,9,1,26,36]),([w6,w2,w101,w4],[6,2,4,17,5,37,36]),([w11,w32,w2,w0],[4,6,1,3,10,14,2,36]),([w12,w1,w48,w4],[4,9,6,12,2,11,36]),([w28,w1,w0,w75],[11,3,4,20,9,1,12,13]),([w2,w1,w141,w4],[11,8,2,5,9,20,4,37]),([w82,w1,w0,w4],[6,4,11,12,2,9,1,26]),([w6,w2,w62,w4],[11,4,2,5,14,17,37,36])]
noncomputable def s4_G3x16:=[([w192,w2,w1,w0],[3,9,1,6,4,7,36]),([w116,w2,w1,w4],[6,2,1,12,4,3,37]),([w92,w2,w1,w4],[6,2,1,12,4,3,40]),([w173,w2,w1,w0],[3,9,1,6,4,7,36]),([w36,w2,w29,w22],[6,2,1,9,29,38]),([w195,w2,w1,w0],[3,9,1,6,4,7,36]),([w11,w3,w26,w0],[4,10,2,1,5,3,38]),([w67,w2,w1,w4],[11,4,9,5,2,14,17,37]),([w11,w3,w60,w0],[4,10,2,1,14,3,38])]
noncomputable def s4_D3:=(BN (BN (BN (BL s4_G3x0) (BN (BL s4_G3x1) (BL s4_G3x2))) (BN (BN (BL s4_G3x3) (BL s4_G3x4)) (BN (BL s4_G3x5) (BL s4_G3x6)))) (BN (BN (BL s4_G3x7) (BN (BL s4_G3x8) (BN (BN (BL s4_G3x9) (BL s4_G3x10)) (BL s4_G3x11)))) (BN (BL s4_G3x12) (BN (BN (BL s4_G3x13) (BL s4_G3x14)) (BN (BL s4_G3x15) (BL s4_G3x16))))))
set_option maxHeartbeats 0 in theorem s4_C3x0 : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C3x1 : K true s4_T s4_t 2 s4_D2 s4_G3x1 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C3x2 : K true s4_T s4_t 2 s4_D2 s4_G3x2 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C3x3 : K true s4_T s4_t 2 s4_D2 s4_G3x3 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C3x4 : K true s4_T s4_t 2 s4_D2 s4_G3x4 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C3x5 : K true s4_T s4_t 2 s4_D2 s4_G3x5 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C3x6 : K true s4_T s4_t 2 s4_D2 s4_G3x6 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C3x7 : K true s4_T s4_t 2 s4_D2 s4_G3x7 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C3x8 : K true s4_T s4_t 2 s4_D2 s4_G3x8 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C3x9 : K true s4_T s4_t 2 s4_D2 s4_G3x9 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C3x10 : K true s4_T s4_t 2 s4_D2 s4_G3x10 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C3x11 : K true s4_T s4_t 2 s4_D2 s4_G3x11 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C3x12 : K true s4_T s4_t 2 s4_D2 s4_G3x12 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C3x13 : K true s4_T s4_t 2 s4_D2 s4_G3x13 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C3x14 : K true s4_T s4_t 2 s4_D2 s4_G3x14 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C3x15 : K true s4_T s4_t 2 s4_D2 s4_G3x15 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C3x16 : K true s4_T s4_t 2 s4_D2 s4_G3x16 = true := rfl
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LN (LN (LN (LL s4_B s4_W s4_I2 s4_C3x0) (LN (LL s4_B s4_W s4_I2 s4_C3x1) (LL s4_B s4_W s4_I2 s4_C3x2))) (LN (LN (LL s4_B s4_W s4_I2 s4_C3x3) (LL s4_B s4_W s4_I2 s4_C3x4)) (LN (LL s4_B s4_W s4_I2 s4_C3x5) (LL s4_B s4_W s4_I2 s4_C3x6)))) (LN (LN (LL s4_B s4_W s4_I2 s4_C3x7) (LN (LL s4_B s4_W s4_I2 s4_C3x8) (LN (LN (LL s4_B s4_W s4_I2 s4_C3x9) (LL s4_B s4_W s4_I2 s4_C3x10)) (LL s4_B s4_W s4_I2 s4_C3x11)))) (LN (LL s4_B s4_W s4_I2 s4_C3x12) (LN (LN (LL s4_B s4_W s4_I2 s4_C3x13) (LL s4_B s4_W s4_I2 s4_C3x14)) (LN (LL s4_B s4_W s4_I2 s4_C3x15) (LL s4_B s4_W s4_I2 s4_C3x16))))))
noncomputable def s4_G4x0:=[([w25,w90,w2,w1,w0],[18,2,10,1,8,4,19,7,5,53]),([w2,w1,w62,w0,w4],[11,2,3,8,1,9,4,5]),([w12,w2,w29,w1,w0],[9,1,3,12,8,6,2,4,42,0]),([w3,w2,w1,w216,w0],[8,1,5,3,10,2,6,4,37]),([w40,w3,w2,w27,w0],[8,2,15,3,1,4,5,13,7,40]),([w18,w3,w2,w45,w0],[23,3,5,4,2,46,6,9,24,38,36]),([w83,w2,w7,w1,w0],[1,5,7,3,11,2,21,37,36,0]),([w2,w1,w27,w0,w4],[15,2,3,8,1,9,4,5]),([w39,w3,w2,w1,w46],[3,7,5,1,15,6,35,11,27,26,37,40,0]),([w2,w29,w1,w0,w21],[11,2,9,1,12,6,4,13,38,0]),([w33,w2,w1,w0,w4],[2,11,3,1,9,4,8,12,7,5,42,53]),([w3,w2,w1,w0,w225],[3,2,10,7,12,21,1,23,5,42,37])]
noncomputable def s4_G4x1:=[([w3,w2,w1,w65,w10],[8,6,5,7,1,11,19,4,40,37,36,38,0]),([w11,w24,w2,w1,w0],[1,9,3,11,6,12,41,4,2,0]),([w3,w2,w27,w0,w144],[8,2,3,5,7,9,10,17,1,66,36,0]),([w6,w2,w1,w27,w0],[15,2,3,8,13,5,1,4]),([w118,w3,w2,w1,w0],[3,10,2,7,8,1,5,13,27,36,38]),([w11,w16,w2,w1,w0],[14,1,15,2,3,4,8,6,12,41,0]),([w15,w30,w2,w1,w0],[15,1,5,2,3,51,4,37]),([w15,w42,w2,w1,w0],[15,1,14,2,3,4,38,37,0]),([w37,w20,w3,w2,w0],[1,5,2,10,4,7,3,12,8,37,0]),([w78,w2,w1,w0,w4],[2,11,3,1,9,4,12,21,5,42,38,0]),([w6,w2,w1,w107,w0],[2,3,8,14,13,9,44,6,0]),([w59,w2,w1,w0,w10],[8,6,3,2,9,14,17,7,4,1])]
noncomputable def s4_G4x2:=[([w178,w3,w2,w1,w0],[3,1,8,7,2,15,5,13,27,36,38]),([w3,w2,w1,w66,w9],[8,7,1,10,12,11,19,3,9,36,6,37,0]),([w11,w28,w2,w1,w0],[1,9,3,6,8,12,4,2,41,0]),([w6,w123,w2,w1,w0],[2,3,23,5,7,46,21,1,6,4,22,54]),([w129,w2,w1,w0,w22],[6,2,30,3,5,7,4,9,12,13,0])]
noncomputable def s4_G4x3:=[([w37,w3,w2,w8,w0],[4,1,10,2,23,37,5,8]),([w6,w33,w2,w1,w0],[11,2,3,23,5,51,1,4]),([w33,w31,w2,w1,w0],[11,5,1,2,3,4,7,21,37,53]),([w6,w2,w29,w1,w4],[6,2,1,9,4,5,17,13,12,38])]
noncomputable def s4_G4x4:=[([w3,w1,w5,w0,w65],[8,4,6,10,1,2,39,11,36,38,0]),([w33,w3,w2,w5,w0],[4,1,3,5,7,53,21,15,12,38]),([w117,w3,w2,w1,w0],[8,10,2,4,7,3,1,5,0]),([w198,w3,w2,w1,w0],[5,8,3,10,2,18,4,7]),([w155,w3,w2,w1,w0],[4,7,1,5,10,15,3,37,36]),([w2,w97,w1,w0],[6,3,12,9,1,4,11,41,36,70]),([w2,w98,w1,w0,w4],[4,12,9,1,3,6,11,5,41,36,0]),([w3,w2,w97,w1,w0],[6,12,15,4,5,1,37,40]),([w110,w38,w3,w1,w0],[8,2,10,5,3,6,4,1,9,17,7,0])]
noncomputable def s4_G4x5:=[([w24,w3,w96,w1,w0],[1,4,7,13,11,3,15,8,37]),([w14,w3,w96,w1,w0],[1,7,4,2,13,3,8,38,31,20,37]),([w25,w3,w5,w0,w9],[1,2,8,10,4,12,3,16,11,17,5,39,0]),([w36,w3,w2,w1,w10],[6,2,5,3,7,13,38,16,28,4]),([w3,w2,w5,w0,w46],[3,2,12,7,1,4,39,21,6,36,0]),([w15,w3,w5,w0,w9],[10,4,3,12,1,17,2,8,22,5,36,39,0]),([w2,w97,w1,w0,w4],[6,4,11,12,9,1,5,38]),([w3,w2,w98,w1,w0],[3,12,1,5,4,11,15,8,6,37]),([w18,w38,w3,w1,w0],[8,1,5,2,3,10,6,4,36,46,0]),([w3,w208,w1,w0,w10],[8,2,3,10,5,6,9,17,7,12,13])]
noncomputable def s4_G4x6:=[([w24,w1,w5,w0,w4],[4,1,9,8,6,11,39,15,3,7,0]),([w24,w1,w5,w17,w0],[1,13,4,39,15,19,9,53,0]),([w38,w3,w7,w1,w0],[2,5,1,7,4,37,8]),([w3,w1,w5,w0,w47],[3,4,6,10,2,18,39,20,7,38,0]),([w14,w1,w5,w0,w4],[4,6,2,10,1,18,8,7,3,5,41,52]),([w38,w16,w3,w1,w0],[5,4,1,7,2,6,10,3,14,8,37,0]),([w25,w2,w5,w0,w4],[2,1,18,8,12,7,39,16,3,6,0]),([w25,w2,w5,w17,w0],[1,13,3,2,16,9,11,39,52,0]),([w15,w2,w5,w0,w4],[2,12,4,7,1,9,8,6,3,5,42,53]),([w6,w2,w1,w5,w4],[9,5,1,13,2,4,6,14,7,37,36,0]),([w89,w3,w13,w5,w0],[5,2,1,6,8,3,39,15,11,24,17,10]),([w76,w3,w13,w5,w0],[1,3,2,6,8,15,20,5,24,17,10,62,39,0]),([w38,w59,w2,w1,w0],[4,1,7,9,8,3,2,14,37])]
noncomputable def s4_G4x7:=[([w3,w2,w5,w0,w66],[8,2,12,7,4,18,39,19,38,36,0]),([w39,w25,w3,w5,w0],[8,18,2,5,10,39,6,1,3,16,11,12]),([w151,w3,w2,w1,w0],[4,7,3,15,5,1,11,9,26,37,36]),([w39,w15,w3,w5,w0],[4,3,5,10,2,6,1,8,22,9,12,36,39,0]),([w28,w1,w5,w0,w4],[1,4,9,8,6,2,11,3,7,5,41,0])]
noncomputable def s4_G4x8:=[([w3,w2,w1,w0,w236],[8,6,3,1,5,2,12,13]),([w40,w24,w3,w5,w0],[8,1,13,4,2,12,5,3,15,11,6,39]),([w158,w3,w2,w1,w0],[10,2,3,5,12,7,4,9,29,37,40]),([w40,w14,w3,w5,w0],[2,3,1,6,4,13,12,5,8,22,38,39,0]),([w3,w70,w1,w0,w9],[8,10,3,1,14,2,38,5,36,40]),([w34,w3,w1,w5,w0],[2,5,3,1,6,52,20,16,10,36]),([w11,w2,w5,w0,w4],[2,12,4,1,9,3,6,21,5,42,38,0]),([w12,w3,w1,w5,w0],[2,18,3,1,6,4,20,14,7,38,36,0]),([w6,w13,w2,w45,w0],[6,14,3,68,9,2,12,7,38,47,0]),([w6,w18,w2,w45,w0],[4,2,23,5,46,9,6,7,22,38]),([w3,w95,w5,w0,w10],[8,3,5,6,7,9,10,2,4,13,38]),([w3,w2,w1,w74,w9],[8,1,3,4,7,5,14,10,6,40,38])]
noncomputable def s4_G4x9:=[([w24,w1,w8,w5,w0],[1,13,3,9,8,39,15,19,52]),([w33,w19,w3,w2,w0],[1,5,3,4,16,38,7,2,11,22,0]),([w19,w3,w2,w0,w46],[3,1,4,7,6,12,10,19,2,22,47]),([w169,w3,w2,w1,w0],[7,4,3,1,6,10,2,14,26,37,40]),([w121,w3,w2,w1,w0],[3,1,5,6,2,10,7,12,4,37,40]),([w23,w3,w2,w1,w9],[8,3,1,4,7,13,40,2,27])]
noncomputable def s4_G4x10:=[([w3,w2,w71,w0,w10],[8,6,7,3,10,5,9,2,17,4,1,37]),([w171,w3,w2,w1,w0],[8,1,4,7,18,3,2,14,37,40]),([w12,w1,w5,w0,w4],[4,6,2,9,1,3,7,20,14,41,36,0]),([w2,w1,w223,w0,w4],[12,4,1,8,3,9,6,13,40,0]),([w23,w3,w2,w1,w4],[1,4,10,7,2,13,37,8,0]),([w3,w2,w1,w140,w0],[8,2,4,1,6,13,12,18,40,37])]
noncomputable def s4_G4x11:=[([w14,w30,w1,w5,w0],[18,13,8,2,4,5,39,22,0]),([w2,w70,w1,w0,w4],[7,4,8,3,1,18,37,40,0]),([w39,w3,w70,w1,w0],[3,4,7,8,18,5,6,1]),([w2,w61,w1,w0,w4],[4,7,3,9,1,53,12,37]),([w2,w1,w140,w0,w4],[6,12,2,1,4,9,3,13,40,37]),([w6,w18,w2,w100,w0],[2,23,5,8,4,46,3,1,6,39,0]),([w19,w3,w44,w1,w0],[5,1,6,3,2,4,7,47,24,36]),([w3,w13,w2,w45,w0],[3,5,6,7,14,4,15,9,2,38,47,0]),([w23,w3,w13,w5,w0],[8,3,2,13,6,1,34,10,27,36,0]),([w76,w30,w2,w1,w0],[1,5,3,20,2,15,16,8,37,0]),([w88,w2,w1,w0,w10],[3,6,8,2,5,9,10,17,7,12,1]),([w3,w95,w1,w0,w41],[8,3,5,10,2,9,17,7,12,13,0]),([w200,w2,w1,w0,w10],[8,6,3,2,5,9,10,17,7,12,30])]
noncomputable def s4_G4x12:=[([w6,w19,w2,w1,w4],[9,1,13,5,6,2,7,4,22,11,36]),([w6,w19,w44,w1,w0],[2,4,5,6,3,13,47,1,7,22,11,36]),([w40,w3,w2,w71,w0],[3,2,8,6,1,13,12,5]),([w2,w7,w1,w0,w66],[7,11,8,12,2,3,19,9,37,36,0]),([w15,w2,w1,w0,w48],[2,10,8,7,14,3,11,4,17,1,38,0]),([w15,w19,w2,w0,w4],[6,15,1,9,7,12,19,8,2,5]),([w11,w19,w3,w2,w0],[1,5,3,4,6,15,7,12,2,38,0])]
noncomputable def s4_G4x13:=[([w25,w3,w2,w103,w0],[2,10,18,5,7,3,16,8,19,38]),([w15,w3,w2,w103,w0],[5,10,7,2,4,3,8,35,21,9,36,38]),([w23,w2,w1,w4],[11,1,7,8,3,2,4,9,37,0]),([w6,w19,w93,w1,w0],[4,5,2,8,13,11,3,9,7,6,47,39,0]),([w194,w3,w2,w1,w0],[8,6,4,7,1,5,3,2,11,37,36]),([w25,w2,w7,w5,w0],[18,1,8,3,12,53,16,11,5,7,39]),([w25,w2,w1,w0,w21],[11,2,1,12,7,3,4,9,6,5,0]),([w16,w2,w1,w0,w46],[7,3,2,15,12,1,37,41,36,0]),([w55,w3,w5,w0],[8,13,1,2,24,3,33,34,39,36,0])]
noncomputable def s4_G4x14:=[([w3,w2,w27,w0,w10],[8,7,2,3,5,9,17,40,1,38,36,0]),([w3,w2,w1,w0,w144],[8,10,3,5,2,9,6,17,7,4,1,37]),([w15,w30,w2,w5,w0],[1,5,8,4,2,13,39,22,0]),([w11,w19,w2,w0,w4],[6,11,1,9,3,7,2,12,5,38,0]),([w11,w3,w2,w5,w0],[4,1,3,5,12,2,21,6,36,38,0]),([w31,w2,w1,w0,w10],[3,11,8,2,5,9,51,4,36,0]),([w119,w3,w2,w1,w0],[3,2,10,7,4,8,1,13,0]),([w197,w3,w2,w1,w0],[1,8,3,13,7,4,6,2]),([w3,w13,w5,w0,w41],[8,3,1,5,34,17,2,10,13,62,0]),([w2,w1,w0,w74,w53],[6,4,11,7,3,1,43]),([w130,w2,w1,w0,w10],[8,10,3,2,5,9,17,7,4,1,36,0])]
noncomputable def s4_G4x15:=[([w3,w2,w213,w1,w0],[8,18,3,6,2,5,7,15,17,38,40]),([w3,w2,w1,w0,w234],[8,4,3,1,12,14,10,2,6,5]),([w18,w3,w61,w1,w0],[3,5,1,7,2,11,6,4,21,38,37]),([w86,w2,w1,w0,w9],[3,4,8,7,1,12,14,10,25,6,9]),([w199,w2,w1,w0,w9],[3,4,8,7,1,12,14,10,25,6,9]),([w40,w3,w2,w1,w47],[3,6,18,7,37,31,4,20,27,8,2,29,40,38,0]),([w12,w25,w2,w1,w0],[1,18,3,7,12,6,42,2,4,0]),([w109,w43,w2,w1,w0],[6,3,5,7,10,8,4,1,9,2,17,37,0])]
noncomputable def s4_G4x16:=[([w2,w1,w71,w0,w4],[6,2,1,8,3,9,30,37,0]),([w3,w2,w1,w0,w233],[3,7,4,15,1,12,11,14,8,25,6,5,37]),([w15,w31,w2,w1,w0],[2,5,1,15,3,8,4,38]),([w50,w11,w2,w1,w0],[12,11,2,1,9,6,3,14,4,41,0]),([w89,w2,w1,w17,w0],[1,5,11,2,3,13,19,4,6,7,0]),([w78,w3,w2,w1,w0],[10,2,1,5,3,8,4,12,21,54]),([w3,w2,w211,w1,w0],[3,2,7,1,5,15,11,21,4,36,37,40]),([w15,w43,w2,w1,w0],[15,1,5,10,3,2,41,4]),([w2,w29,w5,w0,w4],[2,1,9,8,12,41,7,3,17,0]),([w2,w1,w224,w0,w4],[6,2,1,8,3,9,7,5,40,0]),([w6,w11,w2,w1,w4],[6,2,1,9,11,3,4,13,12,5,29]),([w2,w1,w0,w231],[6,7,11,12,1,3,4,41,73,37])]
noncomputable def s4_G4x17:=[([w35,w25,w2,w1,w0],[11,2,3,7,8,5,1,4,12,0]),([w3,w203,w2,w1,w0],[8,2,7,5,6,61,19,9,15,17,38,37]),([w121,w2,w1,w0,w4],[6,1,2,9,12,4,11,7,8,5,40,37]),([w3,w2,w1,w73,w10],[8,5,3,10,2,1,9,40,12,36]),([w3,w2,w215,w0,w9],[8,4,3,12,1,14,25,10,6,5]),([w154,w3,w2,w1,w0],[1,5,10,3,2,4,7,21,37,36]),([w33,w3,w2,w1,w0],[1,5,3,2,15,4,11,7,21,37,36]),([w118,w3,w2,w27,w0],[8,2,15,3,1,5,13,7,27,40])]
noncomputable def s4_G4x18:=[([w24,w3,w5,w0,w10],[5,4,8,6,2,10,3,15,11,9,1,39,0]),([w14,w3,w5,w0,w10],[6,2,3,10,18,5,4,8,22,1,38,39,0]),([w123,w3,w2,w1,w0],[1,5,3,2,7,4,46,21,24,36]),([w3,w2,w137,w0,w9],[3,7,4,15,1,12,11,14,25,6,5,37,0]),([w83,w2,w1,w0],[7,3,9,1,2,11,53,12,0]),([w145,w3,w2,w1,w0],[3,2,10,7,5,4,1,21,9,17,37,36])]
noncomputable def s4_G4x19:=[([w3,w2,w63,w5,w0],[3,1,4,13,2,16,39,6,5,38]),([w23,w2,w1,w5,w4],[8,3,9,1,2,4,11,7,40,0]),([w51,w11,w2,w0,w4],[6,11,4,12,3,1,9,29,38,0]),([w30,w3,w13,w5,w0],[1,2,5,8,15,3,39,6,20,33,17,13]),([w37,w3,w2,w5,w0],[8,4,1,3,5,12,36,10,27,39]),([w18,w3,w1,w0,w47],[3,6,7,10,12,11,4,22,9,46,2]),([w18,w14,w1,w0,w4],[1,7,6,10,12,2,11,4,16,9,8,5]),([w20,w3,w2,w27,w0],[2,1,5,4,39,3,7,36]),([w36,w3,w2,w1,w22],[6,2,5,1,3,7,4,28,29,40]),([w2,w1,w4,w54],[6,7,3,11,12,41,42,37,0]),([w3,w2,w1,w4,w54],[6,7,15,1,12,16,37,8,0])]
noncomputable def s4_G4x20:=[([w193,w3,w1,w5,w0],[8,5,13,2,4,39,1,15,36]),([w3,w132,w1,w17,w0],[5,1,11,3,15,2,8,7,6,10,0]),([w56,w1,w0,w4],[7,2,12,11,9,1,6,4,42,41,5,46]),([w94,w1,w0,w4],[6,7,11,12,9,1,2,4,42,41,5,44,0]),([w2,w99,w1,w0,w4],[6,7,2,1,4,3,10,38,5,40,0]),([w3,w94,w1,w0,w4],[2,7,4,10,6,12,9,1,8,5,0]),([w23,w3,w1,w5,w9],[8,3,13,2,1,7,36,40])]
noncomputable def s4_G4x21:=[([w3,w2,w1,w0,w235],[6,3,2,5,7,16,9,8,10,17,4,1,37]),([w18,w12,w1,w0,w4],[1,9,3,12,7,11,4,6,14,36,0]),([w6,w3,w13,w5,w0],[2,6,15,5,39,8,1,28,24,17,0]),([w23,w3,w2,w5,w10],[8,3,13,4,5,10,2,38,40]),([w38,w3,w1,w5,w0],[8,2,1,3,5,6,36,7,32,39]),([w37,w19,w3,w2,w0],[8,5,1,4,3,7,12,2,36,47,0]),([w85,w2,w1,w0,w10],[8,6,3,11,9,7,17,4,1,41,0]),([w2,w1,w104,w0,w4],[6,12,7,2,1,9,23,36]),([w69,w3,w2,w1,w0],[6,12,3,15,16,1,14,37,40,0]),([w3,w2,w1,w105,w0],[6,3,1,5,2,7,16,8,4,37]),([w51,w11,w3,w2,w0],[6,4,7,1,2,29,3,12,5,10,0]),([w6,w13,w5,w0],[3,8,5,2,6,11,13,44,1,22,17,62,39,0])]
noncomputable def s4_G4x22:=[([w190,w3,w2,w1,w0],[8,12,2,10,1,14,3,4,19,37,38,36]),([w67,w31,w2,w1,w0],[2,7,4,11,1,10,5,28,40,44,0]),([w160,w3,w2,w1,w0],[8,1,5,6,3,2,4,40,37,36]),([w3,w2,w221,w5,w0],[8,1,13,3,4,38,39]),([w2,w1,w0,w73,w52],[11,7,12,2,3,9,44])]
noncomputable def s4_G4x23:=[([w25,w2,w7,w17,w0],[18,1,11,2,5,12,7,47,39,0]),([w35,w2,w1,w4],[11,1,7,5,2,3,4,9,12,13,40,0]),([w35,w3,w2,w1,w21],[7,4,14,3,10,2,12,1,28,26,40]),([w163,w3,w2,w1,w0],[1,5,8,3,6,2,61,10,38]),([w2,w1,w218,w8,w0],[6,5,13,15,4,37,2]),([w81,w3,w2,w1,w0],[7,4,5,1,3,8,2,6,20,61]),([w30,w3,w26,w1,w0],[4,1,5,2,39,3,13]),([w2,w62,w0,w4],[11,7,12,2,3,8,9,1,4,5,42,44,0]),([w50,w6,w2,w1,w4],[4,12,11,2,6,5,26,48,36,0]),([w3,w2,w1,w0,w143],[6,7,2,4,1,14,12,8,10,5]),([w3,w2,w62,w0,w4],[10,4,2,7,12,9,1,8,5,36,0]),([w185,w3,w2,w1,w0],[10,2,7,4,5,1,3]),([w68,w32,w2,w1,w0],[6,4,2,19,13,1,7,28,10,40,43,0]),([w3,w2,w210,w1,w0],[8,1,3,5,4,7,6,12,13,37]),([w59,w2,w1,w0],[6,3,4,14,2,1,7,9,15,36,41,43,0]),([w3,w59,w2,w1,w0],[6,7,5,2,1,4,8,12,13,36])]
noncomputable def s4_G4x24:=[([w35,w2,w7,w1,w4],[4,12,5,3,11,2,10,40]),([w35,w3,w2,w1,w4],[1,4,12,10,2,5,40,3,26]),([w3,w2,w27,w17,w0],[1,5,2,39,4,13,8,0]),([w2,w27,w0,w4],[15,4,2,3,7,8,9,1,12,5,39,42,0]),([w3,w2,w27,w0,w4],[2,4,7,1,12,39,8,15,36,0]),([w115,w3,w26,w1,w0],[8,4,16,3,18,1,13,10,31,40]),([w2,w1,w49,w4],[6,7,9,8,14,4,1,2,11,41,40,0]),([w3,w2,w1,w49,w4],[6,7,1,2,4,5,40,8,10,38]),([w2,w1,w0,w52],[11,7,12,2,3,9,1,4,38,5,42,54,0]),([w6,w28,w2,w1,w4],[7,4,1,9,5,6,2,14,25,12,36]),([w12,w1,w0,w4,w21],[4,12,2,11,42,9,1,14,0]),([w2,w101,w0,w4],[6,7,11,12,9,1,2,4,42,41,5,44,0]),([w3,w2,w1,w0,w52],[10,7,2,4,9,12,23,1,8,6,5,36]),([w3,w2,w101,w0,w4],[6,4,2,7,1,12,9,8,10,5,0]),([w183,w3,w2,w1,w0],[10,2,1,5,3,8,41,40])]
noncomputable def s4_G4x25:=[([w35,w3,w2,w1,w9],[1,4,12,3,15,5,40,11,28,2]),([w34,w16,w1,w8,w0],[9,13,3,10,4,19,22,36,0]),([w30,w2,w1,w8,w0],[3,5,15,13,2,8,37,20,21]),([w42,w2,w1,w8,w0],[3,14,10,2,23,38,1,7]),([w3,w2,w1,w219,w0],[8,1,3,13,4,12,6,16,40,36]),([w2,w1,w0,w49,w22],[6,11,4,7,21,1,43]),([w170,w3,w2,w1,w0],[8,1,5,3,6,2,61,10,38]),([w2,w1,w0,w4,w53],[6,4,11,41,2,9,12,5,0]),([w3,w2,w1,w5,w108],[3,1,5,2,4,13,39,6,7,0])]
noncomputable def s4_G4x26:=[([w2,w212,w7,w1,w0],[4,5,16,11,2,8,3,7,9,37,36]),([w34,w32,w2,w1,w0],[19,1,4,9,3,50,2,13]),([w56,w3,w1,w0,w4],[2,7,10,4,6,12,1,9,8,46]),([w2,w1,w0,w4,w75],[11,4,2,3,6,9,1,12,5,8,0]),([w2,w29,w0,w4,w22],[6,2,1,9,3,17,38,0]),([w31,w2,w1,w0,w4],[4,2,7,1,42,12,5,40,37,0]),([w23,w3,w2,w1,w41],[8,3,10,2,1,5,32,27,40]),([w31,w2,w1,w17,w0],[1,5,3,4,13,50,19,7,37,0]),([w150,w2,w1,w0,w73],[11,2,7,12,3,8,5,42]),([w37,w57,w2,w1,w0],[2,5,1,11,8,3,4,37])]
noncomputable def s4_G4x27:=[([w24,w2,w1,w0,w22],[7,4,1,9,11,6,2,12,13,0]),([w34,w3,w7,w1,w0],[2,5,1,4,47,20,6,24,36]),([w33,w3,w2,w8,w0],[4,1,2,5,7,3,38,21,24,12,46]),([w12,w3,w7,w1,w0],[2,4,7,1,3,6,37,20,14,26]),([w30,w2,w7,w1,w0],[3,5,1,4,15,8,37,20,2,21]),([w32,w2,w7,w1,w0],[3,1,4,13,15,36,6,2,5,38,0]),([w42,w2,w7,w1,w0],[3,4,7,1,2,8,36,10,15,28]),([w30,w3,w2,w1,w0],[5,1,2,4,8,3,20,21,15,37,38,36]),([w34,w3,w2,w1,w0],[5,1,3,4,16,2,6,20,19,37,38]),([w3,w2,w214,w1,w0],[7,4,1,13,11,3,2,8,6]),([w20,w2,w1,w0,w47],[6,3,4,16,11,9,37,42,38,0]),([w2,w1,w0,w48,w21],[4,7,11,2,12,20,1,44]),([w16,w2,w1,w0,w22],[4,3,2,14,1,6,7,9,20,12,13,36,41,61]),([w34,w16,w3,w1,w0],[5,4,1,2,6,39,3,10,19,22,36,0]),([w16,w3,w26,w1,w0],[4,1,14,2,39,3,6,13,38]),([w12,w16,w3,w1,w0],[4,14,7,1,2,10,37,3,6,0]),([w80,w2,w1,w0],[6,3,4,9,2,14,43,11,68,61,47]),([w68,w2,w1,w0],[6,7,4,2,13,14,3,11,41,37,0]),([w165,w3,w2,w1,w0],[1,3,7,4,13,37,2,5,6,20,38]),([w177,w3,w2,w1,w0],[1,2,4,7,13,3,36,5,8,20,38])]
noncomputable def s4_G4x28:=[([w33,w20,w2,w7,w0],[1,5,2,3,7,11,22,38,0]),([w20,w2,w1,w0,w21],[2,3,4,14,1,11,7,6,21,5,38,42,54]),([w33,w20,w3,w2,w0],[1,5,2,4,39,3,7,11,22,38,0]),([w6,w58,w2,w0],[4,7,6,2,5,11,43,44,1,41,47]),([w16,w2,w1,w45,w0],[14,13,4,3,15,2,43,37]),([w6,w34,w2,w1,w0],[19,4,3,5,13,10,50,1,2,6]),([w39,w3,w26,w1,w0],[8,4,16,3,18,5,6,1]),([w115,w3,w2,w1,w0],[3,10,4,7,8,13,1,9,31,40,38]),([w181,w3,w2,w1,w0],[3,13,8,14,10,4,16,18,40,38]),([w28,w2,w1,w0,w22],[7,4,1,9,6,2,12,13,36,0]),([w51,w2,w1,w0,w21],[2,4,3,11,42,12,14,6,9,1,21,13,38]),([w50,w2,w1,w0,w22],[4,11,3,2,6,41,14,20,9,1,12,13,36]),([w6,w2,w1,w4,w22],[6,2,4,1,9,3,17,5,12,13,41]),([w114,w3,w2,w1,w0],[2,4,10,7,8,3,5,1,13,36,38]),([w93,w2,w1,w45,w0],[14,13,4,3,2,43,20,37,68]),([w6,w168,w2,w0],[4,7,6,2,5,11,43,44,1,41,47]),([w6,w30,w2,w1,w0],[2,4,15,5,13,39,3,1]),([w6,w32,w2,w1,w0],[6,4,2,19,5,13,8,1,10,47]),([w111,w42,w2,w1,w0],[4,7,3,14,20,10,2,8,18,1,0]),([w180,w3,w2,w1,w0],[5,1,2,4,10,3,8,21,36,38])]
noncomputable def s4_G4x29:=[([w2,w7,w1,w0,w49],[4,7,11,2,8,6,14,5,3,1,54]),([w3,w26,w7,w1,w0],[2,4,1,13,39,8,5,38,0]),([w2,w1,w17,w0,w4],[11,3,9,2,4,6,7,1,8,5,40,50,51,0]),([w14,w2,w1,w0,w49],[4,7,8,6,10,2,19,5,1,37,0]),([w14,w30,w2,w1,w0],[16,18,4,1,3,50,2,5,37]),([w14,w32,w2,w1,w0],[4,1,18,3,16,8,2,36,13]),([w14,w42,w2,w1,w0],[16,18,4,1,3,42,2,7]),([w146,w3,w2,w1,w0],[3,7,4,6,1,13,2,5,20,37,38]),([w3,w2,w134,w1,w0],[3,7,4,1,13,2,8,6,40,0]),([w6,w2,w26,w1,w0],[16,4,8,3,5,14,13,1,6]),([w28,w1,w0,w4,w21],[4,12,9,1,3,25,36,0]),([w125,w3,w2,w1,w0],[5,1,3,4,6,2,20,47,24,38]),([w80,w3,w2,w1,w0],[2,10,13,18,4,47,38]),([w68,w3,w2,w1,w0],[2,10,7,4,13,1,28,40,38,0])]
noncomputable def s4_G4x30:=[([w120,w3,w2,w1,w0],[3,2,10,4,7,8,1,13,40,0]),([w2,w29,w8,w0,w4],[6,2,1,9,8,7,3,30,13,41,0]),([w6,w26,w1,w0],[2,11,16,4,8,3,13,5,1,41,39]),([w6,w12,w2,w1,w4],[4,7,1,9,14,6,3,2,5,26,17]),([w50,w12,w3,w1,w0],[4,7,2,10,9,3,6,14,26,1,0]),([w6,w125,w2,w1,w0],[4,6,3,5,13,20,47,1,2,22,11,43]),([w6,w80,w2,w1,w0],[6,4,2,5,13,47,9,11,38]),([w3,w201,w2,w1,w0],[10,2,7,4,1,13,8]),([w57,w2,w1,w0,w9],[3,4,8,12,1,14,11,25,2,5])]
noncomputable def s4_G4x31:=[([w13,w5,w0,w4],[3,1,8,2,11,6,41,22,62,5,0]),([w6,w13,w2,w1,w4],[1,5,9,14,7,6,2,4,12,37,36,0]),([w6,w18,w2,w1,w4],[1,9,5,23,6,4,7,2,22,36]),([w3,w13,w5,w0,w4],[2,6,15,1,9,8,24,5,39,36,0]),([w6,w2,w99,w1,w0],[6,7,4,2,14,5,8,1]),([w43,w2,w7,w1,w0],[3,5,1,7,4,36,6]),([w6,w56,w1,w0],[2,11,7,4,44,43,1,41,46]),([w6,w13,w44,w1,w0],[7,14,3,69,1,4,6,11,36,46,0]),([w6,w157,w1,w0],[2,11,7,4,44,43,1,41,46]),([w3,w13,w5,w17,w0],[1,13,3,2,11,15,8,33,17,6,39,0]),([w2,w1,w0,w232],[6,7,11,12,9,3,2,42,72,37]),([w3,w133,w1,w0,w10],[6,3,2,5,7,16,9,10,17,4,1,37,0])]
noncomputable def s4_G4x32:=[([w2,w1,w105,w0,w4],[6,2,1,9,3,4,7,5,42,38,0]),([w77,w3,w2,w1,w0],[4,7,1,5,2,46,36]),([w116,w3,w2,w1,w0],[6,3,7,4,2,5,1,10,40,36,0]),([w87,w2,w1,w0,w9],[3,7,8,12,1,11,25,6,5,42,0]),([w14,w31,w1,w0],[4,1,16,18,3,10,11,2,7,5,36]),([w51,w12,w2,w1,w0],[6,7,4,9,1,3,12,14,2,42,0]),([w3,w13,w44,w1,w0],[3,1,5,6,2,7,16,4,14,46,36,0]),([w3,w102,w5,w0,w9],[8,3,1,14,12,10,7,2,13]),([w23,w3,w2,w1,w10],[8,3,5,10,2,13,40,32,4]),([w67,w3,w2,w1,w0],[4,7,10,2,5,1,28,40,36,0])]
noncomputable def s4_G4x33:=[([w36,w3,w2,w1,w4],[1,6,2,7,4,13,40,3,29]),([w153,w3,w2,w1,w0],[1,10,2,5,8,3,7,54,36]),([w69,w2,w1,w0,w4],[6,12,11,7,14,40,37,36,0]),([w51,w6,w2,w1,w4],[6,2,4,12,1,9,13,29,49,38,0]),([w182,w3,w2,w1,w0],[7,4,1,2,10,23,42]),([w2,w1,w63,w0,w4],[6,2,1,9,3,52,37]),([w3,w2,w1,w139,w0],[8,1,3,14,10,7,25,4,37,40,38,0]),([w20,w90,w2,w1,w0],[5,1,8,10,2,3,7,4,21,36]),([w2,w1,w104,w0],[6,7,1,9,3,2,12,42,71,38]),([w3,w2,w1,w104,w0],[6,7,23,18,2,16,4,37,40,38]),([w2,w44,w100,w1,w0],[1,5,2,3,4,44,21,37,69]),([w184,w3,w2,w1,w0],[2,10,4,7,1,14,3])]
noncomputable def s4_G4x34:=[([w36,w24,w2,w1,w0],[7,4,3,6,8,13,1,2,11,0]),([w159,w3,w2,w1,w0],[8,5,10,2,3,54,7,9,4,27,36]),([w36,w16,w2,w1,w0],[7,4,3,2,8,23,13,20,1,6,43]),([w122,w34,w3,w1,w0],[5,1,2,3,4,6,10,19,36,0]),([w37,w87,w2,w1,w0],[2,11,5,1,8,3,7,9,54]),([w20,w2,w44,w1,w0],[5,1,2,3,16,4,44,37])]
noncomputable def s4_G4x35:=[([w28,w7,w1,w0,w4],[4,7,6,1,12,42,10,3,5,0]),([w33,w124,w3,w2,w0],[1,5,4,3,2,11,38,0]),([w2,w1,w48,w4],[11,7,1,8,14,2,4,9,12,37,42,0]),([w3,w2,w1,w48,w4],[10,7,1,2,4,14,40,8,17,36]),([w3,w2,w1,w220,w0],[10,2,1,5,3,13,19,4,8,7]),([w11,w3,w2,w0,w22],[6,3,4,7,2,1,5,21,29,40]),([w3,w2,w1,w46,w10],[6,3,5,2,7,1,16,40,10,12,37]),([w35,w2,w1,w4,w21],[4,12,11,2,3,1,14,5,40,0]),([w6,w2,w1,w72,w0],[2,4,14,13,3,8,1,6,7,39,0]),([w3,w5,w0,w54],[8,6,15,3,17,2,62,39,36,0]),([w3,w1,w222,w5,w0],[8,5,13,3,2,36,9,39])]
noncomputable def s4_G4x36:=[([w3,w2,w1,w17,w0],[1,5,3,2,4,13,11,19,8,15,6,7]),([w35,w20,w2,w1,w0],[2,11,3,4,8,5,13,21,1,7,44]),([w152,w3,w2,w1,w0],[2,7,3,6,1,13,5,16,29,37,38]),([w3,w2,w1,w47,w9],[3,7,1,4,18,15,11,36,6,12,37]),([w18,w34,w3,w1,w0],[3,1,5,2,15,6,4,36,19,22,0]),([w3,w2,w1,w217,w0],[6,3,4,5,16,20,19,9,2,10,1,40,38,37]),([w3,w202,w2,w1,w0],[8,10,4,1,5,12,11,54,37,36]),([w28,w1,w0,w21],[7,4,11,3,9,1,12,8,20,5,42,44,0]),([w6,w2,w1,w4,w21],[4,12,11,2,3,25,14,6,55]),([w81,w2,w1,w0,w4],[4,7,3,9,1,2,6,20,5,41,36,0]),([w36,w2,w1,w4,w22],[6,2,1,4,3,9,5,13,40,0]),([w18,w12,w3,w1,w0],[3,1,18,2,7,10,6,4,16,14,36,38,0]),([w3,w28,w1,w0,w21],[7,4,25,1,11,3,12,8,5,0]),([w3,w2,w1,w64,w0],[8,2,4,5,13,20,21,3,37,14,38,36,0])]
noncomputable def s4_G4x37:=[([w84,w2,w1,w8,w0],[9,6,13,3,4,19,1,20,37,38,0]),([w166,w3,w2,w1,w0],[2,1,6,7,3,16,13,5,27,37,38]),([w11,w2,w8,w0,w4],[6,12,10,4,1,2,3,21,5,37,38,0]),([w15,w32,w2,w0],[6,15,9,1,3,7,19,4,17,38]),([w2,w29,w0,w22],[6,2,9,1,7,3,11,8,21,13,41,43,0]),([w3,w2,w29,w0,w22],[6,2,17,7,4,1,8,10,13,0]),([w6,w1,w106,w0],[2,4,3,8,13,5,39,67,1,0]),([w3,w2,w1,w72,w0],[3,1,5,2,4,13,39,8,6,7,0]),([w37,w3,w2,w0,w41],[8,4,7,3,1,5,24,27,40]),([w128,w2,w1,w0,w21],[7,4,3,1,9,12,11,2,6,5,0])]
noncomputable def s4_G4x38:=[([w84,w2,w1,w0],[6,3,1,9,4,19,50,10,52,0]),([w24,w91,w2,w1,w0],[1,4,7,13,11,2,6,8,52]),([w6,w2,w1,w17,w0],[11,2,19,4,5,13,8,1,6,7]),([w33,w3,w2,w17,w0],[1,5,3,4,2,19,15,11,21,24,12,7,40]),([w3,w2,w1,w138,w0],[3,2,10,5,13,4,8,9,7,40,0]),([w30,w3,w2,w27,w0],[2,1,5,39,4,3]),([w16,w91,w2,w1,w0],[23,8,7,4,13,3,6,1,2,20,38]),([w36,w2,w1,w4],[6,2,9,7,13,3,1,4,40,0]),([w36,w2,w1,w8,w4],[6,2,13,3,1,7,37,40]),([w11,w3,w2,w8,w0],[4,6,1,2,5,12,37,10,21,29]),([w3,w26,w1,w0,w142],[8,4,3,1,5,10,7,13,67,38,0]),([w11,w20,w3,w2,w0],[6,5,1,4,2,7,10,3,12,37,0]),([w6,w2,w1,w106,w0],[4,8,3,5,13,14,1,43,7,0]),([w6,w2,w1,w64,w0],[2,4,14,13,39,3,0]),([w31,w2,w1,w0,w52],[2,7,4,1,12,42,10,9,5,40,0]),([w32,w2,w1,w0,w53],[6,4,2,1,9,7,30,13,41,40,0]),([w57,w2,w1,w0],[3,2,12,5,1,4,11,42,54,37,0]),([w3,w57,w2,w1,w0],[10,12,5,1,4,2,8,6,36])]
noncomputable def s4_G4x39:=[([w2,w1,w8,w0,w65],[6,4,8,10,19,3,11,1,37,38,0]),([w3,w2,w1,w0,w75],[3,2,7,4,1,5,11,8,6,12,13]),([w3,w2,w27,w8,w0],[2,4,1,13,39,8,5,36,0]),([w3,w61,w1,w5,w0],[3,1,2,5,15,4,39,7,13,38]),([w3,w26,w1,w17,w0],[1,13,4,3,2,39,8,5,0]),([w26,w1,w0,w4],[16,2,4,11,8,3,18,1,6,5,39,41,0]),([w3,w26,w1,w0,w4],[2,4,10,1,6,39,8,18,38,0]),([w2,w26,w1,w0,w4],[16,4,8,3,18,1,6,5]),([w12,w20,w2,w1,w0],[14,18,16,4,3,2,8,6,7,42,0]),([w60,w1,w0,w4],[6,7,11,4,8,3,9,1,2,13,41,43,0]),([w2,w60,w1,w0,w4],[7,4,8,3,9,1,6,13]),([w3,w60,w1,w0,w4],[2,7,4,10,6,9,1,8,13,38,0]),([w77,w2,w1,w0],[2,3,4,7,1,5,44,69,54,46]),([w3,w92,w2,w1,w0],[6,3,7,4,5,2,1,10,40,36,0]),([w37,w3,w5,w0,w9],[8,12,10,4,3,1,14,5,38,0]),([w38,w3,w1,w0,w41],[8,2,10,3,1,5,24,32,40]),([w32,w2,w1,w0,w9],[3,4,8,19,1,14,10,6,50,38,0]),([w131,w2,w1,w0,w9],[3,4,8,7,1,14,10,25,6,13,38,0])]
noncomputable def s4_G4x40:=[([w2,w1,w8,w0,w48],[10,2,4,19,8,7,14,23,3,1,43]),([w189,w3,w2,w5,w0],[8,1,13,4,2,39,16,38]),([w3,w2,w1,w0,w226],[6,3,7,4,10,20,9,5,1,41,37]),([w2,w1,w0,w53],[6,7,11,4,3,9,1,2,36,13,41,43,0]),([w50,w12,w1,w0,w4],[4,2,11,12,6,3,9,1,26,36,0]),([w3,w2,w1,w0,w53],[6,7,2,4,5,1,8,12,13,36]),([w6,w31,w2,w1,w0],[2,7,4,11,23,5,8,1,46]),([w67,w2,w1,w0],[11,2,7,4,3,5,14,13,42,37,0]),([w149,w2,w1,w0,w74],[6,4,7,11,8,3,13,41]),([w112,w37,w3,w2,w0],[8,4,7,1,3,27,12,2,5,14,0])]
noncomputable def s4_G4x41:=[([w24,w1,w8,w17,w0],[1,13,19,4,46,39,0]),([w42,w2,w1,w0,w21],[4,7,2,10,3,12,14,1,20,28,40]),([w12,w3,w1,w0,w21],[4,7,3,2,10,12,1,14,20,26,40]),([w19,w3,w2,w63,w0],[3,1,5,6,4,19,2,7,20,36,37]),([w6,w2,w27,w0],[15,2,4,7,3,8,5,17,13,1,42,39]),([w58,w2,w0,w4],[6,4,11,7,1,9,12,2,41,42,5,47]),([w3,w58,w2,w0,w4],[4,6,2,7,1,12,9,8,10,47]),([w31,w2,w1,w8,w0],[3,1,15,5,2,13,38,7,36,0]),([w3,w2,w1,w0,w142],[8,4,3,1,5,7,6,12,13,37]),([w11,w20,w2,w0,w4],[6,11,12,1,7,4,3,21,5,37,38,0]),([w114,w2,w1,w0,w4],[2,4,11,8,6,3,20,9,1,21,13,41,42,0]),([w2,w1,w0,w4,w52],[11,4,12,2,42,6,9,1,23,0]),([w6,w2,w107,w0],[4,7,2,3,8,5,17,13,39,9,66,0]),([w3,w2,w1,w0,w141],[8,2,10,4,7,5,3,1,40,0]),([w38,w3,w5,w0,w10],[8,6,7,2,3,5,9,1,38,36,0]),([w3,w2,w102,w0,w41],[8,3,1,14,10,4,2,25,6,13,0])]
noncomputable def s4_G4x42:=[([w12,w7,w1,w0,w4],[4,6,7,2,11,3,1,20,12,14,37,36,0]),([w3,w2,w136,w17,w0],[1,3,19,2,15,8,6,4,17,12,7,0]),([w30,w2,w1,w17,w0],[5,1,2,3,4,13,11,19,15,20,21,40]),([w34,w3,w1,w17,w0],[1,5,3,2,4,11,15,19,20,24,6,10,40]),([w3,w2,w135,w1,w0],[8,18,3,10,7,5,6,17,37,40,0]),([w14,w43,w2,w1,w0],[16,18,4,1,3,2,5,36,37,0]),([w12,w16,w1,w0,w4],[4,6,7,1,20,11,2,3,12,14,37,36,0]),([w34,w2,w1,w0,w4],[4,19,3,9,1,2,8,6,10,5,41,52]),([w43,w2,w1,w8,w0],[6,3,5,2,1,8,10,37,7,28]),([w43,w2,w1,w0,w22],[6,3,4,7,5,1,2,11,21,28,40]),([w3,w26,w1,w0,w9],[3,10,4,8,1,14,40,5,36,38,0]),([w2,w1,w0,w4,w143],[6,12,11,4,1,9,14,36,0]),([w11,w2,w0,w4,w22],[6,11,4,1,9,41,5,0]),([w30,w2,w1,w0,w4],[15,4,1,8,2,3,20,18,21,5,37,40,41,42,0]),([w32,w2,w1,w0,w4],[2,4,6,1,9,41,5,40,37,0]),([w6,w92,w2,w1,w0],[6,7,4,2,14,5,36,0]),([w6,w77,w2,w1,w0],[2,4,7,23,5,46,1,36]),([w32,w2,w1,w17,w0],[1,13,4,3,2,50,6,9,0]),([w38,w85,w2,w1,w0],[4,7,1,9,8,3,11,61])]
noncomputable def s4_D4:=(BN (BN (BN (BN (BL s4_G4x0) (BN (BN (BL s4_G4x1) (BL s4_G4x2)) (BL s4_G4x3))) (BN (BN (BN (BL s4_G4x4) (BL s4_G4x5)) (BN (BL s4_G4x6) (BL s4_G4x7))) (BN (BN (BL s4_G4x8) (BL s4_G4x9)) (BN (BL s4_G4x10) (BL s4_G4x11))))) (BN (BN (BN (BL s4_G4x12) (BL s4_G4x13)) (BL s4_G4x14)) (BN (BN (BL s4_G4x15) (BL s4_G4x16)) (BN (BL s4_G4x17) (BL s4_G4x18))))) (BN (BN (BN (BN (BL s4_G4x19) (BL s4_G4x20)) (BN (BL s4_G4x21) (BL s4_G4x22))) (BN (BN (BN (BL s4_G4x23) (BL s4_G4x24)) (BN (BL s4_G4x25) (BL s4_G4x26))) (BN (BN (BL s4_G4x27) (BL s4_G4x28)) (BN (BL s4_G4x29) (BL s4_G4x30))))) (BN (BN (BN (BL s4_G4x31) (BL s4_G4x32)) (BN (BL s4_G4x33) (BL s4_G4x34))) (BN (BN (BN (BL s4_G4x35) (BL s4_G4x36)) (BN (BL s4_G4x37) (BL s4_G4x38))) (BN (BN (BL s4_G4x39) (BL s4_G4x40)) (BN (BL s4_G4x41) (BL s4_G4x42)))))))
set_option maxHeartbeats 0 in theorem s4_C4x0 : K true s4_T s4_t 3 s4_D3 s4_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x1 : K true s4_T s4_t 3 s4_D3 s4_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x2 : K true s4_T s4_t 3 s4_D3 s4_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x3 : K true s4_T s4_t 3 s4_D3 s4_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x4 : K true s4_T s4_t 3 s4_D3 s4_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x5 : K true s4_T s4_t 3 s4_D3 s4_G4x5 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x6 : K true s4_T s4_t 3 s4_D3 s4_G4x6 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x7 : K true s4_T s4_t 3 s4_D3 s4_G4x7 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x8 : K true s4_T s4_t 3 s4_D3 s4_G4x8 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x9 : K true s4_T s4_t 3 s4_D3 s4_G4x9 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x10 : K true s4_T s4_t 3 s4_D3 s4_G4x10 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x11 : K true s4_T s4_t 3 s4_D3 s4_G4x11 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x12 : K true s4_T s4_t 3 s4_D3 s4_G4x12 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x13 : K true s4_T s4_t 3 s4_D3 s4_G4x13 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x14 : K true s4_T s4_t 3 s4_D3 s4_G4x14 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x15 : K true s4_T s4_t 3 s4_D3 s4_G4x15 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x16 : K true s4_T s4_t 3 s4_D3 s4_G4x16 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x17 : K true s4_T s4_t 3 s4_D3 s4_G4x17 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x18 : K true s4_T s4_t 3 s4_D3 s4_G4x18 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x19 : K true s4_T s4_t 3 s4_D3 s4_G4x19 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x20 : K true s4_T s4_t 3 s4_D3 s4_G4x20 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x21 : K true s4_T s4_t 3 s4_D3 s4_G4x21 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x22 : K true s4_T s4_t 3 s4_D3 s4_G4x22 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x23 : K true s4_T s4_t 3 s4_D3 s4_G4x23 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x24 : K true s4_T s4_t 3 s4_D3 s4_G4x24 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x25 : K true s4_T s4_t 3 s4_D3 s4_G4x25 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x26 : K true s4_T s4_t 3 s4_D3 s4_G4x26 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x27 : K true s4_T s4_t 3 s4_D3 s4_G4x27 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x28 : K true s4_T s4_t 3 s4_D3 s4_G4x28 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x29 : K true s4_T s4_t 3 s4_D3 s4_G4x29 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x30 : K true s4_T s4_t 3 s4_D3 s4_G4x30 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x31 : K true s4_T s4_t 3 s4_D3 s4_G4x31 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x32 : K true s4_T s4_t 3 s4_D3 s4_G4x32 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x33 : K true s4_T s4_t 3 s4_D3 s4_G4x33 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x34 : K true s4_T s4_t 3 s4_D3 s4_G4x34 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x35 : K true s4_T s4_t 3 s4_D3 s4_G4x35 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x36 : K true s4_T s4_t 3 s4_D3 s4_G4x36 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x37 : K true s4_T s4_t 3 s4_D3 s4_G4x37 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x38 : K true s4_T s4_t 3 s4_D3 s4_G4x38 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x39 : K true s4_T s4_t 3 s4_D3 s4_G4x39 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x40 : K true s4_T s4_t 3 s4_D3 s4_G4x40 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x41 : K true s4_T s4_t 3 s4_D3 s4_G4x41 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x42 : K true s4_T s4_t 3 s4_D3 s4_G4x42 = true := rfl
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := (LN (LN (LN (LN (LL s4_B s4_W s4_I3 s4_C4x0) (LN (LN (LL s4_B s4_W s4_I3 s4_C4x1) (LL s4_B s4_W s4_I3 s4_C4x2)) (LL s4_B s4_W s4_I3 s4_C4x3))) (LN (LN (LN (LL s4_B s4_W s4_I3 s4_C4x4) (LL s4_B s4_W s4_I3 s4_C4x5)) (LN (LL s4_B s4_W s4_I3 s4_C4x6) (LL s4_B s4_W s4_I3 s4_C4x7))) (LN (LN (LL s4_B s4_W s4_I3 s4_C4x8) (LL s4_B s4_W s4_I3 s4_C4x9)) (LN (LL s4_B s4_W s4_I3 s4_C4x10) (LL s4_B s4_W s4_I3 s4_C4x11))))) (LN (LN (LN (LL s4_B s4_W s4_I3 s4_C4x12) (LL s4_B s4_W s4_I3 s4_C4x13)) (LL s4_B s4_W s4_I3 s4_C4x14)) (LN (LN (LL s4_B s4_W s4_I3 s4_C4x15) (LL s4_B s4_W s4_I3 s4_C4x16)) (LN (LL s4_B s4_W s4_I3 s4_C4x17) (LL s4_B s4_W s4_I3 s4_C4x18))))) (LN (LN (LN (LN (LL s4_B s4_W s4_I3 s4_C4x19) (LL s4_B s4_W s4_I3 s4_C4x20)) (LN (LL s4_B s4_W s4_I3 s4_C4x21) (LL s4_B s4_W s4_I3 s4_C4x22))) (LN (LN (LN (LL s4_B s4_W s4_I3 s4_C4x23) (LL s4_B s4_W s4_I3 s4_C4x24)) (LN (LL s4_B s4_W s4_I3 s4_C4x25) (LL s4_B s4_W s4_I3 s4_C4x26))) (LN (LN (LL s4_B s4_W s4_I3 s4_C4x27) (LL s4_B s4_W s4_I3 s4_C4x28)) (LN (LL s4_B s4_W s4_I3 s4_C4x29) (LL s4_B s4_W s4_I3 s4_C4x30))))) (LN (LN (LN (LL s4_B s4_W s4_I3 s4_C4x31) (LL s4_B s4_W s4_I3 s4_C4x32)) (LN (LL s4_B s4_W s4_I3 s4_C4x33) (LL s4_B s4_W s4_I3 s4_C4x34))) (LN (LN (LN (LL s4_B s4_W s4_I3 s4_C4x35) (LL s4_B s4_W s4_I3 s4_C4x36)) (LN (LL s4_B s4_W s4_I3 s4_C4x37) (LL s4_B s4_W s4_I3 s4_C4x38))) (LN (LN (LL s4_B s4_W s4_I3 s4_C4x39) (LL s4_B s4_W s4_I3 s4_C4x40)) (LN (LL s4_B s4_W s4_I3 s4_C4x41) (LL s4_B s4_W s4_I3 s4_C4x42)))))))
noncomputable def s4_G5x0:=[([w39,w25,w3,w2,w1,w0],[8,7,10,18,5,37,6,1,3,4,11,19,26,12,36,38,0]),([w39,w15,w3,w2,w1,w0],[3,7,15,5,10,53,6,1,8,4,21,9,26,12,37,38,40,0]),([w2,w29,w1,w0,w4],[6,2,9,1,12,41,11,8,64,4,3,13,42,57,0]),([w3,w2,w29,w1,w0,w4],[6,2,1,18,12,41,9,8,4,57,13,0]),([w25,w2,w7,w1,w0],[18,51,2,7,5,1,3,11,8,37,4,19,12,36,0]),([w15,w16,w2,w1,w0],[1,53,14,15,2,3,8,12,7,37,4,38,50,0]),([w33,w3,w2,w7,w1,w0],[5,1,3,2,15,7,4,11,37,36,38,53,46,0]),([w3,w2,w1,w8,w0,w10],[6,2,5,3,38,49,9,10,7,37,0]),([w11,w3,w2,w1,w0,w4],[6,10,12,1,2,18,4,9,3,5,37,40,38,0])]
noncomputable def s4_G5x1:=[([w24,w3,w2,w1,w0,w10],[7,5,6,8,10,3,2,37,11,19,9,17,4,1,38,40,0]),([w40,w24,w3,w2,w1,w0],[8,6,7,1,13,37,4,5,3,2,11,19,27,38,36,0]),([w3,w2,w136,w7,w1,w0],[1,5,3,2,7,51,18,11,8,6,4,0]),([w3,w2,w7,w1,w0,w10],[3,2,7,18,16,5,15,11,8,6,17,4,1,37,36,0]),([w40,w3,w2,w7,w1,w0],[3,2,1,16,13,51,4,5,11,8,6,7,27,0]),([w14,w3,w2,w1,w0,w10],[16,18,6,3,7,5,10,8,2,37,20,17,4,1,0]),([w40,w14,w3,w2,w1,w0],[3,6,16,1,7,13,52,4,5,8,2,20,27,37,36,40,0]),([w16,w3,w2,w1,w0,w10],[7,14,8,2,5,3,6,36,20,19,9,15,17,4,1,38,37,0]),([w40,w16,w3,w2,w1,w0],[8,2,15,7,23,1,38,4,5,3,6,20,19,27,36,37,0]),([w11,w3,w2,w1,w0],[3,6,1,5,12,10,2,57,41,4,21,36,49,0])]
noncomputable def s4_G5x2:=[([w3,w2,w1,w27,w0],[3,2,1,5,8,15,36,39,66,0]),([w25,w3,w2,w1,w0,w9],[10,1,8,7,12,3,4,37,11,19,14,25,6,5,36,40,0]),([w15,w3,w2,w1,w0,w9],[15,1,14,10,7,3,12,8,4,37,21,25,6,5,0])]
noncomputable def s4_G5x3:=[([w6,w2,w1,w5,w0],[3,8,14,13,2,4,45,39,43,44,1,0]),([w3,w2,w1,w0,w9,w41],[8,3,4,7,1,14,10,25,2,12,5,60,0]),([w6,w3,w2,w1,w5,w0],[2,4,14,39,13,8,1,28,6,7,0]),([w3,w1,w5,w0,w9],[8,3,14,2,4,10,1,45,15,36,38,39,0]),([w3,w2,w1,w5,w0,w9],[3,8,1,4,36,14,45,10,38,0]),([w3,w2,w96,w1,w0],[8,4,7,13,1,3,2,45,38,37,0])]
noncomputable def s4_G5x4:=[([w24,w3,w1,w5,w0],[1,39,4,8,13,5,2,6,10,3,15,11,36,38,0]),([w3,w2,w7,w1,w5,w0],[1,5,3,4,36,13,37,15,38,39,0]),([w14,w3,w1,w5,w0],[39,18,13,2,3,4,6,10,36,38,20,52,0]),([w14,w3,w2,w1,w5,w0],[1,4,13,3,18,36,39,2,6,38,0]),([w2,w1,w5,w0,w4],[1,3,8,9,2,4,45,41,42,5,0]),([w3,w2,w1,w5,w0,w4],[2,4,1,18,9,8,6,7,5,37,36,38,40,0]),([w3,w2,w1,w5,w17,w0],[1,13,3,4,2,8,5,15,16,37,0]),([w3,w2,w1,w5,w0],[3,1,8,5,2,4,45,36,13,39,38,0]),([w38,w3,w2,w1,w0],[8,4,7,1,5,6,3,60,37,2,45,36,0]),([w39,w3,w1,w5,w0],[3,8,18,13,4,2,10,36,45,15,6,1,39,38,0]),([w3,w2,w1,w103,w0],[3,2,10,5,8,13,4,45,36,18,37,0])]
noncomputable def s4_G5x5:=[([w40,w3,w2,w5,w0],[3,8,1,13,2,4,7,38,45,16,12,5,39,36,0]),([w23,w3,w2,w1,w0],[8,10,2,7,4,3,13,45,1,37,38,36,0]),([w3,w2,w70,w1,w0],[3,1,5,4,7,8,2,37,38,40,0]),([w3,w2,w61,w1,w0],[3,4,7,1,5,15,37,53,75,51,0]),([w19,w3,w2,w1,w0,w9],[8,1,3,4,36,14,45,6,38,0]),([w112,w3,w2,w1,w0,w9],[8,3,4,7,1,12,14,10,25,6,13,45,38,0]),([w14,w19,w3,w2,w1,w0],[1,18,3,4,36,39,15,52,5,0]),([w3,w2,w1,w8,w5,w0],[1,13,3,2,38,5,37,16,36,39,0]),([w15,w18,w3,w2,w1,w0],[5,1,2,3,38,39,16,36,46,0]),([w19,w3,w2,w1,w0,w4],[18,6,4,15,41,2,7,9,8,24,5,37,0]),([w6,w19,w3,w2,w1,w0],[6,4,5,43,15,47,8,1,2,7,28,24,36,0]),([w30,w3,w2,w1,w5,w0],[1,5,8,2,4,13,3,15,16,36,38,37,0])]
noncomputable def s4_G5x6:=[([w25,w2,w1,w0,w4],[2,41,18,7,6,1,12,11,8,37,4,3,64,42,57,0]),([w15,w2,w1,w0,w4],[15,2,1,9,7,3,12,37,6,4,8,49,53,38,42,57,64,0]),([w6,w19,w2,w1,w0],[43,6,5,3,4,11,14,60,44,1,2,22,37,36,47,45,0]),([w3,w2,w1,w0,w66],[2,8,7,10,64,37,6,18,38,19,36,0]),([w25,w3,w2,w5,w0],[18,39,2,8,13,1,4,12,7,3,16,19,38,36,0]),([w3,w2,w1,w0,w46],[3,2,10,7,57,37,1,21,36,41,49,0]),([w15,w3,w2,w5,w0],[39,1,13,4,3,2,12,7,38,36,21,53,0])]
noncomputable def s4_G5x7:=[([w11,w2,w1,w0,w4],[6,11,9,1,12,3,2,57,41,4,21,5,42,49,0]),([w86,w2,w1,w0],[37,1,4,7,9,38,3,6,10,53,36,70,0]),([w110,w3,w2,w1,w0,w10],[8,3,10,2,5,6,9,17,7,12,13,45,36,0]),([w3,w2,w1,w0,w10,w22],[6,2,3,5,7,16,9,8,10,17,4,1,57,0]),([w3,w2,w1,w71,w0],[3,1,2,10,8,5,4,13,37,36,40,0]),([w18,w3,w2,w1,w0,w10],[8,5,3,2,38,45,9,14,12,36,0]),([w19,w3,w2,w7,w1,w0],[1,5,3,4,36,51,2,6,37,0]),([w15,w19,w3,w2,w0],[1,5,47,3,4,38,6,10,16,2,7,12,22,36,39,53,0])]
noncomputable def s4_G5x8:=[([w19,w2,w1,w0,w4],[41,9,6,11,4,3,1,60,42,2,22,5,45,0]),([w3,w2,w1,w0,w41],[8,3,5,1,10,2,7,4,45,6,12,13,37,60,59,0]),([w19,w3,w2,w0,w10],[8,6,15,5,16,3,17,4,38,18,7,2,12,60,47,36,45,63]),([w3,w2,w5,w0,w10],[8,3,5,4,2,7,45,16,18,17,38,36,39,0]),([w33,w3,w2,w1,w0],[3,2,5,1,15,7,51,12,36,46,4,11,21,40,53,37,0]),([w3,w2,w1,w0,w74],[8,6,4,7,15,5,38,18,3,60,37,45,0]),([w43,w3,w2,w1,w0,w10],[6,10,8,16,18,7,5,2,3,17,4,1,37,0]),([w3,w95,w2,w1,w0,w10],[8,3,5,7,14,6,9,2,60,17,12,13,36,0])]
noncomputable def s4_G5x9:=[([w3,w2,w1,w63,w0],[3,2,10,1,5,16,37,52,77,50,0]),([w3,w2,w1,w0,w54],[3,15,16,6,8,14,63,38,36,7,37,0]),([w18,w3,w1,w0,w9],[8,7,14,1,3,12,15,2,36,10,16,4,6,59,46,38,45,63]),([w13,w2,w1,w0,w4],[42,3,7,12,11,1,41,6,63,2,4,5,0]),([w18,w2,w1,w0,w4],[42,1,12,7,2,3,9,41,59,4,22,5,45,0]),([w3,w13,w2,w1,w0,w4],[6,7,15,1,12,41,19,9,8,2,4,5,37,40,0]),([w3,w2,w1,w0,w73],[3,2,10,7,23,59,8,36,16,1,37,45,0])]
noncomputable def s4_G5x10:=[([w20,w3,w2,w1,w0,w4],[6,1,2,4,37,18,49,8,38,0]),([w51,w3,w2,w1,w0,w4],[6,2,7,4,1,12,9,8,10,13,49,38,0]),([w3,w2,w1,w0,w10,w41],[8,3,10,2,5,9,6,17,7,4,1,59,0]),([w88,w2,w1,w0],[37,2,10,36,3,1,5,12,7,9,52,38,71,0]),([w20,w3,w2,w1,w0,w9],[10,14,1,8,4,3,7,38,11,21,16,25,6,5,36,37,0]),([w3,w13,w5,w0],[3,5,8,36,6,15,2,1,13,62,24,17,39,0])]
noncomputable def s4_G5x11:=[([w3,w2,w7,w1,w0],[4,7,1,5,3,2,37,48,51,36,0]),([w18,w3,w2,w1,w0,w4],[1,2,7,42,12,16,6,4,9,8,24,5,37,0]),([w6,w2,w44,w1,w0],[4,7,14,13,2,37,48,44,3,1,43,0]),([w3,w2,w102,w1,w0,w9],[8,3,1,14,10,12,25,6,4,59,13,38,0]),([w34,w3,w2,w1,w8,w0],[1,5,6,3,4,16,13,2,19,37,38,36,52,47,0]),([w6,w2,w1,w4],[2,6,7,4,5,37,12,1,9,14,13,40,0]),([w3,w90,w2,w1,w0],[2,10,7,4,5,1,3,36,48,38,0])]
noncomputable def s4_G5x12:=[([w6,w2,w7,w1,w0],[4,7,11,2,14,13,3,37,48,8,1,43,36,51,0]),([w35,w3,w2,w7,w1,w0],[7,4,3,2,15,5,1,11,10,48,44,0]),([w6,w16,w2,w1,w0],[4,44,7,14,2,15,8,13,37,3,1,55,43,0]),([w6,w93,w2,w1,w0],[4,7,44,14,2,37,13,55,3,8,9,43,0]),([w3,w2,w44,w1,w0],[3,4,7,1,5,2,37,48,44,38,0]),([w35,w3,w2,w1,w0],[10,2,7,4,3,5,48,44,1,13,38,37,0]),([w3,w2,w1,w8,w0,w22],[6,2,1,5,3,19,4,7,13,49,41,0])]
noncomputable def s4_G5x13:=[([w6,w2,w1,w8,w0],[2,10,19,4,14,13,3,37,49,8,1,44,50,38,0]),([w34,w3,w2,w1,w0],[3,4,1,5,16,6,50,10,38,47,2,20,19,40,52,37,0]),([w3,w2,w1,w0,w22],[6,2,5,1,3,7,4,49,8,12,13,41,36,58,57,0]),([w3,w26,w1,w0],[8,2,10,4,1,38,13,3,16,39,67,0]),([w3,w2,w26,w1,w0],[8,4,1,3,16,13,38,39,67,0]),([w20,w2,w1,w0,w4],[41,2,4,6,11,58,16,8,37,3,1,18,21,42,49,0]),([w51,w2,w1,w0,w4],[6,4,11,41,7,1,9,8,12,3,21,13,58,42,49,0]),([w12,w3,w2,w1,w0],[3,4,7,18,14,6,56,42,2,1,20,38,48,0]),([w30,w3,w2,w1,w0],[2,4,1,5,8,15,16,39,38,36,3,20,21,40,0]),([w3,w2,w1,w0,w9,w21],[7,3,12,15,4,1,11,14,8,25,2,18,56,0]),([w42,w3,w2,w1,w0],[2,10,4,7,1,14,8,55,3,18,38,48,37,0])]
noncomputable def s4_G5x14:=[([w3,w2,w1,w45,w0],[3,2,10,14,13,4,37,49,43,9,36,0]),([w37,w3,w2,w1,w0,w9],[8,3,1,14,10,12,4,25,2,5,36,40,38,0])]
noncomputable def s4_G5x15:=[([w124,w3,w2,w7,w1,w0],[1,5,4,3,2,7,11,8,51,6,0]),([w39,w3,w2,w1,w8,w0],[3,4,5,15,50,13,6,1,19,8,9,10,26,7,0]),([w3,w2,w1,w0,w49],[8,6,4,7,5,10,2,58,38,3,14,36,49,0]),([w6,w2,w1,w45,w0],[2,11,14,13,4,37,49,3,43,9,44,0]),([w32,w2,w1,w0],[6,3,38,9,2,4,13,1,50,10,61,19,0]),([w3,w32,w2,w1,w0],[6,4,1,2,13,38,16,10,50,61,47,0])]
noncomputable def s4_G5x16:=[([w24,w2,w1,w8,w0],[1,50,4,6,13,9,3,19,8,2,11,10,37,38,0]),([w3,w2,w7,w1,w8,w0],[1,5,2,4,37,13,15,36,51,50,38,0]),([w3,w58,w2,w0],[38,2,5,1,10,36,4,7,8,47,76,0]),([w16,w2,w1,w8,w0],[50,14,13,3,2,4,15,19,8,37,38,20,0]),([w16,w3,w2,w1,w8,w0],[1,4,13,2,14,37,3,38,8,15,36,0]),([w3,w2,w1,w8,w0],[2,10,1,5,3,4,13,37,49,50,38,0]),([w2,w1,w0,w4,w21],[7,12,11,2,9,1,3,4,42,6,14,41,48,56,0]),([w3,w2,w1,w0,w4,w21],[7,10,12,2,4,9,1,3,6,14,55,0]),([w3,w2,w1,w5,w0,w41],[8,3,1,5,2,4,10,7,13,45,0])]
noncomputable def s4_G5x17:=[([w6,w13,w2,w1,w0],[44,3,14,7,6,43,63,1,2,4,37,0]),([w6,w18,w2,w1,w0],[44,23,3,2,5,59,46,38,1,6,4,22,37,45,43,0]),([w36,w3,w2,w1,w8,w0],[6,2,13,3,4,16,1,19,10,7,49,43,0]),([w43,w3,w2,w1,w0],[6,4,7,1,5,8,10,2,58,3,36,49,37,0]),([w6,w3,w13,w2,w1,w0],[6,7,5,14,44,16,8,1,11,28,2,4,12,37,38,0]),([w3,w2,w99,w1,w0],[2,10,4,7,5,1,3,36,38,40,0])]
noncomputable def s4_G5x18:=[([w20,w2,w7,w1,w0],[51,5,1,3,4,2,16,11,8,36,37,21,0]),([w16,w20,w3,w2,w1,w0],[1,14,2,4,37,15,51,50,0]),([w122,w3,w2,w1,w8,w0],[1,23,2,4,3,5,6,50,19,8,7,0]),([w6,w2,w100,w1,w0],[2,11,43,5,4,37,14,58,8,3,1,44,0]),([w36,w3,w2,w1,w0],[6,7,4,3,2,13,49,23,43,1,36,37,0]),([w39,w20,w3,w2,w1,w0],[8,4,16,10,5,18,36,6,1,3,7,11,21,26,38,37,0]),([w15,w3,w2,w1,w5,w0],[5,1,2,3,38,13,39,4,7,36,0]),([w3,w2,w1,w5,w0,w10],[8,3,5,2,38,45,9,14,7,36,0]),([w38,w3,w2,w1,w0,w10],[8,3,5,7,14,6,2,9,17,4,1,38,40,36,0])]
noncomputable def s4_G5x19:=[([w3,w2,w1,w0,w21],[7,4,10,2,3,14,1,12,42,48,8,6,5,38,55,56,0]),([w3,w2,w7,w1,w0,w21],[7,4,1,3,2,12,11,14,10,15,5,48,42,0]),([w6,w20,w2,w1,w0],[2,43,11,5,4,16,8,14,37,3,1,58,44,0]),([w28,w2,w1,w0,w4],[4,42,1,6,12,9,65,8,2,3,5,41,56,0]),([w50,w2,w1,w0,w4],[4,42,2,1,12,9,11,8,55,6,3,20,5,41,48,0]),([w3,w28,w2,w1,w0,w4],[7,4,6,1,42,12,9,8,2,56,5,0]),([w50,w3,w2,w1,w0,w4],[4,10,2,7,12,6,9,1,8,5,48,36,0])]
noncomputable def s4_G5x20:=[([w24,w2,w1,w0,w4],[4,42,1,6,12,7,11,9,8,2,37,3,65,41,56,0]),([w20,w3,w2,w7,w1,w0],[1,5,2,4,37,3,36,8,15,38,0]),([w2,w7,w1,w0,w4],[7,4,3,18,11,48,12,2,1,37,36,41,51,55,0]),([w3,w2,w7,w1,w0,w4],[4,7,2,1,37,12,55,3,15,36,48,0]),([w3,w2,w1,w17,w0],[1,5,3,2,4,15,16,13,39,11,19,8,6,7,50,51,40,0]),([w3,w2,w7,w1,w17,w0],[1,5,4,3,2,13,11,15,7,50,39,38,0]),([w3,w2,w1,w0,w47],[3,4,7,6,10,18,37,56,20,38,42,48,0]),([w14,w2,w1,w0,w4],[16,4,6,1,18,10,3,37,12,2,8,48,36,52,41,56,65,0]),([w16,w2,w1,w0,w4],[42,4,2,1,12,55,9,8,37,3,15,20,41,48,0]),([w16,w3,w2,w1,w0,w4],[4,1,12,2,37,48,8,7,15,36,0]),([w15,w3,w2,w1,w0,w10],[6,15,5,3,38,2,49,9,12,37,0]),([w128,w3,w2,w1,w0,w9],[7,4,8,15,1,10,14,12,3,25,6,5,55,37,0]),([w111,w3,w2,w1,w0,w9],[4,3,7,15,1,12,8,11,14,25,6,5,48,37,0]),([w37,w3,w2,w1,w0],[8,2,10,5,1,12,3,59,37,4,36,45,0])]
noncomputable def s4_G5x21:=[([w3,w2,w7,w1,w0,w9],[7,4,3,1,36,12,48,14,10,37,0]),([w14,w3,w2,w1,w0,w9],[4,16,3,1,12,36,48,14,6,37,0]),([w3,w2,w1,w0,w48],[2,10,8,7,4,14,55,36,3,23,38,48,0]),([w3,w2,w1,w0,w65],[4,8,6,7,1,65,12,37,36,11,38,0]),([w14,w20,w2,w1,w0],[18,52,1,16,4,3,8,6,10,37,2,5,36,51,0]),([w2,w1,w0,w4,w22],[6,2,7,4,9,1,3,11,41,12,5,42,49,57,0]),([w3,w2,w1,w0,w4,w22],[6,2,7,4,1,9,3,10,12,5,58,0]),([w89,w3,w2,w1,w5,w0],[5,1,8,2,4,39,13,3,6,7,0]),([w76,w3,w2,w1,w5,w0],[1,3,5,2,4,13,8,39,6,7,45,0]),([w129,w3,w2,w1,w0,w10],[6,2,18,16,7,5,3,8,10,17,12,13,58,37,0]),([w109,w3,w2,w1,w0,w10],[6,3,2,5,7,8,16,9,10,17,12,13,49,37,0]),([w3,w91,w2,w1,w0],[6,4,7,13,1,2,3,49,38,36,0])]
noncomputable def s4_G5x22:=[([w18,w14,w3,w1,w0],[1,46,18,3,2,36,12,7,15,4,10,6,22,38,39,52,0]),([w12,w3,w2,w1,w0,w4],[4,7,6,1,18,12,2,9,3,14,37,40,36,0]),([w3,w2,w27,w0],[36,3,4,1,5,7,2,8,15,39,66,0]),([w18,w3,w2,w1,w8,w0],[5,1,3,2,38,13,50,4,7,37,0]),([w3,w2,w1,w8,w0,w9],[10,1,3,4,15,23,16,19,8,25,6,7,5,37,38,0])]
noncomputable def s4_G5x23:=[([w2,w1,w8,w0,w4],[6,2,9,3,19,49,1,4,37,38,42,50,41,0]),([w3,w2,w1,w8,w0,w4],[2,6,1,4,37,18,49,41,38,0]),([w3,w132,w2,w1,w8,w0],[1,5,6,3,4,50,13,19,8,2,7,0]),([w3,w2,w1,w8,w17,w0],[1,13,2,4,3,19,5,15,6,51,39,36,0]),([w56,w3,w1,w0],[36,1,4,7,5,38,2,10,8,46,74,0]),([w31,w2,w1,w0],[36,3,4,1,7,5,2,51,54,11,0]),([w3,w31,w2,w1,w0],[2,7,4,1,5,36,15,46,54,51,0]),([w12,w2,w1,w0,w4],[4,7,1,9,6,3,12,56,42,2,20,14,41,48,0]),([w6,w18,w3,w2,w1,w0],[2,16,23,5,46,8,1,6,4,28,24,44,38,0]),([w23,w3,w2,w1,w5,w0],[8,3,13,2,4,45,1,10,7,36,38,0]),([w42,w3,w2,w1,w0,w9],[4,7,8,15,1,10,14,12,3,25,2,18,37,0])]
noncomputable def s4_D5:=(BN (BN (BN (BN (BL s4_G5x0) (BN (BL s4_G5x1) (BL s4_G5x2))) (BN (BN (BL s4_G5x3) (BL s4_G5x4)) (BL s4_G5x5))) (BN (BN (BL s4_G5x6) (BL s4_G5x7)) (BL s4_G5x8))) (BN (BN (BN (BL s4_G5x9) (BL s4_G5x10)) (BN (BN (BL s4_G5x11) (BL s4_G5x12)) (BN (BN (BL s4_G5x13) (BL s4_G5x14)) (BN (BL s4_G5x15) (BL s4_G5x16))))) (BN (BN (BL s4_G5x17) (BL s4_G5x18)) (BN (BN (BN (BL s4_G5x19) (BL s4_G5x20)) (BL s4_G5x21)) (BN (BL s4_G5x22) (BL s4_G5x23))))))
set_option maxHeartbeats 0 in theorem s4_C5x0 : K true s4_T s4_t 4 s4_D4 s4_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x1 : K true s4_T s4_t 4 s4_D4 s4_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x2 : K true s4_T s4_t 4 s4_D4 s4_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x3 : K true s4_T s4_t 4 s4_D4 s4_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x4 : K true s4_T s4_t 4 s4_D4 s4_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x5 : K true s4_T s4_t 4 s4_D4 s4_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x6 : K true s4_T s4_t 4 s4_D4 s4_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x7 : K true s4_T s4_t 4 s4_D4 s4_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x8 : K true s4_T s4_t 4 s4_D4 s4_G5x8 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x9 : K true s4_T s4_t 4 s4_D4 s4_G5x9 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x10 : K true s4_T s4_t 4 s4_D4 s4_G5x10 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x11 : K true s4_T s4_t 4 s4_D4 s4_G5x11 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x12 : K true s4_T s4_t 4 s4_D4 s4_G5x12 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x13 : K true s4_T s4_t 4 s4_D4 s4_G5x13 = true := rfl
theorem s4_C5x14 : K true s4_T s4_t 4 s4_D4 s4_G5x14 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x15 : K true s4_T s4_t 4 s4_D4 s4_G5x15 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x16 : K true s4_T s4_t 4 s4_D4 s4_G5x16 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x17 : K true s4_T s4_t 4 s4_D4 s4_G5x17 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x18 : K true s4_T s4_t 4 s4_D4 s4_G5x18 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x19 : K true s4_T s4_t 4 s4_D4 s4_G5x19 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x20 : K true s4_T s4_t 4 s4_D4 s4_G5x20 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x21 : K true s4_T s4_t 4 s4_D4 s4_G5x21 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x22 : K true s4_T s4_t 4 s4_D4 s4_G5x22 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x23 : K true s4_T s4_t 4 s4_D4 s4_G5x23 = true := rfl
theorem s4_I5 : LevelNT true s4_T 5 s4_D5 := (LN (LN (LN (LN (LL s4_B s4_W s4_I4 s4_C5x0) (LN (LL s4_B s4_W s4_I4 s4_C5x1) (LL s4_B s4_W s4_I4 s4_C5x2))) (LN (LN (LL s4_B s4_W s4_I4 s4_C5x3) (LL s4_B s4_W s4_I4 s4_C5x4)) (LL s4_B s4_W s4_I4 s4_C5x5))) (LN (LN (LL s4_B s4_W s4_I4 s4_C5x6) (LL s4_B s4_W s4_I4 s4_C5x7)) (LL s4_B s4_W s4_I4 s4_C5x8))) (LN (LN (LN (LL s4_B s4_W s4_I4 s4_C5x9) (LL s4_B s4_W s4_I4 s4_C5x10)) (LN (LN (LL s4_B s4_W s4_I4 s4_C5x11) (LL s4_B s4_W s4_I4 s4_C5x12)) (LN (LN (LL s4_B s4_W s4_I4 s4_C5x13) (LL s4_B s4_W s4_I4 s4_C5x14)) (LN (LL s4_B s4_W s4_I4 s4_C5x15) (LL s4_B s4_W s4_I4 s4_C5x16))))) (LN (LN (LL s4_B s4_W s4_I4 s4_C5x17) (LL s4_B s4_W s4_I4 s4_C5x18)) (LN (LN (LN (LL s4_B s4_W s4_I4 s4_C5x19) (LL s4_B s4_W s4_I4 s4_C5x20)) (LL s4_B s4_W s4_I4 s4_C5x21)) (LN (LL s4_B s4_W s4_I4 s4_C5x22) (LL s4_B s4_W s4_I4 s4_C5x23))))))
noncomputable def s4_G6x0:=[([w3,w2,w1,w0,w10],[8,6,3,40,2,7,18,14,38,16,37,36,0]),([w3,w2,w1,w5,w0],[8,5,3,1,2,4,36,13,38,45,37,0]),([w25,w3,w2,w1,w0],[37,2,18,38,1,8,7,10,64,3,4,19,36,0]),([w15,w3,w2,w1,w0],[37,15,1,2,5,3,7,57,38,4,21,36,0]),([w19,w3,w2,w1,w0],[38,5,3,1,6,15,4,36,60,2,24,37,0]),([w40,w3,w2,w1,w0],[38,3,2,40,1,13,8,16,6,5,7,37,36,0])]
noncomputable def s4_G6x1:=[([w24,w3,w2,w1,w0],[37,4,1,36,5,8,6,7,3,2,11,10,65,38,0]),([w3,w2,w7,w1,w0],[7,4,1,5,3,2,36,15,37,48,11,38,0]),([w14,w3,w2,w1,w0],[37,16,18,4,1,3,6,36,10,56,2,20,38,0]),([w16,w3,w2,w1,w0],[36,14,4,7,1,2,8,37,15,55,3,20,38,0]),([w6,w3,w2,w1,w0],[37,2,4,40,7,10,14,13,1,36,38,0]),([w39,w3,w2,w1,w0],[36,3,4,40,7,15,18,13,8,1,10,37,38,0]),([w6,w2,w1,w0],[2,11,4,7,40,8,3,14,13,37,1,0]),([w3,w2,w1,w8,w0],[6,1,2,5,3,4,37,16,13,38,49,10,19,36,0])]
noncomputable def s4_G6x2:=[([w3,w13,w2,w1,w0],[36,3,14,38,1,15,6,16,63,7,2,4,37,0]),([w20,w3,w2,w1,w0],[38,5,2,1,10,8,4,37,16,58,3,21,36,0]),([w18,w3,w2,w1,w0],[36,1,3,5,7,2,8,59,16,38,4,24,37,0]),([w3,w2,w1,w0,w9],[8,7,40,3,10,4,12,1,14,36,15,37,38,0]),([w2,w1,w0,w4],[6,7,11,12,40,3,8,2,4,1,9,5,0]),([w3,w2,w1,w0,w4],[6,7,40,2,4,12,1,18,37,36,38,0])]
noncomputable def s4_D6:=(BN (BL s4_G6x0) (BN (BL s4_G6x1) (BL s4_G6x2)))
set_option maxHeartbeats 0 in theorem s4_C6x0 : K true s4_T s4_t 5 s4_D5 s4_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C6x1 : K true s4_T s4_t 5 s4_D5 s4_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C6x2 : K true s4_T s4_t 5 s4_D5 s4_G6x2 = true := rfl
theorem s4_I6 : LevelNT true s4_T 6 s4_D6 := (LN (LL s4_B s4_W s4_I5 s4_C6x0) (LN (LL s4_B s4_W s4_I5 s4_C6x1) (LL s4_B s4_W s4_I5 s4_C6x2)))
noncomputable def s4_G7x0:=[([w3,w2,w1,w0],[8,6,7,4,5,1,3,2,40,10,0])]
noncomputable def s4_D7:=(BL s4_G7x0)
theorem s4_C7x0 : K true s4_T s4_t 6 s4_D6 s4_G7x0 = true := rfl
theorem s4_I7 : LevelNT true s4_T 7 s4_D7 := (LL s4_B s4_W s4_I6 s4_C7x0)
theorem s4_L : LowN true s4_R s4_T 8 := lowSearchT s4_B s4_I7 5 (rfl)
def stop_T : Nat := 0x155e1ddc155e1ddc155e1ddc155e1ddc
def stop_R : List Nat := [0,1,2,3,4]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8),(4,1,17)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,8,[1,2,3,0])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) stop_B s4_B s4_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def stop_t : Tabs := (1,0,stop_C.map (mkCut true stop_Z),RE,RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D7 : BTree StP := BL []
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := levelEmpty
noncomputable def stop_G8x0:=[([w3,w2,w1,w0,w237],[1])]
noncomputable def stop_D8:=(BL stop_G8x0)
theorem stop_C8x0 : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LL stop_B stop_W stop_I7 stop_C8x0)
theorem stop_L : LowN true stop_R stop_T 9 := lowSearchT stop_B stop_I8 48 (rfl)

def target (x : Fin 5 → Bool) : Bool := (3936477731 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4]
def graphF : Sig := W 311879897478065732056972805485826794019
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem neg_graphF : neg graphF = graph := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using neg_graphF
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨0, by omega⟩ ⟨4, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨4, by omega⟩ ⟨5, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨5, by omega⟩ ⟨7, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨4, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨5, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨7, by omega⟩ graphF = false := by decide +kernel
def sample (r : Row) (i : Fin 5) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 5 => theInputs.getD i.val zero) = theInputs := rfl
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
    (computes : ∀ x : Fin 5 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates theInputs).getD C.output zero = graphF := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let r : Row := ⟨j, hj⟩
  exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 5 → Bool, C.eval (List.ofFn x) = target x) :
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
theorem excludes (low : LowN true [0,1,2,3,4] stop_T 9) :
    ∀ k, k < 9 → ¬Live true graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 5 target t) : 11 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hnot : 2 ≤ C.gates.countP isNot := two_drops_implies_two_nots
    (fun g hg => (legal g hg).1) hle01 hle12 hle23 hT0 hT1 hT2 hT3 (goal_eq C legal correct)
  have hpart := countP_part isNot C.gates
  obtain ⟨k, hk, run⟩ := physical_true C legal correct
  exact excludes stop_L k (by omega) run
end Cof0


namespace Cof1
abbrev RE {α : Type} : RTree α := RTree.empty
abbrev RL {α : Type} := @RTree.leaf α
abbrev RN {α : Type} := @RTree.node α
abbrev BL {α : Type} := @BTree.leaf α
abbrev BN {α : Type} := @BTree.node α
abbrev LL {u R T E t k next xs} := @levelLeaf u R T E t k next xs
abbrev LN {u T k l r} := @levelNode u T k l r
abbrev K := levelOKP
def w0:=0xcccccccccccccccccccccccccccccccc
def w1:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w2:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w3:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w4:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w5:=0xffff0000ffff0000ffff0000ffff0000
def w6:=0xaaaa0000aaaa0000aaaa0000aaaa0000
def w7:=0xffaaff00ffaaff00ffaaff00ffaaff00
def w8:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w9:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w10:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w11:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w12:=0x33303330333033303330333033303330
def w13:=0x55505550555055505550555055505550
def w14:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w15:=0xeeeecccceeeecccceeeecccceeeecccc
def w16:=0x22222222222222222222222222222222
def w17:=0xfffcfffcfffcfffcfffcfffcfffcfffc
def w18:=0x4444cccc4444cccc4444cccc4444cccc
def w19:=0xfafafafafafafafafafafafafafafafa
def w20:=0xffccffccffccffccffccffccffccffcc
def w21:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def w22:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def w23:=0xa000a000a000a000a000a000a000a
def w24:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w25:=0xeee0eee0eee0eee0eee0eee0eee0eee0
def w26:=0xfffafffafffafffafffafffafffafffa
def w27:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w28:=0xf000f000f000f000f000f000f000f0
def w29:=0xff000000ff000000ff000000ff0000
def w30:=0x32323232323232323232323232323232
def w31:=0x33223322332233223322332233223322
def w32:=0xee00cc00ee00cc00ee00cc00ee00cc
def w33:=0xee00ee00ee00ee00ee00ee00ee00ee
def w34:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w35:=0xffeeffccffeeffccffeeffccffeeffcc
def w36:=0xfa00fa00fa00fa00fa00fa00fa00fa
def w37:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w38:=0xbbba3330bbba3330bbba3330bbba3330
def w39:=0xddd0ddd0ddd0ddd0ddd0ddd0ddd0ddd0
def w40:=0xdddcdddcdddcdddcdddcdddcdddcdddc
def w41:=0xeeeceeeceeeceeeceeeceeeceeeceeec
def w42:=0xfafa0000fafa0000fafa0000fafa0000
def w43:=0xffaa0000ffaa0000ffaa0000ffaa0000
def w44:=0x44444444444444444444444444444444
def w45:=0xaaee00ccaaee00ccaaee00ccaaee00cc
def w46:=0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
def w47:=0xcccf0000cccf0000cccf0000cccf0000
def w48:=0xcececececececececececececececece
def w49:=0xeeee0000eeee0000eeee0000eeee0000
def w50:=0xff0aff0aff0aff0aff0aff0aff0aff0a
def w51:=0xff22ff22ff22ff22ff22ff22ff22ff22
def w52:=0xfffafff0fffafff0fffafff0fffafff0
def w53:=0x33223300332233003322330033223300
def w54:=0x33323332333233323332333233323332
def w55:=0x5550fff05550fff05550fff05550fff0
def w56:=0xaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
def w57:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w58:=0xf000f000f000f000f000f000f000f000
def w59:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w60:=0xfefefefefefefefefefefefefefefefe
def w61:=0xff32ff32ff32ff32ff32ff32ff32ff32
def w62:=0xffeeffeeffeeffeeffeeffeeffeeffee
def w63:=0xe000e000e000e000e000e000e000e
def w64:=0xaa000000aa000000aa000000aa0000
def w65:=0xce00ce00ce00ce00ce00ce00ce00ce
def w66:=0xf200f200f200f200f200f200f200f2
def w67:=0xf000f000f000f000f000f000f000f00
def w68:=0xf0a0f000f0a0f000f0a0f000f0a0f00
def w69:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w70:=0x54545454545454545454545454545454
def w71:=0x555a555a555a555a555a555a555a555a
def w72:=0xaa00aaaaaa00aaaaaa00aaaaaa00aaaa
def w73:=0xaaaf0000aaaf0000aaaf0000aaaf0000
def w74:=0xccceccceccceccceccceccceccceccce
def w75:=0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
def w76:=0xf4f4fcfcf4f4fcfcf4f4fcfcf4f4fcfc
def w77:=0xff0eff0eff0eff0eff0eff0eff0eff0e
def w78:=0xffa0ff00ffa0ff00ffa0ff00ffa0ff00
def w79:=0xfff2fff2fff2fff2fff2fff2fff2fff2
def w80:=0xfffa0000fffa0000fffa0000fffa0000
def w81:=0x320032003200320032003200320032
def w82:=0x3020302030203020302030203020302
def w83:=0xc0e0c0e0c0e0c0e0c0e0c0e0c0e0c0e
def w84:=0xcae0cae0cae0cae0cae0cae0cae0cae
def w85:=0xf020f020f020f020f020f020f020f02
def w86:=0xf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e
def w87:=0x30303030303030303030303030303030
def w88:=0x30323032303230323032303230323032
def w89:=0x33023302330233023302330233023302
def w90:=0x33fc33fc33fc33fc33fc33fc33fc33fc
def w91:=0x50505050505050505050505050505050
def w92:=0x55445544554455445544554455445544
def w93:=0x88888888888888888888888888888888
def w94:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w95:=0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w96:=0xaeae0000aeae0000aeae0000aeae0000
def w97:=0xaeae0c0caeae0c0caeae0c0caeae0c0c
def w98:=0xafaeafaeafaeafaeafaeafaeafaeafae
def w99:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w100:=0xbbbb0000bbbb0000bbbb0000bbbb0000
def w101:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w102:=0xcc8acc00cc8acc00cc8acc00cc8acc00
def w103:=0xcceecceecceecceecceecceecceeccee
def w104:=0xccfeccfeccfeccfeccfeccfeccfeccfe
def w105:=0xcfcecfcecfcecfcecfcecfcecfcecfce
def w106:=0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w107:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w108:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w109:=0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
def w110:=0xf0faf0faf0faf0faf0faf0faf0faf0fa
def w111:=0xf3f2f3f2f3f2f3f2f3f2f3f2f3f2f3f2
def w112:=0xf3f30000f3f30000f3f30000f3f30000
def w113:=0xfcccfcccfcccfcccfcccfcccfcccfccc
def w114:=0xff30ff30ff30ff30ff30ff30ff30ff30
def w115:=0xffceffceffceffceffceffceffceffce
def w116:=0xffeeff00ffeeff00ffeeff00ffeeff00
def w117:=0xfffaff00fffaff00fffaff00fffaff00
def s1_T : Nat := 0x3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,7,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RL (1,0)) (RL (3,6))) (RN (RL (5,6)) (RL (3,7)))) (RN (RN (RL (2,0)) (RL (5,7))) (RL (4,0)))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D0 : BTree StP := BL []
theorem s1_I0 : LevelNT true s1_T 0 s1_D0 := levelEmpty
noncomputable def s1_G1x0:=[([w48,w3],[1,3]),([w0,w59],[1,3,2])]
noncomputable def s1_D1:=(BL s1_G1x0)
theorem s1_C1x0 : K true s1_T s1_t 0 s1_D0 s1_G1x0 = true := rfl
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := (LL s1_B s1_W s1_I0 s1_C1x0)
noncomputable def s1_G2x0:=[([w24,w0,w3],[2,3,1,5,0]),([w0,w3,w19],[2,3,4]),([w0,w8,w3],[4,5,2]),([w16,w0,w3],[4,5,3,1,0])]
noncomputable def s1_D2:=(BL s1_G2x0)
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LL s1_B s1_W s1_I1 s1_C2x0)
noncomputable def s1_G3x0:=[([w2,w0,w3],[1,2,6,4,7,0])]
noncomputable def s1_D3:=(BL s1_G3x0)
theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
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
def s2_t : Tabs := (0,9,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RN (RL (1,0)) (RL (2,6))) (RL (3,5))) (RN (RL (4,5)) (RL (4,6)))) (RN (RN (RL (4,0)) (RL (3,6))) (RN (RL (2,0)) (RL (1,5))))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D0 : BTree StP := BL []
theorem s2_I0 : LevelNT true s2_T 0 s2_D0 := levelEmpty
noncomputable def s2_G1x0:=[([w8,w3],[1,3])]
noncomputable def s2_D1:=(BL s2_G1x0)
theorem s2_C1x0 : K true s2_T s2_t 0 s2_D0 s2_G1x0 = true := rfl
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := (LL s2_B s2_W s2_I0 s2_C1x0)
noncomputable def s2_G2x0:=[([w8,w3],[1,3,2,5]),([w0,w8,w3],[2,6,4]),([w2,w8,w3],[2,5,1]),([w16,w0,w3],[6,2,1,3,0]),([w44,w2,w3],[4,7,1,3,0])]
noncomputable def s2_D2:=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
noncomputable def s2_G3x0:=[([w2,w0,w3],[1,4,2,3,7,8,9,0])]
noncomputable def s2_D3:=(BL s2_G3x0)
theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0x35e035e035e035e035e035e035e035e
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[1,0,2]),(0x55555555555555555555555555555555,4,[1,2,3]),(0x33333333333333333333333333333333,4,[0,3,2])]
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s3_B s1_B s1_L rfl,mkSlice (w:=0) s3_B s1_B s1_L rfl,mkSlice (w:=0) s3_B s2_B s2_L rfl,mkSlice (w:=0) s3_B s2_B s2_L rfl,by simp⟩
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (2,[])) (RL (2,[(2,0,1)]))) (RN (RL (3,[(1,0,1)])) (RL (0,[(2,0,2)])))) (RN (RN (RL (0,[])) (RL (0,[(1,0,1)]))) (RL (1,[(1,0,2)])))) (RN (RN (RN (RL (1,[])) (RL (3,[(2,0,1)]))) (RN (RL (2,[(1,0,1)])) (RL (1,[(2,0,2)])))) (RN (RN (RL (3,[])) (RL (1,[(1,0,1)]))) (RL (0,[(1,0,2)])))))
def s3_t : Tabs := (14,29,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RN (RN (RL (9,11)) (RL (6,10))) (RN (RL (6,5)) (RL (2,7)))) (RN (RN (RL (3,5)) (RL (3,0))) (RN (RL (3,7)) (RL (9,10))))) (RN (RN (RN (RL (6,7)) (RL (6,12))) (RN (RL (4,0)) (RL (8,10)))) (RN (RN (RL (1,0)) (RL (4,14))) (RL (4,12))))) (RN (RN (RN (RN (RL (3,10)) (RL (9,12))) (RN (RL (2,10)) (RL (1,11)))) (RN (RN (RL (2,0)) (RL (4,5))) (RL (3,11)))) (RN (RN (RN (RL (1,5)) (RL (8,13))) (RN (RL (8,12)) (RL (6,14)))) (RN (RN (RL (8,0)) (RL (9,13))) (RL (9,5)))))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D2 : BTree StP := BL []
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := levelEmpty
noncomputable def s3_G3x0:=[([w21,w2,w9,w1],[5,14,6,1,19,9,32]),([w37,w0,w3,w11],[2,13,1,7,3,18,31]),([w22,w2,w9,w1],[1,11,5,10,9,8,2,32]),([w21,w0,w11,w4],[6,1,11,2,32]),([w9,w11,w4],[7,9,6,1,2,34,35]),([w0,w9,w11,w4],[7,3,2,34,6]),([w2,w9,w11,w4],[6,1,5,35,7]),([w21,w9,w1,w11],[6,1,5,2,19,35,32])]
noncomputable def s3_G3x1:=[([w84,w3,w1],[11,9,1,8,18,4,2,19]),([w33,w0,w3,w11],[2,4,1,11,3,5,9,31]),([w37,w3,w9,w11],[7,9,2,5,18,34,31]),([w37,w2,w9,w4],[7,9,5,8,31]),([w2,w104,w3,w1],[9,4,8,1,18,2,11,17,30,33]),([w69,w2,w9,w1],[7,5,10,4,1,9,2,35,33]),([w36,w0,w3,w11],[6,2,4,8,3,5,34,30]),([w98,w0,w3,w1],[3,2,1,4,9,8,5,19,16,30])]
noncomputable def s3_D3:=(BN (BL s3_G3x0) (BL s3_G3x1))
set_option maxHeartbeats 0 in theorem s3_C3x0 : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem s3_C3x1 : K true s3_T s3_t 2 s3_D2 s3_G3x1 = true := rfl
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LN (LL s3_B s3_W s3_I2 s3_C3x0) (LL s3_B s3_W s3_I2 s3_C3x1))
noncomputable def s3_G4x0:=[([w21,w2,w0,w3,w1],[1,3,15,14,6,11,4,25,30,31,0]),([w0,w3,w11,w4],[6,7,3,1,16,2,37,34,31,30,0]),([w2,w0,w3,w11,w4],[6,1,16,14,15,18,20,30,31,32,0])]
noncomputable def s3_G4x1:=[([w27,w0,w3,w9,w1],[3,7,10,8,13,2,5,6,17,39]),([w70,w2,w3,w9,w1],[8,5,10,7,35,9,1,14,4,17]),([w37,w2,w0,w3,w1],[3,1,12,13,7,8,10,26,33,32,0]),([w2,w8,w3,w9,w1],[8,9,1,5,10,40,2,17,33,30,0]),([w3,w9,w1,w11],[2,9,7,5,1,6,36,4,37,8,34,35,0]),([w0,w3,w9,w1,w11],[2,3,7,13,34,6,8,31,0]),([w2,w3,w9,w1,w11],[5,1,6,14,35,7,4,32,0]),([w2,w3,w9,w60,w1],[8,9,10,5,29,1,7,2,4,17,40,30,0]),([w12,w2,w0,w3,w1],[22,10,13,12,3,15,1,2]),([w27,w3,w9,w1],[9,7,19,8,35,36,2,4,39]),([w2,w3,w9,w1,w20],[7,3,10,1,19,5,2,31,33,32,0])]
noncomputable def s3_G4x2:=[([w21,w0,w3,w1,w11],[6,1,11,2,4,3,25,15,31,30,32,0]),([w2,w0,w3,w1,w17],[7,3,10,15,1,2,5,12,6,4,8]),([w2,w9,w1,w4],[7,6,1,9,17,5,36,35,32,33,0]),([w2,w0,w9,w1,w4],[7,3,17,13,12,19,23,33,32,31,0]),([w22,w2,w0,w3,w1],[10,3,1,8,11,4,9,20,2,12,30,33,0])]
noncomputable def s3_G4x3:=[([w30,w2,w0,w3,w1],[15,3,4,10,22,13,1,18,2]),([w2,w0,w3,w1,w26],[6,1,4,12,3,2,15,7,5,11,8]),([w31,w2,w0,w3,w1],[4,3,10,13,6,1,11,21,2,23,16,30,31]),([w70,w2,w0,w3,w1],[10,1,4,14,7,3,8,21,20,5,16,30,32,33]),([w92,w2,w0,w3,w1],[12,1,4,14,10,3,7,21,5,19,30,31]),([w37,w2,w3,w9,w1],[7,9,8,5,10,12,1,26,32,33,31,0]),([w34,w2,w3,w1,w11],[1,6,11,4,14,5,2,7,16,38]),([w33,w2,w0,w3,w1],[4,3,1,12,8,10,9,5,23,30,33,0]),([w34,w3,w1,w11],[1,6,4,2,9,18,11,34,37,5,8,38]),([w0,w3,w1,w11,w62],[4,1,11,2,5,34,3,6,16,10,0]),([w2,w3,w9,w1,w17],[7,9,10,2,12,17,5,1,8,36,0])]
noncomputable def s3_G4x4:=[([w2,w0,w3,w1,w62],[11,3,1,4,10,9,2,7,5,19,6,16,8]),([w27,w34,w3,w1],[9,8,1,4,18,39,19,38,2,5,31,32,34,35,0]),([w36,w2,w0,w3,w1],[6,3,4,12,1,15,8,5,30,32,33,0]),([w0,w3,w19,w1,w11],[6,1,4,3,18,2,5,32,30,31,0]),([w13,w2,w0,w3,w1],[27,4,12,14,15,1,3,5]),([w0,w8,w3,w1,w11],[4,1,2,3,11,34,5,16,30,31,0]),([w2,w0,w3,w60,w1],[8,3,1,4,10,9,18,7,2,5,6,11,16]),([w69,w2,w0,w3,w1],[7,10,1,15,3,12,2,4,30,33,31,0]),([w0,w3,w1,w11,w26],[6,1,4,5,16,2,3,11,15,37,0]),([w31,w0,w3,w1,w11],[11,2,4,6,34,1,13,3,16,10])]
noncomputable def s3_D4:=(BN (BN (BN (BL s3_G4x0) (BL s3_G4x1)) (BL s3_G4x2)) (BN (BL s3_G4x3) (BL s3_G4x4)))
set_option maxHeartbeats 0 in theorem s3_C4x0 : K true s3_T s3_t 3 s3_D3 s3_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s3_C4x1 : K true s3_T s3_t 3 s3_D3 s3_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s3_C4x2 : K true s3_T s3_t 3 s3_D3 s3_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s3_C4x3 : K true s3_T s3_t 3 s3_D3 s3_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s3_C4x4 : K true s3_T s3_t 3 s3_D3 s3_G4x4 = true := rfl
theorem s3_I4 : LevelNT true s3_T 4 s3_D4 := (LN (LN (LN (LL s3_B s3_W s3_I3 s3_C4x0) (LL s3_B s3_W s3_I3 s3_C4x1)) (LL s3_B s3_W s3_I3 s3_C4x2)) (LN (LL s3_B s3_W s3_I3 s3_C4x3) (LL s3_B s3_W s3_I3 s3_C4x4)))
noncomputable def s3_G5x0:=[([w34,w2,w3,w1],[9,8,14,32,33,1,4,12,5,38,43,30,0]),([w2,w0,w8,w3,w1],[4,10,12,15,1,3,30,33,40,2,5,41,0]),([w2,w0,w3,w1,w4],[7,6,3,1,24,15,32,31,12,28,30,33,0]),([w2,w3,w9,w1],[9,14,7,8,32,1,5,35,36,17,33,0]),([w2,w0,w3,w9,w1],[3,14,7,8,13,33,32,35,36,17,0]),([w2,w0,w3,w1,w20],[3,11,7,13,14,1,28,31,27,33,30,32,0]),([w0,w3,w1,w11],[6,4,1,31,3,13,2,11,34,37,16,30,0]),([w2,w0,w3,w1,w11],[1,4,6,11,14,30,13,31,34,37,16,0]),([w27,w0,w3,w1],[6,4,30,10,15,31,3,13,2,39,42,33,0]),([w2,w0,w3,w19,w1],[1,14,6,8,13,3,24,32,22,30,33,31,0])]
noncomputable def s3_D5:=(BL s3_G5x0)
set_option maxHeartbeats 0 in theorem s3_C5x0 : K true s3_T s3_t 4 s3_D4 s3_G5x0 = true := rfl
theorem s3_I5 : LevelNT true s3_T 5 s3_D5 := (LL s3_B s3_W s3_I4 s3_C5x0)
noncomputable def s3_G6x0:=[([w2,w0,w3,w1],[7,6,4,14,15,3,1,12,13,30,33,32,31,0])]
noncomputable def s3_D6:=(BL s3_G6x0)
theorem s3_C6x0 : K true s3_T s3_t 5 s3_D5 s3_G6x0 = true := rfl
theorem s3_I6 : LevelNT true s3_T 6 s3_D6 := (LL s3_B s3_W s3_I5 s3_C6x0)
theorem s3_L : LowN true s3_R s3_T 7 := lowSearchT s3_B s3_I6 5 (rfl)
def s4_T : Nat := 0x1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := []
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  intro s hs; cases hs
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s4_t : Tabs := (0,8,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RL (1,0)) (RL (4,5))) (RN (RL (3,5)) (RL (1,2)))) (RN (RN (RL (4,6)) (RL (3,7))) (RN (RL (4,0)) (RL (3,2))))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D0 : BTree StP := BL []
theorem s4_I0 : LevelNT true s4_T 0 s4_D0 := levelEmpty
noncomputable def s4_G1x0:=[([w108,w3],[1,2]),([w2,w99],[1,3,2])]
noncomputable def s4_D1:=(BL s4_G1x0)
theorem s4_C1x0 : K true s4_T s4_t 0 s4_D0 s4_G1x0 = true := rfl
theorem s4_I1 : LevelNT true s4_T 1 s4_D1 := (LL s4_B s4_W s4_I0 s4_C1x0)
noncomputable def s4_G2x0:=[([w2,w101,w3],[1,2,3,4,6,0]),([w87,w2,w3],[1,5,3]),([w2,w8,w3],[3,4,1]),([w44,w2,w3],[3,4,7,2,0])]
noncomputable def s4_D2:=(BL s4_G2x0)
set_option maxHeartbeats 0 in theorem s4_C2x0 : K true s4_T s4_t 1 s4_D1 s4_G2x0 = true := rfl
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := (LL s4_B s4_W s4_I1 s4_C2x0)
noncomputable def s4_G3x0:=[([w2,w0,w3],[1,2,4,6,8,5,0])]
noncomputable def s4_D3:=(BL s4_G3x0)
theorem s4_C3x0 : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := rfl
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LL s4_B s4_W s4_I2 s4_C3x0)
theorem s4_L : LowN true s4_R s4_T 4 := lowSearchT s4_B s4_I3 63 (rfl)
def s5_T : Nat := 0x2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := []
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  intro s hs; cases hs
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s5_t : Tabs := (0,8,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RL (2,1)) (RL (2,0))) (RN (RL (5,1)) (RL (3,6)))) (RN (RN (RL (5,4)) (RL (5,6))) (RN (RL (5,7)) (RL (2,6))))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D0 : BTree StP := BL []
theorem s5_I0 : LevelNT true s5_T 0 s5_D0 := levelEmpty
noncomputable def s5_G1x0:=[([w106,w3],[1,2]),([w0,w107],[1,6])]
noncomputable def s5_D1:=(BL s5_G1x0)
theorem s5_C1x0 : K true s5_T s5_t 0 s5_D0 s5_G1x0 = true := rfl
theorem s5_I1 : LevelNT true s5_T 1 s5_D1 := (LL s5_B s5_W s5_I0 s5_C1x0)
noncomputable def s5_G2x0:=[([w94,w0,w3],[1,4,3]),([w91,w0,w3],[1,4,2,7,0]),([w0,w8,w3],[3,5,1,6,2,0]),([w16,w0,w3],[7,3,1])]
noncomputable def s5_D2:=(BL s5_G2x0)
set_option maxHeartbeats 0 in theorem s5_C2x0 : K true s5_T s5_t 1 s5_D1 s5_G2x0 = true := rfl
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := (LL s5_B s5_W s5_I1 s5_C2x0)
noncomputable def s5_G3x0:=[([w2,w0,w3],[2,5,4,8,3,0])]
noncomputable def s5_D3:=(BL s5_G3x0)
theorem s5_C3x0 : K true s5_T s5_t 2 s5_D2 s5_G3x0 = true := rfl
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := (LL s5_B s5_W s5_I2 s5_C3x0)
theorem s5_L : LowN true s5_R s5_T 4 := lowSearchT s5_B s5_I3 63 (rfl)
def s6_T : Nat := 0x3ec03ec03ec03ec03ec03ec03ec03ec
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0x33333333333333333333333333333333,4,[0,3,2])]
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s6_B s4_B s4_L rfl,mkSlice (w:=1) s6_B s2_B s2_L rfl,mkSlice (w:=0) s6_B s5_B s5_L rfl,by simp⟩
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (1,[])) (RL (0,[(0,1,2),(1,3,0)]))) (RL (2,[]))) (RN (RN (RL (0,[])) (RL (0,[(3,1,2)]))) (RL (0,[(0,1,2)]))))
def s6_t : Tabs := (6,15,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RN (RL (5,4)) (RL (6,4))) (RN (RL (8,12)) (RL (9,13)))) (RN (RN (RL (8,0)) (RL (8,4))) (RN (RL (2,1)) (RL (6,14))))) (RN (RN (RN (RL (5,1)) (RL (8,1))) (RN (RL (5,13)) (RL (2,14)))) (RN (RN (RL (2,0)) (RL (2,4))) (RL (8,10))))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D2 : BTree StP := BL []
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := levelEmpty
noncomputable def s6_G3x0:=[([w2,w3,w113,w1],[1,2,4,3,10,11,18,20,16])]
noncomputable def s6_D3:=(BL s6_G3x0)
theorem s6_C3x0 : K true s6_T s6_t 2 s6_D2 s6_G3x0 = true := rfl
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := (LL s6_B s6_W s6_I2 s6_C3x0)
noncomputable def s6_G4x0:=[([w2,w0,w58,w3,w1],[4,1,2,3,7,10,12,8,5,6,11,19,16,18,0]),([w2,w0,w3,w1,w4],[4,1,9,6,5,15,7,13,11,2,3,17,16]),([w28,w2,w0,w3,w1],[9,1,8,5,3,2,6,7,13,10,14,17,16]),([w67,w2,w0,w3,w1],[8,1,4,2,6,5,3,7,21,12,14,16])]
noncomputable def s6_D4:=(BL s6_G4x0)
set_option maxHeartbeats 0 in theorem s6_C4x0 : K true s6_T s6_t 3 s6_D3 s6_G4x0 = true := rfl
theorem s6_I4 : LevelNT true s6_T 4 s6_D4 := (LL s6_B s6_W s6_I3 s6_C4x0)
noncomputable def s6_G5x0:=[([w2,w0,w3,w1],[1,4,2,3,16,18,5,9,8,6,17,0])]
noncomputable def s6_D5:=(BL s6_G5x0)
theorem s6_C5x0 : K true s6_T s6_t 4 s6_D4 s6_G5x0 = true := rfl
theorem s6_I5 : LevelNT true s6_T 5 s6_D5 := (LL s6_B s6_W s6_I4 s6_C5x0)
theorem s6_L : LowN true s6_R s6_T 6 := lowSearchT s6_B s6_I5 5 (rfl)
def s7_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := []
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  intro s hs; cases hs
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s7_t : Tabs := (0,4,s7_C.map (mkCut true s7_Z),(RN (RN (RL (1,0)) (RL (5,4))) (RN (RL (2,0)) (RL (5,7)))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D1 : BTree StP := BL []
theorem s7_I1 : LevelNT true s7_T 1 s7_D1 := levelEmpty
noncomputable def s7_G2x0:=[([w2,w0,w3],[1,2,4,3])]
noncomputable def s7_D2:=(BL s7_G2x0)
theorem s7_C2x0 : K true s7_T s7_t 1 s7_D1 s7_G2x0 = true := rfl
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := (LL s7_B s7_W s7_I1 s7_C2x0)
theorem s7_L : LowN true s7_R s7_T 3 := lowSearchT s7_B s7_I2 63 (rfl)
def s8_T : Nat := 0x2efa2efa2efa2efa2efa2efa2efa2efa
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3]),(0xcccccccccccccccccccccccccccccccc,4,[0,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,3,[0,1,2])]
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s8_B s5_B s5_L rfl,mkSlice (w:=2) s8_B s1_B s1_L rfl,mkSlice (w:=8) s8_B s7_B s7_L rfl,by simp⟩
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (2,[])) (RL (0,[]))) (RN (RL (1,[])) (RL (0,[(0,0,2)]))))
def s8_t : Tabs := (4,13,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RN (RL (13,12)) (RL (4,12))) (RN (RL (13,15)) (RL (6,14)))) (RN (RN (RL (10,8)) (RL (7,14))) (RL (10,2)))) (RN (RN (RN (RL (1,0)) (RL (11,14))) (RL (10,14))) (RN (RN (RL (4,0)) (RL (9,8))) (RL (6,12))))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D2 : BTree StP := BL []
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := levelEmpty
noncomputable def s8_G3x0:=[([w57,w109,w3,w1],[4,10,1,11,15,16]),([w2,w57,w58,w3],[2,5,3,1,6])]
noncomputable def s8_D3:=(BL s8_G3x0)
theorem s8_C3x0 : K true s8_T s8_t 2 s8_D2 s8_G3x0 = true := rfl
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := (LL s8_B s8_W s8_I2 s8_C3x0)
noncomputable def s8_G4x0:=[([w2,w0,w58,w3,w1],[2,3,1,5,7,9,4,14,0]),([w2,w57,w3,w1],[2,4,6,1,5,3,8,17,15,14,0]),([w67,w2,w0,w3,w1],[12,5,3,2,1,13,7,8,4,14])]
noncomputable def s8_D4:=(BL s8_G4x0)
set_option maxHeartbeats 0 in theorem s8_C4x0 : K true s8_T s8_t 3 s8_D3 s8_G4x0 = true := rfl
theorem s8_I4 : LevelNT true s8_T 4 s8_D4 := (LL s8_B s8_W s8_I3 s8_C4x0)
noncomputable def s8_G5x0:=[([w2,w0,w3,w1],[2,15,4,9,1,16,7,3,6,5,14,0])]
noncomputable def s8_D5:=(BL s8_G5x0)
theorem s8_C5x0 : K true s8_T s8_t 4 s8_D4 s8_G5x0 = true := rfl
theorem s8_I5 : LevelNT true s8_T 5 s8_D5 := (LL s8_B s8_W s8_I4 s8_C5x0)
theorem s8_L : LowN true s8_R s8_T 6 := lowSearchT s8_B s8_I5 5 (rfl)
def s9_T : Nat := 0x2fc02fc02fc02fc02fc02fc02fc02fc
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s9_B s2_B s2_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s9_t : Tabs := (1,0,s9_C.map (mkCut true s9_Z),RE,RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D3 : BTree StP := BL []
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := levelEmpty
noncomputable def s9_G4x0:=[([w2,w0,w3,w1],[1])]
noncomputable def s9_D4:=(BL s9_G4x0)
theorem s9_C4x0 : K true s9_T s9_t 3 s9_D3 s9_G4x0 = true := rfl
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := (LL s9_B s9_W s9_I3 s9_C4x0)
theorem s9_L : LowN true s9_R s9_T 5 := lowSearchT s9_B s9_I4 5 (rfl)
def s10_T : Nat := 0x2e002e002e002e002e002e002e002e
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := []
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  intro s hs; cases hs
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s10_t : Tabs := (0,8,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RL (1,0)) (RL (5,7))) (RN (RL (5,4)) (RL (5,9)))) (RN (RN (RL (2,0)) (RL (1,9))) (RN (RL (2,10)) (RL (2,6))))),RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D2 : BTree StP := BL []
theorem s10_I2 : LevelNT true s10_T 2 s10_D2 := levelEmpty
noncomputable def s10_G3x0:=[([w2,w0,w3,w1],[1,2,4,5,3,6,7,8])]
noncomputable def s10_D3:=(BL s10_G3x0)
theorem s10_C3x0 : K true s10_T s10_t 2 s10_D2 s10_G3x0 = true := rfl
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := (LL s10_B s10_W s10_I2 s10_C3x0)
theorem s10_L : LowN true s10_R s10_T 4 := lowSearchT s10_B s10_I3 5 (rfl)
def stop_T : Nat := 0x115e11dc115e11dc115e11dc115e11dc
def stop_R : List Nat := [0,1,2,3,4]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8),(4,1,17)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,7,[1,2,3,0]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[4,1,0,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,6,[1,4,2,0]),(0x5555000055550000555500005555,4,[2,1,3]),(0x330033003300330033003300330033,4,[4,2,0]),(0xf0f00000f0f00000f0f00000f0f,4,[1,0,3]),(0x33333333333333333333333333333333,5,[4,2,3,0]),(0x3030303030303030303030303030303,4,[4,3,0]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,4,2,3]),(0x33330000333300003333000033330000,4,[2,3,0]),(0xaa00aa00aa00aa00aa00aa00aa00aa,3,[1,4,2]),(0xff000000ff000000ff000000ff0000,4,[1,0,2])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) stop_B s3_B s3_L rfl,mkSlice (w:=0) stop_B s6_B s6_L rfl,mkSlice (w:=0) stop_B s8_B s8_L rfl,mkSlice (w:=0) stop_B s1_B s1_L rfl,mkSlice (w:=0) stop_B s5_B s5_L rfl,mkSlice (w:=0) stop_B s4_B s4_L rfl,mkSlice (w:=0) stop_B s9_B s9_L rfl,mkSlice (w:=0) stop_B s5_B s5_L rfl,mkSlice (w:=1) stop_B s10_B s10_L rfl,mkSlice (w:=16) stop_B s2_B s2_L rfl,mkSlice (w:=1) stop_B s7_B s7_L rfl,mkSlice (w:=16) stop_B s1_B s1_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (10,[])) (RL (0,[(1,0,1)]))) (RL (4,[(3,0,2)]))) (RN (RL (2,[(0,1,3)])) (RL (0,[(1,1,2),(2,0,3)])))) (RN (RN (RN (RL (8,[])) (RL (0,[(2,1,3)]))) (RL (0,[(1,1,2),(3,0,4)]))) (RN (RL (0,[(1,0,3),(1,2,3)])) (RL (0,[(2,0,2),(1,4,3),(1,1,2),(2,0,3)]))))) (RN (RN (RN (RN (RL (7,[])) (RL (2,[(0,2,3),(0,1,3)]))) (RL (0,[(1,0,3),(2,4,2),(1,1,2)]))) (RN (RL (2,[(3,2,3)])) (RL (2,[(0,2,3)])))) (RN (RN (RN (RL (7,[(0,0,2)])) (RL (0,[(3,1,3),(1,0,1)]))) (RL (0,[(1,1,3),(2,4,0)]))) (RN (RL (1,[(0,0,2),(0,2,3)])) (RL (6,[(1,1,2),(2,0,4)])))))) (RN (RN (RN (RN (RN (RL (5,[])) (RL (0,[(1,0,1),(1,4,3)]))) (RL (2,[(3,0,2),(3,4,1)]))) (RN (RL (1,[(2,2,3)])) (RL (0,[(2,0,2),(1,1,2),(3,0,5),(1,4,6)])))) (RN (RN (RN (RL (0,[])) (RL (0,[(1,2,3)]))) (RL (0,[(1,1,2),(1,4,0)]))) (RN (RL (3,[(2,0,2)])) (RL (0,[(1,0,3),(3,2,3)]))))) (RN (RN (RN (RN (RL (3,[(1,0,2)])) (RL (0,[(3,0,3),(1,4,1)]))) (RL (1,[(0,0,2),(3,2,3)]))) (RN (RL (0,[(1,0,3),(1,1,2)])) (RL (0,[(1,1,2),(3,3,4)])))) (RN (RN (RL (2,[])) (RL (0,[(1,0,2)]))) (RN (RL (1,[(3,2,3)])) (RL (0,[(1,0,3),(1,0,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (3,[])) (RL (0,[(1,0,3),(2,0,2),(1,1,2)]))) (RL (0,[(1,2,3),(2,4,1)]))) (RN (RL (3,[(1,0,1)])) (RL (0,[(2,0,2),(1,1,2)])))) (RN (RN (RN (RL (9,[])) (RL (0,[(1,1,3)]))) (RL (0,[(1,2,3),(2,4,0)]))) (RN (RL (5,[(1,0,1)])) (RL (0,[(1,1,2),(3,0,1),(1,5,2)]))))) (RN (RN (RN (RN (RL (11,[])) (RL (0,[(1,0,3),(2,1,2)]))) (RL (0,[(1,0,3),(2,4,2)]))) (RN (RL (1,[(1,2,3)])) (RL (1,[(1,0,3)])))) (RN (RN (RN (RL (6,[])) (RL (0,[(3,0,3)]))) (RL (0,[(1,0,3),(2,4,1)]))) (RN (RL (0,[(1,0,3),(1,2,3),(1,1,2)])) (RL (0,[(3,1,3),(1,4,0)])))))) (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(1,1,2),(1,3,4)]))) (RL (0,[(1,1,2)]))) (RN (RL (2,[(0,1,3),(1,4,0)])) (RL (0,[(2,0,2),(1,1,2),(3,0,5)])))) (RN (RN (RN (RL (1,[])) (RL (0,[(3,1,3)]))) (RL (3,[(2,0,1)]))) (RN (RL (0,[(1,0,3),(1,2,4)])) (RL (0,[(0,0,3)]))))) (RN (RN (RN (RN (RL (4,[(0,0,2)])) (RL (0,[(3,0,3),(1,2,3)]))) (RL (5,[(3,1,2)]))) (RN (RL (1,[(0,2,3)])) (RL (0,[(2,0,2),(1,1,2),(2,0,3)])))) (RN (RN (RL (0,[(1,0,3)])) (RL (0,[(2,1,2)]))) (RN (RL (0,[(1,0,3),(1,2,3),(3,2,4)])) (RL (0,[(1,0,1),(1,1,2)]))))))))
def stop_t : Tabs := (78,51,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RL (7,23)) (RL (18,23))) (RN (RL (3,1)) (RL (22,30)))) (RN (RN (RL (4,0)) (RL (19,27))) (RL (28,30)))) (RN (RN (RN (RL (4,5)) (RL (4,14))) (RL (19,11))) (RN (RN (RL (7,5)) (RL (2,10))) (RL (7,15))))) (RN (RN (RN (RN (RL (22,23)) (RL (6,0))) (RN (RL (17,21)) (RL (20,21)))) (RN (RN (RL (3,11)) (RL (2,11))) (RL (4,1)))) (RN (RN (RN (RL (12,14)) (RL (4,16))) (RL (7,11))) (RN (RN (RL (8,0)) (RL (24,16))) (RL (8,10)))))) (RN (RN (RN (RN (RN (RL (19,23)) (RL (8,16))) (RN (RL (17,16)) (RL (3,5)))) (RN (RN (RL (6,10)) (RL (19,1))) (RL (22,14)))) (RN (RN (RN (RL (2,0)) (RL (8,1))) (RL (12,13))) (RN (RN (RL (2,1)) (RL (3,0))) (RL (7,10))))) (RN (RN (RN (RN (RL (17,1)) (RL (19,25))) (RL (22,26))) (RN (RN (RL (17,25)) (RL (7,21))) (RL (24,25)))) (RN (RN (RN (RL (8,9)) (RL (17,27))) (RL (7,14))) (RN (RN (RL (6,14)) (RL (3,9))) (RL (19,14))))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D1 : BTree StP := BL []
theorem stop_I1 : LevelNT true stop_T 1 stop_D1 := levelEmpty
noncomputable def stop_G2x0:=[([w10,w14,w38],[14,2,1,9,5])]
noncomputable def stop_D2:=(BL stop_G2x0)
theorem stop_C2x0 : K true stop_T stop_t 1 stop_D1 stop_G2x0 = true := rfl
theorem stop_I2 : LevelNT true stop_T 2 stop_D2 := (LL stop_B stop_W stop_I1 stop_C2x0)
noncomputable def stop_G3x0:=[([w18,w13,w7,w4],[7,14,4,5,2,11,54,53]),([w0,w39,w7,w4],[14,3,4,5,36,12,52,53]),([w14,w38,w0,w1],[5,1,10,14,2,8,32,53,0]),([w10,w2,w38,w4],[5,6,1,2,14,10,55,57,0]),([w0,w40,w7,w4],[4,3,12,2,52]),([w13,w0,w78,w7],[14,7,53,54,11])]
noncomputable def stop_G3x1:=[([w0,w25,w3,w7],[14,5,3,4,13,54]),([w2,w102,w0,w4],[5,6,9,2,3,14,55,54]),([w8,w7,w35,w4],[5,9,2,8,55]),([w10,w6,w25,w4],[14,3,4,10,52]),([w10,w6,w41,w4],[3,4,2,10,14,11,52,61]),([w10,w12,w14,w6],[2,5,1,4,13,9,0]),([w13,w15,w7,w4],[1,14,5,2,28,4,13,58]),([w6,w45,w8,w4],[9,2,6,55,108]),([w0,w41,w7,w4],[3,4,9,2,14]),([w0,w25,w7,w4],[14,3,4,13,52])]
noncomputable def stop_D3:=(BN (BL stop_G3x0) (BL stop_G3x1))
set_option maxHeartbeats 0 in theorem stop_C3x0 : K true stop_T stop_t 2 stop_D2 stop_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C3x1 : K true stop_T stop_t 2 stop_D2 stop_G3x1 = true := rfl
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := (LN (LL stop_B stop_W stop_I2 stop_C3x0) (LL stop_B stop_W stop_I2 stop_C3x1))
noncomputable def stop_G4x0:=[([w18,w13,w6,w1,w4],[7,14,10,4,1,28,5,2,11,58,54,0]),([w66,w2,w0,w4,w5],[10,5,15,6,1,3,11,4,54,57]),([w6,w0,w40,w3,w1],[4,12,3,11,19,2,10,60]),([w12,w90,w2,w4,w5],[3,1,17,5,18,4,55,13,102]),([w0,w8,w7,w4],[3,2,9,14,8,59,6,52,13,56,0]),([w16,w0,w7,w4],[3,12,2,5,6,7,58,55,52,57,56,0]),([w32,w2,w15,w3,w7],[2,9,5,15,1,12,83,53,57]),([w68,w2,w0,w7,w4],[5,6,31,9,12,8,14,63]),([w2,w38,w0,w1,w4],[6,5,1,2,10,14,8,19,11,54,57,55,0])]
noncomputable def stop_G4x1:=[([w13,w0,w51,w4,w5],[6,1,4,3,8,2,12,52,53]),([w18,w2,w7,w4],[5,7,10,2,6,58,59,52,54,0]),([w10,w13,w6,w0,w4],[10,7,1,4,2,12,52,3,9]),([w6,w0,w39,w1,w4],[14,3,7,4,10,5,12,54,53,0]),([w55,w2,w15,w1,w4],[5,13,6,10,1,3,54,8,2,7,58])]
noncomputable def stop_G4x2:=[([w2,w0,w61,w4,w5],[5,6,2,3,1,4,12,27,52]),([w13,w0,w7,w4],[7,14,4,1,5,12,2,52,58,54,0]),([w10,w54,w2,w4,w5],[5,2,1,4,3,12,27,52]),([w10,w2,w0,w4,w80],[5,2,9,3,1,55,52]),([w6,w0,w39,w3,w1],[14,3,12,24,4,7,53,57]),([w10,w6,w8,w4],[2,9,14,3,4,10,5,6,52,18,59,107,0]),([w10,w2,w73,w0,w4],[5,1,9,2,10,7,52,55,57]),([w32,w6,w2,w15,w4],[9,2,5,23,1,59,10,3,88]),([w6,w0,w40,w1,w4],[4,3,10,19,2,52,7,8,11,0]),([w10,w12,w2,w47,w4],[5,3,2,6,1,13,10,9,18,55,57])]
noncomputable def stop_G4x3:=[([w2,w38,w0,w3,w1],[6,5,1,2,11,8,12,14,19,10,65,62]),([w55,w2,w0,w7,w4],[6,5,10,4,13,58,2,52]),([w29,w2,w0,w3,w61],[5,6,1,12,3,2,7,8,10,54]),([w14,w0,w3,w7,w4],[14,1,4,13,5,52,54]),([w18,w2,w1,w4,w52],[5,6,7,8,14,58,2,4,54])]
noncomputable def stop_G4x4:=[([w2,w0,w77,w4,w5],[3,9,17,1,11,4,5,6,54,52]),([w33,w14,w0,w4,w5],[18,14,1,4,10,13,5,3,52]),([w2,w0,w7,w4,w17],[5,1,13,2,7,3,32,36,6,56,9,58,52]),([w10,w14,w8,w4,w5],[1,4,14,9,7,18,3,6,10,5,55,52]),([w13,w0,w50,w4,w5],[10,17,1,4,3,13,5,52,53]),([w10,w12,w6,w2,w4],[1,5,6,2,7,4,13,14,10,3,52,61,0]),([w32,w2,w0,w3,w7],[2,9,5,7,15,1,53,52,83])]
noncomputable def stop_G4x5:=[([w71,w0,w1,w4,w5],[6,8,1,7,4,10,38,20,55,60,53]),([w6,w0,w8,w7,w4],[2,9,14,10,59,28,6,8,81]),([w2,w0,w78,w7,w4],[6,5,7,8,54,14,53,0]),([w10,w2,w25,w4,w5],[6,1,18,4,3,10,52,0]),([w6,w56,w15,w3,w1],[9,12,2,15,61,23]),([w13,w0,w3,w7,w4],[7,14,4,1,52,57,54,53]),([w10,w12,w14,w2,w5],[1,2,18,17,9,4,13,6,25,5,55,52,0])]
noncomputable def stop_G4x6:=[([w6,w0,w25,w1,w4],[14,3,4,10,13,15,52,54,0]),([w13,w6,w0,w7,w4],[7,14,2,58,28,52,0]),([w2,w0,w7,w35,w4],[5,9,2,7,1,3,44,6,52,57,55,0]),([w10,w14,w6,w0,w4],[1,4,23,7,10,9,5,52,80,0]),([w53,w2,w0,w7,w4],[5,2,9,8,12,6,7,14,1,37,55]),([w2,w0,w9,w7,w4],[5,2,1,12,8,13,7,32,56,54]),([w2,w15,w7,w4],[5,1,2,9,7,6,81,58,71,59,54,0]),([w2,w0,w15,w7,w4],[5,2,9,1,59,58,81]),([w32,w6,w2,w0,w4],[2,9,10,7,59,1,3,88]),([w12,w2,w0,w7,w4],[5,1,6,2,13,9,14,3,32,35,56,58,52,54,0])]
noncomputable def stop_G4x7:=[([w6,w0,w25,w3,w1],[14,3,24,4,15,13,52,0]),([w65,w2,w0,w4,w5],[5,17,9,2,3,1,6,4,57,54]),([w10,w2,w41,w4,w5],[3,2,1,4,18,10,6,11,52,65,0]),([w10,w2,w74,w4,w5],[5,2,9,3,1,4,6,7,57]),([w23,w10,w12,w2,w5],[1,17,6,4,3,5,12,18,13,25,9]),([w10,w6,w2,w15,w4],[9,2,23,59,1,10,6,3,57]),([w6,w0,w41,w1,w4],[3,4,10,9,2,13,14,8,11,57,0]),([w6,w2,w45,w0,w4],[7,9,2,59,3,1,57,54,0]),([w36,w14,w0,w4,w5],[6,18,1,13,4,10,8,3,52]),([w6,w45,w8,w3,w1],[9,12,2,15,61,0])]
noncomputable def stop_G4x8:=[([w0,w8,w3,w7,w4],[3,14,5,13,8,56,6,52,0]),([w16,w0,w3,w7,w4],[3,5,6,7,12,56,52,54,57,53]),([w13,w6,w15,w1,w4],[7,14,1,10,3,5,4,2,11,58,54,0]),([w12,w14,w6,w0,w1],[1,5,10,2,14,13,8,4,32,53,52,80,0]),([w8,w3,w1,w7,w35],[9,5,8,2,12,11,83,65,0]),([w2,w0,w7,w4,w52],[6,5,7,1,2,14,3,32,54,57,52]),([w71,w0,w3,w1,w5],[6,8,1,7,4,38,52,10,26]),([w14,w0,w7,w4],[14,4,1,13,5,9,32,7,58,52,57,0]),([w14,w6,w0,w1,w17],[1,4,10,5,2,8,19,13,32,7,14,15])]
noncomputable def stop_D4:=(BN (BN (BN (BL stop_G4x0) (BL stop_G4x1)) (BN (BL stop_G4x2) (BL stop_G4x3))) (BN (BN (BN (BL stop_G4x4) (BL stop_G4x5)) (BL stop_G4x6)) (BN (BL stop_G4x7) (BL stop_G4x8))))
set_option maxHeartbeats 0 in theorem stop_C4x0 : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x1 : K true stop_T stop_t 3 stop_D3 stop_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x2 : K true stop_T stop_t 3 stop_D3 stop_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x3 : K true stop_T stop_t 3 stop_D3 stop_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x4 : K true stop_T stop_t 3 stop_D3 stop_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x5 : K true stop_T stop_t 3 stop_D3 stop_G4x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x6 : K true stop_T stop_t 3 stop_D3 stop_G4x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x7 : K true stop_T stop_t 3 stop_D3 stop_G4x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x8 : K true stop_T stop_t 3 stop_D3 stop_G4x8 = true := rfl
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LN (LN (LN (LL stop_B stop_W stop_I3 stop_C4x0) (LL stop_B stop_W stop_I3 stop_C4x1)) (LN (LL stop_B stop_W stop_I3 stop_C4x2) (LL stop_B stop_W stop_I3 stop_C4x3))) (LN (LN (LN (LL stop_B stop_W stop_I3 stop_C4x4) (LL stop_B stop_W stop_I3 stop_C4x5)) (LL stop_B stop_W stop_I3 stop_C4x6)) (LN (LL stop_B stop_W stop_I3 stop_C4x7) (LL stop_B stop_W stop_I3 stop_C4x8))))
noncomputable def stop_G5x0:=[([w28,w6,w0,w8,w1],[64,11,3,52,2,14,5,12,13,10,77,18,6,8]),([w6,w56,w0,w3,w1],[52,9,2,12,3,29,14,5,61,8,13,56,53,0]),([w12,w2,w0,w47,w3,w1],[5,2,11,3,1,6,8,13,35,40,21,10,54,86,55,62])]
noncomputable def stop_G5x1:=[([w64,w0,w8,w3,w1],[9,2,15,24,14,59,3,53,8,5,18,12,13,84,56]),([w2,w0,w49,w1,w4],[59,58,2,6,3,7,1,8,20,4,54,52]),([w18,w6,w2,w76,w1],[12,10,64,2,59,13,7,54,1,61,53]),([w10,w6,w2,w0,w4],[59,2,9,1,23,7,10,4,5,57,54,52,0]),([w2,w0,w3,w1,w116],[52,7,9,2,6,12,53,1,54,21,20,62]),([w2,w0,w42,w1,w4],[58,5,6,7,1,2,3,64,8,10,20,52,55,57]),([w54,w2,w0,w3,w1,w5],[19,12,5,1,11,3,4,2,8,10,60]),([w2,w0,w3,w1,w117],[52,7,9,2,6,12,53,1,54,21,20,65]),([w2,w0,w7,w4],[5,6,2,1,7,58,59,8,52,14,53,63,54,0]),([w2,w0,w40,w3,w1,w5],[18,16,12,19,4,3,1,2,60,0])]
noncomputable def stop_G5x2:=[([w16,w6,w0,w1,w4],[59,58,3,6,7,8,19,4,11,52,64,0]),([w2,w73,w0,w1,w4],[58,52,2,7,6,1,4,5,9,8,10,54,57,105,0]),([w12,w2,w1,w4,w17,w5],[3,4,8,18,1,7,56,20,25,10]),([w30,w6,w2,w0,w3,w1],[12,2,1,5,11,19,6,56,60,3,27,22,10,53]),([w31,w6,w2,w0,w3,w1],[19,12,1,8,11,2,9,6,60,3,55,24,10,53]),([w18,w2,w15,w3,w1],[59,54,11,15,2,9,1,53,10]),([w81,w2,w0,w3,w1,w5],[5,2,1,6,8,4,7,3,11,12,10,21,53,63,52]),([w29,w30,w2,w0,w3,w1],[5,2,3,11,1,19,15,56,12,27,10,57,53,52,0]),([w88,w2,w0,w3,w1,w5],[11,5,2,1,3,4,19,15,12,8,10,21,52])]
noncomputable def stop_G5x3:=[([w2,w0,w3,w111,w1,w5],[5,6,11,1,13,16,4,8,12,3,2,53,60,62]),([w13,w6,w0,w3,w1],[91,7,52,4,1,12,3,2,19,11,10,57,61,0]),([w12,w2,w0,w114,w4,w5],[3,1,5,4,55,18,10,7,2,20,54,109]),([w2,w0,w59,w1,w4,w5],[3,13,1,19,16,6,22,56,53,26,57,54,0]),([w18,w6,w2,w1,w4],[58,59,7,6,2,8,1,18,4,54,52,0]),([w10,w13,w2,w0,w4,w5],[1,10,7,2,18,4,52,12,5,9,33,57,0]),([w2,w0,w39,w1,w4,w5],[6,3,1,7,18,4,10,30,12,20,55,54,53,0]),([w16,w13,w0,w1,w4,w5],[1,10,4,7,2,19,3,52,5,11,20,58,56,0]),([w55,w6,w2,w0,w1,w4],[6,5,10,13,4,2,54,1,18,8,7,58,52,0]),([w2,w0,w3,w1,w79,w5],[5,6,1,13,16,12,4,8,3,2,11,53,60,62]),([w2,w97,w0,w3,w1],[59,2,9,15,13,11,54,7,61,16]),([w36,w2,w0,w4,w5],[52,6,15,2,10,25,5,4,1,3,57,63,55,0])]
noncomputable def stop_G5x4:=[([w2,w0,w51,w4,w5],[58,12,55,1,6,7,3,4,8,54,0]),([w2,w0,w39,w3,w1,w5],[6,18,12,16,1,3,4,7,53,57,0]),([w16,w13,w0,w3,w1,w5],[2,12,1,11,4,3,19,56,5,10,60,53]),([w6,w2,w15,w3,w1,w35],[9,2,11,5,8,12,7,3,59,48,10,15,79]),([w18,w6,w8,w3,w1],[11,2,64,59,9,12,15,53,3,13,14,18,10,84]),([w6,w8,w3,w1,w20],[59,2,9,36,8,3,24,13,5,61,14,56,52,79]),([w12,w2,w9,w1,w4,w5],[3,1,8,25,56,10,18,4,20,55,54])]
noncomputable def stop_G5x5:=[([w14,w6,w0,w3,w1,w4],[14,1,4,13,16,80,57,7,52,0]),([w12,w2,w3,w1,w17,w5],[3,1,8,25,11,4,55,13,14,17,10,21,56]),([w0,w8,w3,w1,w43],[59,2,9,12,24,3,8,53,5,14,13,18,60,56]),([w0,w8,w3,w1,w7],[59,2,9,12,8,14,3,5,53,13,21,52,56,0]),([w16,w0,w3,w1,w7],[59,2,8,3,12,5,6,9,7,53,56,52,0]),([w2,w0,w3,w1,w61,w5],[5,6,2,1,7,3,4,8,12,19,11,0]),([w6,w2,w0,w76,w1],[59,12,10,1,13,8,5,54,7,61,56,53,60]),([w54,w2,w0,w1,w4,w5],[5,1,10,19,3,4,2,52,8,27,11,20,0]),([w2,w0,w1,w4,w80],[58,5,6,7,1,2,3,20,8,9,52,55,54,57,0]),([w2,w0,w40,w1,w4,w5],[18,1,3,10,4,19,2,52,30,7,11,20,56,0])]
noncomputable def stop_G5x6:=[([w10,w2,w8,w4,w5],[2,9,1,3,10,52,4,7,17,20,55,6,117,0]),([w66,w2,w0,w3,w1,w5],[5,6,1,19,8,13,11,4,12,3,15,21,53,52,62,0]),([w28,w16,w6,w0,w1],[64,3,11,12,19,2,59,78,10,52]),([w30,w2,w0,w1,w4,w5],[22,1,3,19,10,4,2,52,27,20,56,0]),([w2,w0,w3,w42,w1,w20],[5,9,1,2,3,11,7,8,10,21,55,12,52]),([w68,w2,w0,w3,w1,w7],[6,5,8,31,12,13,54,2,9,1,0]),([w31,w2,w0,w3,w1,w43],[19,8,11,1,12,2,6,9,60,24,3,55,10,53]),([w10,w2,w0,w4,w26,w5],[1,10,5,2,3,4,12,52,27,18,9,55,57,0]),([w6,w0,w8,w1,w4],[59,2,9,10,14,3,8,4,52,18,6,13,11,74,100,64,0]),([w12,w2,w0,w47,w1,w4],[3,8,10,1,6,2,13,9,18,35,20,11,55,57,54,86,0]),([w33,w2,w0,w4,w5],[52,9,25,2,10,17,3,8,1,4,20,55,54,0])]
noncomputable def stop_G5x7:=[([w6,w2,w0,w75,w1],[69,12,52,1,10,17,61,56]),([w18,w2,w3,w1,w7],[59,13,2,9,7,54,53,12,0]),([w6,w46,w0,w3,w1],[77,12,2,52,1,61,5,8,11,30,56,53]),([w10,w6,w8,w3,w1],[2,9,12,3,15,64,52,6,13,11,61,0]),([w2,w0,w1,w4,w79,w5],[5,6,1,7,4,3,8,27,19,10,12,20,55,52,53,54,57,0]),([w30,w2,w0,w3,w42,w1],[12,5,2,1,11,3,19,56,27,22,10,60]),([w32,w6,w2,w15,w3,w1],[2,9,15,5,1,7,11,3,59,8,37,53,89,0]),([w96,w46,w0,w3,w1],[77,12,2,52,1,61,5,8,11,30,56,53]),([w13,w6,w0,w1,w4],[7,14,4,10,1,52,2,5,19,58,3,11,90,119,0])]
noncomputable def stop_G5x8:=[([w2,w0,w3,w9,w1,w7],[5,8,13,7,2,12,1,21,54,9,56,0]),([w6,w2,w45,w0,w3,w1],[9,12,2,7,15,61,1,37,53,0]),([w14,w0,w1,w4,w26,w5],[7,1,6,4,5,8,3,10,38,20,18,58,60,0]),([w14,w0,w8,w1,w4,w5],[4,10,1,14,13,18,3,5,6,9,15,20,52,56,58,0]),([w2,w0,w3,w1,w7,w52],[6,5,7,8,2,54,14,1,9,53,52,0]),([w6,w2,w0,w9,w1,w4],[1,5,2,10,64,3,13,7,8,54,69,0]),([w33,w2,w0,w3,w4,w5],[3,13,1,8,15,4,17,52,6,10,26,54,55]),([w6,w2,w0,w3,w1,w17],[1,5,11,4,13,31,8,3,21,6,10,2,9,12,53,60]),([w21,w2,w0,w9,w1,w5],[2,11,5,1,12,4,8,3,55,10,6]),([w14,w6,w0,w1,w4],[58,13,4,1,14,7,5,10,9,120,15,52,54,80,0]),([w12,w14,w2,w0,w1,w5],[1,10,2,18,6,4,23,53,52,13,39,5,14,20,55,75,0])]
noncomputable def stop_G5x9:=[([w24,w12,w2,w0,w1,w5],[11,1,17,2,5,3,56,10,19,4,13,39,21,53]),([w2,w15,w3,w1,w7],[5,2,7,9,71,12,53,54,76,61,0]),([w2,w0,w15,w3,w1,w7],[5,2,9,12,1,53,21,61,76,57,0]),([w10,w6,w2,w15,w3,w1],[2,9,12,15,61,1,6,11,53,0]),([w23,w10,w2,w0,w4,w5],[1,4,10,7,3,5,9,18,33,55,52,70,0])]
noncomputable def stop_G5x10:=[([w6,w2,w0,w15,w1,w4],[2,10,9,8,59,58,3,54,74,71,0]),([w6,w2,w0,w7,w4],[58,2,6,7,5,59,8,10,14,57,54,0]),([w2,w0,w47,w1,w4],[58,17,1,7,5,2,20,3,8,112,54,18,55,86]),([w6,w2,w0,w3,w1,w35],[9,2,12,7,8,11,59,3,1,6,10,15,79]),([w53,w2,w0,w3,w1,w7],[19,5,8,6,9,12,21,7,2,14,1,42,11,65,0]),([w6,w2,w0,w1,w4,w52],[6,5,7,1,2,8,54,3,4,14,58,52,0]),([w12,w6,w2,w0,w1,w4],[1,5,10,4,6,2,13,3,14,8,35,11,54,52,58,61,0]),([w23,w12,w2,w0,w1,w5],[1,17,5,10,3,4,6,19,18,11,13,39,8,20,53,52,70,0])]
noncomputable def stop_G5x11:=[([w63,w2,w0,w3,w1,w5],[3,13,1,8,4,17,16,15,11,34,52,53]),([w21,w2,w0,w3,w1,w43],[6,5,11,1,8,4,16,17,13,12,3,60]),([w83,w2,w0,w3,w1,w5],[11,3,13,1,4,16,17,5,52,15,9,21,53]),([w22,w6,w0,w8,w3,w1],[11,3,14,24,13,12,9,5,56,51,7,22,60,54]),([w22,w6,w2,w0,w3,w1],[11,7,17,1,16,9,60,56,3,12,53]),([w10,w12,w2,w4,w5],[1,3,5,2,17,20,7,4,18,103,55,13,52,0])]
noncomputable def stop_G5x12:=[([w2,w0,w48,w1,w4,w5],[3,1,22,2,10,56,6,20,53,57,55,52,54,0]),([w23,w13,w0,w3,w1,w5],[6,1,3,8,4,7,43,17,11,10,26,52,0]),([w6,w0,w8,w3,w1,w7],[2,9,12,14,5,8,53,59,28,36,76,79,0]),([w86,w2,w0,w3,w1,w5],[17,11,3,8,1,4,13,16,12,60]),([w2,w0,w41,w1,w4,w5],[18,1,3,10,4,9,2,30,6,13,11,20,66,56,0]),([w2,w0,w74,w1,w4,w5],[3,1,8,2,9,10,17,6,4,11,20,57,54,0]),([w2,w0,w25,w3,w1,w5],[6,9,3,15,1,13,16,4,52,24,34,53,0]),([w16,w6,w0,w3,w1,w4],[3,4,5,6,7,8,24,10,52,64,53,0]),([w2,w0,w3,w1,w115,w5],[3,9,1,2,5,11,12,4,8,6,10,15,53,62])]
noncomputable def stop_G5x13:=[([w29,w22,w2,w0,w3,w1],[5,13,4,11,1,16,17,3,12,52,15,9,53]),([w21,w6,w2,w0,w3,w1],[17,12,16,1,4,5,8,13,6,3,60]),([w6,w2,w15,w3,w1,w20],[9,2,11,8,7,59,1,21,10,61]),([w2,w0,w9,w1,w50,w5],[5,1,11,2,12,4,8,3,55,6,10]),([w2,w0,w105,w3,w1,w5],[3,9,11,2,5,1,12,4,8,6,15,10,63,53,62]),([w65,w2,w0,w3,w1,w5],[3,8,9,17,1,7,2,15,11,4,34,53,62,0]),([w6,w2,w15,w1,w4],[58,2,7,6,5,1,23,9,71,3,59,54,74,0])]
noncomputable def stop_G5x14:=[([w22,w2,w0,w49,w3,w1],[11,3,1,13,16,17,5,9,12,56,60,53]),([w13,w6,w0,w3,w1,w4],[7,14,1,4,16,90,3,52,57,53,0]),([w14,w2,w0,w1,w17,w5],[4,18,1,23,13,7,20,5,19,6,15,52,53,0]),([w23,w2,w0,w1,w17,w5],[1,5,4,13,2,10,3,18,55,11,8,7,6,15,20,53,52]),([w85,w2,w0,w3,w1,w5],[6,3,8,12,16,1,4,17,19,9,2,65]),([w2,w48,w3,w1,w20,w5],[5,7,2,1,9,11,3,4,57,22,10,21,56]),([w31,w2,w3,w9,w1,w5],[13,12,8,3,4,1,11,2,63,10,55]),([w72,w2,w0,w3,w9,w1],[11,15,1,18,3,2,13,54,56,9,10]),([w89,w2,w0,w3,w1,w5],[2,5,11,1,12,4,8,3,9,17,19,10,63]),([w24,w2,w0,w1,w17,w5],[1,2,3,11,4,5,56,10,6,21,53,60]),([w82,w2,w0,w3,w1,w5],[5,11,1,4,8,12,3,9,2,17,19,10])]
noncomputable def stop_G5x15:=[([w2,w0,w3,w7,w4],[5,6,1,13,12,8,54,7,21,58,59,52,53,0]),([w53,w6,w2,w0,w3,w1],[19,12,6,9,11,5,1,8,7,2,3,42,14,10,53,57]),([w14,w0,w3,w1,w26,w5],[6,1,5,7,8,4,16,38,3,9,15,26,18,53,0]),([w2,w0,w3,w51,w4,w5],[3,7,1,16,4,8,6,12,54,55,53]),([w6,w0,w8,w3,w1,w4],[3,14,5,4,24,13,8,64,18,6,52,0]),([w63,w2,w0,w1,w4,w5],[5,17,4,7,1,8,18,3,9,52,10,15,20,0]),([w22,w2,w0,w1,w4,w5],[17,4,3,1,16,9,22,13,52,56,26,0])]
noncomputable def stop_G5x16:=[([w24,w13,w0,w1,w4,w5],[6,1,10,4,7,17,3,52,8,11,20,54,53,0]),([w2,w0,w3,w1,w7,w35],[5,9,2,8,7,12,21,44,1,6,11,65,0]),([w32,w6,w2,w0,w3,w1],[2,7,9,15,1,8,59,11,3,37,53,89,0]),([w10,w14,w2,w0,w4,w5],[1,4,23,7,10,9,18,5,27,52,75,55,0]),([w23,w13,w0,w1,w4,w5],[6,1,7,4,3,8,17,10,43,20,60,53,0]),([w2,w0,w3,w1,w77,w5],[3,8,9,13,1,4,11,17,12,15,52,0]),([w2,w0,w50,w4,w5],[58,17,13,1,5,4,11,3,8,10,9,55,0]),([w2,w0,w25,w1,w4,w5],[6,18,1,10,3,4,13,30,15,20,52,54,0]),([w14,w0,w19,w1,w4,w5],[6,1,16,7,4,18,3,8,58,15,26,56,60,0]),([w6,w2,w0,w1,w4,w17],[1,5,4,10,13,7,2,3,8,50,6,11,64,58,52,0]),([w12,w6,w2,w0,w3,w1],[11,2,1,5,6,8,13,54,3,21,14,35,40,10,57,56,53,60,0])]
noncomputable def stop_D5:=(BN (BN (BN (BN (BN (BL stop_G5x0) (BL stop_G5x1)) (BL stop_G5x2)) (BL stop_G5x3)) (BN (BN (BN (BL stop_G5x4) (BL stop_G5x5)) (BL stop_G5x6)) (BL stop_G5x7))) (BN (BN (BN (BL stop_G5x8) (BN (BL stop_G5x9) (BL stop_G5x10))) (BN (BL stop_G5x11) (BL stop_G5x12))) (BN (BN (BL stop_G5x13) (BL stop_G5x14)) (BN (BL stop_G5x15) (BL stop_G5x16)))))
set_option maxHeartbeats 0 in theorem stop_C5x0 : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x1 : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x2 : K true stop_T stop_t 4 stop_D4 stop_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x3 : K true stop_T stop_t 4 stop_D4 stop_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x4 : K true stop_T stop_t 4 stop_D4 stop_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x5 : K true stop_T stop_t 4 stop_D4 stop_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x6 : K true stop_T stop_t 4 stop_D4 stop_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x7 : K true stop_T stop_t 4 stop_D4 stop_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x8 : K true stop_T stop_t 4 stop_D4 stop_G5x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x9 : K true stop_T stop_t 4 stop_D4 stop_G5x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x10 : K true stop_T stop_t 4 stop_D4 stop_G5x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x11 : K true stop_T stop_t 4 stop_D4 stop_G5x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x12 : K true stop_T stop_t 4 stop_D4 stop_G5x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x13 : K true stop_T stop_t 4 stop_D4 stop_G5x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x14 : K true stop_T stop_t 4 stop_D4 stop_G5x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x15 : K true stop_T stop_t 4 stop_D4 stop_G5x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x16 : K true stop_T stop_t 4 stop_D4 stop_G5x16 = true := rfl
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x0) (LL stop_B stop_W stop_I4 stop_C5x1)) (LL stop_B stop_W stop_I4 stop_C5x2)) (LL stop_B stop_W stop_I4 stop_C5x3)) (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x4) (LL stop_B stop_W stop_I4 stop_C5x5)) (LL stop_B stop_W stop_I4 stop_C5x6)) (LL stop_B stop_W stop_I4 stop_C5x7))) (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x8) (LN (LL stop_B stop_W stop_I4 stop_C5x9) (LL stop_B stop_W stop_I4 stop_C5x10))) (LN (LL stop_B stop_W stop_I4 stop_C5x11) (LL stop_B stop_W stop_I4 stop_C5x12))) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x13) (LL stop_B stop_W stop_I4 stop_C5x14)) (LN (LL stop_B stop_W stop_I4 stop_C5x15) (LL stop_B stop_W stop_I4 stop_C5x16)))))
noncomputable def stop_G6x0:=[([w27,w0,w8,w3,w1,w5],[53,2,55,28,1,15,16,3,9,22,13,17,110,56,60,0]),([w2,w0,w19,w1,w4,w5],[52,6,25,5,16,2,1,4,3,56,49,53,57,22,58,0]),([w2,w0,w103,w3,w1,w5],[52,53,11,2,9,15,1,4,8,3,13,17,16,21,63,62,0]),([w10,w6,w2,w0,w3,w1],[59,2,9,12,1,7,15,64,57,53,11,37,52,0]),([w28,w6,w2,w0,w1],[54,12,5,68,2,9,6,1,11,52,10,14,78,8,57,55,0]),([w6,w0,w8,w3,w1],[2,12,9,24,3,14,64,5,15,52,53,13,8,61,67,65,59,77,0]),([w33,w2,w0,w3,w1,w5],[52,7,9,3,8,2,1,15,4,17,25,47,53,55,62,54,60,0]),([w29,w2,w0,w8,w3,w1],[52,9,53,11,2,15,1,13,17,16,3,56,61,57,54,0]),([w44,w6,w2,w0,w3,w1],[64,16,52,53,12,2,61,1,67,54,0])]
noncomputable def stop_G6x1:=[([w10,w2,w8,w3,w1,w5],[52,56,3,12,15,9,2,1,61,6,11,7,0]),([w30,w2,w0,w3,w19,w1,w5],[12,4,16,1,5,3,2,19,15,56,60,95,96,0]),([w64,w2,w0,w3,w1],[53,2,11,54,68,1,5,9,15,12,14,10,65,57,0]),([w2,w56,w0,w3,w1,w5],[56,1,11,3,60,9,61,15,55,2,23,53,0]),([w72,w2,w0,w3,w1],[53,17,11,2,57,1,9,3,18,13,15,16,54,84,63,0])]
noncomputable def stop_G6x2:=[([w2,w0,w49,w8,w3,w1],[52,9,11,53,2,15,1,17,13,16,67,12,61,56,54,0]),([w6,w2,w0,w3,w1,w11],[52,6,9,2,12,29,53,1,4,13,57,61,54,0]),([w30,w2,w0,w3,w1,w5],[56,1,11,3,19,12,22,2,4,6,96,60,95,31,10,57,0]),([w2,w0,w3,w1,w26,w5],[52,6,25,5,19,11,4,1,3,8,12,2,16,85,18,58,15,65,53,0]),([w31,w2,w0,w3,w1,w5],[55,2,1,12,16,3,4,8,19,9,6,93,60,63,0]),([w2,w0,w3,w110,w1,w5],[52,53,6,16,15,19,8,3,2,1,4,13,34,65,62,0]),([w6,w2,w0,w3,w1,w20],[59,2,9,41,7,16,1,8,5,57,31,36,56,53,52,54,61,0]),([w13,w2,w0,w1,w4,w5],[52,7,106,23,18,6,10,4,1,19,2,5,33,11,58,55,82,0])]
noncomputable def stop_G6x3:=[([w2,w0,w3,w42,w19,w1],[52,54,12,3,2,16,1,6,19,15,53,56,64,62,0]),([w95,w0,w3,w1,w5],[53,55,12,1,13,5,6,56,11,10,62]),([w18,w6,w2,w0,w3,w1],[59,53,12,2,11,54,1,10,61,67,0]),([w2,w0,w3,w1,w4,w17,w5],[3,1,18,4,13,31,8,55,56,6,26,16,0]),([w2,w0,w3,w59,w1,w5],[56,1,16,53,11,13,6,3,22,122,7,19,57,0]),([w29,w2,w0,w3,w19,w1],[52,54,16,3,1,15,2,6,19,53,12,11,56,57,55,0])]
noncomputable def stop_G6x4:=[([w31,w2,w0,w3,w1,w11,w5],[2,1,6,9,11,8,12,55,19,60,28,23,16,93,53,0]),([w2,w0,w1,w4,w26,w5],[52,6,25,5,19,4,1,10,3,2,20,58,8,27,18,11,57,55,73,0]),([w18,w6,w2,w3,w1],[53,2,12,13,54,11,59,7,1,8,10,61,0]),([w46,w0,w3,w1,w5],[56,1,5,11,61,55,14,7,15,9,30,60,0]),([w2,w46,w0,w3,w1,w5],[56,1,16,60,7,9,61,55,17,53,0]),([w2,w0,w8,w1,w4,w5],[52,9,10,2,55,74,3,13,30,6,17,4,1,56,0]),([w16,w2,w0,w1,w4,w5],[58,55,1,19,6,7,4,3,30,20,56,52,0]),([w2,w0,w75,w1,w5],[56,3,10,1,61,55,7,11,5,60,53,54,0]),([w2,w0,w3,w19,w1,w20,w5],[1,3,19,11,31,4,22,2,52,45,56,9,16,21,53,57,55,0]),([w2,w0,w3,w1,w43],[53,2,12,68,54,5,11,9,1,14,10,65,62,0]),([w2,w0,w3,w1,w7],[68,7,9,2,8,13,54,1,12,59,5,53,21,52,0])]
noncomputable def stop_G6x5:=[([w0,w8,w3,w1,w11,w5],[55,2,1,9,11,3,8,60,12,13,24,4,76,17,22,53,56,0]),([w2,w0,w3,w60,w1,w5],[52,56,11,3,118,17,15,22,13,6,1,9,10,53]),([w2,w0,w3,w1,w51,w5],[55,53,2,1,12,7,6,19,3,4,8,54,0]),([w16,w0,w3,w1,w11,w5],[53,55,2,3,12,1,24,22,9,8,7,6,4,56,60,123]),([w10,w2,w0,w4,w5],[55,3,1,2,9,101,23,7,18,10,5,4,66,63,0]),([w14,w2,w0,w3,w1,w4,w5],[13,1,6,29,4,18,58,75,5,7,26,52,55,0]),([w23,w2,w0,w3,w1,w4,w5],[17,1,7,4,8,3,16,18,52,10,26,70,73,53,0]),([w2,w0,w3,w1,w62,w5],[55,2,1,9,11,3,8,60,12,13,16,4,17,6,25,54,15,62,0]),([w6,w2,w0,w1,w4],[6,68,2,8,1,4,10,58,7,59,52,57,14,23,54,53,0]),([w2,w8,w3,w1,w20,w5],[52,9,11,2,55,7,3,1,16,114,56,13,0]),([w28,w2,w0,w8,w1,w5],[52,56,11,9,121,15,2,10,3,6,1,54,0]),([w28,w16,w2,w0,w1,w5],[78,56,1,12,19,3,55,2,11,4,10,52,0])]
noncomputable def stop_G6x6:=[([w2,w0,w3,w42,w1],[53,2,12,54,3,11,8,1,7,6,9,64,10,65,52,0]),([w12,w2,w0,w3,w1,w4,w5],[3,1,8,56,16,18,6,4,55,13,26,54,57,0]),([w2,w100,w0,w3,w1],[53,55,2,11,54,61,14,10,62]),([w13,w2,w0,w3,w1,w5],[52,7,82,16,1,12,18,4,2,25,5,33,19,62,53,65,66,91,58,0]),([w34,w6,w2,w0,w3,w1],[59,54,12,16,19,9,13,11,7,2,1,53,61,60,0]),([w2,w0,w3,w112,w1],[53,55,11,5,13,61,54,10,62]),([w6,w2,w0,w3,w19,w1],[52,54,12,16,1,6,2,19,15,53,3,56,124,61,0]),([w36,w2,w0,w3,w1,w5],[52,7,5,70,1,3,45,4,47,19,25,53,8,2,62,65,60,78,0]),([w6,w2,w0,w8,w3,w1],[52,9,12,53,2,16,1,17,13,15,61,56,54,0]),([w2,w0,w49,w3,w1],[53,2,12,54,3,11,8,1,7,6,59,10,62,0]),([w16,w6,w0,w3,w1],[53,12,2,24,3,6,7,59,8,5,64,14,67,65,0]),([w2,w0,w3,w1,w43,w11],[52,6,9,53,12,2,29,1,4,13,8,57,59,54,0])]
noncomputable def stop_G6x7:=[([w24,w2,w0,w1,w4,w5],[58,17,1,7,4,3,22,72,56,20,33,52,0]),([w6,w2,w15,w3,w1],[53,2,12,54,15,5,7,6,3,1,14,8,9,10,71,65,67,0]),([w14,w2,w0,w1,w4,w5],[58,13,4,23,1,18,6,7,104,9,5,27,15,20,52,55,75,0]),([w23,w2,w0,w1,w4,w5],[58,17,1,7,4,3,8,20,9,72,18,33,15,52,55,70,0]),([w2,w0,w3,w1,w50,w5],[53,13,9,12,1,3,8,7,4,73,11,65,72,52,0]),([w24,w2,w0,w9,w1,w5],[69,12,56,1,2,11,3,22,4,7,13,63,52,128,0]),([w2,w0,w3,w1,w4,w26,w5],[6,1,13,5,4,8,16,52,18,3,7,26,73,72,70,54,57,0])]
noncomputable def stop_G6x8:=[([w2,w0,w3,w1,w17,w5],[55,3,1,8,4,11,2,94,18,13,7,56,16,6,53,60,0]),([w6,w2,w0,w3,w1,w7],[53,2,7,6,12,5,9,8,54,59,41,14,57,68,0]),([w2,w0,w9,w1,w4,w5],[55,3,1,8,2,23,4,13,56,18,115,7,10,69,52,58,63,0]),([w29,w2,w0,w3,w9,w1],[54,3,55,1,8,11,15,2,69,56,13,10,52,61,0]),([w22,w2,w0,w3,w1,w5],[56,1,16,3,17,11,7,97,22,4,9,60,55,0]),([w12,w2,w0,w1,w4,w5],[3,1,55,8,23,2,92,18,17,4,13,6,10,58,52,56,63,0]),([w13,w2,w0,w3,w1,w4,w5],[7,1,6,18,29,4,16,52,5,82,26,57,53,54,0])]
noncomputable def stop_G6x9:=[([w2,w0,w3,w9,w1,w11,w5],[1,13,2,8,11,4,12,22,55,7,28,6,23,56,15,60,54,61,0]),([w12,w2,w0,w3,w1,w5],[55,3,8,1,11,2,92,56,53,13,17,6,16,60,0]),([w27,w2,w0,w3,w9,w1,w5],[1,13,2,7,8,15,16,69,55,52,11,28,6,34,54,61,57]),([w2,w0,w1,w4,w17,w5],[3,1,55,18,4,23,2,94,13,7,8,56,10,6,58,52,0]),([w2,w0,w48,w3,w1,w5],[56,1,11,53,2,9,15,3,22,113,17,10,57,0]),([w6,w2,w0,w3,w9,w1],[64,11,1,5,7,2,54,13,8,69,61,12,10,60,57,0])]
noncomputable def stop_G6x10:=[([w24,w2,w0,w3,w1,w20,w5],[1,7,11,4,16,3,5,9,56,31,21,52,53,55,0]),([w6,w2,w0,w15,w3,w1],[53,2,12,9,5,54,11,15,67,71,61,8,10,0]),([w2,w0,w8,w3,w1,w4,w5],[1,3,13,16,56,17,52,24,6,74,53,55,54,0]),([w16,w2,w0,w3,w1,w4,w5],[1,3,7,6,58,56,55,24,26,52,54,57,61,0]),([w21,w2,w0,w3,w1,w5],[5,6,16,12,1,4,8,9,17,3,7,73,85,60,72,65,0]),([w6,w2,w0,w3,w1,w4],[54,5,13,1,6,29,4,68,58,52,8,59,7,57,53,64,0]),([w22,w2,w0,w8,w3,w1,w5],[11,1,15,56,3,17,13,16,7,97,60,53,0]),([w21,w2,w0,w3,w1,w11,w5],[17,1,9,6,11,8,4,29,12,60,24,5,28,13,16,53,63,85,0])]
noncomputable def stop_D6:=(BN (BN (BN (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BL stop_G6x2)) (BL stop_G6x3)) (BN (BN (BL stop_G6x4) (BL stop_G6x5)) (BL stop_G6x6))) (BN (BN (BL stop_G6x7) (BL stop_G6x8)) (BN (BL stop_G6x9) (BL stop_G6x10))))
set_option maxHeartbeats 0 in theorem stop_C6x0 : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x1 : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x2 : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x3 : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x4 : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x5 : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x6 : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x7 : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x8 : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x9 : K true stop_T stop_t 5 stop_D5 stop_G6x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x10 : K true stop_T stop_t 5 stop_D5 stop_G6x10 = true := rfl
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x0) (LL stop_B stop_W stop_I5 stop_C6x1)) (LL stop_B stop_W stop_I5 stop_C6x2)) (LL stop_B stop_W stop_I5 stop_C6x3)) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x4) (LL stop_B stop_W stop_I5 stop_C6x5)) (LL stop_B stop_W stop_I5 stop_C6x6))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x7) (LL stop_B stop_W stop_I5 stop_C6x8)) (LN (LL stop_B stop_W stop_I5 stop_C6x9) (LL stop_B stop_W stop_I5 stop_C6x10))))
noncomputable def stop_G7x0:=[([w27,w2,w0,w3,w1,w5],[53,2,17,1,66,22,16,15,13,4,28,55,11,34,70,62,0]),([w2,w0,w3,w19,w1,w5],[11,125,13,63,15,5,6,52,1,3,22,2,56,7,53,19,16,57,0]),([w10,w2,w0,w3,w1,w5],[56,3,1,61,2,66,8,7,15,11,9,12,53,0]),([w6,w2,w0,w3,w1],[6,2,12,16,9,1,5,54,4,13,53,8,7,68,62,0]),([w28,w2,w0,w1,w5],[5,99,6,9,11,63,15,66,2,3,17,1,10,55,0]),([w93,w2,w0,w3,w1,w5],[56,53,2,1,11,55,3,17,14,5,10,111]),([w2,w0,w8,w3,w1,w5],[9,67,11,2,15,56,17,1,3,52,16,53,13,14,55,0]),([w16,w2,w0,w3,w1,w5],[53,19,12,1,16,4,3,6,7,56,2,55,17,46,67,129,0]),([w44,w2,w0,w3,w1,w5],[56,16,61,5,55,17,1,11,2,3,53,46,67,63,0])]
noncomputable def stop_G7x1:=[([w2,w0,w3,w1,w11,w5],[6,126,9,66,2,13,8,1,11,55,73,22,12,29,53,60,0]),([w34,w2,w0,w3,w1,w5],[55,61,11,63,1,3,16,13,2,7,19,9,8,53,62,0]),([w2,w0,w1,w4,w5],[6,87,8,23,9,66,2,3,1,7,17,18,4,55,10,63,0]),([w2,w0,w3,w1,w20,w5],[55,3,2,1,8,98,11,7,9,16,56,31,66,53,0]),([w29,w2,w0,w3,w1],[5,6,9,2,11,1,66,3,4,54,13,15,57,16,53,62,55,0])]
noncomputable def stop_G7x2:=[([w2,w0,w3,w9,w1,w5],[56,3,1,11,116,2,8,13,7,15,55,10,63,53,0]),([w24,w2,w0,w3,w1,w5],[53,12,17,1,63,7,4,3,22,9,11,2,56,10,72,127,0]),([w2,w0,w3,w1,w4,w5],[6,87,8,66,13,63,1,3,29,18,4,55,16,7,53,56,0])]
noncomputable def stop_D7:=(BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BL stop_G7x2))
set_option maxHeartbeats 0 in theorem stop_C7x0 : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x1 : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x2 : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LL stop_B stop_W stop_I6 stop_C7x0) (LL stop_B stop_W stop_I6 stop_C7x1)) (LL stop_B stop_W stop_I6 stop_C7x2))
noncomputable def stop_G8x0:=[([w2,w0,w3,w1,w5],[5,62,6,9,15,2,11,13,8,1,16,63,3,7,66,4,0])]
noncomputable def stop_D8:=(BL stop_G8x0)
theorem stop_C8x0 : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LL stop_B stop_W stop_I7 stop_C8x0)
theorem stop_L : LowN true stop_R stop_T 9 := lowSearchT stop_B stop_I8 48 (rfl)

def target (x : Fin 5 → Bool) : Bool := (4003589667 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4]
def graphF : Sig := W 317197052851358636076604539374963650083
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem neg_graphF : neg graphF = graph := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using neg_graphF
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨0, by omega⟩ ⟨4, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨4, by omega⟩ ⟨5, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨5, by omega⟩ ⟨7, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨4, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨5, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨7, by omega⟩ graphF = false := by decide +kernel
def sample (r : Row) (i : Fin 5) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 5 => theInputs.getD i.val zero) = theInputs := rfl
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
    (computes : ∀ x : Fin 5 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates theInputs).getD C.output zero = graphF := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let r : Row := ⟨j, hj⟩
  exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 5 → Bool, C.eval (List.ofFn x) = target x) :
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
theorem excludes (low : LowN true [0,1,2,3,4] stop_T 9) :
    ∀ k, k < 9 → ¬Live true graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 5 target t) : 11 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hnot : 2 ≤ C.gates.countP isNot := two_drops_implies_two_nots
    (fun g hg => (legal g hg).1) hle01 hle12 hle23 hT0 hT1 hT2 hT3 (goal_eq C legal correct)
  have hpart := countP_part isNot C.gates
  obtain ⟨k, hk, run⟩ := physical_true C legal correct
  exact excludes stop_L k (by omega) run
end Cof1


namespace Main
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def target (x : Fin 6 → Bool) : Bool := (17195282833483227683 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def swap : Fin 6 → Fin 6 := ![0, 1, 2, 3, 5, 4]
def tableWitness : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [7, 10]⟩, ⟨.not, [7]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [0, 13]⟩, ⟨.or, [11, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 target 13 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower (t : ℕ) (h : HasCircuitSize 6 target t) : 13 ≤ t := by
  have permuted := Transfer.relabel_size swap target t h
  obtain ⟨b, s', save, step⟩ := Transfer.gate_elim_two 5
    (fun x : Fin 6 → Bool => target (x ∘ swap)) t
    (by refine ⟨![false, true, false, true, false, false], ?_⟩; decide +kernel)
    (by
      intro b
      cases b
      · refine ⟨![false, true, false, false, false], ![false, false, false, false, false], ?_⟩; decide +kernel
      · refine ⟨![false, true, false, false, false], ![false, false, false, false, false], ?_⟩; decide +kernel)
    permuted
  cases b
  · have eq : (fun y : Fin 5 → Bool => target ((Fin.snoc y false) ∘ swap)) = Cof0.target :=
      funext (by decide +kernel)
    rw [eq] at step
    have base := Cof0.lower s' step
    omega
  · have eq : (fun y : Fin 5 → Bool => target ((Fin.snoc y true) ∘ swap)) = Cof1.target :=
      funext (by decide +kernel)
    rw [eq] at step
    have base := Cof1.lower s' step
    omega

end Main

end PEqualNP.Outside.V_meta_129298__k13

theorem PEqualNP.Outside.V_meta_129298__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17195282833483227683 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17195282833483227683 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129298__k13.Main.upper, PEqualNP.Outside.V_meta_129298__k13.Main.lower⟩
