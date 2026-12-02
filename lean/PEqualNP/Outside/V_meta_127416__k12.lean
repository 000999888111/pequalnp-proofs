import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127416__k12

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
def w1:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w2:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w3:=0xffff0000ffff0000ffff0000ffff0000
def w4:=0xcccccccccccccccccccccccccccccccc
def w5:=0xffffffff00000000ffffffff00000000
def w6:=0xffccffccffccffccffccffccffccffcc
def w7:=0xffffffffccccccccffffffffcccccccc
def w8:=0xffffffffffccffccffffffffffccffcc
def w9:=0xf000f000f000f000f000f000f000f0
def w10:=0xff00ff00cc00cc00ff00ff00cc00cc
def w11:=0xffcc0000ffcc0000ffcc0000ffcc
def w12:=0xffffffffff00ff00ffffffffff00ff00
def w13:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w14:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w15:=0xffffa0a0ffffa0a0ffffa0a0ffffa0a0
def w16:=0xff33ff33ff00ff00ff33ff33ff00ff00
def w17:=0x330033000000000033003300000000
def w18:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w19:=0x33333333000000003333333300000000
def w20:=0xf0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c
def w21:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
def w22:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w23:=0xecececececececececececececececec
def w24:=0xf0f00000f0f00000f0f00000f0f0
def w25:=0xf0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0
def w26:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w27:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w28:=0xffffffffa0a0a0a0ffffffffa0a0a0a0
def w29:=0xffff0000ffcc0000ffff0000ffcc
def w30:=0x55555555554455445555555555445544
def w31:=0xaaaa0000aaaa0000aaaa0000aaaa
def w32:=0xffcc0000ffcc0000ffcc0000ffcc0000
def w33:=0xff00ff0000000000ff00ff00000000
def w34:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w35:=0x33333333330033003333333333003300
def w36:=0x5f4c5f4c5f4c5f4c5f4c5f4c5f4c5f4c
def w37:=0xf000f000f000f000f000f000f000f00
def w38:=0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c
def w39:=0xaaaaaaaaaa88aa88aaaaaaaaaa88aa88
def w40:=0xfafafafafafafafafafafafafafafafa
def w41:=0xfffffffff0f0f0f0fffffffff0f0f0f0
def w42:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w43:=0xff0fff0fff0cff0cff0fff0fff0cff0c
def w44:=0xf0f0f0f000000000f0f0f0f0
def w45:=0x22222222222222222222222222222222
def w46:=0x30303030303030303030303030303030
def w47:=0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
def w48:=0xccffccffccccccccccffccffcccccccc
def w49:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w50:=0xaaaaaaaa00000000aaaaaaaa
def w51:=0xffffffffffff0000ffffffffffff0000
def w52:=0x33ffff0000ffcc0033ffff0000ffcc
def w53:=0xf000f000c000c000f000f000c000c0
def w54:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w55:=0x44444444444444444444444444444444
def w56:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w57:=0x50505050505050505050505050505050
def w58:=0x5f5f00005f5f00005f5f00005f5f0000
def w59:=0x5f5f5f5f000000005f5f5f5f00000000
def w60:=0xff0aff0aff0aff0aff0aff0aff0aff0a
def w61:=0xffff3030ffff3030ffff3030ffff3030
def w62:=0xffffff00ffffff00ffffff00ffffff00
def w63:=0xffffffff0000ffccffffffff0000ffcc
def w64:=0xff00f000ff00f000ff00f000ff00f0
def w65:=0xff00ff00f000f000ff00ff00f000f0
def w66:=0xf0f0f0f0f000f000f0f0f0f0f000f00
def w67:=0xf3f0f3f0f0c0f0c0f3f0f3f0f0c0f0c
def w68:=0x5f5f5f5f4c4c4c4c5f5f5f5f4c4c4c4c
def w69:=0xaaaaaaaa88888888aaaaaaaa88888888
def w70:=0xffcc0f0cffcc0f0cffcc0f0cffcc0f0c
def w71:=0x222222220000000022222222
def w72:=0x303030300000000030303030
def w73:=0xffccffcc00000000ffccffcc
def w74:=0xa000a000a000a000a000a000a000a
def w75:=0xf000f000c000c000f000f000c000c
def w76:=0xaa00aa0088008800aa00aa00880088
def w77:=0xff00ff00a000a000ff00ff00a000a0
def w78:=0x32323232323232323232323232323232
def w79:=0x33333333303030303333333330303030
def w80:=0x5f5f5f5f5f4c5f4c5f5f5f5f5f4c5f4c
def w81:=0xaa00aa00aa22aa22aa00aa00aa22aa22
def w82:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w83:=0xaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8a
def w84:=0xb3b3b3b3a0a0a0a0b3b3b3b3a0a0a0a0
def w85:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w86:=0xcccccccceeeeeeeecccccccceeeeeeee
def w87:=0xccccccccfcfcfcfcccccccccfcfcfcfc
def w88:=0xf000f000f030f030f000f000f030f030
def w89:=0xf0f0f0f0f000f000f0f0f0f0f000f000
def w90:=0xf0f3f0f3f0c0f0c0f0f3f0f3f0c0f0c0
def w91:=0xf0faf0faf0faf0faf0faf0faf0faf0fa
def w92:=0xf0fff0fff0fcf0fcf0fff0fff0fcf0fc
def w93:=0xff00ff00fff0fff0ff00ff00fff0fff0
def w94:=0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
def w95:=0xffff0000ffff3030ffff0000ffff3030
def w96:=0xffff003300000000ffff003300000000
def w97:=0xffff0033ffcc0000ffff0033ffcc0000
def w98:=0xffffffffececececffffffffecececec
def w99:=0xfffffffffcfcfcfcfffffffffcfcfcfc
def w100:=0xaa00aa0000000000aa00aa
def w101:=0xf000f00000000000f000f0
def w102:=0xeeee0000eeee0000eeee0000eeee
def w103:=0xfffc0000fffc0000fffc0000fffc
def w104:=0xffff0000f0f00000ffff0000f0f0
def w105:=0xffff0000ff000000ffff0000ff00
def w106:=0x220022002200220022002200220022
def w107:=0x300030003000300030003000300030
def w108:=0x88008800aa00aa0088008800aa00aa
def w109:=0xc000c000f000f000c000c000f000f0
def w110:=0xcc00cc00ee00ee00cc00cc00ee00ee
def w111:=0xee00ee00ee00ee00ee00ee00ee00ee
def w112:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w113:=0xff00ff00ec00ec00ff00ff00ec00ec
def w114:=0xff00ff00ff000000ff00ff00ff0000
def w115:=0xaaa0aaa0a8a0a8a0aaa0aaa0a8a0a8a
def w116:=0xf0f00000f0f00000f0f00000f0f0000
def w117:=0xf0f0f0f0f0f0f000f0f0f0f0f0f0f00
def w118:=0xf3f0f3f0c0c0c0c0f3f0f3f0c0c0c0c
def w119:=0x3f3f3f3f0f0c0f0c3f3f3f3f0f0c0f0c
def w120:=0x55550000555500005555000055550000
def w121:=0xa0b3a0b3a0a0a0a0a0b3a0b3a0a0a0a0
def w122:=0xaa88aa88aa88aa88aa88aa88aa88aa88
def w123:=0xaaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8
def w124:=0xaaaaaaaaaa00aa00aaaaaaaaaa00aa00
def w125:=0xc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc
def w126:=0xee00ee00ee00ee00ee00ee00ee00ee00
def w127:=0xf0f00030f0f00030f0f00030f0f00030
def w128:=0xf0f0f0f0f0f0f000f0f0f0f0f0f0f000
def w129:=0xf0f0fffcf0f0fffcf0f0fffcf0f0fffc
def w130:=0xfa00fa00fa00fa00fa00fa00fa00fa00
def w131:=0xfafa0000fafa0000fafa0000fafa0000
def w132:=0xff00ff00ffaaffaaff00ff00ffaaffaa
def w133:=0xff0fff0fcc0ccc0cff0fff0fcc0ccc0c
def w134:=0xff30ff30ff30ff30ff30ff30ff30ff30
def w135:=0xff33ff33ff30ff30ff33ff33ff30ff30
def w136:=0xfff0fff0ffc0ffc0fff0fff0ffc0ffc0
def w137:=0xfff3fff3fff0fff0fff3fff3fff0fff0
def w138:=0xfffcfffcfffcfffcfffcfffcfffcfffc
def w139:=0xffff0000ffcc0000ffff0000ffcc0000
def w140:=0xffff0022ffff0022ffff0022ffff0022
def w141:=0xffff0030ffff0030ffff0030ffff0030
def w142:=0xfffff000fffff030fffff000fffff030
def w143:=0xffffffccffffffccffffffccffffffcc
def w144:=0xffffffff0000f0f0ffffffff0000f0f0
def w145:=0xffffffff0f0c0f0cffffffff0f0c0f0c
def w146:=0xffffffffaa88aa88ffffffffaa88aa88
def w147:=0xfffffffff0c0f0c0fffffffff0c0f0c0
def w148:=0xfffffffffff0fff0fffffffffff0fff0
def w149:=0xffffffffffffff00ffffffffffffff00
def w150:=0xaaaa000000000000aaaa
def w151:=0xf0f0000000000000f0f0
def w152:=0xa0a0a0a000000000a0a0a0a
def w153:=0xa0a0a0a000000000a0a0a0a0
def w154:=0xfcfcfcfc00000000fcfcfcfc
def w155:=0xfff0fff000000000fff0fff0
def w156:=0xfffff0f000000000fffff0f0
def w157:=0xffffff0000000000ffffff00
def w158:=0xaa000000aa000000aa000000aa
def w159:=0xf0000000f0000000f0000000f0
def w160:=0xa0a00000a0a00000a0a00000a0a
def w161:=0xa0a00000a0a00000a0a00000a0a0
def w162:=0xcccc0000cccc0000cccc0000cccc
def w163:=0xcece0000cece0000cece0000cece
def w164:=0xfafa0000fafa0000fafa0000fafa
def w165:=0xff000000ff000000ff000000ff00
def w166:=0xfff00000fff00000fff00000fff0
def w167:=0x22aaaa0000aa880022aaaa0000aa88
def w168:=0x5f005f004c004c005f005f004c004c
def w169:=0xa000a000a000a000a000a000a000a0
def w170:=0xb300b300a000a000b300b300a000a0
def w171:=0xcccccc00cccccc00cccccc00cccccc
def w172:=0xec00ec00ec00ec00ec00ec00ec00ec
def w173:=0xf000fc00f000fc00f000fc00f000fc
def w174:=0xf300f300f000f000f300f300f000f0
def w175:=0xff00ff000000f000ff00ff000000f0
def w176:=0xff00ff00fc00fc00ff00ff00fc00fc
def w177:=0x2020202020202020202020202020202
def w178:=0xa0a0a0a080808080a0a0a0a08080808
def w179:=0xc0f0c0f0c0c0c0c0c0f0c0f0c0c0c0c
def w180:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def w181:=0xf0f0f000f0f0f000f0f0f000f0f0f00
def w182:=0xf0f0f0f0f0f00000f0f0f0f0f0f0000
def w183:=0x13131313000000001313131300000000
def w184:=0x20202020202020202020202020202020
def w185:=0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def w186:=0x30333033303030303033303330303030
def w187:=0x33303330333033303330333033303330
def w188:=0x33333333202020203333333320202020
def w189:=0x3333ffff0000ffcc3333ffff0000ffcc
def w190:=0x4c5f4c5f4c4c4c4c4c5f4c5f4c4c4c4c
def w191:=0x54545454545454545454545454545454
def w192:=0x55005500550055005500550055005500
def w193:=0x555f555f444c444c555f555f444c444c
def w194:=0x5f5f5f5f5f005f005f5f5f5f5f005f00
def w195:=0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a
def w196:=0xa0a0a0a0a2a2a2a2a0a0a0a0a2a2a2a2
def w197:=0xa0b3a0b300000000a0b3a0b300000000
def w198:=0xa0eca0eca0eca0eca0eca0eca0eca0ec
def w199:=0xa0ffa0ffa0a0a0a0a0ffa0ffa0a0a0a0
def w200:=0xa0ffa0ffa0eca0eca0ffa0ffa0eca0ec
def w201:=0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w202:=0xaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a
def w203:=0xaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0a
def w204:=0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0
def w205:=0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00
def w206:=0xaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0a
def w207:=0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
def w208:=0xaaaaaaaaaaaa0000aaaaaaaaaaaa0000
def w209:=0xaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee
def w210:=0xb3b3b3b3b3a0b3a0b3b3b3b3b3a0b3a0
def w211:=0xbbb3bbb3aaa0aaa0bbb3bbb3aaa0aaa0
def w212:=0xc0c0c0c0c0f0c0f0c0c0c0c0c0f0c0f0
def w213:=0xc0f0c0f0c0c0c0c0c0f0c0f0c0c0c0c0
def w214:=0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def w215:=0xcccc0000cccc0000cccc0000cccc0000
def w216:=0xcccccccccccceeeecccccccccccceeee
def w217:=0xccccccccececececccccccccecececec
def w218:=0xccccececccccececccccececccccecec
def w219:=0xccecccecccecccecccecccecccecccec
def w220:=0xcceecceecceecceecceecceecceeccee
def w221:=0xccfcccfcccfcccfcccfcccfcccfcccfc
def w222:=0xcececececececececececececececece
def w223:=0xcfcccfcccfcccfcccfcccfcccfcccfcc
def w224:=0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0
def w225:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w226:=0xe0eee0eee0eee0eee0eee0eee0eee0ee
def w227:=0xe2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2
def w228:=0xeecceecceeeeeeeeeecceecceeeeeeee
def w229:=0xeeeceeeceeeceeeceeeceeeceeeceeec
def w230:=0xeeee0000eeee0000eeee0000eeee0000
def w231:=0xf050f050f050f050f050f050f050f050
def w232:=0xf0f0f000f0f0f000f0f0f000f0f0f000
def w233:=0xf0f0f0f050505050f0f0f0f050505050
def w234:=0xf0f0f0f0f0f00000f0f0f0f0f0f00000
def w235:=0xf0f0f0f0f2f2f2f2f0f0f0f0f2f2f2f2
def w236:=0xf0f0f0f0fafafafaf0f0f0f0fafafafa
def w237:=0xf0f3f0f3c0c0c0c0f0f3f0f3c0c0c0c0
def w238:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w239:=0xf3f3f3f3f0c0f0c0f3f3f3f3f0c0f0c0
def w240:=0xf3f3f3f3f3f0f3f0f3f3f3f3f3f0f3f0
def w241:=0xfcccfcccfcfcfcfcfcccfcccfcfcfcfc
def w242:=0xff000000ff000000ff000000ff000000
def w243:=0xff00ff00ff22ff22ff00ff00ff22ff22
def w244:=0xff00ff00ff30ff30ff00ff00ff30ff30
def w245:=0xff00fff0ff00fff0ff00fff0ff00fff0
def w246:=0xff13ff13ff00ff00ff13ff13ff00ff00
def w247:=0xff33ff33ff20ff20ff33ff33ff20ff20
def w248:=0xff55ff55cc44cc44ff55ff55cc44cc44
def w249:=0xff5fff5fff4cff4cff5fff5fff4cff4c
def w250:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w251:=0xffb3ffb3ffa0ffa0ffb3ffb3ffa0ffa0
def w252:=0xffecffecffecffecffecffecffecffec
def w253:=0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def w254:=0xfff0fff0ccc0ccc0fff0fff0ccc0ccc0
def w255:=0xffff0000ffffa0a0ffff0000ffffa0a0
def w256:=0xffff0000ffffaaaaffff0000ffffaaaa
def w257:=0xffff0000fffff0f0ffff0000fffff0f0
def w258:=0xffff0033cccc0000ffff0033cccc0000
def w259:=0xffff00a0ffff00a0ffff00a0ffff00a0
def w260:=0xffff00aaffff00aaffff00aaffff00aa
def w261:=0xffff00f0ffff00f0ffff00f0ffff00f0
def w262:=0xffff0a0affff0a0affff0a0affff0a0a
def w263:=0xffff2020ffff2020ffff2020ffff2020
def w264:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w265:=0xffffccccffffccccffffccccffffcccc
def w266:=0xfffffff0fffffff0fffffff0fffffff0
def w267:=0xffffffff0000a0a0ffffffff0000a0a0
def w268:=0xffffffff00a000a0ffffffff00a000a0
def w269:=0xffffffff00aa00aaffffffff00aa00aa
def w270:=0xffffffff00f000f0ffffffff00f000f0
def w271:=0xffffffff0a0a0a0affffffff0a0a0a0a
def w272:=0xffffffff20202020ffffffff20202020
def w273:=0xffffffff30303030ffffffff30303030
def w274:=0xffffffff5f4c5f4cffffffff5f4c5f4c
def w275:=0xffffffffa8a8a8a8ffffffffa8a8a8a8
def w276:=0xffffffffaaa0aaa0ffffffffaaa0aaa0
def w277:=0xffffffffffa0ffa0ffffffffffa0ffa0
def w278:=0xfffffffffffff0f0fffffffffffff0f0
def s1_T : Nat := 0x28a028a028a028a028a028a028a028a
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,8,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RL (1,0)) (RL (9,11))) (RN (RL (9,8)) (RL (9,5)))) (RN (RN (RL (7,6)) (RL (7,5))) (RN (RL (1,5)) (RL (3,11))))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D2 : BTree StP := BL []
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := levelEmpty
noncomputable def s1_G3x0:=[([w0,w4,w1,w2],[1,4,5,6,2,3,7,8])]
noncomputable def s1_D3:=(BL s1_G3x0)
theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearchT s1_B s1_I3 5 (rfl)
def s2_T : Nat := 0xacacacacacacacacacacacacacacacac
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,6,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (2,1)) (RL (5,1))) (RL (3,6))) (RN (RN (RL (2,0)) (RL (2,4))) (RL (5,4)))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D1 : BTree StP := BL []
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := levelEmpty
noncomputable def s2_G2x0:=[([w0,w4,w1],[2,4,5,1,3,6])]
noncomputable def s2_D2:=(BL s2_G2x0)
theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
theorem s2_L : LowN true s2_R s2_T 3 := lowSearchT s2_B s2_I2 63 (rfl)
def s3_T : Nat := 0x88fa88fa88fa88fa88fa88fa88fa88fa
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,7,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RL (1,0)) (RL (6,2))) (RN (RL (4,0)) (RL (6,14)))) (RN (RN (RL (11,14)) (RL (1,9))) (RL (11,10)))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D2 : BTree StP := BL []
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := levelEmpty
noncomputable def s3_G3x0:=[([w0,w4,w1,w2],[1,3,4,6,7,5,2])]
noncomputable def s3_D3:=(BL s3_G3x0)
theorem s3_C3x0 : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := rfl
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LL s3_B s3_W s3_I2 s3_C3x0)
theorem s3_L : LowN true s3_R s3_T 4 := lowSearchT s3_B s3_I3 5 (rfl)
def s4_T : Nat := 0xaaaee0eeaaaee0eeaaaee0eeaaaee0ee
def s4_R : List Nat := [0,1,2,3,4]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,1,9),(4,6,22)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3,4]),(0xcc00cc00cc00cc00cc00cc00cc00cc00,3,[0,2,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,4,1,3])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s4_B s1_B s1_L rfl,mkSlice (w:=10) s4_B s2_B s2_L rfl,mkSlice (w:=0) s4_B s3_B s3_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (1,[])) (RL (0,[]))) (RL (2,[])))
def s4_t : Tabs := (3,26,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RN (RN (RL (1,0)) (RL (5,4))) (RN (RL (6,22)) (RL (2,10)))) (RN (RN (RL (18,26)) (RL (27,26))) (RL (14,12)))) (RN (RN (RN (RL (2,0)) (RL (13,12))) (RL (14,22))) (RN (RN (RL (13,9)) (RL (14,10))) (RL (21,22))))) (RN (RN (RN (RN (RL (18,22)) (RL (13,11))) (RN (RL (25,9)) (RL (14,30)))) (RN (RN (RL (23,22)) (RL (17,16))) (RL (25,11)))) (RN (RN (RN (RL (18,16)) (RL (25,26))) (RL (6,4))) (RN (RN (RL (1,9)) (RL (27,11))) (RL (3,9)))))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D2 : BTree StP := BL []
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := levelEmpty
noncomputable def s4_G3x0:=[([w0,w226,w1,w3],[15,14,11,20,4,2,27]),([w37,w0,w4,w131],[1,7,10,2,5,15,3])]
noncomputable def s4_D3:=(BL s4_G3x0)
theorem s4_C3x0 : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := rfl
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LL s4_B s4_W s4_I2 s4_C3x0)
noncomputable def s4_G4x0:=[([w0,w4,w1,w131,w2],[1,3,10,9,19,13,5,15,7,0]),([w164,w0,w4,w1,w2],[17,3,2,7,5,13,1,11,15,19,29,27]),([w0,w125,w1,w2,w3],[1,3,2,18,9,6,27,4]),([w171,w0,w1,w2,w3],[1,12,2,7,9,27,6]),([w120,w27,w1,w2,w3],[1,18,2,16,4,5,19,29]),([w37,w0,w125,w1,w3],[1,11,14,6,20,3,27,2]),([w209,w4,w1,w2,w3],[1,7,2,4,8,5,6,14,24]),([w37,w0,w223,w1,w3],[1,14,20,2,11,12,4,8,6,27]),([w0,w4,w2,w253,w3],[1,3,2,9,8,6,13,19,4,11,27]),([w37,w0,w27,w1,w3],[14,11,3,20,15,12,16,1,4,27,0]),([w37,w55,w0,w1,w3],[14,11,3,17,5,16,2,12,1,27])]
noncomputable def s4_G4x1:=[([w37,w116,w0,w4,w3],[1,7,5,3,22,4,15,28]),([w55,w0,w1,w22,w3],[14,11,16,5,18,3,12,1,17,2,27]),([w54,w37,w0,w4,w3],[1,21,11,7,24,12,27,10,28]),([w37,w0,w4,w40,w3],[7,5,3,11,17,6,12,1,4,2,0]),([w0,w4,w22,w3,w26],[1,6,3,2,8,4,28])]
noncomputable def s4_D4:=(BN (BL s4_G4x0) (BL s4_G4x1))
set_option maxHeartbeats 0 in theorem s4_C4x0 : K true s4_T s4_t 3 s4_D3 s4_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x1 : K true s4_T s4_t 3 s4_D3 s4_G4x1 = true := rfl
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := (LN (LL s4_B s4_W s4_I3 s4_C4x0) (LL s4_B s4_W s4_I3 s4_C4x1))
noncomputable def s4_G5x0:=[([w0,w4,w1,w40,w2,w3],[3,5,9,10,13,8,17,7,15,1,29,0]),([w37,w0,w4,w1,w2,w3],[21,3,9,10,6,13,27,1,28,0]),([w116,w0,w4,w1,w2,w3],[22,3,8,5,6,4,7,1,2,18,9,28,0]),([w0,w27,w1,w2,w3],[27,15,2,9,18,3,14,16,13,20,4,5,1,29,0]),([w55,w0,w1,w2,w3],[18,2,16,14,9,5,3,17,22,27,12,4,0]),([w55,w0,w4,w1,w2,w3],[7,2,8,5,10,9,27,29]),([w165,w0,w4,w1,w2,w3],[19,3,7,2,6,13,4,27,8,9]),([w192,w0,w4,w1,w2,w3],[3,23,9,13,2,26,1,6,27,4,29])]
noncomputable def s4_G5x1:=[([w54,w0,w4,w1,w2,w3],[21,8,9,1,5,24,6,12,28,10,27,0]),([w162,w0,w4,w1,w2,w3],[1,23,5,2,6,8,25,4,3,7,10,27,29,0]),([w0,w4,w1,w242,w2,w3],[1,3,2,21,7,13,4,27,5,9,28,0]),([w120,w0,w4,w1,w2,w3],[3,2,7,8,5,4,1,6,10,29,0]),([w0,w215,w4,w1,w2,w3],[6,2,7,8,5,1,27,4,10]),([w0,w4,w1,w2,w3,w264],[8,3,7,2,5,4,22,23,25,15,10,1,29]),([w37,w0,w4,w1,w3],[1,3,11,10,21,2,8,5,6,12,4,28,27,0])]
noncomputable def s4_G5x2:=[([w0,w4,w1,w22,w3],[27,1,7,10,6,3,11,8,5,23,28,4,2,0]),([w0,w4,w1,w2,w3,w26],[1,3,5,6,8,12,2,4,9,7,28,0])]
noncomputable def s4_D5:=(BN (BN (BL s4_G5x0) (BL s4_G5x1)) (BL s4_G5x2))
set_option maxHeartbeats 0 in theorem s4_C5x0 : K true s4_T s4_t 4 s4_D4 s4_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x1 : K true s4_T s4_t 4 s4_D4 s4_G5x1 = true := rfl
theorem s4_C5x2 : K true s4_T s4_t 4 s4_D4 s4_G5x2 = true := rfl
theorem s4_I5 : LevelNT true s4_T 5 s4_D5 := (LN (LN (LL s4_B s4_W s4_I4 s4_C5x0) (LL s4_B s4_W s4_I4 s4_C5x1)) (LL s4_B s4_W s4_I4 s4_C5x2))
noncomputable def s4_G6x0:=[([w0,w4,w1,w2,w3],[1,3,7,2,8,10,9,5,6,27,13,29,4,28,0])]
noncomputable def s4_D6:=(BL s4_G6x0)
theorem s4_C6x0 : K true s4_T s4_t 5 s4_D5 s4_G6x0 = true := rfl
theorem s4_I6 : LevelNT true s4_T 6 s4_D6 := (LL s4_B s4_W s4_I5 s4_C6x0)
theorem s4_L : LowN true s4_R s4_T 7 := lowSearchT s4_B s4_I6 48 (rfl)
def s5_T : Nat := 0x2ee02ee02ee02ee02ee02ee02ee02ee
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := []
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  intro s hs; cases hs
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s5_t : Tabs := (0,7,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RL (1,0)) (RL (6,4))) (RN (RL (2,0)) (RL (5,13)))) (RN (RN (RL (9,10)) (RL (2,10))) (RL (5,4)))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D2 : BTree StP := BL []
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := levelEmpty
noncomputable def s5_G3x0:=[([w0,w4,w1,w2],[1,3,6,7,4,5,2])]
noncomputable def s5_D3:=(BL s5_G3x0)
theorem s5_C3x0 : K true s5_T s5_t 2 s5_D2 s5_G3x0 = true := rfl
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := (LL s5_B s5_W s5_I2 s5_C3x0)
theorem s5_L : LowN true s5_R s5_T 4 := lowSearchT s5_B s5_I3 5 (rfl)
def s6_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  intro s hs; cases hs
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s6_t : Tabs := (0,4,s6_C.map (mkCut true s6_Z),(RN (RN (RL (1,0)) (RL (5,4))) (RN (RL (2,0)) (RL (5,7)))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D1 : BTree StP := BL []
theorem s6_I1 : LevelNT true s6_T 1 s6_D1 := levelEmpty
noncomputable def s6_G2x0:=[([w0,w4,w1],[1,2,4,3])]
noncomputable def s6_D2:=(BL s6_G2x0)
theorem s6_C2x0 : K true s6_T s6_t 1 s6_D1 s6_G2x0 = true := rfl
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := (LL s6_B s6_W s6_I1 s6_C2x0)
theorem s6_L : LowN true s6_R s6_T 3 := lowSearchT s6_B s6_I2 63 (rfl)
def s7_T : Nat := 0x2eee2eee2eee2eee2eee2eee2eee2eee
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,3,[0,1,3])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s7_B s6_B s6_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s7_t : Tabs := (1,0,s7_C.map (mkCut true s7_Z),RE,RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D2 : BTree StP := BL []
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := levelEmpty
noncomputable def s7_G3x0:=[([w0,w4,w1,w2],[1])]
noncomputable def s7_D3:=(BL s7_G3x0)
theorem s7_C3x0 : K true s7_T s7_t 2 s7_D2 s7_G3x0 = true := rfl
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := (LL s7_B s7_W s7_I2 s7_C3x0)
theorem s7_L : LowN true s7_R s7_T 4 := lowSearchT s7_B s7_I3 5 (rfl)
def s8_T : Nat := 0xac00ac00ac00ac00ac00ac00ac00ac
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := []
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  intro s hs; cases hs
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s8_t : Tabs := (0,8,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RL (2,1)) (RL (5,1))) (RN (RL (3,6)) (RL (2,4)))) (RN (RN (RL (2,0)) (RL (2,10))) (RN (RL (5,4)) (RL (5,13))))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D2 : BTree StP := BL []
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := levelEmpty
noncomputable def s8_G3x0:=[([w0,w4,w1,w2],[2,4,5,6,8,1,3,7])]
noncomputable def s8_D3:=(BL s8_G3x0)
theorem s8_C3x0 : K true s8_T s8_t 2 s8_D2 s8_G3x0 = true := rfl
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := (LL s8_B s8_W s8_I2 s8_C3x0)
theorem s8_L : LowN true s8_R s8_T 4 := lowSearchT s8_B s8_I3 5 (rfl)
def s9_T : Nat := 0xacfcacfcacfcacfcacfcacfcacfcacfc
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0x55555555555555555555555555555555,3,[1,2,3])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s9_B s6_B s6_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s9_t : Tabs := (1,0,s9_C.map (mkCut true s9_Z),RE,RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D2 : BTree StP := BL []
theorem s9_I2 : LevelNT true s9_T 2 s9_D2 := levelEmpty
noncomputable def s9_G3x0:=[([w0,w4,w1,w2],[1])]
noncomputable def s9_D3:=(BL s9_G3x0)
theorem s9_C3x0 : K true s9_T s9_t 2 s9_D2 s9_G3x0 = true := rfl
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := (LL s9_B s9_W s9_I2 s9_C3x0)
theorem s9_L : LowN true s9_R s9_T 4 := lowSearchT s9_B s9_I3 5 (rfl)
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
noncomputable def s10_G3x0:=[([w0,w4,w1,w2],[1,2,4,5,3,6,7,8])]
noncomputable def s10_D3:=(BL s10_G3x0)
theorem s10_C3x0 : K true s10_T s10_t 2 s10_D2 s10_G3x0 = true := rfl
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := (LL s10_B s10_W s10_I2 s10_C3x0)
theorem s10_L : LowN true s10_R s10_T 4 := lowSearchT s10_B s10_I3 5 (rfl)
def s11_T : Nat := 0x2ee2ee002ee2ee002ee2ee002ee2ee
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,2,10),(4,6,22)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,4,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0,1,2,4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[2,0,1,4]),(0xffff0000ffff0000ffff0000ffff,4,[2,0,1,3]),(0xffff0000ffff0000ffff0000ffff0000,4,[0,1,2,3])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s11_B s1_B s1_L rfl,mkSlice (w:=0) s11_B s5_B s5_L rfl,mkSlice (w:=4) s11_B s5_B s5_L rfl,mkSlice (w:=0) s11_B s7_B s7_L rfl,mkSlice (w:=8) s11_B s8_B s8_L rfl,mkSlice (w:=0) s11_B s9_B s9_L rfl,mkSlice (w:=16) s11_B s10_B s10_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[])) (RL (3,[]))) (RN (RL (2,[])) (RL (4,[])))) (RN (RN (RL (1,[])) (RL (5,[]))) (RL (6,[]))))
def s11_t : Tabs := (7,30,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RN (RN (RL (1,0)) (RL (15,11))) (RN (RL (17,25)) (RL (14,12)))) (RN (RN (RL (7,22)) (RL (9,11))) (RN (RL (21,25)) (RL (5,16))))) (RN (RN (RN (RL (3,10)) (RL (14,11))) (RN (RL (7,10)) (RL (13,12)))) (RN (RN (RL (21,22)) (RL (21,23))) (RL (2,10))))) (RN (RN (RN (RN (RL (13,25)) (RL (21,29))) (RN (RL (9,8)) (RL (21,20)))) (RN (RN (RL (9,10)) (RL (6,22))) (RN (RL (6,4)) (RL (7,16))))) (RN (RN (RN (RL (19,22)) (RL (5,4))) (RN (RL (2,0)) (RL (5,8)))) (RN (RN (RL (17,16)) (RL (18,16))) (RL (9,25)))))),RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D2 : BTree StP := BL []
theorem s11_I2 : LevelNT true s11_T 2 s11_D2 := levelEmpty
noncomputable def s11_G3x0:=[([w102,w111,w4,w1],[10,5,3,6,7,4,11]),([w4,w227,w2,w3],[1,12,3,13,7,8]),([w185,w4,w2,w3],[1,14,2,5,6,10])]
noncomputable def s11_D3:=(BL s11_G3x0)
set_option maxHeartbeats 0 in theorem s11_C3x0 : K true s11_T s11_t 2 s11_D2 s11_G3x0 = true := rfl
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := (LL s11_B s11_W s11_I2 s11_C3x0)
noncomputable def s11_G4x0:=[([w4,w230,w27,w1,w2],[4,9,6,7,5,1,12,8,2,3,29,10,11]),([w85,w4,w27,w2,w3],[3,2,5,13,1,7,11,4,12,10,8,0]),([w54,w4,w27,w2,w3],[3,2,13,5,1,6,4,19,14,10,8,0]),([w54,w45,w4,w2,w3],[3,13,2,12,4,19,7,1,8,14,30,0]),([w4,w126,w27,w1,w3],[4,5,7,6,3,1,12,10,11,9,28,8,2]),([w180,w4,w27,w2,w3],[3,5,7,6,4,27,26,1,11,2,14,9]),([w102,w4,w27,w1,w2],[4,3,7,6,5,8,1,2,9,24,26,11,0]),([w4,w27,w1,w2,w3],[3,4,5,6,7,11,2,9,31,32,33,35,37,36,34]),([w111,w4,w27,w1,w3],[4,5,6,7,3,10,1,11,9,25,27,2,0]),([w45,w85,w4,w2,w3],[3,2,5,13,6,14,11,4,0]),([w4,w225,w27,w2,w3],[3,5,6,7,4,1,12,20,11,2,10,8,9])]
noncomputable def s11_D4:=(BL s11_G4x0)
set_option maxHeartbeats 0 in theorem s11_C4x0 : K true s11_T s11_t 3 s11_D3 s11_G4x0 = true := rfl
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := (LL s11_B s11_W s11_I3 s11_C4x0)
noncomputable def s11_G5x0:=[([w54,w0,w4,w2,w3],[1,15,13,22,2,17,14,23,33,10,8,25,31,32,34,35,0]),([w4,w27,w1,w2,w3],[4,9,16,5,1,6,7,19,3,20,10,8,18,31,0]),([w0,w4,w27,w1,w2,w3],[17,9,16,15,21,31,23,1,18,2,32,33,35,37,36,34]),([w45,w4,w1,w2,w3],[4,9,16,5,3,12,25,19,31,24,18,6,33,32,37,35,34,36,0]),([w55,w0,w4,w1,w2,w3],[17,18,15,16,21,20,8,23,2,31,32,33,36,34,0]),([w0,w85,w4,w2,w3],[1,15,22,2,13,17,12,21,32,10,8,24,31,33,35,34,0])]
noncomputable def s11_D5:=(BL s11_G5x0)
set_option maxHeartbeats 0 in theorem s11_C5x0 : K true s11_T s11_t 4 s11_D4 s11_G5x0 = true := rfl
theorem s11_I5 : LevelNT true s11_T 5 s11_D5 := (LL s11_B s11_W s11_I4 s11_C5x0)
noncomputable def s11_G6x0:=[([w0,w4,w1,w2,w3],[1,12,17,9,16,22,15,21,33,34,31,37,35,32,20,36,14,18,0])]
noncomputable def s11_D6:=(BL s11_G6x0)
theorem s11_C6x0 : K true s11_T s11_t 5 s11_D5 s11_G6x0 = true := rfl
theorem s11_I6 : LevelNT true s11_T 6 s11_D6 := (LL s11_B s11_W s11_I5 s11_C6x0)
theorem s11_L : LowN true s11_R s11_T 7 := lowSearchT s11_B s11_I6 48 (rfl)
def s12_T : Nat := 0x98989898989898989898989898989898
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := []
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  intro s hs; cases hs
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s12_t : Tabs := (0,5,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RL (4,5)) (RL (4,0))) (RL (4,6))) (RN (RL (3,2)) (RL (3,1)))),RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D0 : BTree StP := BL []
theorem s12_I0 : LevelNT true s12_T 0 s12_D0 := levelEmpty
noncomputable def s12_G1x0:=[([w78,w0],[3,1,2]),([w191,w4],[1,2])]
noncomputable def s12_D1:=(BL s12_G1x0)
theorem s12_C1x0 : K true s12_T s12_t 0 s12_D0 s12_G1x0 = true := rfl
theorem s12_I1 : LevelNT true s12_T 1 s12_D1 := (LL s12_B s12_W s12_I0 s12_C1x0)
noncomputable def s12_G2x0:=[([w0,w4,w49],[1,2,5,4,0]),([w46,w0,w4],[2,1,3]),([w0,w4,w40],[4,3,2,5,0]),([w57,w0,w4],[4,3,1])]
noncomputable def s12_D2:=(BL s12_G2x0)
set_option maxHeartbeats 0 in theorem s12_C2x0 : K true s12_T s12_t 1 s12_D1 s12_G2x0 = true := rfl
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := (LL s12_B s12_W s12_I1 s12_C2x0)
noncomputable def s12_G3x0:=[([w0,w4,w1],[1,2,3,4,5,0])]
noncomputable def s12_D3:=(BL s12_G3x0)
theorem s12_C3x0 : K true s12_T s12_t 2 s12_D2 s12_G3x0 = true := rfl
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := (LL s12_B s12_W s12_I2 s12_C3x0)
theorem s12_L : LowN true s12_R s12_T 4 := lowSearchT s12_B s12_I3 63 (rfl)
def s13_T : Nat := 0x98fa98fa98fa98fa98fa98fa98fa98fa
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2]),(0x33333333333333333333333333333333,3,[2,0,3])]
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s13_B s12_B s12_L rfl,mkSlice (w:=0) s13_B s6_B s6_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (1,[])) (RL (0,[(1,0,2),(2,3,1)]))) (RL (0,[(3,0,2)]))) (RN (RL (0,[])) (RL (0,[(1,0,2)]))))
def s13_t : Tabs := (5,16,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RN (RL (1,9)) (RL (3,2))) (RN (RL (1,0)) (RL (5,0)))) (RN (RN (RL (12,14)) (RL (11,10))) (RN (RL (11,14)) (RL (15,13))))) (RN (RN (RN (RL (6,14)) (RL (12,13))) (RN (RL (6,2)) (RL (3,0)))) (RN (RN (RL (11,9)) (RL (5,13))) (RN (RL (4,0)) (RL (12,10)))))),RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D2 : BTree StP := BL []
theorem s13_I2 : LevelNT true s13_T 2 s13_D2 := levelEmpty
noncomputable def s13_G3x0:=[([w57,w4,w40,w2],[4,1,2,3,5,11,18]),([w0,w4,w130,w40],[3,2,1,4,5,8,6,18]),([w0,w214,w40,w2],[2,1,3,4,5,6,8,16]),([w78,w0,w1,w2],[4,2,1,3,9,7,6]),([w78,w0,w40,w2],[2,1,3,4,9,6,17,21]),([w0,w4,w1,w130],[5,3,8,1,2,4,7]),([w0,w4,w126,w1],[5,8,11,4,2,1,7,6]),([w0,w4,w238,w2],[3,9,1,6,2,14,7,17,18]),([w0,w4,w224,w2],[5,3,1,2,4,7,17])]
noncomputable def s13_D3:=(BL s13_G3x0)
set_option maxHeartbeats 0 in theorem s13_C3x0 : K true s13_T s13_t 2 s13_D2 s13_G3x0 = true := rfl
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := (LL s13_B s13_W s13_I2 s13_C3x0)
noncomputable def s13_G4x0:=[([w0,w4,w27,w1,w2],[8,1,2,6,9,17,7,3,18,0]),([w45,w0,w4,w1,w2],[8,2,1,9,3,4,7,6,17,0]),([w0,w4,w40,w2],[3,2,1,6,10,4,20,7,5,17,19,0]),([w57,w0,w4,w1,w2],[3,1,2,4,10,8,5,13,0]),([w0,w4,w1,w49,w2],[9,1,2,5,6,17,7,4]),([w57,w0,w4,w2],[4,1,2,3,6,5,11,20,17,19,0]),([w13,w0,w4,w1,w2],[15,1,2,3,12,8,10,7,5,4,19]),([w14,w0,w4,w1,w2],[4,2,1,3,5,8,10,13,20]),([w46,w0,w4,w1,w2],[5,1,10,12,4,3,9,6,2,17]),([w0,w4,w1,w40,w2],[3,2,1,4,7,10,5,8,17,18,0])]
noncomputable def s13_D4:=(BL s13_G4x0)
set_option maxHeartbeats 0 in theorem s13_C4x0 : K true s13_T s13_t 3 s13_D3 s13_G4x0 = true := rfl
theorem s13_I4 : LevelNT true s13_T 4 s13_D4 := (LL s13_B s13_W s13_I3 s13_C4x0)
noncomputable def s13_G5x0:=[([w0,w4,w1,w2],[5,18,8,3,4,2,1,10,9,6,17,0])]
noncomputable def s13_D5:=(BL s13_G5x0)
theorem s13_C5x0 : K true s13_T s13_t 4 s13_D4 s13_G5x0 = true := rfl
theorem s13_I5 : LevelNT true s13_T 5 s13_D5 := (LL s13_B s13_W s13_I4 s13_C5x0)
theorem s13_L : LowN true s13_R s13_T 6 := lowSearchT s13_B s13_I5 5 (rfl)
def s14_T : Nat := 0xaad8aad8aad8aad8aad8aad8aad8aad8
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0,3,2])]
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s14_B s12_B s12_L rfl,by simp⟩
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s14_t : Tabs := (1,0,s14_C.map (mkCut true s14_Z),RE,RE)
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s14_D3 : BTree StP := BL []
theorem s14_I3 : LevelNT true s14_T 3 s14_D3 := levelEmpty
noncomputable def s14_G4x0:=[([w0,w4,w1,w2],[1])]
noncomputable def s14_D4:=(BL s14_G4x0)
theorem s14_C4x0 : K true s14_T s14_t 3 s14_D3 s14_G4x0 = true := rfl
theorem s14_I4 : LevelNT true s14_T 4 s14_D4 := (LL s14_B s14_W s14_I3 s14_C4x0)
theorem s14_L : LowN true s14_R s14_T 5 := lowSearchT s14_B s14_I4 5 (rfl)
def s15_T : Nat := 0x88988898889888988898889888988898
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0,1,2])]
theorem s15_Y : ∀ s ∈ s15_Z, SliceN true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s15_B s12_B s12_L rfl,by simp⟩
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s15_t : Tabs := (1,0,s15_C.map (mkCut true s15_Z),RE,RE)
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s15_D3 : BTree StP := BL []
theorem s15_I3 : LevelNT true s15_T 3 s15_D3 := levelEmpty
noncomputable def s15_G4x0:=[([w0,w4,w1,w2],[1])]
noncomputable def s15_D4:=(BL s15_G4x0)
theorem s15_C4x0 : K true s15_T s15_t 3 s15_D3 s15_G4x0 = true := rfl
theorem s15_I4 : LevelNT true s15_T 4 s15_D4 := (LL s15_B s15_W s15_I3 s15_C4x0)
theorem s15_L : LowN true s15_R s15_T 5 := lowSearchT s15_B s15_I4 5 (rfl)
def s16_T : Nat := 0xaac8aac8aac8aac8aac8aac8aac8aac8
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := []
theorem s16_Y : ∀ s ∈ s16_Z, SliceN true s16_R s16_T s := by
  intro s hs; cases hs
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s16_t : Tabs := (0,9,s16_C.map (mkCut true s16_Z),(RN (RN (RN (RN (RL (3,2)) (RL (9,5))) (RL (9,8))) (RN (RL (9,12)) (RL (6,12)))) (RN (RN (RL (3,1)) (RL (6,4))) (RN (RL (6,2)) (RL (9,1))))),RE)
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s16_D2 : BTree StP := BL []
theorem s16_I2 : LevelNT true s16_T 2 s16_D2 := levelEmpty
noncomputable def s16_G3x0:=[([w0,w4,w1,w2],[1,2,4,5,8,3,6,7,9])]
noncomputable def s16_D3:=(BL s16_G3x0)
theorem s16_C3x0 : K true s16_T s16_t 2 s16_D2 s16_G3x0 = true := rfl
theorem s16_I3 : LevelNT true s16_T 3 s16_D3 := (LL s16_B s16_W s16_I2 s16_C3x0)
theorem s16_L : LowN true s16_R s16_T 4 := lowSearchT s16_B s16_I3 5 (rfl)
def s17_T : Nat := 0xaaaaccd8aaaaccd8aaaaccd8aaaaccd8
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,2,10),(4,1,17)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,5,[0,1,2,4]),(0x33333333333333333333333333333333,5,[0,4,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3,4]),(0x5555000055550000555500005555,3,[1,2,3]),(0xf000f000f000f000f000f000f000f000,3,[0,1,4])]
theorem s17_Y : ∀ s ∈ s17_Z, SliceN true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s17_B s14_B s14_L rfl,mkSlice (w:=0) s17_B s15_B s15_L rfl,mkSlice (w:=0) s17_B s16_B s16_L rfl,mkSlice (w:=0) s17_B s2_B s2_L rfl,mkSlice (w:=12) s17_B s2_B s2_L rfl,by simp⟩
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (3,[])) (RL (0,[]))) (RN (RL (1,[])) (RL (0,[(1,1,3)])))) (RN (RN (RL (4,[])) (RL (0,[(1,0,2)]))) (RL (2,[]))))
def s17_t : Tabs := (7,21,s17_C.map (mkCut true s17_Z),(RN (RN (RN (RN (RN (RL (10,2)) (RL (21,24))) (RL (17,5))) (RN (RN (RL (4,5)) (RL (25,24))) (RL (17,9)))) (RN (RN (RN (RL (4,12)) (RL (19,26))) (RL (10,8))) (RN (RL (3,2)) (RL (17,16))))) (RN (RN (RN (RN (RL (6,2)) (RL (6,20))) (RL (6,22))) (RN (RL (10,26)) (RL (17,24)))) (RN (RN (RN (RL (3,1)) (RL (19,22))) (RL (17,1))) (RN (RL (4,0)) (RL (25,28)))))),RE)
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s17_D4 : BTree StP := BL []
theorem s17_I4 : LevelNT true s17_T 4 s17_D4 := levelEmpty
noncomputable def s17_G5x0:=[([w0,w4,w1,w250,w3],[23,22,19,13,8,10,1,3,4,14,2,26]),([w0,w4,w2,w3,w26],[22,23,7,4,10,3,1,9,5,2,24,25]),([w0,w1,w2,w3,w265],[22,5,21,8,1,3,18,6,2,28,25,23,24]),([w24,w0,w4,w2,w3],[22,4,5,2,3,16,1,6,12,23,25,7,24]),([w0,w4,w40,w2,w3],[22,4,11,9,6,1,3,2,5,16,20,25,24,27]),([w0,w4,w1,w3,w62],[22,23,7,4,6,8,13,1,3,5,2,26]),([w57,w0,w4,w2,w3],[22,4,10,2,3,1,9,7,23,24,15,17,6,25])]
noncomputable def s17_D5:=(BL s17_G5x0)
set_option maxHeartbeats 0 in theorem s17_C5x0 : K true s17_T s17_t 4 s17_D4 s17_G5x0 = true := rfl
theorem s17_I5 : LevelNT true s17_T 5 s17_D5 := (LL s17_B s17_W s17_I4 s17_C5x0)
noncomputable def s17_G6x0:=[([w0,w4,w1,w2,w3],[5,11,8,1,12,24,26,15,6,22,4,3,23,14,2,9,25,0])]
noncomputable def s17_D6:=(BL s17_G6x0)
theorem s17_C6x0 : K true s17_T s17_t 5 s17_D5 s17_G6x0 = true := rfl
theorem s17_I6 : LevelNT true s17_T 6 s17_D6 := (LL s17_B s17_W s17_I5 s17_C6x0)
theorem s17_L : LowN true s17_R s17_T 7 := lowSearchT s17_B s17_I6 48 (rfl)
def s18_T : Nat := 0xaad8fafaaad8fafaaad8fafaaad8fafa
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,17,19),(2,0,4),(3,17,25),(4,1,17)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0x33333333333333333333333333333333,6,[0,3,2,4])]
theorem s18_Y : ∀ s ∈ s18_Z, SliceN true s18_R s18_T s := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s18_B s13_B s13_L rfl,by simp⟩
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s18_t : Tabs := (1,0,s18_C.map (mkCut true s18_Z),RE,RE)
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s18_D5 : BTree StP := BL []
theorem s18_I5 : LevelNT true s18_T 5 s18_D5 := levelEmpty
noncomputable def s18_G6x0:=[([w0,w4,w1,w2,w3],[1])]
noncomputable def s18_D6:=(BL s18_G6x0)
theorem s18_C6x0 : K true s18_T s18_t 5 s18_D5 s18_G6x0 = true := rfl
theorem s18_I6 : LevelNT true s18_T 6 s18_D6 := (LL s18_B s18_W s18_I5 s18_C6x0)
theorem s18_L : LowN true s18_R s18_T 7 := lowSearchT s18_B s18_I6 48 (rfl)
def s19_T : Nat := 0xaefeaefeaefeaefeaefeaefeaefeaefe
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := []
theorem s19_Y : ∀ s ∈ s19_Z, SliceN true s19_R s19_T s := by
  intro s hs; cases hs
def s19_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s19_t : Tabs := (0,8,s19_C.map (mkCut true s19_Z),(RN (RN (RN (RL (1,0)) (RL (4,0))) (RN (RL (2,0)) (RL (10,8)))) (RN (RN (RL (13,14)) (RL (9,8))) (RN (RL (9,12)) (RL (10,14))))),RE)
theorem s19_W : TabsP true s19_R s19_T s19_t := ⟨cutsGoodT s19_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s19_D2 : BTree StP := BL []
theorem s19_I2 : LevelNT true s19_T 2 s19_D2 := levelEmpty
noncomputable def s19_G3x0:=[([w0,w4,w1,w2],[1,3,5,8,6,7,2,4])]
noncomputable def s19_D3:=(BL s19_G3x0)
theorem s19_C3x0 : K true s19_T s19_t 2 s19_D2 s19_G3x0 = true := rfl
theorem s19_I3 : LevelNT true s19_T 3 s19_D3 := (LL s19_B s19_W s19_I2 s19_C3x0)
theorem s19_L : LowN true s19_R s19_T 4 := lowSearchT s19_B s19_I3 5 (rfl)
def s20_T : Nat := 0xaefefefeaefefefeaefefefeaefefefe
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,20,28),(4,12,28)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2,4])]
theorem s20_Y : ∀ s ∈ s20_Z, SliceN true s20_R s20_T s := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s20_B s19_B s19_L rfl,by simp⟩
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s20_t : Tabs := (1,0,s20_C.map (mkCut true s20_Z),RE,RE)
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s20_D3 : BTree StP := BL []
theorem s20_I3 : LevelNT true s20_T 3 s20_D3 := levelEmpty
noncomputable def s20_G4x0:=[([w0,w4,w1,w2,w3],[1])]
noncomputable def s20_D4:=(BL s20_G4x0)
theorem s20_C4x0 : K true s20_T s20_t 3 s20_D3 s20_G4x0 = true := rfl
theorem s20_I4 : LevelNT true s20_T 4 s20_D4 := (LL s20_B s20_W s20_I3 s20_C4x0)
theorem s20_L : LowN true s20_R s20_T 5 := lowSearchT s20_B s20_I4 48 (rfl)
def stop_T : Nat := 0xff1ff557ff0cf544ff1ff557ff0cf544
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,9,13),(3,0,8),(4,3,19),(5,0,32)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xffffffff00000000ffffffff,7,[3,1,4,0,2]),(0xff00ff00ff00ff00ff00ff00ff00ff,7,[5,1,4,0,2]),(0x3333000033330000333300003333,6,[3,2,5,0]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[3,4,5,1,2]),(0x33333333333333333333333333333333,7,[3,4,5,2,0]),(0xaaaa0000aaaa0000aaaa0000aaaa,5,[2,3,5,1]),(0xffff000000000000ffff,4,[3,2,1,0]),(0x2020202020202020202020202020202,3,[4,5,3]),(0xa000a000a000a000a000a000a000a,3,[4,5,1]),(0xff00ff0000000000ff00ff,4,[1,4,0,2]),(0x550000005500000055000000550000,3,[5,1,2]),(0xf0000000f0000000f0000000f,3,[5,1,0]),(0xff000000ff000000ff000000ff0000,4,[5,1,0,2]),(0x888888880000000088888888,3,[3,4,2]),(0x303000003030000030300000303,3,[5,3,0]),(0x3030303030303030303030303030303,4,[4,5,3,0]),(0x55550000555500005555000055550000,4,[3,5,1,2]),(0x500050005000500050005000500050,3,[5,1,4]),(0x550055005500550055005500550055,4,[5,1,2,4]),(0xf000f000f000f000f000f000f000f0,4,[5,1,4,0]),(0x22222222222222222222222222222222,5,[3,4,5,2]),(0x88888888000000008888888800000000,3,[3,4,2]),(0xf000f000f000f000f000f000f000f,4,[4,5,1,0]),(0x55555555555555555555555555555555,5,[3,5,1,2,4])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) stop_B s4_B s4_L rfl,mkSlice (w:=0) stop_B s11_B s11_L rfl,mkSlice (w:=0) stop_B s13_B s13_L rfl,mkSlice (w:=1) stop_B s17_B s17_L rfl,mkSlice (w:=0) stop_B s18_B s18_L rfl,mkSlice (w:=1) stop_B s15_B s15_L rfl,mkSlice (w:=0) stop_B s3_B s3_L rfl,mkSlice (w:=1) stop_B s2_B s2_L rfl,mkSlice (w:=1) stop_B s2_B s2_L rfl,mkSlice (w:=0) stop_B s1_B s1_L rfl,mkSlice (w:=16) stop_B s6_B s6_L rfl,mkSlice (w:=0) stop_B s6_B s6_L rfl,mkSlice (w:=16) stop_B s5_B s5_L rfl,mkSlice (w:=3) stop_B s2_B s2_L rfl,mkSlice (w:=0) stop_B s6_B s6_L rfl,mkSlice (w:=0) stop_B s9_B s9_L rfl,mkSlice (w:=16) stop_B s19_B s19_L rfl,mkSlice (w:=4) stop_B s6_B s6_L rfl,mkSlice (w:=0) stop_B s7_B s7_L rfl,mkSlice (w:=4) stop_B s10_B s10_L rfl,mkSlice (w:=1) stop_B s14_B s14_L rfl,mkSlice (w:=35) stop_B s2_B s2_L rfl,mkSlice (w:=0) stop_B s9_B s9_L rfl,mkSlice (w:=0) stop_B s20_B s20_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (21,[])) (RL (2,[(1,0,2),(3,1,4)]))) (RN (RL (0,[(2,3,4)])) (RL (1,[(0,1,2)])))) (RN (RN (RL (18,[])) (RL (2,[(1,0,2),(3,0,2)]))) (RL (3,[(1,3,4)])))) (RN (RN (RN (RL (2,[])) (RL (0,[(2,1,4)]))) (RL (0,[(3,2,3)]))) (RN (RN (RL (4,[])) (RL (1,[(3,1,3),(1,5,2)]))) (RL (6,[]))))) (RN (RN (RN (RN (RL (15,[])) (RL (3,[(2,2,3),(1,5,0)]))) (RN (RL (0,[(1,0,1),(3,0,4)])) (RL (1,[(1,0,1),(0,2,5)])))) (RN (RN (RL (7,[])) (RL (0,[(0,3,4),(3,5,2)]))) (RL (0,[(3,0,3)])))) (RN (RN (RN (RL (14,[])) (RL (3,[(3,0,2)]))) (RL (3,[(1,0,3)]))) (RN (RN (RL (1,[(2,0,1)])) (RL (4,[(0,3,4),(1,5,1)]))) (RL (1,[(1,0,1),(2,5,3),(3,4,5)])))))) (RN (RN (RN (RN (RN (RL (17,[])) (RL (1,[(2,1,2),(2,0,1)]))) (RN (RL (1,[(1,0,1),(3,4,5)])) (RL (1,[(0,1,2),(1,0,1),(3,5,6)])))) (RN (RN (RL (2,[(1,0,2)])) (RL (3,[(1,0,4)]))) (RL (3,[(1,0,2)])))) (RN (RN (RN (RL (10,[])) (RL (0,[(1,0,2)]))) (RL (0,[(3,2,4)]))) (RN (RN (RL (0,[(1,0,1)])) (RL (4,[(0,3,4),(1,5,2)]))) (RL (1,[(1,0,1),(3,2,5)]))))) (RN (RN (RN (RN (RL (8,[])) (RL (2,[(3,2,3)]))) (RL (2,[(3,1,3)]))) (RN (RN (RL (23,[])) (RL (3,[(1,0,3),(3,0,4)]))) (RL (0,[(0,3,4),(3,5,1)])))) (RN (RN (RN (RL (20,[])) (RL (1,[(0,1,2),(2,0,1),(1,5,6)]))) (RL (3,[(1,1,4)]))) (RN (RN (RL (2,[(1,0,1)])) (RL (5,[(2,2,3),(2,4,1)]))) (RL (0,[(0,1,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (19,[])) (RL (1,[(1,0,1),(3,3,5)]))) (RN (RL (2,[(3,0,3)])) (RL (1,[(0,1,2),(1,0,1)])))) (RN (RN (RL (1,[])) (RL (2,[(3,0,3),(1,0,2)]))) (RL (1,[(1,0,1),(0,3,5)])))) (RN (RN (RN (RL (9,[])) (RL (4,[(1,0,2),(0,3,5)]))) (RL (2,[(0,1,3)]))) (RN (RN (RL (5,[])) (RL (4,[(3,0,4),(1,5,1)]))) (RL (2,[(2,0,1)]))))) (RN (RN (RN (RN (RL (16,[])) (RL (4,[(2,2,3)]))) (RL (0,[(1,0,4)]))) (RN (RN (RL (1,[(1,0,1)])) (RL (3,[(1,3,4),(3,0,2)]))) (RL (0,[(1,2,4)])))) (RN (RN (RN (RL (0,[])) (RL (2,[(0,0,3)]))) (RL (2,[(1,1,2)]))) (RN (RN (RL (0,[(0,3,4),(1,5,2)])) (RL (5,[(1,1,3)]))) (RL (1,[(2,1,2),(1,0,1)])))))) (RN (RN (RN (RN (RN (RL (11,[])) (RL (0,[(3,1,3)]))) (RN (RL (1,[(2,1,2)])) (RL (1,[(0,1,2),(2,0,1)])))) (RN (RN (RL (2,[(3,0,2)])) (RL (0,[(0,3,4),(1,5,1)]))) (RL (2,[(3,1,2)])))) (RN (RN (RN (RL (13,[])) (RL (0,[(1,0,2),(0,5,4)]))) (RL (3,[(1,2,3),(2,5,0)]))) (RN (RN (RL (0,[(0,3,4)])) (RL (2,[(0,2,3)]))) (RL (4,[(1,2,3)]))))) (RN (RN (RN (RN (RL (12,[])) (RL (4,[(2,0,3)]))) (RL (0,[(3,0,4)]))) (RN (RN (RL (3,[])) (RL (1,[(3,1,3)]))) (RL (3,[(1,2,4)])))) (RN (RN (RN (RL (22,[])) (RL (2,[(1,0,2),(3,3,4)]))) (RL (1,[(1,0,1),(0,4,5)]))) (RN (RN (RL (0,[(3,0,1)])) (RL (4,[(1,0,3)]))) (RL (1,[(3,0,1)]))))))))
def stop_t : Tabs := (101,77,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RL (8,9)) (RL (50,54))) (RL (6,7))) (RN (RL (33,35)) (RL (28,16)))) (RN (RN (RN (RL (13,5)) (RL (29,53))) (RL (34,35))) (RN (RL (28,22)) (RL (32,1))))) (RN (RN (RN (RN (RL (15,11)) (RL (13,41))) (RL (30,22))) (RN (RL (33,37)) (RL (13,1)))) (RN (RN (RN (RL (2,3)) (RL (8,4))) (RL (45,39))) (RN (RL (52,54)) (RL (25,17)))))) (RN (RN (RN (RN (RN (RL (6,22)) (RL (6,0))) (RL (2,1))) (RN (RL (32,0)) (RL (6,3)))) (RN (RN (RN (RL (19,3)) (RL (31,54))) (RL (52,21))) (RN (RL (48,16)) (RL (15,35))))) (RN (RN (RN (RN (RL (15,7)) (RL (18,16))) (RL (33,5))) (RN (RL (36,4)) (RL (49,17)))) (RN (RN (RL (6,4)) (RL (38,54))) (RN (RL (33,1)) (RL (40,41))))))) (RN (RN (RN (RN (RN (RN (RL (36,37)) (RL (33,0))) (RL (52,20))) (RN (RL (13,9)) (RL (36,0)))) (RN (RN (RN (RL (18,22)) (RL (19,16))) (RL (45,37))) (RN (RL (52,53)) (RL (2,7))))) (RN (RN (RN (RN (RL (2,0)) (RL (10,0))) (RL (62,54))) (RN (RL (33,41)) (RL (10,11)))) (RN (RN (RL (19,17)) (RL (31,53))) (RN (RL (52,37)) (RL (34,0)))))) (RN (RN (RN (RN (RN (RL (25,9)) (RL (19,23))) (RL (45,41))) (RN (RL (33,9)) (RL (57,41)))) (RN (RN (RN (RL (24,16)) (RL (40,0))) (RL (13,37))) (RN (RL (51,35)) (RL (2,4))))) (RN (RN (RN (RN (RL (33,3)) (RL (31,39))) (RL (49,53))) (RN (RL (49,37)) (RL (8,0)))) (RN (RN (RL (52,22)) (RL (29,21))) (RN (RL (32,16)) (RL (29,9)))))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D3 : BTree StP := BL []
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := levelEmpty
noncomputable def stop_G4x0:=[([w20,w30,w2,w16,w3],[1,14,5,3,4,13,35,78]),([w10,w0,w25,w16,w3],[6,5,1,3,4,13,87,2,78]),([w10,w0,w1,w6,w15],[13,7,30,24,9,8,1,81,5,78]),([w10,w39,w1,w16,w3],[35,11,1,8,5,10,4,2,3,87,78]),([w10,w115,w1,w6,w3],[8,1,3,2,9,11,81,12,80,88]),([w10,w0,w1,w6,w142],[10,25,2,3,1,8,9,24,81,78]),([w9,w121,w0,w6,w3],[1,43,6,11,7,5,15,24,14,82,79,85]),([w10,w30,w1,w16,w3],[14,10,5,1,20,3,4,87])]
noncomputable def stop_G4x1:=[([w9,w36,w0,w3,w8],[10,2,11,7,31,1,5,16,6,3,80,88]),([w17,w9,w0,w6,w15],[30,1,5,24,6,8,9,21,14,90,80,85]),([w0,w1,w16,w6,w15],[1,6,24,7,30,14,81,13,15,5,78]),([w10,w20,w0,w16,w3],[5,1,15,11,13,4,3,87,2,78])]
noncomputable def stop_G4x2:=[([w52,w9,w0,w1,w6],[1,14,2,5,84,79,24,49,94,85,87,78,96]),([w11,w119,w0,w1,w2],[11,2,7,15,24,1,9,78,46,36,83,85]),([w9,w0,w70,w3,w8],[1,10,11,7,15,26,5,16,6,84,85]),([w9,w67,w0,w6,w3],[1,15,11,7,3,2,49,84,79,94,87]),([w29,w20,w0,w2,w16],[14,15,4,2,5,1,13,78]),([w9,w0,w6,w15,w8],[1,24,5,30,31,7,21,8,16,6,80,85]),([w9,w0,w90,w6,w3],[1,6,16,2,11,3,7,82,87]),([w9,w0,w1,w6,w97],[1,2,6,15,82,79,24,87,85]),([w29,w10,w0,w1,w16],[14,3,8,1,10,5,13,6,11,9,78])]
noncomputable def stop_G4x3:=[([w11,w67,w0,w1,w2],[11,2,7,15,24,1,9,78,46,49,83,85]),([w52,w18,w0,w1,w2],[11,7,2,1,14,24,80,9,49,78,96]),([w11,w118,w0,w1,w2],[11,2,1,18,7,15,46,90,78,85]),([w9,w80,w0,w6,w3],[1,10,16,7,5,8,11,3,79,82,85]),([w20,w30,w43,w6,w3],[1,16,8,11,3,79,84]),([w11,w9,w0,w21,w8],[24,2,7,1,5,16,23,14,6,49]),([w9,w20,w30,w6,w3],[1,16,8,3,11,79,39]),([w53,w20,w0,w6,w3],[3,2,1,11,9,16,5,87,84]),([w167,w52,w1,w2,w6],[5,1,2,19,24,7,25,78,20,80]),([w30,w1,w43,w6,w3],[1,43,8,16,5,3,11,84,78]),([w9,w18,w0,w32,w8],[1,24,16,11,2,15,31,10,6,49]),([w0,w25,w43,w6,w3],[5,2,3,1,11,8,16,80])]
noncomputable def stop_D4:=(BN (BN (BL stop_G4x0) (BN (BL stop_G4x1) (BL stop_G4x2))) (BL stop_G4x3))
set_option maxHeartbeats 0 in theorem stop_C4x0 : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x1 : K true stop_T stop_t 3 stop_D3 stop_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x2 : K true stop_T stop_t 3 stop_D3 stop_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x3 : K true stop_T stop_t 3 stop_D3 stop_G4x3 = true := rfl
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LN (LN (LL stop_B stop_W stop_I3 stop_C4x0) (LN (LL stop_B stop_W stop_I3 stop_C4x1) (LL stop_B stop_W stop_I3 stop_C4x2))) (LL stop_B stop_W stop_I3 stop_C4x3))
noncomputable def stop_G5x0:=[([w10,w0,w4,w1,w2,w15],[13,8,10,4,1,11,30,9,6,7,24,12,5,82,80,0]),([w10,w39,w1,w6,w3],[78,19,10,3,12,5,8,4,1,26,16,80,88]),([w0,w4,w48,w1,w2,w15],[1,24,9,4,13,11,7,10,30,6,12,5,82,80]),([w20,w30,w2,w6,w3],[78,3,10,25,5,16,8,4,1,43,7,9,138,0])]
noncomputable def stop_G5x1:=[([w113,w0,w4,w1,w2,w3],[1,18,8,43,4,11,39,78,13,12,24,102]),([w200,w0,w4,w1,w2,w3],[1,8,43,10,7,12,11,4,39,13,78,79]),([w10,w0,w4,w1,w2,w95],[10,1,3,4,13,5,8,78,16,9,82]),([w10,w0,w228,w1,w2,w3],[13,3,8,5,14,12,9,19,16,11,2,78,80]),([w10,w186,w0,w1,w2,w3],[1,16,3,2,4,10,5,8,78,9,79]),([w10,w115,w4,w1,w2,w3],[8,1,3,10,13,9,16,12,6,20,81,2,30,24,80,83,0]),([w10,w0,w4,w1,w2,w142],[8,10,1,3,4,13,34,9,6,20,2,16,12,84,0]),([w20,w0,w2,w16,w3,w8],[2,11,5,4,1,13,3,15,87,6,78,79,0])]
noncomputable def stop_G5x2:=[([w0,w21,w1,w16,w6,w3],[1,3,7,33,11,14,21,6,82,15,32,78]),([w10,w0,w25,w6,w3],[78,27,10,3,12,5,7,8,4,1,26,16]),([w76,w10,w0,w1,w6,w3],[5,9,4,21,3,8,1,11,12,13,10,78,94]),([w10,w81,w0,w1,w6,w3],[5,9,10,11,12,4,19,2,78,1,3]),([w10,w0,w88,w1,w6,w3],[1,8,11,9,2,3,27,10,50,5,12,79,81,78,97,0])]
noncomputable def stop_G5x3:=[([w0,w23,w1,w2,w246,w3],[6,1,10,3,4,13,5,78,18,20,82]),([w29,w0,w1,w2,w16,w8],[1,5,10,3,4,13,71,6,14,78,85,0]),([w10,w30,w1,w6,w3],[78,10,25,9,3,5,16,4,13,7,8,26,1,84]),([w0,w88,w1,w6,w3,w8],[1,3,25,10,19,8,16,7,2,30,5,46,24,50,6,27,84,99]),([w20,w30,w4,w2,w3],[78,9,3,4,1,10,16,5,8,43,20,48,138]),([w10,w0,w1,w16,w3,w8],[1,5,11,10,13,4,158,3,0]),([w0,w4,w1,w2,w15,w8],[1,24,4,8,30,31,7,20,13,10,6,5,9,80,78,83]),([w35,w0,w4,w1,w2,w15],[1,20,7,24,13,30,6,14,8,81,15,5,83,80,78]),([w34,w0,w1,w16,w3,w8],[5,11,20,1,6,10,4,14,87,21,3,15,95]),([w11,w9,w0,w4,w1,w8],[1,11,7,18,16,3,23,31,2,20,56,46,24,13,5,14]),([w10,w79,w0,w1,w2,w3],[1,16,3,2,4,10,5,8,78,9,82])]
noncomputable def stop_G5x4:=[([w0,w4,w1,w90,w2,w3],[6,1,3,12,7,16,11,2,78,35]),([w11,w9,w18,w0,w6,w5],[1,2,19,11,24,5,49,28,10,36,16,79,81,89]),([w67,w0,w1,w2,w6,w3],[1,3,21,4,2,15,7,78,9,94,82,96,0]),([w18,w0,w1,w16,w6,w3],[2,11,1,3,15,21,46,80,78,6,32,81,96,87]),([w118,w0,w1,w2,w6,w3],[2,3,1,7,15,4,82,79,96,85,0]),([w0,w84,w1,w2,w3,w98],[1,43,9,12,39,8,16,15,14,24,82])]
noncomputable def stop_G5x5:=[([w109,w0,w1,w16,w6,w3],[1,6,11,33,3,15,14,87,5,8,32,81,79]),([w11,w0,w1,w2,w6,w258],[2,1,24,5,37,7,78,6,12,86]),([w20,w0,w4,w47,w2,w3],[2,11,9,8,1,3,7,18,4,78,27,13,79]),([w174,w35,w0,w4,w1,w3],[1,7,3,4,18,6,2,15,87,16,35,79,82]),([w36,w0,w1,w2,w3,w8],[2,11,10,1,7,25,31,8,16,3,6,9,80,88,0]),([w11,w9,w0,w21,w6,w5],[2,24,19,1,5,11,14,28,89,29,59,79,81,88,0]),([w17,w36,w0,w1,w2,w3],[2,3,1,10,6,25,9,8,46,14,53,24,81,78,80,88]),([w0,w210,w4,w1,w2,w3],[6,1,9,18,11,4,43,78,35,12,20,24,100,102]),([w0,w211,w4,w1,w2,w3],[6,13,5,9,12,43,11,14,18,7,24,78,86,87,83]),([w170,w0,w4,w1,w2,w3],[6,1,5,43,11,39,4,9,35,25,12,24,86,78,83])]
noncomputable def stop_G5x6:=[([w9,w18,w0,w4,w3,w8],[1,11,21,18,3,27,2,5,13,4,10,12,15,78,79,84,81]),([w9,w0,w21,w6,w3,w8],[1,21,11,3,2,27,5,8,33,16,6,78,79,84,81,0]),([w9,w0,w1,w6,w3,w63],[14,1,29,7,5,88,8,81,79,85,84]),([w10,w0,w21,w1,w6,w3],[7,27,11,1,3,33,8,12,9,21,78]),([w11,w17,w9,w0,w1,w6],[2,1,7,5,11,3,23,14,6,16,24,49,81,97,0]),([w10,w0,w1,w92,w6,w3],[13,11,8,12,1,10,4,3,39,7,2,5,9,82]),([w10,w0,w1,w241,w2,w3],[1,11,10,8,5,13,4,78,27,3,18,12])]
noncomputable def stop_G5x7:=[([w0,w4,w1,w2,w16,w15],[6,1,24,30,20,13,44,14,81,15,8,5,9,83,78,80,0]),([w24,w17,w9,w0,w6,w3],[1,7,2,11,5,23,6,15,10,3,8,26,14,82,85]),([w11,w9,w0,w1,w6,w8],[1,2,7,5,23,31,11,3,16,8,24,46,14,0]),([w10,w20,w0,w6,w3],[78,10,25,9,3,5,16,4,1,26,7,8,112,0]),([w67,w0,w4,w1,w2,w3],[20,1,3,4,8,15,9,2,78,100]),([w17,w0,w1,w2,w6,w15],[30,1,24,11,7,15,14,8,5,9,4,81,80,85,0]),([w17,w9,w0,w1,w32,w6],[2,1,7,3,11,23,6,15,81,8,24,14,0]),([w108,w0,w1,w16,w6,w3],[5,6,4,68,14,11,1,87,2,3,15,78,94]),([w11,w189,w0,w1,w2,w6],[2,24,1,5,25,7,10,78,8,88,12])]
noncomputable def stop_G5x8:=[([w0,w4,w1,w2,w247,w3],[6,1,18,11,4,43,9,78,35,20,24,92,100,79]),([w9,w18,w0,w32,w6,w5],[2,19,1,28,15,5,80,10,81,36,29,11,78,89,0]),([w29,w9,w0,w1,w6,w5],[28,14,29,2,1,27,5,85,59,81,79,78,89]),([w10,w0,w47,w1,w6,w3],[1,7,27,11,2,3,9,16,8,78]),([w9,w18,w0,w6,w3,w8],[1,11,2,21,3,27,16,10,8,15,78,79,84,81,0])]
noncomputable def stop_G5x9:=[([w11,w0,w21,w1,w2,w7],[2,3,7,12,23,1,16,90,6,78,0]),([w0,w4,w1,w2,w251,w3],[6,1,5,11,4,43,7,20,35,18,78,24,12,79,102]),([w0,w1,w2,w6,w15,w8],[1,24,11,30,31,7,10,5,20,4,8,16,6,80,85,0]),([w0,w84,w1,w2,w6,w3],[2,39,1,7,15,25,14,43,82,24,78,86,85,93]),([w9,w0,w1,w32,w6,w8],[1,7,5,2,3,11,23,31,8,24,16,6,96,0]),([w39,w1,w2,w16,w3,w8],[3,5,10,4,1,2,35,14,15,71,78,87,94,0])]
noncomputable def stop_G5x10:=[([w121,w0,w1,w2,w6,w3],[1,43,39,11,7,6,25,78,24,9,14,82,86,85,0]),([w0,w1,w90,w2,w6,w3],[1,3,2,21,4,6,7,78,12,14,82,97,0]),([w0,w1,w2,w70,w3,w8],[1,10,11,26,7,21,15,25,9,16,6,84,88,78,0]),([w0,w25,w2,w16,w3,w8],[1,3,4,5,13,14,6,87,2,15,78,82,0]),([w17,w9,w18,w0,w6,w3],[11,1,2,7,3,15,49,16,32,10,6,81,79,0]),([w24,w9,w0,w6,w3,w8],[7,1,5,11,2,23,8,16,10,3,26,84,6,85,0]),([w11,w18,w19,w0,w1,w2],[52,15,2,1,7,14,24,78,46,49,81,86,0])]
noncomputable def stop_G5x11:=[([w10,w18,w0,w1,w6,w3],[11,27,2,1,3,9,21,16,8,78,99,97,80,81]),([w29,w10,w0,w1,w6],[78,27,3,10,12,4,7,8,5,26,1,16]),([w0,w1,w239,w2,w6,w3],[2,3,1,4,16,7,90,78,93,97]),([w0,w1,w16,w6,w137,w3],[1,3,6,11,13,15,2,7,5,4,14,87,79,82]),([w0,w1,w43,w6,w3,w7],[1,5,3,2,8,4,16,18,82,78,15,79]),([w17,w9,w0,w21,w6,w3],[11,1,21,2,3,78,33,8,32,6,15,14,81,0]),([w30,w1,w2,w16,w3,w8],[3,5,10,4,2,1,14,35,157,78,87,0])]
noncomputable def stop_G5x12:=[([w80,w0,w1,w2,w6,w3],[1,10,3,25,16,7,8,78,11,9,79,82,86,85,0]),([w68,w0,w1,w2,w6,w3],[10,13,3,4,16,7,1,8,78,25,93,82]),([w17,w9,w0,w6,w3,w26],[1,2,3,6,15,10,81,79,8,24,21,30,14,11,88]),([w52,w0,w1,w2,w6],[78,10,25,5,1,4,14,7,2,8,79,24,20,176,94,0]),([w11,w0,w1,w16,w6],[78,19,24,3,2,7,13,4,5,10,14,46,6,96]),([w0,w1,w237,w2,w6,w3],[1,3,2,21,18,4,6,7,9,14,82,78,97]),([w10,w83,w4,w1,w2,w3],[1,3,4,8,2,10,5,16,78,9,82]),([w10,w0,w4,w1,w43,w3],[13,8,5,20,11,9,2,3,4,80,15,18,87]),([w9,w14,w0,w32,w6,w5],[31,15,17,28,88,24,78,11,79,81,89]),([w10,w0,w4,w1,w136,w3],[1,7,27,11,5,9,8,3,13,2,18,4,78]),([w0,w4,w48,w1,w43,w3],[1,5,3,4,9,13,18,2,78,15,87])]
noncomputable def stop_G5x13:=[([w9,w0,w6,w15,w5],[80,14,5,19,30,1,17,90,85,0]),([w38,w0,w4,w2,w15,w7],[1,22,18,13,9,8,10,78,2,7,15,82]),([w36,w0,w1,w2,w3,w274],[2,9,11,10,25,1,31,8,16,3,53,80,91,88]),([w13,w0,w1,w16,w6,w3],[7,6,46,11,3,10,1,88,2,78,82,96,0]),([w0,w1,w60,w32,w6,w5],[5,1,23,2,28,15,88,11,8,81,78,79,86,89]),([w14,w0,w1,w16,w6,w3],[6,3,11,14,10,78,88,1,84,15,79,81]),([w110,w0,w1,w2,w3,w7],[10,11,13,14,5,4,1,78,3,12,80]),([w0,w4,w1,w2,w249,w3],[1,5,11,8,10,13,4,3,18,25,20,78,9,83,82,86])]
noncomputable def stop_G5x14:=[([w36,w197,w0,w1,w2,w3],[1,25,3,2,10,6,9,14,46,81,53,24,89,78,80,88]),([w10,w13,w0,w1,w6,w3],[7,8,11,9,1,10,12,3,88,2,78,82,97,0]),([w10,w14,w0,w1,w6,w3],[9,3,8,11,2,10,12,84,88,1,78,79,81]),([w18,w0,w1,w2,w32,w8],[2,7,11,1,16,15,31,8,6,24,4,9,78,96,0]),([w10,w0,w25,w1,w6,w3],[1,7,27,11,2,3,8,16,78]),([w53,w0,w1,w6,w3,w8],[1,3,2,8,16,11,19,10,5,6,27,79,84,0]),([w9,w0,w25,w6,w3,w8],[1,7,3,2,5,8,16,11,19,6,27,87,84,79,0]),([w9,w0,w1,w6,w139,w8],[1,8,16,7,3,11,23,31,2,10,6,85]),([w64,w0,w1,w6,w3,w8],[1,5,7,3,2,8,16,4,81,88,6,87,79,84]),([w53,w0,w25,w6,w3,w8],[1,3,2,8,16,11,19,6,27,87,84,0]),([w29,w10,w0,w1,w6,w3],[7,26,1,10,12,5,8,85,16,78]),([w20,w0,w4,w25,w2,w3],[2,20,11,8,1,7,3,4,78,27,13,79])]
noncomputable def stop_G5x15:=[([w19,w0,w1,w2,w6,w15],[30,1,7,6,90,15,14,80,8,78,86,85,0]),([w9,w13,w0,w6,w3,w8],[10,11,5,1,8,31,16,7,2,3,6,88,79,0]),([w9,w14,w0,w6,w3,w8],[11,10,8,16,3,7,5,84,88,21,1,6,79,81]),([w9,w39,w1,w6,w3,w8],[3,1,2,8,16,11,19,80,10,35,84,88]),([w20,w0,w43,w6,w3,w8],[2,11,1,16,8,3,23,15,34,87,0]),([w34,w14,w4,w1,w16,w3],[6,20,4,3,1,2,14,15,79,30,8,78,93,87,101]),([w0,w1,w133,w6,w3,w7],[5,2,3,9,8,13,11,4,98,12,80,78])]
noncomputable def stop_G5x16:=[([w11,w9,w0,w1,w6,w63],[1,7,5,14,29,23,31,85,8,88,87]),([w11,w0,w1,w2,w6,w97],[2,1,24,5,25,7,78,6,46,86]),([w36,w0,w1,w2,w3,w7],[2,11,1,16,9,3,4,82,80,6,78,86]),([w9,w30,w1,w6,w3,w8],[3,2,1,8,16,11,31,10,7,5,14,55,94,0]),([w53,w10,w0,w1,w6,w3],[1,9,11,2,16,3,5,27,10,39,8,79,81]),([w20,w30,w4,w1,w2,w3],[1,20,11,8,16,3,9,79,4,78]),([w19,w0,w4,w2,w22,w15],[30,5,13,9,24,6,90,1,8,44,7,15,14,93,80,85]),([w0,w1,w60,w6,w3,w8],[1,5,3,2,8,16,11,84,88,6,87,78,79,81]),([w29,w9,w0,w1,w6,w8],[1,11,7,16,8,3,27,2,34,10,55,14,81]),([w11,w17,w18,w0,w1,w2],[2,1,11,7,15,24,14,9,78,46,49,97,0]),([w75,w10,w0,w1,w6,w3],[1,9,4,8,2,3,13,11,10,5,50,12,82,79])]
noncomputable def stop_G5x17:=[([w11,w52,w0,w1,w2,w6],[2,24,1,5,25,7,10,78,8,12,88]),([w9,w20,w0,w6,w3,w8],[1,3,2,8,16,11,23,10,7,15,34,82,0])]
noncomputable def stop_G5x18:=[([w113,w0,w23,w1,w2,w3],[1,10,3,4,13,8,5,78,18,12,82]),([w10,w0,w23,w1,w2,w3],[1,10,3,4,13,8,5,78,18,12,82]),([w10,w0,w86,w1,w2,w3],[13,3,8,5,19,12,9,16,11,78,2,80,83]),([w11,w9,w0,w1,w6,w7],[2,1,23,7,5,3,4,16,90,24,14]),([w9,w0,w6,w3,w26,w8],[1,8,16,7,3,2,88,81,10,21,30,6,11,79,84]),([w11,w9,w0,w1,w6,w96],[1,2,7,5,14,29,23,85,6,28,81]),([w11,w9,w19,w0,w1,w6],[2,1,23,7,5,52,3,14,90,24,16,49,86])]
noncomputable def stop_G5x19:=[([w11,w173,w0,w1,w6,w5],[5,1,2,23,52,14,29,85,90,4,79]),([w0,w23,w1,w2,w16,w3],[6,1,10,3,4,13,5,78,18,20,82]),([w9,w36,w0,w6,w3,w5],[1,19,2,5,53,80,88,36,30,82,0]),([w0,w1,w2,w6,w97],[78,24,25,1,2,5,4,7,6,16,156,9,79,0]),([w9,w18,w0,w6,w3,w7],[2,11,1,27,3,16,7,90,10,5,18,15,79]),([w10,w0,w87,w1,w2,w3],[1,11,8,5,13,4,15,27,3,12,9,2,18,78])]
noncomputable def stop_G5x20:=[([w19,w36,w0,w1,w2,w3],[2,14,3,1,9,4,81,8,46,78,82,80,88,86]),([w11,w0,w21,w1,w2,w8],[2,11,7,3,24,1,16,19,20,6,14,46,23,12,78,0]),([w193,w0,w4,w1,w2,w3],[9,1,5,11,8,10,13,4,20,3,18,7,100,101,91]),([w20,w30,w1,w2,w6,w3],[1,11,7,8,16,3,31,79,9,4,78,138,0]),([w119,w0,w1,w2,w6,w3],[1,3,21,4,2,36,15,7,78,9,94,82,96,0]),([w0,w1,w2,w135,w3,w7],[1,3,4,5,13,6,22,9,2,79,78,102,87]),([w0,w1,w2,w6,w15,w7],[30,1,10,7,16,90,85,6,82,86,80,0]),([w9,w18,w19,w0,w6,w3],[2,11,1,15,3,7,36,49,81,10,16,32,82,79,87]),([w80,w0,w4,w1,w2,w3],[20,1,10,3,8,4,9,78,13,83,16,86]),([w17,w0,w1,w60,w6,w3],[1,5,3,2,6,11,14,84,79,8,15,81,88,87,78]),([w10,w20,w0,w1,w6,w3],[7,11,2,1,9,8,3,50,4,16,99,82,78,0]),([w10,w38,w0,w1,w6,w3],[11,1,9,8,2,3,4,13,79,82,12,78])]
noncomputable def stop_G5x21:=[([w11,w10,w0,w1,w6],[78,24,3,4,2,1,5,7,12,16,97,81]),([w20,w0,w25,w2,w6,w3],[2,11,1,7,3,8,16,27,20,4,78,79,0]),([w190,w0,w4,w1,w2,w3],[9,1,10,18,3,4,13,8,20,86,78]),([w9,w0,w70,w6,w3,w5],[2,7,19,15,36,85,9,39,84,88,79,87,0]),([w17,w9,w13,w0,w6,w3],[10,11,5,1,6,7,14,57,8,81,15,2,53,3,88,79,0]),([w17,w9,w14,w0,w6,w3],[11,10,6,14,3,7,5,84,88,8,21,15,1,79,81]),([w0,w1,w43,w6,w3,w8],[1,5,3,2,8,16,11,23,15,34,87,78,82,0]),([w168,w0,w4,w1,w2,w3],[1,5,11,8,10,13,4,20,3,18,9,7,102,91]),([w0,w4,w2,w22,w15,w7],[13,5,1,7,10,9,90,2,6,82,93,80,85]),([w17,w64,w0,w1,w6,w3],[1,7,3,2,5,6,4,14,81,8,15,79,87,88])]
noncomputable def stop_D5:=(BN (BN (BN (BN (BN (BL stop_G5x0) (BN (BL stop_G5x1) (BL stop_G5x2))) (BL stop_G5x3)) (BN (BL stop_G5x4) (BL stop_G5x5))) (BN (BN (BL stop_G5x6) (BN (BL stop_G5x7) (BL stop_G5x8))) (BN (BN (BL stop_G5x9) (BL stop_G5x10)) (BL stop_G5x11)))) (BN (BN (BN (BL stop_G5x12) (BL stop_G5x13)) (BN (BN (BL stop_G5x14) (BL stop_G5x15)) (BL stop_G5x16))) (BN (BN (BL stop_G5x17) (BN (BL stop_G5x18) (BL stop_G5x19))) (BN (BL stop_G5x20) (BL stop_G5x21)))))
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
theorem stop_C5x17 : K true stop_T stop_t 4 stop_D4 stop_G5x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x18 : K true stop_T stop_t 4 stop_D4 stop_G5x18 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x19 : K true stop_T stop_t 4 stop_D4 stop_G5x19 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x20 : K true stop_T stop_t 4 stop_D4 stop_G5x20 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x21 : K true stop_T stop_t 4 stop_D4 stop_G5x21 = true := rfl
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x0) (LN (LL stop_B stop_W stop_I4 stop_C5x1) (LL stop_B stop_W stop_I4 stop_C5x2))) (LL stop_B stop_W stop_I4 stop_C5x3)) (LN (LL stop_B stop_W stop_I4 stop_C5x4) (LL stop_B stop_W stop_I4 stop_C5x5))) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x6) (LN (LL stop_B stop_W stop_I4 stop_C5x7) (LL stop_B stop_W stop_I4 stop_C5x8))) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x9) (LL stop_B stop_W stop_I4 stop_C5x10)) (LL stop_B stop_W stop_I4 stop_C5x11)))) (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x12) (LL stop_B stop_W stop_I4 stop_C5x13)) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x14) (LL stop_B stop_W stop_I4 stop_C5x15)) (LL stop_B stop_W stop_I4 stop_C5x16))) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x17) (LN (LL stop_B stop_W stop_I4 stop_C5x18) (LL stop_B stop_W stop_I4 stop_C5x19))) (LN (LL stop_B stop_W stop_I4 stop_C5x20) (LL stop_B stop_W stop_I4 stop_C5x21)))))
noncomputable def stop_G6x0:=[([w34,w0,w4,w1,w16,w3],[159,10,21,6,146,3,4,73,1,20,14,87,100,11,15,8,93,79,0]),([w0,w4,w1,w2,w61,w12],[88,78,84,20,6,1,5,24,8,10,4,81,94,86,89]),([w109,w0,w4,w1,w2,w16,w3],[1,6,11,33,3,4,15,20,5,87,8,12,115,82,0]),([w19,w0,w23,w1,w2,w3],[78,90,13,4,3,10,6,1,5,80,8,20,92,83,0]),([w33,w0,w4,w1,w2,w15],[80,4,17,81,30,7,12,6,13,107,20,85,82,0]),([w11,w17,w0,w1,w2,w6,w3],[2,10,1,5,7,25,21,78,96,6,26,12,85,97]),([w30,w4,w1,w2,w3,w8],[78,3,4,18,10,1,20,37,8,55,26,16,14,9,143,103,100,0])]
noncomputable def stop_G6x1:=[([w35,w0,w1,w2,w3,w8],[78,1,18,20,10,4,3,14,15,37,16,8,26,70,87,91]),([w76,w10,w0,w4,w1,w2,w3],[16,5,4,3,21,1,8,11,12,13,78,43,6,10,9,94,0]),([w10,w81,w0,w4,w1,w2,w3],[8,5,10,4,3,12,9,13,19,66,6,1,2,18,78,97,0]),([w10,w0,w4,w88,w1,w2,w3],[1,8,11,9,12,10,27,16,2,3,6,50,20,5,97,79,81,121,0]),([w183,w0,w23,w1,w2,w3],[78,90,13,4,3,10,1,5,80,8,20,6,18,92,83,0]),([w58,w0,w4,w1,w2,w5,w28],[2,7,17,12,1,6,80,78,90,83,22]),([w77,w0,w4,w1,w2,w3],[80,4,17,81,2,12,14,1,28,78,13,25,5,102,94]),([w199,w0,w4,w1,w2,w3],[80,17,9,81,12,2,6,88,13,7,30,102,78,93]),([w17,w0,w21,w1,w2,w6,w3],[1,3,21,4,33,14,7,6,78,8,32,15,12,80,84,81,87,97,0]),([w18,w0,w1,w2,w32,w6,w5],[2,19,1,4,7,24,78,80,90,29,15,89,86,0]),([w20,w0,w2,w6,w3,w8],[78,2,10,5,3,4,1,7,16,8,23,25,34,112,26,20,15,93,0]),([w10,w0,w1,w6,w3],[97,10,1,2,7,11,8,27,21,78,12,3,5,9,4,0])]
noncomputable def stop_G6x2:=[([w0,w4,w1,w2,w3,w98],[78,90,4,13,39,1,12,43,5,6,24,11,79,0]),([w0,w21,w1,w2,w6,w3,w8],[1,3,21,4,33,7,8,27,2,16,20,6,78,80,84,99,96,81,0]),([w10,w0,w1,w6,w3,w8],[78,1,10,5,25,8,3,4,16,26,7,97,20,99,0]),([w0,w4,w25,w2,w3,w8],[78,1,18,20,10,4,3,37,8,26,19,16,27,6,12,125,84,79,0]),([w0,w87,w1,w2,w3,w7],[78,90,15,4,13,3,1,9,10,5,92,91,0]),([w10,w0,w4,w1,w2,w3,w41],[11,1,17,2,9,3,12,16,81,78,4,8,80,87,0]),([w20,w0,w4,w2,w3,w12],[78,80,4,38,20,23,13,1,15,29,34,5,93,79,85,89])]
noncomputable def stop_G6x3:=[([w0,w4,w1,w2,w3,w277],[78,80,14,9,4,1,5,93,6,8,48,12,86,94,83,101]),([w188,w0,w4,w1,w2,w3],[78,90,39,43,4,1,9,11,8,35,6,5,24,95,83,0]),([w33,w0,w4,w1,w2,w61],[89,81,24,1,9,6,5,7,88,8,84,86,78,94]),([w29,w0,w1,w2,w6,w8],[78,3,26,10,5,1,4,25,16,8,55,34,7,96,14,136,0]),([w0,w4,w1,w2,w3,w147],[84,78,16,2,4,6,1,3,7,81,82,9,91]),([w20,w0,w4,w2,w3,w8],[78,2,18,20,10,4,3,37,16,8,23,1,34,26,15,9,112,82,0]),([w10,w0,w4,w1,w2,w3,w99],[11,1,4,13,10,5,8,9,12,78,3,16,18,80,93,0]),([w0,w4,w1,w93,w3,w12],[78,81,3,15,7,2,18,13,84,1,14,82,91,95]),([w0,w4,w25,w2,w3,w12],[78,81,3,1,4,13,20,6,8,5,94,79,82,89]),([w0,w4,w128,w2,w3,w12],[88,78,18,84,6,1,20,8,4,12,85,81,82,87]),([w117,w0,w4,w2,w3,w12],[78,88,17,20,6,79,1,5,13,4,9,32,87,85])]
noncomputable def stop_G6x4:=[([w0,w23,w1,w2,w3,w7],[90,78,4,13,3,1,9,10,8,5,80,102,91,0]),([w0,w4,w1,w2,w15,w12],[80,17,81,30,72,20,6,13,85,1,9,82,93,107,0]),([w0,w86,w1,w2,w3,w7],[78,12,13,4,3,8,10,14,16,5,9,19,26,54,80,0]),([w39,w4,w1,w2,w3,w12],[78,80,4,19,1,20,35,88,87,8,5,89]),([w0,w1,w2,w252,w3,w5],[78,80,25,4,19,1,5,57,90,8,27,93,94,83,101,86,91]),([w0,w4,w1,w132,w3,w12],[78,80,14,9,5,88,89,6,19,91]),([w11,w9,w0,w1,w6,w3,w5],[1,23,2,5,14,85,29,81,11,86,79,114,0]),([w39,w4,w1,w2,w3,w8],[78,3,4,18,10,1,20,37,8,19,26,16,35,12,127,80,83,101])]
noncomputable def stop_G6x5:=[([w19,w0,w4,w1,w2,w94,w3],[1,5,11,9,6,10,13,4,93,57,8,44,90,3,18,7,83,78,79,0]),([w0,w4,w1,w2,w15,w5,w7],[13,24,7,30,22,10,1,90,9,78,107,86,80,83]),([w14,w19,w0,w4,w2,w22,w3],[3,6,5,2,9,10,98,37,14,88,8,44,11,81,79,82]),([w9,w19,w0,w1,w6,w3],[98,3,15,2,1,114,90,79,8,32,5,14,92,87,78,99,0]),([w35,w0,w4,w1,w240,w2,w3],[1,20,4,3,13,18,6,15,78,11,16,2,87,82,0]),([w18,w0,w1,w2,w6,w3,w8],[2,11,1,21,7,3,27,16,8,46,4,15,78,96,99,80,84,81,0]),([w9,w0,w1,w6,w3,w7],[98,3,16,2,1,27,90,5,12,18,10,78,4,92,79,99,106,0]),([w11,w18,w0,w4,w1,w2,w5],[1,29,2,48,19,24,78,82,80,89,13,49,86,85,0])]
noncomputable def stop_G6x6:=[([w58,w59,w0,w4,w1,w2],[81,83,22,5,17,7,6,41,1,80,90,89]),([w0,w1,w2,w6,w3,w28],[78,81,25,14,4,80,1,59,8,19,94,92,82]),([w14,w38,w0,w4,w2,w3,w7],[9,3,4,10,18,2,22,8,16,78,11,12,15,82,98,80]),([w0,w1,w2,w6,w3,w146],[78,80,25,8,88,5,6,2,20,7,92,93,86]),([w103,w0,w1,w2,w6,w5],[78,88,14,5,7,79,1,2,9,16,19,94,86,82,87]),([w17,w18,w0,w1,w2,w6,w3],[2,11,1,21,3,7,15,78,16,32,6,9,4,81,87,97,0]),([w11,w0,w4,w1,w2,w96],[89,85,1,18,23,12,7,2,14,29,6,3,11,24,38,78,81])]
noncomputable def stop_G6x7:=[([w19,w13,w0,w1,w2,w6,w3],[3,6,7,10,13,4,82,14,78,88,8,2,1,15,92,79,81,86,0]),([w74,w0,w4,w1,w2,w3,w7],[11,1,4,5,8,2,16,7,9,3,13,21,98,6,79,84]),([w178,w0,w4,w1,w2,w3,w7],[9,11,1,4,22,8,16,2,3,78,13,6,98,79]),([w112,w0,w1,w6,w3,w5],[80,78,12,19,98,90,20,92,79,95,89]),([w38,w0,w1,w2,w6,w3,w7],[1,11,7,16,8,13,4,18,3,112,78,2,15,82,0]),([w82,w0,w4,w1,w2,w3,w7],[5,4,3,12,7,16,13,10,8,1,78,98,6,100,79,0]),([w196,w0,w4,w1,w2,w3,w7],[22,4,3,10,16,9,13,98,8,78,1,12,6,100,79])]
noncomputable def stop_G6x8:=[([w14,w19,w0,w1,w2,w6,w3],[3,7,6,98,10,2,88,25,8,15,14,92,79,82,81,0]),([w9,w0,w6,w3,w26,w5],[81,88,2,14,17,79,1,19,21,85,86,82,0]),([w0,w4,w1,w2,w43,w3,w7],[1,5,3,4,2,8,22,18,78,82,13,15,59,9,79,0]),([w0,w84,w4,w1,w2,w3],[90,43,7,14,12,10,69,1,3,52,6,8,100,91,95,0]),([w19,w13,w0,w4,w2,w22,w3],[11,1,9,6,5,13,4,81,82,69,57,8,44,2,18,21,3,7,79,88,78,0]),([w123,w4,w1,w2,w3,w5],[78,79,35,9,19,83,2,5,16,94,93,91]),([w83,w4,w1,w2,w3,w5],[84,78,83,5,6,90,8,80,94,89]),([w11,w0,w1,w2,w6,w63],[78,88,25,14,47,31,29,5,23,28,7,8,12,87,0]),([w0,w4,w1,w2,w136,w3,w7],[13,5,3,1,4,7,18,82,11,78,2,6,93,87,79,0])]
noncomputable def stop_G6x9:=[([w0,w4,w1,w2,w140,w5],[78,12,18,13,30,24,6,7,19,166,27,15,16,23,167,93,79]),([w172,w0,w1,w2,w3,w5],[90,80,4,41,1,5,11,12,78,8,20,32,91,94,93]),([w198,w0,w1,w2,w3,w5],[88,82,9,1,4,80,92,22,81,8,91,78]),([w68,w0,w4,w1,w2,w3,w7],[1,9,11,10,18,13,4,22,78,3,92,100,132]),([w38,w13,w0,w4,w2,w3,w7],[9,11,1,13,4,22,18,78,90,2,3,15,0]),([w11,w0,w1,w2,w6,w3,w8],[2,10,1,5,25,7,31,26,21,23,78,8,97,46,88,96]),([w11,w19,w0,w1,w2,w6],[78,24,2,1,52,5,3,23,7,86,14,16,144,81,0]),([w11,w0,w4,w21,w1,w2,w5],[13,14,7,2,24,90,78,89,80,1,83,86,0])]
noncomputable def stop_G6x10:=[([w74,w19,w0,w4,w1,w2,w3],[11,9,1,14,5,4,2,6,3,84,13,21,8,79,44,18,7,98,83,81]),([w64,w0,w1,w6,w3,w5],[81,88,5,14,2,17,1,79,19,85,95,82,0]),([w29,w0,w4,w1,w2,w8],[78,3,4,26,20,37,16,10,8,5,1,55,34,96,14,12,136]),([w17,w0,w4,w21,w1,w2,w3],[1,3,6,33,21,12,7,11,78,8,20,32,15,14,80,84,81,0]),([w29,w0,w4,w1,w2,w12],[78,88,14,20,4,29,13,1,18,27,34,44,94,81,79,89])]
noncomputable def stop_G6x11:=[([w0,w4,w1,w2,w94,w3,w7],[13,5,11,1,4,10,18,7,9,78,82,3,6,93,0]),([w13,w0,w1,w2,w6,w3,w7],[3,7,16,4,10,13,1,90,78,2,79,6,92,86,0]),([w14,w0,w1,w2,w6,w3,w7],[3,7,16,98,2,79,37,10,8,6,92,88,82,81,0]),([w10,w0,w4,w1,w92,w2,w3],[13,8,4,3,1,10,9,12,15,39,7,2,16,5,80,82,97,0]),([w59,w0,w23,w1,w2,w3],[89,90,80,83,5,8,20,35,92,91,93,82,94]),([w9,w13,w0,w6,w3,w5],[88,17,81,5,14,80,1,36,164,19,53,82,79,0]),([w9,w14,w0,w6,w3,w5],[84,88,6,19,79,17,11,21,28,94,92,82,0]),([w24,w17,w0,w1,w2,w6,w3],[1,2,11,10,23,7,6,25,15,82,5,3,26,64,9,14,96,85,0]),([w11,w0,w4,w1,w2,w63],[78,12,85,1,31,18,7,14,29,23,8,47,28,10,83,91])]
noncomputable def stop_G6x12:=[([w42,w0,w1,w2,w3,w28],[80,4,81,2,9,12,6,82,1,35,78,8,83,85]),([w103,w0,w4,w1,w2,w5],[78,79,1,14,9,19,83,5,2,16,85,102,91]),([w11,w0,w1,w2,w6,w96],[89,88,38,14,3,29,4,24,1,5,6,2,23,12,78,81,0]),([w17,w18,w0,w4,w1,w2,w3],[2,11,1,15,21,9,3,78,4,16,44,32,6,13,53,81,87,97,0]),([w83,w4,w1,w2,w3,w7],[78,90,4,13,3,9,1,10,8,16,6,5,80,0]),([w77,w0,w4,w1,w2,w3,w28],[1,14,69,4,2,17,12,80,78,81,83,94]),([w0,w4,w1,w2,w3,w275],[78,80,12,8,83,6,5,90,91,94]),([w11,w0,w21,w1,w2,w6,w5],[2,19,1,7,24,78,81,80,89,29,14,88,90,86,0]),([w0,w4,w1,w2,w3,w146],[78,80,8,20,83,6,5,2,9,91,94,82,86]),([w11,w0,w1,w2,w6,w7],[78,2,1,24,18,4,3,23,7,86,16,14,139,81,0]),([w108,w0,w4,w1,w2,w16,w3],[6,5,4,3,68,1,14,2,11,87,78,18,20,16,94,0]),([w0,w4,w1,w2,w3,w276],[84,78,12,83,9,6,80,8,81,102])]
noncomputable def stop_G6x13:=[([w0,w4,w1,w2,w15,w28],[80,90,7,17,30,1,83,6,12,82]),([w13,w0,w4,w2,w22,w3,w7],[11,9,13,1,4,18,5,7,82,78,2,21,3,6,93,79,0]),([w68,w0,w4,w1,w2,w3,w5],[22,13,10,3,18,4,1,9,78,82,41,8,132]),([w0,w1,w60,w6,w3,w5],[84,88,6,19,79,1,17,11,28,94,92,95,0]),([w14,w0,w4,w2,w22,w3,w7],[3,18,2,9,10,37,5,98,8,16,6,11,81,88,82,79]),([w19,w82,w0,w4,w1,w2,w3],[9,4,5,3,6,13,10,12,84,8,44,1,14,18,7,83,78,79,81,102,0]),([w0,w1,w16,w6,w3],[96,10,21,1,14,3,2,78,13,15,4,87,94,82,79,0]),([w10,w0,w4,w47,w1,w2,w3],[1,8,11,2,18,27,16,9,3,12,6,39,99,78,79,81,0])]
noncomputable def stop_G6x14:=[([w34,w14,w4,w1,w2,w3,w7],[4,3,2,12,1,37,8,16,98,30,6,79,92,100,84]),([w39,w1,w2,w6,w3,w8],[78,3,10,25,5,8,16,4,19,1,26,7,127,20,35,80,88,92,0]),([w18,w0,w4,w1,w2,w3,w8],[2,11,16,7,21,1,3,27,4,78,8,20,13,46,15,9,96,80,84,81,0]),([w34,w14,w19,w4,w1,w2,w3],[4,1,14,2,12,3,15,37,84,82,30,8,79,92,83,87,81,0]),([w0,w4,w1,w235,w2,w3,w7],[2,12,3,18,19,13,9,11,78,98,6,83])]
noncomputable def stop_G6x15:=[([w0,w1,w2,w6,w3,w147],[78,81,2,1,3,4,21,14,7,59,8,79,82,97]),([w0,w4,w47,w1,w2,w3,w8],[1,3,4,8,2,16,20,7,19,6,9,27,78,84,79,0]),([w66,w0,w4,w1,w2,w3,w7],[1,28,9,13,17,22,3,16,4,78,2,87,82,93,79]),([w0,w1,w2,w16,w3,w8],[1,10,3,5,87,6,14,26,16,46,8,11,20,15,96,78,109,0]),([w56,w0,w1,w2,w3,w28],[80,90,6,2,9,12,83,1,35,25,8,30,82,78]),([w0,w25,w2,w6,w3,w8],[78,1,3,10,5,26,4,7,8,16,19,25,27,125,20,6,84,79,0]),([w0,w1,w2,w6,w139,w8],[78,1,3,10,5,26,4,7,8,16,19,23,25,31,178,20,97,85,96,0]),([w20,w0,w4,w1,w2,w3,w7],[2,22,11,1,8,9,16,3,4,78,15,82,79,0])]
noncomputable def stop_G6x16:=[([w0,w23,w1,w2,w15,w5],[80,90,9,17,83,1,41,6,22,51,92]),([w0,w4,w1,w2,w16,w137,w3],[6,1,3,4,13,5,15,20,11,87,2,16,9,117,79,0]),([w0,w4,w1,w2,w3,w272],[93,1,15,4,5,27,43,7,14,12,28,39,17,10,13,9,100,168,86]),([w0,w217,w1,w2,w3,w5],[78,90,94,5,83,102,2,1,8,82,93,89]),([w0,w4,w1,w2,w248,w3,w7],[1,10,18,12,3,4,54,8,78,16,14,100]),([w0,w1,w134,w6,w3,w5],[78,81,2,3,9,4,1,14,8,19,102,95,89]),([w11,w18,w0,w1,w2,w6,w5],[1,2,19,7,24,78,79,93,89,48,16,81,86,82,88,0]),([w75,w0,w4,w1,w2,w3,w7],[1,11,13,4,5,9,18,7,3,10,22,2,15,12,92,91,93]),([w0,w229,w1,w2,w3,w5],[78,84,83,5,19,9,8,94,79,82,86,91])]
noncomputable def stop_G6x17:=[([w9,w0,w1,w6,w3,w5,w8],[1,3,2,7,5,28,17,29,36,80,84,8,19,78,87,114,81,0]),([w123,w1,w2,w6,w3,w5],[78,88,5,35,2,4,79,9,16,19,93,94,82,87,89]),([w30,w1,w2,w6,w3,w8],[78,3,10,25,5,8,16,4,31,2,1,7,55,26,143,20,14,94,0]),([w10,w0,w4,w1,w3,w12],[78,10,3,17,4,1,18,9,20,13,26,29,12,109,70,79,85]),([w35,w0,w212,w4,w1,w2,w3],[1,20,3,4,33,7,6,15,87,8,18,79])]
noncomputable def stop_G6x18:=[([w0,w219,w1,w2,w3,w5],[78,90,94,5,83,57,1,8,102,82,93,91,89]),([w0,w1,w2,w6,w140,w5],[78,80,14,5,85,1,30,19,12,16,92,89,86]),([w9,w0,w1,w6,w3,w5,w51],[14,2,1,15,5,85,81,17,36,86,78,89,79,87]),([w24,w0,w1,w2,w6,w3,w8],[1,2,11,10,23,25,8,7,16,84,5,3,26,64,20,97,78,85,0]),([w0,w4,w21,w1,w2,w3,w8],[1,3,4,33,8,21,20,7,27,78,16,6,12,80,84,81,0]),([w10,w0,w4,w1,w3,w8],[78,1,20,4,37,3,18,10,12,9,8,26,16,99,70]),([w65,w0,w4,w1,w3,w12],[78,80,14,11,17,1,5,40,12,13,79,81,85]),([w114,w0,w4,w1,w3,w12],[78,88,7,18,47,6,27,1,35,15,28,85,93,79,95,91])]
noncomputable def stop_G6x19:=[([w0,w1,w2,w6,w15,w5],[80,4,17,81,30,1,7,6,45,19,85,82,0]),([w0,w4,w1,w2,w6,w15,w5],[13,19,30,7,82,80,85,81,1,72,90,107,0]),([w9,w0,w1,w32,w6,w5],[81,2,15,23,28,1,17,25,5,31,11,80,24,36,14,78,86,113,0]),([w0,w47,w1,w2,w6,w3,w7],[2,3,1,4,16,7,90,18,6,78,93,79,0]),([w31,w23,w1,w2,w3,w5],[80,90,9,17,83,5,1,22,6,57,78]),([w39,w1,w2,w6,w3,w5],[78,80,4,35,1,2,5,88,22,8,19,89]),([w19,w0,w21,w1,w2,w6,w3],[33,3,7,82,6,21,4,14,80,78,8,32,1,15,84,81,0])]
noncomputable def stop_G6x20:=[([w24,w9,w0,w6,w3,w5],[88,7,15,23,2,17,81,5,84,36,45,85,86,79,0]),([w0,w25,w2,w6,w3,w5],[78,81,3,1,2,5,4,14,8,19,94,79,82,89]),([w79,w0,w1,w2,w3,w7],[78,9,1,26,4,16,3,12,6,10,5,86,14,79,0]),([w35,w0,w1,w2,w3,w7],[78,18,4,1,3,16,26,22,10,6,37,87,15,70,14,82,86]),([w0,w4,w1,w91,w2,w3,w7],[1,3,4,7,2,8,19,16,98,79,6,5,9,78]),([w73,w9,w0,w1,w6,w3,w5],[11,1,2,5,17,23,29,3,28,19,79,82,62,87,99]),([w0,w1,w2,w6,w3,w145],[78,80,25,21,15,29,1,2,7,40,36,9,86,85,92,87]),([w0,w1,w2,w6,w3,w63],[88,78,25,8,47,14,5,29,1,7,28,20,93,79,92,86,0]),([w0,w4,w1,w2,w135,w3,w5],[1,6,23,5,11,9,4,2,78,80,35,22,102,0])]
noncomputable def stop_G6x21:=[([w76,w0,w4,w1,w2,w3,w7],[21,11,4,1,5,8,12,16,10,18,78,13,3,43,6,84,100]),([w0,w21,w1,w2,w6,w3,w7],[33,3,4,1,7,8,21,82,78,2,16,79,6,0]),([w10,w0,w1,w6,w3,w7],[78,1,4,26,18,9,10,8,3,7,37,12,82,99,97,0]),([w11,w0,w4,w1,w129,w2,w5],[1,7,14,19,12,2,23,47,5,83,81,3,18,16,38,78]),([w0,w4,w1,w2,w95,w7],[78,90,4,13,3,1,9,10,34,8,16,6,5,0]),([w72,w10,w0,w4,w1,w2,w3],[1,11,9,10,8,5,13,4,78,18,27,3,16,79,121,97,0]),([w0,w4,w25,w2,w3,w7],[78,90,4,13,3,1,5,12,125,2,6,102,79]),([w81,w0,w4,w1,w2,w3,w7],[5,4,3,12,2,10,18,78,13,99,1,66,6,100]),([w65,w0,w4,w1,w2,w3,w7],[1,28,18,4,2,17,21,12,78,3,13,92,93,79,87])]
noncomputable def stop_G6x22:=[([w58,w0,w23,w1,w2,w5],[80,90,9,17,83,5,1,41,6,22,92]),([w19,w0,w4,w1,w91,w2,w3],[9,1,3,4,19,14,2,6,15,79,98,8,44,7,5,83]),([w17,w0,w1,w2,w6,w3,w26],[1,2,3,10,7,6,15,81,88,30,24,5,9,25,14,11,96,79,87,0]),([w176,w0,w4,w1,w2,w3,w7],[1,10,18,11,13,4,8,12,78,3,15,97,95]),([w20,w0,w4,w2,w3,w7],[78,9,4,2,3,1,16,5,10,8,23,22,48,26,15,34,112,82,0])]
noncomputable def stop_G6x23:=[([w0,w23,w1,w2,w3,w98],[78,90,4,13,3,1,10,5,12,8,39,80,91,0]),([w0,w4,w2,w22,w15,w5],[80,17,5,81,1,7,6,42,30,85,13,82,93,0]),([w17,w13,w0,w1,w2,w6,w3],[11,10,1,25,6,7,14,3,78,8,88,2,15,9,81,92,79,97,0]),([w17,w14,w0,w1,w2,w6,w3],[3,10,2,7,6,14,11,25,84,88,8,1,15,9,78,87,79,81,0]),([w0,w1,w2,w6,w61,w5],[78,81,1,5,24,4,6,19,84,8,88,94,86,89]),([w0,w1,w2,w6,w141,w5],[78,88,5,84,4,6,1,24,8,19,93,94,82,89]),([w11,w0,w1,w129,w2,w6,w5],[1,23,2,7,5,14,29,47,19,88,25,3,12,45,81,78,0]),([w0,w23,w1,w2,w3,w12],[78,80,14,20,4,1,46,93,6,8,9,90,83,94,92]),([w0,w4,w1,w2,w15,w7],[90,7,30,24,12,3,4,1,8,31,16,10,6,80,107,0]),([w0,w1,w2,w32,w6,w8],[78,1,24,3,4,2,7,96,19,5,23,31,8,97,16,175,0]),([w71,w10,w0,w4,w1,w2,w3],[18,4,3,9,2,78,13,12,80,1,84,98,0]),([w39,w4,w1,w2,w3,w7],[78,12,18,4,13,3,10,1,7,8,19,26,16,35,127,80,83])]
noncomputable def stop_G6x24:=[([w13,w0,w4,w1,w2,w3,w8],[11,8,20,1,10,7,16,3,78,2,13,6,4,9,81,96,83,101,79,0]),([w14,w0,w4,w1,w2,w3,w8],[3,16,7,8,11,20,2,10,37,78,1,84,6,9,83,79,81]),([w9,w0,w21,w6,w3,w5],[84,3,2,21,19,14,17,5,33,28,81,36,89,79,0]),([w10,w38,w0,w4,w1,w2,w3],[8,11,1,4,13,9,16,3,2,12,79,82,15,76,78,0]),([w0,w4,w1,w2,w15,w5,w12],[1,6,30,22,17,80,42,81,85,13,45,107,93]),([w36,w0,w1,w2,w6,w3,w5],[1,4,2,19,7,80,78,81,88,92,89,82,0]),([w163,w0,w4,w1,w2,w5],[78,84,83,7,5,24,14,9,8,19,100,102,91]),([w14,w35,w0,w4,w1,w2,w3],[20,37,3,6,11,14,10,2,84,83,1,8,15,78,79,81]),([w9,w0,w1,w6,w3,w8],[1,11,26,27,8,16,25,5,3,79,96,10,84,6,81,78,99,114,0]),([w18,w0,w1,w2,w6,w3,w7],[2,11,1,7,3,21,16,4,93,78,82,15,135,79,0]),([w29,w0,w4,w1,w2,w5],[78,85,1,18,7,2,14,29,22,89,83,82,79])]
noncomputable def stop_G6x25:=[([w0,w4,w1,w2,w133,w3,w7],[13,5,3,9,1,4,18,22,8,11,2,15,82,91,0]),([w11,w17,w0,w1,w2,w6],[78,24,2,1,5,11,25,7,3,4,97,23,16,14,144,81,0]),([w20,w0,w1,w2,w6,w3,w8],[2,3,1,4,16,8,7,23,20,15,34,78,112,82,0]),([w29,w0,w1,w2,w6,w3,w8],[26,10,1,5,16,8,25,7,55,34,96,14,78,0]),([w11,w0,w4,w1,w2,w8],[78,2,4,24,3,5,1,16,7,31,23,96,97,13,14,139,0]),([w0,w4,w1,w2,w254,w3,w7],[1,5,3,4,9,2,18,7,8,13,6,12,102,91,79])]
noncomputable def stop_G6x26:=[([w59,w0,w4,w1,w2,w15],[80,82,7,17,83,41,22,1,6,81,51,89]),([w13,w0,w4,w48,w1,w2,w3],[12,11,8,9,1,10,13,78,3,16,2,6,81,97,79,83,0]),([w14,w0,w4,w48,w1,w2,w3],[9,3,16,8,11,61,2,78,1,84,10,12,6,83,79,81]),([w9,w18,w0,w6,w3,w5],[80,11,1,26,19,15,29,21,25,36,28,5,27,10,82,85,0]),([w0,w213,w4,w48,w1,w2,w3],[1,3,9,2,8,16,7,11,12,27,6,18,78,79,81]),([w11,w9,w0,w1,w6,w5],[1,2,23,7,5,11,29,14,31,88,28,80,36,81,86,78,0]),([w50,w10,w0,w4,w1,w2,w3],[17,10,3,5,2,12,89,16,80,8,9,87,103,83,0]),([w17,w9,w0,w4,w1,w6,w3],[11,1,2,18,3,12,13,5,4,78,81,32,97,53,56,79,99,87])]
noncomputable def stop_G6x27:=[([w56,w0,w1,w2,w15,w5],[80,90,17,30,9,1,83,6,22,25,82]),([w14,w0,w1,w2,w32,w6,w5],[31,7,17,15,2,88,78,25,84,81,79,89,90,0]),([w29,w0,w4,w1,w2,w7],[78,12,4,18,26,3,1,10,16,7,8,27,14,34,96,136]),([w56,w0,w1,w2,w3,w5,w28],[6,2,9,1,78,12,83,80,90,25,82]),([w56,w59,w0,w1,w2,w3],[80,90,17,9,11,41,1,22,83,25,18,91]),([w36,w0,w4,w1,w2,w3,w5],[13,9,4,2,78,82,80,1,91,86,83,93,0]),([w0,w1,w2,w6,w3,w26,w8],[1,2,3,10,7,8,16,88,81,30,24,5,20,25,11,97,84,79,99,0])]
noncomputable def stop_G6x28:=[([w13,w0,w1,w2,w6,w3,w8],[11,10,1,25,8,7,16,3,78,2,20,6,81,88,96,92,79,0]),([w14,w0,w1,w2,w6,w3,w8],[3,10,2,7,16,8,11,25,78,1,84,20,6,88,99,79,81,0]),([w14,w69,w4,w1,w2,w3,w7],[9,3,4,2,1,78,98,8,16,6,80]),([w31,w0,w1,w2,w6,w3,w8],[10,5,16,8,31,25,7,3,80,1,78,20,97,85]),([w9,w0,w1,w6,w3,w143,w5],[1,23,2,5,14,85,29,81,86,80,113]),([w11,w0,w127,w1,w2,w6,w5],[1,2,23,25,5,45,14,29,28,81,85,11,79,90]),([w0,w25,w1,w2,w6,w3,w8],[1,3,2,4,8,16,7,19,20,6,27,78,125,84,79,0]),([w9,w18,w0,w4,w6,w3,w5],[1,11,19,21,36,49,79,5,13,98,10,32,78,80,90,0]),([w11,w17,w0,w4,w1,w2],[78,24,12,2,13,5,7,14,11,97,3,96,1,16,23,81]),([w18,w19,w0,w1,w2,w6,w3],[2,11,1,7,3,15,21,78,81,82,16,32,4,92,0]),([w10,w69,w0,w4,w1,w2,w3],[16,18,4,10,3,78,19,12,8,13])]
noncomputable def stop_G6x29:=[([w17,w0,w1,w2,w32,w6],[78,24,1,2,3,4,7,97,5,23,96,6,15,14,81,177,0]),([w33,w0,w23,w1,w2,w3],[80,4,17,41,28,5,14,1,9,12,90,78,93,83,94,163]),([w19,w0,w4,w1,w2,w15],[90,7,30,24,1,3,31,14,10,4,107,6,12,8,20,83,0]),([w58,w0,w4,w1,w2,w28],[80,90,7,17,2,12,83,1,6,78]),([w11,w0,w1,w2,w6,w8],[78,2,24,1,5,11,25,7,31,23,3,4,96,16,14,139,0]),([w0,w23,w1,w2,w3,w28],[78,80,12,90,9,82,35,8,92,83,93,91]),([w36,w0,w1,w2,w3,w5],[80,11,25,81,2,1,19,9,88,78,91,8,53,46,0])]
noncomputable def stop_G6x30:=[([w35,w13,w0,w4,w1,w2,w3],[20,11,6,7,1,10,13,4,3,78,8,2,15,82,96,79,0]),([w0,w4,w1,w2,w141,w5],[84,78,83,18,6,90,8,85,89]),([w0,w4,w1,w2,w243,w3,w7],[1,3,4,18,10,13,9,78,8,6,97,95]),([w53,w10,w0,w4,w1,w2,w3],[1,8,11,2,16,3,9,27,12,10,6,39,5,20,79,81,0]),([w0,w4,w1,w2,w15,w5,w28],[30,7,17,1,22,6,80,81,83,12,82]),([w0,w1,w2,w70,w6,w3,w5],[2,21,4,1,19,10,7,85,15,45,86,93,82,87,78,0]),([w75,w10,w0,w4,w1,w2,w3],[1,16,4,3,13,5,8,11,9,10,15,50,7,2,12,79,82,0]),([w179,w0,w4,w48,w1,w2,w3],[1,9,11,13,4,18,16,8,78,3,2,15,12,82,97,0])]
noncomputable def stop_G6x31:=[([w9,w0,w4,w2,w15,w5],[80,5,17,82,30,1,85,6,22,12,9,81,0]),([w42,w0,w1,w2,w3,w5,w28],[1,4,6,2,9,78,12,80,93,83]),([w194,w0,w4,w1,w2,w3],[81,80,4,7,33,20,1,11,87,8,102,78]),([w31,w17,w0,w1,w2,w6,w3],[10,5,31,6,7,25,14,78,80,1,3,15,9,96,172,85]),([w20,w0,w2,w6,w3,w5],[78,80,25,4,15,29,5,1,2,9,7,85,89,93]),([w11,w9,w0,w4,w1,w6,w5],[2,13,23,11,18,12,90,5,86,28,78,49,79,85,0]),([w0,w4,w25,w1,w2,w3,w8],[1,3,4,8,2,16,20,7,19,6,12,27,78,84,79,0]),([w0,w4,w1,w2,w244,w3,w7],[13,3,4,18,1,9,78,82,2,6,87,97]),([w0,w4,w1,w2,w93,w3,w7],[13,3,18,1,4,9,78,11,82,2,87,93,79]),([w0,w4,w89,w1,w2,w3,w8],[1,3,29,20,8,2,44,4,27,47,78,23,12,80,84,87,81]),([w66,w0,w4,w1,w2,w3,w8],[1,28,17,7,16,20,2,3,34,84,4,9,87,78,82,81])]
noncomputable def stop_G6x32:=[([w68,w0,w4,w1,w2,w3],[90,7,11,13,18,10,1,4,8,22,12,3,79,16,101,132,0]),([w13,w0,w4,w1,w2,w16,w3],[6,11,20,1,10,13,4,44,3,82,2,51,15,8,96,78,87,79,0]),([w14,w0,w4,w1,w2,w16,w3],[6,3,4,20,10,2,14,44,84,1,100,58,15,8,78,79,0]),([w20,w0,w4,w1,w2,w3,w8],[2,3,4,16,1,8,7,20,23,15,9,34,78,82,0]),([w38,w0,w4,w1,w2,w3,w8],[1,4,16,7,8,22,3,34,13,11,2,98,15,9,78,93,90])]
noncomputable def stop_G6x33:=[([w65,w0,w1,w6,w3,w5],[78,80,14,11,5,17,1,2,40,34,81,95,85]),([w29,w0,w1,w2,w6,w5],[78,88,14,5,7,29,4,1,2,22,94,89,79,86,0]),([w0,w4,w1,w2,w3,w145],[80,78,8,9,4,13,20,1,29,21,40,48,86,87,83,79,101]),([w20,w0,w4,w2,w3,w5],[78,80,4,9,13,5,2,15,29,1,48,89,87,102,83]),([w0,w4,w1,w92,w2,w3,w7],[1,3,4,7,12,13,10,8,2,16,78,15,5,39,99,79])]
noncomputable def stop_G6x34:=[([w0,w4,w1,w2,w3,w268],[78,80,12,6,5,83,90,35,8,91,94]),([w0,w4,w1,w2,w3,w267],[78,80,12,6,9,82,91,35,8,83]),([w77,w0,w4,w1,w2,w3,w5],[1,14,5,4,2,12,17,80,78,81,83,94]),([w0,w4,w1,w2,w255,w5],[78,80,9,90,2,6,1,35,82,8,91]),([w0,w4,w1,w2,w95,w5],[84,78,83,21,6,5,90,8,100,89]),([w10,w0,w1,w6,w3,w5],[78,10,3,9,7,1,26,5,17,4,89,12,82,85]),([w9,w0,w4,w1,w6,w3,w8],[1,3,18,4,2,27,20,13,5,78,96,10,8,79,106,84,81,0]),([w0,w4,w25,w2,w3,w5],[84,78,6,3,1,5,2,4,81,82,8,102,95,89]),([w175,w0,w4,w1,w2,w3,w5],[1,18,6,4,12,78,17,88,84,91,85]),([w0,w4,w128,w2,w3,w5],[84,78,12,83,6,5,90,8,85,102]),([w117,w0,w4,w2,w3,w5],[78,79,1,9,17,83,5,6,2,32,85])]
noncomputable def stop_G6x35:=[([w0,w4,w1,w2,w263,w5],[93,1,15,30,7,11,19,5,24,14,9,17,28,100,22,27,170]),([w0,w4,w1,w2,w259,w5],[80,90,30,17,1,12,83,5,6,22,25,94]),([w110,w0,w4,w1,w2,w3,w5],[1,14,4,19,5,13,22,80,2,78,82,86,83,94,89,0]),([w9,w0,w1,w6,w3,w5,w7],[2,3,1,29,12,28,5,90,79,59,4,87,78,89]),([w39,w4,w1,w2,w3,w5],[78,80,83,35,22,19,2,5,8,87,94,89])]
noncomputable def stop_G6x36:=[([w42,w0,w1,w2,w15,w5],[80,90,17,30,9,1,85,6,22,7,82]),([w0,w218,w1,w2,w3,w5],[78,90,94,5,83,102,43,1,8,93,91,89]),([w10,w13,w0,w4,w1,w2,w3],[8,11,12,9,1,10,13,3,16,81,6,2,51,78,97,79,83,0]),([w10,w14,w0,w4,w1,w2,w3],[8,3,9,16,11,61,2,10,84,83,6,1,58,12,78,79,81,0]),([w0,w216,w1,w2,w3,w5],[78,80,83,22,5,2,35,102,103,89,93,94]),([w17,w9,w0,w1,w6,w3],[1,26,11,25,5,6,3,15,114,14,81,80,97,87,8,32,78,84,99,85,0]),([w11,w0,w4,w127,w1,w2,w5],[1,7,14,2,23,48,5,28,90,11,13,18,16,38,85,79,78,86]),([w44,w10,w0,w4,w1,w2,w3],[1,8,3,4,33,9,27,12,21,78,79,16,87,0])]
noncomputable def stop_D6:=(BN (BN (BN (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BN (BN (BL stop_G6x2) (BL stop_G6x3)) (BL stop_G6x4))) (BN (BN (BL stop_G6x5) (BN (BL stop_G6x6) (BL stop_G6x7))) (BN (BL stop_G6x8) (BL stop_G6x9)))) (BN (BN (BN (BL stop_G6x10) (BL stop_G6x11)) (BN (BL stop_G6x12) (BL stop_G6x13))) (BN (BN (BL stop_G6x14) (BL stop_G6x15)) (BN (BL stop_G6x16) (BN (BL stop_G6x17) (BL stop_G6x18)))))) (BN (BN (BN (BN (BL stop_G6x19) (BL stop_G6x20)) (BN (BN (BL stop_G6x21) (BL stop_G6x22)) (BL stop_G6x23))) (BN (BN (BL stop_G6x24) (BL stop_G6x25)) (BL stop_G6x26))) (BN (BN (BN (BL stop_G6x27) (BL stop_G6x28)) (BL stop_G6x29)) (BN (BN (BL stop_G6x30) (BN (BL stop_G6x31) (BL stop_G6x32))) (BN (BN (BL stop_G6x33) (BL stop_G6x34)) (BN (BL stop_G6x35) (BL stop_G6x36)))))))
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
set_option maxHeartbeats 0 in theorem stop_C6x11 : K true stop_T stop_t 5 stop_D5 stop_G6x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x12 : K true stop_T stop_t 5 stop_D5 stop_G6x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x13 : K true stop_T stop_t 5 stop_D5 stop_G6x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x14 : K true stop_T stop_t 5 stop_D5 stop_G6x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x15 : K true stop_T stop_t 5 stop_D5 stop_G6x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x16 : K true stop_T stop_t 5 stop_D5 stop_G6x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x17 : K true stop_T stop_t 5 stop_D5 stop_G6x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x18 : K true stop_T stop_t 5 stop_D5 stop_G6x18 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x19 : K true stop_T stop_t 5 stop_D5 stop_G6x19 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x20 : K true stop_T stop_t 5 stop_D5 stop_G6x20 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x21 : K true stop_T stop_t 5 stop_D5 stop_G6x21 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x22 : K true stop_T stop_t 5 stop_D5 stop_G6x22 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x23 : K true stop_T stop_t 5 stop_D5 stop_G6x23 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x24 : K true stop_T stop_t 5 stop_D5 stop_G6x24 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x25 : K true stop_T stop_t 5 stop_D5 stop_G6x25 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x26 : K true stop_T stop_t 5 stop_D5 stop_G6x26 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x27 : K true stop_T stop_t 5 stop_D5 stop_G6x27 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x28 : K true stop_T stop_t 5 stop_D5 stop_G6x28 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x29 : K true stop_T stop_t 5 stop_D5 stop_G6x29 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x30 : K true stop_T stop_t 5 stop_D5 stop_G6x30 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x31 : K true stop_T stop_t 5 stop_D5 stop_G6x31 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x32 : K true stop_T stop_t 5 stop_D5 stop_G6x32 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x33 : K true stop_T stop_t 5 stop_D5 stop_G6x33 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x34 : K true stop_T stop_t 5 stop_D5 stop_G6x34 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x35 : K true stop_T stop_t 5 stop_D5 stop_G6x35 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x36 : K true stop_T stop_t 5 stop_D5 stop_G6x36 = true := rfl
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x0) (LL stop_B stop_W stop_I5 stop_C6x1)) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x2) (LL stop_B stop_W stop_I5 stop_C6x3)) (LL stop_B stop_W stop_I5 stop_C6x4))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x5) (LN (LL stop_B stop_W stop_I5 stop_C6x6) (LL stop_B stop_W stop_I5 stop_C6x7))) (LN (LL stop_B stop_W stop_I5 stop_C6x8) (LL stop_B stop_W stop_I5 stop_C6x9)))) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x10) (LL stop_B stop_W stop_I5 stop_C6x11)) (LN (LL stop_B stop_W stop_I5 stop_C6x12) (LL stop_B stop_W stop_I5 stop_C6x13))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x14) (LL stop_B stop_W stop_I5 stop_C6x15)) (LN (LL stop_B stop_W stop_I5 stop_C6x16) (LN (LL stop_B stop_W stop_I5 stop_C6x17) (LL stop_B stop_W stop_I5 stop_C6x18)))))) (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x19) (LL stop_B stop_W stop_I5 stop_C6x20)) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x21) (LL stop_B stop_W stop_I5 stop_C6x22)) (LL stop_B stop_W stop_I5 stop_C6x23))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x24) (LL stop_B stop_W stop_I5 stop_C6x25)) (LL stop_B stop_W stop_I5 stop_C6x26))) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x27) (LL stop_B stop_W stop_I5 stop_C6x28)) (LL stop_B stop_W stop_I5 stop_C6x29)) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x30) (LN (LL stop_B stop_W stop_I5 stop_C6x31) (LL stop_B stop_W stop_I5 stop_C6x32))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x33) (LL stop_B stop_W stop_I5 stop_C6x34)) (LN (LL stop_B stop_W stop_I5 stop_C6x35) (LL stop_B stop_W stop_I5 stop_C6x36)))))))
noncomputable def stop_G7x0:=[([w0,w4,w1,w236,w2,w3,w5],[80,89,12,17,19,28,41,33,9,14,83,5,22,86]),([w0,w4,w1,w2,w138,w3,w5],[80,78,4,13,19,9,2,18,15,29,10,1,21,48,86,101,93,82,83,89,0]),([w9,w0,w4,w1,w2,w3,w5,w51],[1,17,2,5,12,85,6,56,36,90,86,9,22,78,87,91,79,0]),([w0,w4,w1,w2,w3,w41,w12],[80,78,14,4,1,22,38,17,11,79,13,21,40,39,81,34,91,95,85,0]),([w35,w0,w4,w1,w2,w3,w12],[78,87,1,18,4,20,3,6,26,14,10,38,17,15,62,81,79,85,102,89,0]),([w0,w4,w1,w2,w3,w12,w148],[80,78,14,11,38,20,1,17,13,5,40,39,9,81,34,79,87,85,0]),([w0,w4,w1,w2,w3,w12,w149],[88,78,6,1,13,18,20,47,27,34,4,15,17,44,12,32,93,79,87,86,0]),([w0,w4,w1,w2,w3,w12,w51],[88,78,18,1,6,22,17,47,27,34,52,103,85,15,42,91,93,79,95,0])]
noncomputable def stop_G7x1:=[([w34,w14,w4,w1,w2,w3,w5],[84,83,4,37,6,79,12,17,19,1,38,28,58,95,101,0]),([w0,w4,w1,w2,w134,w3,w5],[84,23,13,4,5,6,9,10,173,2,81,3,17,78,1,44,32,79,91,0]),([w11,w0,w4,w1,w2,w6,w5],[78,2,24,19,1,5,86,7,13,89,82,79,113,0]),([w69,w0,w4,w1,w2,w3,w7],[78,12,18,4,169,10,1,3,9,8,16,13,127,6,98,80,92,0]),([w71,w0,w4,w1,w2,w3,w7],[78,18,9,4,13,12,3,148,10,1,2,54,6,98,80,92,99,0]),([w24,w0,w4,w1,w2,w3,w12],[84,96,2,15,1,23,44,20,4,17,40,85,45,10,9,78,79,87,88,120]),([w0,w4,w1,w2,w3,w12,w8],[78,96,13,10,3,4,1,18,20,44,2,89,128,87,93,79,99,0])]
noncomputable def stop_G7x2:=[([w42,w13,w0,w1,w2,w3,w5],[80,4,17,92,9,22,81,6,88,7,1,109,79,86,0]),([w42,w14,w0,w1,w2,w3,w5],[84,88,9,92,22,79,6,17,12,11,28,7,94,82]),([w154,w0,w4,w1,w2,w3,w5],[89,90,13,4,3,15,17,2,78,1,5,10,79]),([w73,w0,w4,w1,w2,w3,w5],[78,3,18,37,17,2,1,22,4,89,10,29,26,19,62,96,141]),([w44,w42,w0,w1,w2,w3,w5],[81,15,3,33,4,9,2,82,84,21,78,8,1,50,20,32,87,79]),([w72,w0,w4,w1,w2,w3,w7],[78,90,4,9,13,3,1,10,18,8,16,6,5,50,92,99,86,79,93,0]),([w10,w0,w4,w1,w2,w3],[97,10,13,5,11,1,8,99,27,4,3,121,16,2,12,7,9,109,79,0]),([w38,w0,w4,w1,w2,w3,w5],[80,129,13,7,11,22,26,17,18,15,4,28,1,50,91,78])]
noncomputable def stop_G7x3:=[([w33,w45,w0,w4,w1,w2,w3],[80,4,97,18,7,13,6,145,27,9,12,16,14,94,11,92,78]),([w46,w0,w1,w2,w6,w3,w5],[78,93,2,23,86,1,3,10,5,14,67,4,8,95,79,89,0]),([w107,w0,w1,w2,w6,w3,w5],[81,78,2,23,3,1,4,10,5,14,21,67,8,79,86,82,89,0]),([w155,w0,w4,w1,w2,w3,w5],[78,81,9,1,4,15,5,2,3,8,19,22,79,84]),([w156,w0,w4,w1,w2,w3,w5],[78,81,12,33,3,14,10,2,9,15,8,24,83,90]),([w104,w0,w4,w1,w2,w3,w5],[85,123,2,13,7,15,10,83,22,17,27,23,21,78]),([w157,w0,w4,w1,w2,w3,w5],[78,81,12,14,18,1,4,26,10,6,22,8,19,83]),([w0,w4,w89,w1,w2,w3,w5],[84,29,47,42,12,2,6,1,4,82,81,87,45,39,78,91,95]),([w66,w0,w4,w1,w2,w3,w5],[80,4,17,7,1,26,22,28,14,10,34,142,87,13,50,48,78,95,91,83,0]),([w105,w0,w4,w1,w2,w3,w5],[83,87,17,5,22,2,96,34,1,15,25,42,21,12,85,81,78,79]),([w0,w4,w48,w1,w2,w3],[97,10,13,18,3,7,4,1,99,27,78,16,8,2,12,101,91,79,0]),([w0,w4,w234,w1,w2,w3,w5],[84,29,47,7,2,4,1,6,42,5,82,81,39,78,91,86]),([w182,w0,w4,w1,w2,w3,w5],[80,134,41,52,22,17,27,7,129,14,1,18,78,79])]
noncomputable def stop_G7x4:=[([w9,w0,w4,w1,w6,w3,w5],[98,3,23,2,13,18,12,22,90,5,28,78,92,95,53,36,114,0]),([w0,w4,w1,w2,w3,w8],[96,10,13,37,3,27,99,78,16,8,2,20,23,11,101,6,9,0]),([w45,w0,w4,w1,w2,w3,w12],[78,80,4,18,20,19,13,96,54,14,16,6,9,11,94,92]),([w59,w13,w0,w4,w1,w2,w3],[80,82,7,11,83,105,8,20,81,33,35,51,133,89,0]),([w64,w0,w4,w1,w2,w3,w5],[81,88,5,22,2,17,6,4,1,79,90,56,83,85,0]),([w104,w0,w4,w1,w2,w3,w5,w41],[6,9,1,12,2,17,11,40,78,21,14,39,10,81,80,91]),([w35,w0,w4,w1,w2,w3],[96,10,13,37,18,4,3,1,106,78,14,2,15,8,20,100,101,82,79,0]),([w101,w0,w4,w1,w2,w3,w12],[81,78,3,33,15,4,1,20,8,5,21,50,12,87,79,82,0]),([w24,w33,w0,w4,w1,w2,w3],[84,97,2,15,12,7,23,120,85,8,20,93,79]),([w0,w4,w232,w1,w2,w3,w5],[84,90,26,29,48,34,6,1,21,22,25,24,153,28,83,86,95,78]),([w124,w0,w4,w1,w2,w3,w12],[78,80,17,38,20,88,87,1,43,5,12,101]),([w100,w0,w4,w1,w2,w3,w12],[78,80,14,68,11,20,17,2,88,1,66,5,4,12,87,101,0])]
noncomputable def stop_G7x5:=[([w13,w0,w4,w1,w2,w3,w7],[90,7,3,4,13,10,1,92,9,8,2,6,80,99,86,78,105,0]),([w0,w4,w1,w2,w60,w3,w5],[84,88,5,22,6,19,1,79,17,4,61,28,98,94,100,0]),([w14,w0,w4,w1,w2,w3,w7],[98,3,7,12,8,16,4,10,2,116,79,6,92,82,99,100,78,110,0]),([w50,w0,w4,w1,w2,w3,w7],[78,12,18,4,2,9,17,10,3,92,89,41,63,26,80,91,98,103,83,0]),([w0,w1,w2,w6,w3,w26,w5],[81,88,7,2,1,6,17,79,45,19,86,25,85,95,93,0]),([w34,w0,w4,w1,w2,w3,w5,w7],[5,11,1,12,21,4,78,54,17,10,63,130,3,84,92,80,87])]
noncomputable def stop_G7x6:=[([w56,w13,w0,w1,w2,w3,w5],[80,90,9,17,83,92,6,22,25,2,126,93,86,132,0]),([w0,w4,w1,w2,w94,w3,w5],[80,4,13,5,14,7,17,28,1,42,90,83,94,93,160,78,91,102,0]),([w13,w0,w1,w2,w6,w3,w5],[80,81,7,17,25,6,88,1,122,45,19,92,78,104,79,93,86,0]),([w14,w0,w1,w2,w6,w3,w5],[84,88,7,6,19,79,17,25,45,92,58,94,78,93,95,89,0]),([w31,w0,w1,w2,w6,w3,w5],[80,171,25,6,19,85,5,17,21,45,86,94,78,0]),([w50,w0,w1,w2,w6,w3,w5],[89,80,14,25,88,17,5,78,2,66,7,92,87]),([w10,w0,w4,w1,w2,w3,w5,w7],[1,5,11,2,4,17,10,78,9,18,109,13,3,95,97])]
noncomputable def stop_G7x7:=[([w11,w0,w1,w2,w6,w5],[2,1,24,31,5,78,25,11,88,14,29,45,113,86,23,28,89,94,79,0]),([w0,w4,w2,w22,w3,w26,w5],[81,88,7,2,108,13,79,6,17,42,1,48,5,85,93,90,95]),([w13,w0,w4,w1,w2,w3,w5,w28],[9,17,12,41,78,105,6,80,83,2,82,81,0]),([w9,w19,w0,w4,w1,w2,w3],[98,3,2,15,1,117,90,6,106,9,8,20,32,35,5,4,79,0]),([w0,w4,w1,w2,w22,w3,w7],[108,13,27,37,1,5,3,4,16,9,8,99,2,18,98,11,79,6,78,115,0]),([w13,w0,w4,w2,w22,w3,w5],[80,81,1,5,11,7,17,36,6,42,41,4,21,82,88,79,95,0]),([w14,w0,w4,w2,w22,w3,w5],[84,88,9,6,37,19,79,17,5,11,42,28,95,94,98,93,101,0])]
noncomputable def stop_G7x8:=[([w0,w4,w1,w2,w3,w15,w5],[90,83,17,7,85,15,40,1,41,10,22,119,100]),([w9,w13,w0,w4,w2,w3,w5],[80,4,17,5,82,1,88,41,36,6,22,12,9,101,81,79,95,0]),([w9,w14,w0,w4,w2,w3,w5],[84,88,12,22,6,19,79,17,11,98,21,9,28,94,101,82,0]),([w0,w4,w1,w2,w3,w256,w5],[89,85,2,6,22,21,19,9,17,83,80,103,82]),([w50,w42,w0,w1,w2,w3,w5],[80,14,11,5,9,92,12,88,22,17,19,78,87]),([w9,w0,w1,w6,w3,w5],[1,26,23,6,3,84,25,5,80,28,27,14,17,15,36,86,78,81,95,114,0]),([w9,w0,w4,w2,w3,w26,w5],[81,88,12,2,22,17,6,79,90,1,9,21,85,82,103,0])]
noncomputable def stop_G7x9:=[([w169,w0,w4,w1,w2,w3,w5],[80,90,11,17,12,22,5,1,41,6,83,21,9,25,86,91,79,78,94,0]),([w0,w4,w1,w2,w3,w5,w271],[78,84,12,15,10,3,2,33,9,31,83,26,8,21,98,86]),([w158,w0,w4,w1,w2,w3,w5],[80,111,5,4,21,17,26,54,37,31,6,38,9,85,81,78,84,91]),([w0,w4,w1,w2,w3,w5,w269],[78,84,12,6,3,10,1,26,18,22,14,17,83,31,86]),([w31,w0,w4,w1,w2,w62,w5],[80,17,5,83,103,21,19,38,12,6,86,89,78]),([w202,w0,w4,w1,w2,w3,w5],[84,83,5,22,6,19,17,98,12,79,25,94,11,28,82]),([w205,w0,w4,w1,w2,w3,w5],[80,155,5,55,14,37,17,83,38,103,30,12,85,78,95,91,81])]
noncomputable def stop_G7x10:=[([w13,w0,w4,w1,w2,w15,w5],[80,90,7,17,83,41,1,6,22,30,24,51,101,86,107,0]),([w153,w0,w4,w1,w2,w3,w5],[78,81,9,2,83,8,82,80,33,35,1,6,86,89,133,0]),([w74,w0,w4,w1,w2,w3,w5],[84,83,7,5,6,19,42,17,79,11,21,1,28,98,94,93,0]),([w160,w0,w4,w1,w2,w3,w5],[83,79,17,31,22,7,116,40,6,5,33,2,10,3,81,78,84,91,85]),([w14,w19,w0,w4,w1,w2,w3],[98,3,7,14,2,10,116,110,6,12,79,8,20,4,92,82,87,83,0]),([w73,w0,w1,w2,w6,w3,w5],[78,3,10,25,2,1,5,17,4,89,29,7,26,22,19,62,141,91,99,0]),([w11,w0,w4,w1,w2,w5],[86,5,13,31,113,2,28,83,7,24,14,89,29,38,23,78,12,100,79,91,0]),([w82,w0,w4,w1,w2,w3,w5],[84,83,9,5,4,6,17,80,7,42,81,98,78,91,79,102,94,0]),([w204,w0,w4,w1,w2,w3,w5],[80,90,14,7,55,17,124,83,22,79,78,91,103]),([w206,w0,w4,w1,w2,w3,w5],[84,78,83,9,6,80,98,8,11,82])]
noncomputable def stop_G7x11:=[([w31,w34,w4,w1,w2,w3,w5],[80,111,5,17,21,38,54,26,85,31,6,12,63,92,95,118]),([w44,w0,w1,w2,w6,w3,w5],[78,81,3,33,7,15,2,4,1,21,36,50,14,8,19,87,79,82]),([w0,w4,w1,w2,w3,w5,w270],[78,80,4,12,14,5,1,2,17,40,22,81,34,83]),([w0,w4,w1,w2,w3,w5,w144],[78,12,123,10,26,1,4,6,9,17,36,47,23,120,85,0]),([w0,w4,w1,w2,w3,w257,w5],[90,83,17,21,7,85,15,2,1,10,20,78])]
noncomputable def stop_G7x12:=[([w0,w4,w47,w1,w2,w3,w5,w7],[13,3,7,4,2,18,9,78,1,140,82,92,79]),([w0,w4,w1,w2,w26,w62,w5],[81,83,1,48,86,2,17,4,38,79,6,12,24,95]),([w24,w0,w4,w1,w2,w3,w5,w144],[2,15,9,12,23,17,40,85,10,6,21,47,84,7,64,22,86,83,91]),([w0,w4,w1,w2,w3,w28],[13,14,39,7,12,80,4,43,10,78,17,81,1,69,82,83,32,91,86,0]),([w19,w13,w0,w4,w1,w2,w3],[90,7,3,92,10,13,105,4,6,1,80,8,20,2,83,87,86,0]),([w0,w1,w2,w6,w3,w5,w7],[78,1,18,4,2,3,17,7,10,29,86,99,91,89,93,79,0])]
noncomputable def stop_G7x13:=[([w0,w1,w2,w6,w3,w143,w5],[88,78,19,1,21,2,7,14,5,29,86,4,11,85,93,79,89,113,0]),([w0,w4,w1,w2,w16,w3],[96,10,13,5,3,4,1,106,146,6,2,87,15,8,44,20,100,82,79,91,0]),([w13,w0,w4,w1,w2,w6,w3,w5],[4,19,7,13,80,78,82,92,1,79,86,89,94,81,83,105,0]),([w14,w0,w4,w1,w2,w6,w3,w5],[19,7,98,79,78,94,37,84,82,116,83,110,89,0]),([w17,w0,w1,w2,w6,w3],[1,26,5,3,21,78,106,6,10,14,104,25,97,15,11,8,32,7,94,92,93,79,99,85,86,0]),([w17,w0,w4,w1,w2,w6,w3],[78,21,1,26,97,4,3,18,13,7,19,96,32,106,99,79,0]),([w0,w4,w1,w2,w3,w266,w5],[81,83,7,5,1,17,6,42,108,2,85,21,79,90,93]),([w0,w4,w1,w2,w3,w261,w5],[90,83,17,5,79,1,2,6,22,12,85,25,82])]
noncomputable def stop_G7x14:=[([w184,w0,w4,w1,w2,w3,w5],[78,93,9,1,119,10,4,6,2,18,35,57,8,22,100,126,91,0]),([w177,w0,w4,w1,w2,w3,w5],[78,79,4,31,22,13,116,9,1,100,14,16,6,92]),([w71,w0,w4,w1,w2,w3,w5],[78,18,9,4,13,148,3,94,1,14,8,6,22,19,23,92,100,79,93]),([w201,w0,w4,w1,w2,w3,w5],[78,90,94,5,6,83,126,16,79,91,92,89,0]),([w0,w1,w49,w2,w6,w3,w5],[80,78,4,1,2,19,86,10,5,29,60,15,95,93,89,0]),([w195,w0,w4,w1,w2,w3,w5],[84,78,83,9,6,5,94,8,92,82,89]),([w69,w0,w4,w1,w2,w3,w5],[78,80,9,83,6,5,1,92,13,35,8,91,94,89]),([w0,w4,w221,w1,w2,w3,w5],[78,90,18,13,4,80,7,1,16,15,79,98,93]),([w0,w1,w2,w6,w138,w3,w5],[80,78,10,25,19,1,5,15,29,2,4,60,21,9,7,86,122,93,85,89,0]),([w0,w4,w1,w2,w22,w3,w5,w51],[1,6,5,7,85,48,2,81,17,36,86,42,78,90,91,79,87])]
noncomputable def stop_G7x15:=[([w46,w0,w4,w1,w2,w61,w5],[90,78,2,9,23,84,6,86,29,1,8]),([w44,w0,w4,w1,w2,w3,w7],[78,90,33,3,4,9,1,8,21,36,50,92,91,79,99,0]),([w0,w4,w1,w2,w3,w26,w5,w12],[1,6,22,38,79,17,81,88,2,24,5,85,131,103,93]),([w72,w0,w4,w1,w2,w3,w5],[78,81,9,2,3,4,6,1,21,15,18,23,8,82,101,86,84,89,0]),([w0,w1,w2,w6,w3,w8],[1,10,3,26,78,19,25,16,8,99,21,31,23,27,96,11,5,7,104,0]),([w0,w4,w1,w2,w6,w3,w8],[78,96,13,10,4,3,18,27,2,1,7,21,23,8,97,92,106,99,0]),([w38,w0,w4,w1,w2,w3,w7],[129,13,12,7,4,1,3,18,16,8,22,2,98,11,80,78,112,15,50,150,0]),([w19,w0,w4,w1,w2,w22,w3],[108,13,26,37,5,3,115,6,106,11,15,98,14,80,84,8,44,32,1,0]),([w187,w0,w4,w1,w2,w3,w5],[78,81,9,1,4,23,18,3,6,2,8,10,79,84])]
noncomputable def stop_G7x16:=[([w107,w0,w4,w1,w2,w3,w5],[84,78,23,2,18,4,1,6,7,81,3,21,9,8,82,79,86,0]),([w9,w0,w4,w1,w2,w3,w7],[98,3,2,16,1,4,8,22,12,5,99,90,18,9,6,79,78,117,0]),([w112,w0,w4,w1,w2,w3,w5],[80,90,4,13,18,10,29,15,12,78,98,20,32,102,93,0]),([w0,w4,w1,w2,w3,w62,w5,w41],[1,14,2,4,12,17,38,80,81,21,40,52,87,90,78,91,83]),([w0,w4,w87,w1,w2,w3,w5],[78,90,4,13,21,3,2,5,1,89,15,93,79,91,0])]
noncomputable def stop_G7x17:=[([w13,w0,w4,w1,w2,w3,w5,w12],[6,4,42,1,80,17,22,78,41,105,96,81,88,79,87,101,0]),([w14,w0,w4,w1,w2,w3,w5,w12],[6,11,22,38,17,79,84,88,78,94,110,93]),([w31,w0,w4,w1,w2,w3,w5,w12],[17,5,10,22,6,38,26,78,118,80,103,85,81]),([w0,w1,w2,w32,w6,w5],[1,10,19,86,2,78,25,6,3,17,174,24,28,31,15,23,81,5,45,14,89,113,0]),([w0,w23,w1,w2,w3,w5],[126,3,19,9,22,4,13,90,5,14,17,78,1,83,23,33,80,41,32,92,94,161,0]),([w0,w4,w23,w1,w2,w3,w5],[90,78,4,13,10,3,19,1,5,92,9,100,91,89,0]),([w0,w4,w222,w1,w2,w3,w5],[78,84,12,19,13,26,5,14,9,3,92,83,8,86,0]),([w0,w4,w86,w1,w2,w3,w5],[78,12,13,21,26,52,3,14,5,9,92,89,83,54,79,82,86,0])]
noncomputable def stop_G7x18:=[([w58,w13,w0,w4,w1,w2,w5],[80,90,7,17,83,41,1,6,22,124,2,5,51,86,162,0]),([w0,w4,w1,w2,w3,w262,w5],[84,15,83,7,19,40,22,2,17,10,98,85,64,11,28,86,101,100,91,78]),([w122,w0,w1,w2,w6,w3,w5],[78,80,25,31,88,6,5,1,2,35,7,16,92,104,0]),([w106,w0,w1,w2,w6,w3,w5],[78,80,31,21,88,13,5,4,6,2,92,1,74,16,86,89,0]),([w0,w4,w1,w2,w132,w3,w5],[80,89,14,2,1,9,17,88,5,19,4,100,101,91,0]),([w18,w0,w4,w1,w2,w3,w5],[80,4,1,7,19,26,15,29,21,149,27,78,13,67,53,40,48,44,95,91,83,86,89,0]),([w9,w0,w4,w1,w2,w3,w5,w7],[2,3,4,1,17,18,22,36,12,82,28,78,9,13,5,117,53,92,87,79,0])]
noncomputable def stop_G7x19:=[([w45,w0,w1,w2,w6,w3,w5],[78,80,4,92,6,5,7,13,86,54,71,16,19,94]),([w0,w4,w1,w2,w3,w260,w5],[84,111,5,37,6,83,21,17,38,19,1,85,78,100,91]),([w14,w13,w4,w1,w2,w3,w5],[83,93,9,17,1,82,33,11,2,79,41,6,22,28,101,30,7]),([w31,w13,w4,w1,w2,w3,w5],[90,80,7,17,26,83,1,41,6,22,51,119,101,118,0]),([w0,w4,w1,w49,w2,w3,w12],[80,78,4,27,13,20,1,10,15,29,5,60,18,81,38,11,85,89]),([w0,w4,w47,w1,w2,w3,w5],[84,3,29,7,2,82,81,1,6,18,78,39,4,20,32,91,102]),([w24,w0,w4,w2,w22,w3,w5],[81,2,23,7,15,4,17,88,42,5,1,108,21,36,10,40,93,95,79,85,82]),([w0,w4,w1,w2,w93,w3,w5],[84,3,15,13,5,7,21,81,2,17,1,4,115,9,82,32,78,79,0])]
noncomputable def stop_G7x20:=[([w46,w0,w4,w1,w2,w3,w12],[78,93,2,23,44,96,6,3,14,20,1,8,4,79,84,89,0]),([w0,w4,w1,w2,w245,w3,w5],[88,5,108,1,15,84,7,23,17,4,42,85,40,78,82,91]),([w34,w0,w4,w1,w2,w3,w7],[111,10,37,54,4,18,3,12,92,8,21,16,99,11,84,1,100,6,82,78,79,130,0]),([w24,w0,w1,w2,w6,w3,w5],[88,2,15,23,7,84,25,40,17,86,10,45,85,78,79,87,0]),([w0,w4,w21,w1,w2,w3,w5],[84,3,7,23,82,33,81,6,21,17,78,1,2,60,4,20,32,91,95,102,89,0]),([w10,w0,w4,w1,w2,w3,w7],[97,10,13,18,1,11,4,99,3,8,78,16,2,12,109,9,82,121,0]),([w38,w0,w4,w1,w2,w3,w5,w7],[1,9,11,22,17,2,4,18,78,13,3,150,82])]
noncomputable def stop_G7x21:=[([w31,w24,w0,w4,w1,w2,w5],[84,80,9,15,17,22,103,23,83,86,7,78,89]),([w19,w0,w1,w2,w6,w3],[86,10,104,2,1,21,106,14,25,3,15,78,11,5,8,32,94,92,93,79,99,0]),([w13,w0,w4,w1,w2,w3,w12],[80,4,17,44,81,20,1,11,6,13,78,96,51,45,9,92,79,87,94,105,0]),([w14,w0,w4,w1,w2,w3,w12],[84,88,20,6,79,4,17,44,11,58,75,45,9,78,94,92,93,110,0]),([w31,w0,w4,w1,w2,w3,w12],[80,96,10,5,17,38,20,26,85,6,103,9,78,87,128,118]),([w0,w4,w233,w1,w2,w3,w5],[84,89,2,42,80,1,6,4,81,82,8,32,100]),([w50,w0,w4,w1,w2,w3,w12],[78,80,14,5,11,38,22,17,88,101,19,91,95,0])]
noncomputable def stop_G7x22:=[([w0,w4,w231,w1,w2,w3,w5],[84,90,37,80,14,17,22,28,11,21,58,101,95,100]),([w0,w4,w1,w2,w3,w5,w99],[78,80,4,12,17,10,13,1,9,15,2,29,6,5,18,89,86,83,82]),([w0,w4,w1,w2,w3,w5,w8],[78,96,13,4,18,3,7,2,22,1,104,17,87,9,19,101,82,79,97,0]),([w42,w0,w1,w2,w3,w5,w41],[80,4,14,13,26,9,17,12,28,21,34,65,22,137,81,39,87,78,85]),([w0,w4,w1,w2,w3,w5,w148],[80,78,14,4,1,9,2,17,5,13,11,40,48,12,81,34,87,83]),([w0,w4,w1,w2,w3,w5,w278],[78,85,1,6,56,79,17,2,9,24,27,5,32,11,83,81]),([w0,w4,w1,w2,w3,w5,w149],[78,85,13,6,18,12,2,42,17,15,28,47,81,34,9,32,79,87,0])]
noncomputable def stop_G7x23:=[([w24,w0,w4,w1,w2,w3,w5,w41],[15,9,1,14,12,4,28,79,82,80,21,7,17,22,78,129,91,84]),([w24,w0,w4,w1,w2,w3,w5,w12],[2,15,42,17,4,1,40,10,85,22,5,45,64,120,78,84,81,79,87,83]),([w31,w33,w0,w4,w1,w2,w3],[80,97,5,17,12,7,118,85,19,20,103,94,89]),([w0,w4,w1,w2,w3,w26,w12],[81,88,38,20,17,96,79,13,1,6,9,85,131,93])]
noncomputable def stop_G7x24:=[([w33,w0,w4,w1,w49,w2,w3],[80,89,12,27,4,13,1,9,15,29,10,60,18,5,81,92,78,86,85]),([w18,w0,w1,w2,w6,w3,w5],[80,4,1,26,19,7,15,29,21,27,78,67,40,9,25,45,93,86,104,95,85,89,149,0]),([w0,w4,w1,w2,w3,w7,w99],[78,12,4,1,26,123,9,3,34,13,10,5,15,39,18,82,147,99,0]),([w0,w4,w1,w2,w3,w7,w8],[78,96,13,10,18,4,1,3,99,2,22,7,9,92,104,82,0]),([w13,w0,w23,w1,w2,w3,w5],[80,90,9,11,17,41,1,6,83,33,78,51,20,102,89,0]),([w9,w0,w4,w1,w22,w3,w5],[84,80,14,17,28,81,79,11,82,95]),([w0,w4,w1,w2,w3,w7,w41],[78,12,4,1,123,26,9,3,34,13,21,36,17,91,39,82,99,0]),([w0,w4,w1,w2,w3,w7,w12],[78,96,13,10,1,18,4,3,99,2,22,42,91,93,79,82,0]),([w0,w4,w1,w2,w3,w5,w273],[78,12,3,10,6,1,29,26,9,5,89,4,35,82,137])]
noncomputable def stop_G7x25:=[([w34,w19,w0,w4,w1,w2,w3],[111,10,37,21,4,130,14,15,106,92,11,3,83,98,5,8,1,84,79,0]),([w0,w1,w2,w6,w3,w5,w41],[78,80,14,4,25,1,2,17,21,7,36,40,39,9,81,34,87,95,85,0]),([w0,w1,w2,w6,w3,w5,w51],[88,78,5,6,1,7,2,15,34,25,86,17,81,85,79,87,0]),([w11,w0,w1,w2,w6,w3,w5],[88,5,1,2,23,7,21,14,29,86,25,45,81,85,78,104,79,0]),([w0,w1,w2,w6,w3,w5,w8],[78,1,3,10,25,26,5,17,4,29,104,7,99,22,19,86,122,93,79,85,0]),([w46,w0,w1,w49,w2,w3,w5],[78,80,4,2,1,9,82,29,15,86]),([w33,w46,w0,w4,w1,w2,w3],[89,81,23,9,2,3,4,6,1,8,32,18,14,10,5,97,78,79,0])]
noncomputable def stop_G7x26:=[([w0,w4,w1,w2,w61,w5],[86,7,1,2,23,84,5,29,24,4,83,6,19,78,35,89,9,20,100,82,85,0]),([w0,w4,w1,w2,w22,w3,w5,w7],[1,3,5,9,13,4,17,42,28,2,18,36,78,115,7,77,82,102,87,93,79]),([w79,w0,w4,w1,w2,w3,w5],[78,9,1,52,23,21,26,3,6,12,5,137,10,35,89,79,83,86,82,0]),([w35,w0,w4,w1,w2,w3,w5],[78,18,4,1,22,37,26,87,6,3,14,10,17,86,15,62,79,82,83,95,0]),([w13,w0,w4,w1,w2,w3,w28],[80,82,7,11,17,12,83,41,6,105,2,51,78,81,0]),([w166,w0,w4,w1,w2,w3,w5],[81,83,9,5,15,1,23,17,40,7,42,108,84,78,79,91,85]),([w159,w0,w4,w1,w2,w3,w5],[84,90,15,2,23,12,85,5,22,17,21,9,25,40,83,79,78,91]),([w181,w0,w4,w1,w2,w3,w5],[81,80,4,14,7,12,27,1,2,17,135,42,52,78,83,91])]
noncomputable def stop_G7x27:=[([w0,w4,w1,w91,w2,w3,w5],[80,4,1,6,7,19,12,28,17,84,14,42,79,83,78,86,91,0]),([w18,w0,w4,w1,w2,w6,w3,w5],[1,11,19,2,21,7,80,4,78,135,13,82,89,0]),([w0,w4,w47,w1,w2,w3,w7],[98,3,7,13,18,4,1,16,8,9,90,2,125,6,39,78,147,140,0]),([w33,w0,w4,w1,w2,w3,w26],[81,88,7,2,12,97,17,131,56,20,79,85,93]),([w0,w4,w1,w2,w3,w5,w28],[78,12,3,10,6,1,26,36,4,17,9,105,15,14,94,83,86,0]),([w0,w1,w2,w6,w3,w7],[86,10,27,1,2,99,78,16,37,8,18,3,4,21,104,92,79,0]),([w44,w0,w4,w1,w2,w3,w41],[78,81,33,9,15,3,4,1,12,6,91]),([w44,w0,w4,w1,w2,w3,w12],[81,78,3,33,15,4,1,20,42,8,50,91,95,79,82,0]),([w0,w4,w89,w1,w2,w3,w12],[84,29,47,1,20,6,87,2,81,44,4,78,13,151,45,39,12,79,0]),([w66,w0,w4,w1,w2,w3,w12],[80,4,17,1,87,20,38,28,26,14,142,10,13,50,9,34,78,85,82,0]),([w105,w0,w4,w1,w2,w3,w12],[88,5,96,1,17,38,87,2,15,20,34,12,85,81,78,79])]
noncomputable def stop_G7x28:=[([w10,w0,w4,w1,w2,w3,w5],[97,10,13,5,11,17,1,109,4,2,12,9,3,29,21,78,99,28,100,82,79,121,0]),([w44,w31,w0,w4,w1,w2,w3,w5],[15,9,12,27,21,26,78,40,81,80,103,98,8,89,83,91,84]),([w0,w21,w1,w2,w6,w3,w5],[84,3,33,23,7,81,21,14,2,17,45,78,1,60,4,32,79,104,82,92,95,89,0]),([w0,w4,w21,w1,w2,w6,w3,w5],[13,3,19,4,2,7,21,78,82,33,1,79,89,81,0]),([w101,w0,w4,w1,w2,w3,w5],[81,78,3,33,15,12,4,2,5,9,8,21,82,87,79]),([w24,w0,w4,w1,w2,w26,w5],[81,2,15,9,23,22,83,17,82,103,47,3,7,84,79]),([w151,w0,w4,w1,w2,w3,w5],[81,78,9,33,15,10,83,21,82,5,3,23,8,85,84]),([w65,w0,w4,w1,w2,w3,w5],[80,4,14,1,26,18,17,40,28,12,23,78,34,13,117,56,86,83,82,0]),([w114,w0,w4,w1,w2,w3,w5],[88,134,2,5,97,1,17,4,7,21,28,15,56,34,85,83,81,0])]
noncomputable def stop_G7x29:=[([w0,w4,w1,w2,w15,w5],[124,15,19,7,22,10,81,4,30,24,1,14,17,80,83,119,78,13,32,107,0]),([w33,w13,w0,w4,w1,w2,w3],[80,81,9,11,12,105,13,1,7,88,8,92,20,97,51,89,79,0]),([w33,w14,w0,w4,w1,w2,w3],[84,88,61,6,7,19,79,17,4,110,20,58,12,94,89,93,0])]
noncomputable def stop_G7x30:=[([w106,w0,w4,w1,w2,w3,w5],[78,12,111,31,13,4,21,23,3,5,7,2,14,16,6,100,92,79,93,165,0]),([w161,w0,w4,w1,w2,w3,w5],[81,83,9,82,41,80,1,17,6,22,2,5,51,7,91,102,124,78,85,0]),([w13,w0,w4,w1,w2,w3,w5,w7],[9,3,13,10,4,78,1,82,41,92,2,105,86,80,0]),([w152,w0,w4,w1,w2,w3,w5],[78,79,14,61,11,83,17,9,2,1,33,19,100,89,84]),([w14,w0,w4,w1,w2,w3,w5,w7],[9,3,4,2,10,78,17,98,33,12,110,100,92,82,79]),([w0,w4,w220,w1,w2,w3,w5],[78,84,111,10,4,13,18,19,3,8,14,100,89]),([w100,w0,w4,w1,w2,w3,w5],[78,80,14,12,68,11,17,83,2,1,22,5,87,89,84]),([w150,w0,w4,w1,w2,w3,w5],[78,80,9,17,5,83,6,103,1,102,94,89,0]),([w122,w0,w4,w1,w2,w3,w5],[78,80,83,6,5,7,2,92,1,35,16,95,91,94,89,0]),([w24,w9,w0,w4,w2,w3,w5],[81,98,2,15,5,12,23,22,40,17,85,36,9,10,1,95,86,79,0]),([w203,w0,w4,w1,w2,w3,w5],[84,83,22,7,17,80,6,103,98,82]),([w207,w0,w4,w1,w2,w3,w5],[78,80,17,83,9,19,22,133,6,24,79]),([w124,w0,w4,w1,w2,w3,w5],[78,80,12,17,83,5,87,1,43,22,95,91]),([w208,w0,w4,w1,w2,w3,w5],[78,80,14,9,5,17,83,103,85,94])]
noncomputable def stop_D7:=(BN (BN (BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BN (BL stop_G7x2) (BL stop_G7x3))) (BL stop_G7x4)) (BN (BN (BL stop_G7x5) (BL stop_G7x6)) (BL stop_G7x7))) (BN (BN (BN (BN (BL stop_G7x8) (BL stop_G7x9)) (BN (BL stop_G7x10) (BL stop_G7x11))) (BN (BL stop_G7x12) (BL stop_G7x13))) (BN (BN (BL stop_G7x14) (BL stop_G7x15)) (BN (BL stop_G7x16) (BL stop_G7x17))))) (BN (BN (BN (BN (BL stop_G7x18) (BL stop_G7x19)) (BL stop_G7x20)) (BN (BN (BL stop_G7x21) (BL stop_G7x22)) (BL stop_G7x23))) (BN (BN (BL stop_G7x24) (BL stop_G7x25)) (BN (BN (BL stop_G7x26) (BL stop_G7x27)) (BN (BL stop_G7x28) (BN (BL stop_G7x29) (BL stop_G7x30)))))))
set_option maxHeartbeats 0 in theorem stop_C7x0 : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x1 : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x2 : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x3 : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x4 : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x5 : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x6 : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x7 : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x8 : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x9 : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x10 : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x11 : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x12 : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x13 : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x14 : K true stop_T stop_t 6 stop_D6 stop_G7x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x15 : K true stop_T stop_t 6 stop_D6 stop_G7x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x16 : K true stop_T stop_t 6 stop_D6 stop_G7x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x17 : K true stop_T stop_t 6 stop_D6 stop_G7x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x18 : K true stop_T stop_t 6 stop_D6 stop_G7x18 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x19 : K true stop_T stop_t 6 stop_D6 stop_G7x19 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x20 : K true stop_T stop_t 6 stop_D6 stop_G7x20 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x21 : K true stop_T stop_t 6 stop_D6 stop_G7x21 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x22 : K true stop_T stop_t 6 stop_D6 stop_G7x22 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x23 : K true stop_T stop_t 6 stop_D6 stop_G7x23 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x24 : K true stop_T stop_t 6 stop_D6 stop_G7x24 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x25 : K true stop_T stop_t 6 stop_D6 stop_G7x25 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x26 : K true stop_T stop_t 6 stop_D6 stop_G7x26 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x27 : K true stop_T stop_t 6 stop_D6 stop_G7x27 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x28 : K true stop_T stop_t 6 stop_D6 stop_G7x28 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x29 : K true stop_T stop_t 6 stop_D6 stop_G7x29 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x30 : K true stop_T stop_t 6 stop_D6 stop_G7x30 = true := rfl
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x0) (LL stop_B stop_W stop_I6 stop_C7x1)) (LN (LL stop_B stop_W stop_I6 stop_C7x2) (LL stop_B stop_W stop_I6 stop_C7x3))) (LL stop_B stop_W stop_I6 stop_C7x4)) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x5) (LL stop_B stop_W stop_I6 stop_C7x6)) (LL stop_B stop_W stop_I6 stop_C7x7))) (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x8) (LL stop_B stop_W stop_I6 stop_C7x9)) (LN (LL stop_B stop_W stop_I6 stop_C7x10) (LL stop_B stop_W stop_I6 stop_C7x11))) (LN (LL stop_B stop_W stop_I6 stop_C7x12) (LL stop_B stop_W stop_I6 stop_C7x13))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x14) (LL stop_B stop_W stop_I6 stop_C7x15)) (LN (LL stop_B stop_W stop_I6 stop_C7x16) (LL stop_B stop_W stop_I6 stop_C7x17))))) (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x18) (LL stop_B stop_W stop_I6 stop_C7x19)) (LL stop_B stop_W stop_I6 stop_C7x20)) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x21) (LL stop_B stop_W stop_I6 stop_C7x22)) (LL stop_B stop_W stop_I6 stop_C7x23))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x24) (LL stop_B stop_W stop_I6 stop_C7x25)) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x26) (LL stop_B stop_W stop_I6 stop_C7x27)) (LN (LL stop_B stop_W stop_I6 stop_C7x28) (LN (LL stop_B stop_W stop_I6 stop_C7x29) (LL stop_B stop_W stop_I6 stop_C7x30)))))))
noncomputable def stop_G8x0:=[([w0,w4,w1,w2,w3,w5,w7],[86,10,13,12,7,91,18,28,1,4,2,78,17,3,99,29,21,22,92,0]),([w9,w0,w4,w1,w2,w3,w5],[1,15,3,23,98,26,14,95,5,12,28,36,80,22,27,17,13,117,86,9,90,101,0]),([w0,w4,w1,w2,w3,w12],[1,6,10,3,4,5,13,96,38,27,95,17,26,128,15,14,20,23,91,0]),([w44,w0,w4,w1,w2,w3,w5],[1,15,9,3,78,33,19,14,4,12,81,65,91,36,26,27,86,82,22,23,84,7,8,101,95,0]),([w33,w0,w4,w1,w2,w3],[2,6,10,3,4,91,12,7,95,19,13,97,14,15,154,23,27,26,8,20,0])]
noncomputable def stop_G8x1:=[([w0,w4,w1,w2,w22,w3,w5],[1,6,4,23,84,5,9,26,3,80,95,13,36,28,37,108,27,17,15,14,42,115,22,101,0]),([w46,w0,w4,w1,w2,w3,w5],[86,7,1,2,84,10,23,3,12,6,78,9,19,17,4,5,15,20,32,101,95,91,89,0]),([w13,w0,w4,w1,w2,w3,w5],[6,9,11,19,101,10,81,22,4,119,3,13,15,7,17,23,28,83,105,1,65,2,41,82,95,86,91,80,0]),([w14,w0,w4,w1,w2,w3,w5],[14,22,11,31,83,2,7,3,15,84,10,116,23,4,101,17,28,33,65,110,1,12,26,95,79,0]),([w31,w0,w4,w1,w2,w3,w5],[103,10,12,27,6,86,80,26,7,21,22,17,5,14,118,47,95,101,0]),([w50,w0,w4,w1,w2,w3,w5],[14,10,9,11,80,18,91,12,2,17,19,92,41,89,28,26,63,4,103,22,7,83,21,95,0]),([w0,w4,w1,w2,w3,w62,w5],[86,10,26,27,38,6,21,81,1,14,12,95,23,103,4,83,2,17,15,152,52,0]),([w0,w4,w1,w49,w2,w3,w5],[86,13,12,80,10,7,4,19,1,2,78,3,23,5,29,15,126,6,20,32,95,91,89,0]),([w0,w4,w1,w2,w3,w26,w5],[86,7,27,1,2,6,22,10,79,3,40,14,19,124,12,17,81,131,30,11,47,83,95,0])]
noncomputable def stop_G8x2:=[([w0,w4,w1,w2,w3,w7],[86,10,13,12,7,18,3,4,19,1,8,92,16,2,23,99,91,0]),([w42,w0,w1,w2,w3,w5],[86,10,12,95,1,6,2,3,21,28,17,19,9,92,23,22,15,7,14,109,0]),([w0,w1,w2,w6,w3,w5],[1,26,10,3,19,21,25,6,95,28,45,14,122,86,17,104,15,23,27,5,0]),([w0,w4,w1,w2,w6,w3,w5],[86,10,13,19,37,78,2,3,95,21,11,23,122,104,5,1,38,32,102,91,0]),([w24,w0,w4,w1,w2,w3,w5],[86,26,7,23,10,15,22,93,1,4,17,40,2,28,103,83,19,120,3,95,0]),([w45,w0,w4,w1,w2,w3,w5],[92,10,3,7,19,86,12,13,15,80,78,5,29,4,33,54,41,6,145,39,20,32,101,95,0]),([w0,w4,w1,w2,w3,w5,w41],[1,14,12,78,26,4,34,80,65,7,17,36,91,123,13,28,133,22,19,95,0]),([w0,w4,w1,w2,w3,w5,w12],[1,6,10,3,78,26,95,17,4,21,96,13,38,91,22,14,15,28,128,87,0]),([w0,w4,w1,w2,w3,w5,w51],[86,5,26,7,1,22,6,21,91,83,47,52,17,103,34,85,15,27,134,95,0]),([w19,w0,w4,w1,w2,w3],[86,10,12,91,7,2,14,19,1,3,4,5,15,23,92,8,20,32,106,0]),([w34,w0,w4,w1,w2,w3,w5],[14,5,11,31,80,21,1,37,95,92,6,10,84,4,19,17,28,111,54,63,12,38,83,3,130,101,0])]
noncomputable def stop_D8:=(BN (BN (BL stop_G8x0) (BL stop_G8x1)) (BL stop_G8x2))
set_option maxHeartbeats 0 in theorem stop_C8x0 : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x1 : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x2 : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LL stop_B stop_W stop_I7 stop_C8x0) (LL stop_B stop_W stop_I7 stop_C8x1)) (LL stop_B stop_W stop_I7 stop_C8x2))
noncomputable def stop_G9x0:=[([w0,w4,w1,w2,w3,w5],[1,6,10,12,3,19,26,7,21,4,86,17,101,22,28,95,13,14,5,91,15,23,27,0])]
noncomputable def stop_D9:=(BL stop_G9x0)
theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LL stop_B stop_W stop_I8 stop_C9x0)
theorem stop_L : LowN true stop_R stop_T 10 := lowSearchT stop_B stop_I9 47 (rfl)

def target (x : Fin 6 → Bool) : Bool := (18383681962239653188 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 339119076289905503514035433585064604996
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = false := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  have heq : graphF = graph := by decide +kernel
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using heq
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨2, by omega⟩ ⟨3, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨3, by omega⟩ ⟨19, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨19, by omega⟩ ⟨23, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨2, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨3, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨19, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨23, by omega⟩ graphF = false := by decide +kernel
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
theorem excludes (low : LowN true [0,1,2,3,4,5] stop_T 10) :
    ∀ k, k < 10 → ¬Live true graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 12 ≤ t := by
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

def tableWitness : Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [2, 11]⟩, ⟨.and, [8, 12]⟩, ⟨.not, [13]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [10, 16]⟩], 17⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 12 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_127416__k12

theorem PEqualNP.Outside.V_meta_127416__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18383681962239653188 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18383681962239653188 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127416__k12.Main.upper, PEqualNP.Outside.V_meta_127416__k12.LB.lower⟩
