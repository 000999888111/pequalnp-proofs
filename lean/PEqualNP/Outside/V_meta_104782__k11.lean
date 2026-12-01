import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_104782__k11_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

-- moveBits & lower_iso!
def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

-- lower_slice!
def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    -- Use gvN_step directly on roots=roots:
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffaa00aa000000ff00000000000000ffffaa00aa000000ff00000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffeeccaa000000ff00000000000000ffffeeccaa000000ff00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffccccf0f00000ff00000000000000ffffccccf0f00000ff00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffaa00faf00000ff00000000000000ffffaa00faf00000ff00000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffeeccfaf00000ff00000000000000ffffeeccfaf00000ff00000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_121
def pairsG : List (Nat × Nat) := [(24, 56), (25, 57), (25, 89), (40, 56), (41, 57), (41, 105), (48, 56), (48, 112), (49, 57), (49, 113), (73, 89), (73, 105), (80, 112), (81, 89), (81, 113), (88, 89), (88, 120), (96, 112), (97, 105), (97, 113), (104, 105), (104, 120)]
def r1sG : List Nat := [24, 25, 25, 40, 41, 41, 48, 48, 49, 49, 73, 73, 80, 81, 81, 88, 88, 96, 97, 97, 104, 104]
def r2sG : List Nat := [56, 57, 89, 56, 57, 105, 56, 112, 57, 113, 89, 105, 112, 89, 113, 89, 120, 112, 105, 113, 105, 120]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [45188582562104]
def xsM : List Nat := roots_121.map (· &&& dom_121)
def goalM : Nat := goal_121 &&& dom_121
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd5ba44c8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3030303000000000303030300000000c0c00000c0c00000c0c00000c0c0003000300030003000300030003000300808080808080808080808080808080b030303030303030000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 122 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e03f807cf1f18c3f31bcdbffc00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3f5bfbafdf7f5ad7f73bcdbffea4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 22 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 22 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_121 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_121 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_121 == dom_121) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_121 goalM u ys) : RunD dom_121 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_121 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_121 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_121 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_121 roots_121 goal_121 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_121 goal_121 := by
    have h0 : isConstB dom_121 goal_121 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_121

theorem low_121 : Lower dom_121 roots_121 goal_121 6 := S_121.noCircuit

namespace S_123
def pairsG : List (Nat × Nat) := [(24, 56), (25, 57), (25, 89), (26, 58), (27, 59), (27, 91), (34, 98), (35, 99), (40, 56), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (48, 56), (48, 112), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (66, 98), (67, 99), (73, 89), (73, 105), (74, 106), (75, 91), (75, 107), (80, 112), (81, 89), (81, 113), (82, 114), (83, 91), (83, 115), (88, 89), (88, 120), (90, 91), (90, 122), (96, 98), (96, 112), (97, 99), (97, 105), (97, 113), (104, 105), (104, 106), (104, 120)]
def r1sG : List Nat := [24, 25, 25, 26, 27, 27, 34, 35, 40, 41, 41, 42, 42, 43, 43, 48, 48, 49, 49, 50, 50, 51, 51, 66, 67, 73, 73, 74, 75, 75, 80, 81, 81, 82, 83, 83, 88, 88, 90, 90, 96, 96, 97, 97, 97, 104, 104, 104]
def r2sG : List Nat := [56, 57, 89, 58, 59, 91, 98, 99, 56, 57, 105, 58, 106, 59, 107, 56, 112, 57, 113, 58, 114, 59, 115, 98, 99, 89, 105, 106, 91, 107, 112, 89, 113, 114, 91, 115, 89, 120, 91, 122, 98, 112, 99, 105, 113, 105, 106, 120]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [47396229306680, 114672847643241, 106872399083632, 91478967269488, 99279920773209, 82580064057433, 106838173562985, 53984842441272, 56192691429944, 45188615201336]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 16
  | 6 => 121
  | 7 => 42
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe2b47150e24f52dedd0f5835b32d63679b7dde0d9529fb9e821a10e981def95f734cec275697198e53c7f53150ef6df62b19ffea2970e7e92553118f1ee75292
  | 6, 0 => 0x7c11cded7a82c5b97373bd036fb28fb96eeeab586eea69596aafed866191650a611e890c5ebc9a965d22ec49595bf14b569c0c2d55b280305548aee352ff57d2526a0d0b5221c2404f22d4904d73d5954b4ae38049a2dab64762a5f9454dc4c3435caf9d41e4e9c04172085a3db772c03d5f90e03cf7e42b3a6bb22337abcd0534fc86783361c57d3341d9a732c2e53031c799aa2dbd6c922a91b45b2712f18a2630013825f99cd31ff75add1f5beff41e4628e61dcb41851d211fe71cef5bfb1a613ac918a6fbb815e7169a15dd0da2140d0c2b10c68f3a0ec029060bdf423f0923539406f8bd6406d6224f06381e0505aa185c012ff42d006bb0cc00036e50
  | 6, 1 => 0xfd50be05fc45a9d0fb3c217efa294a6cf3ef82caefe1089eee0e3d00e9f1b767e3f498aadf0605d7dedcc2c7dead62f0dd4895a6d717d1f4d4cce91ccf9e9a57cd1a0691ccdeb539cc6704b5cb1180a7c5a0cef4c2e0e9d6c19369e0c015c6afbfa3b037bce3cb19bc803c24bc72156cbc13d058ba12d2b8b82792ccb71ac66cb37edee2b2f3e1c2ae29c769a98cc057a82ca8aca2cb3473a2ade1ff9f9a64969edcd3239e5110449e4a1c879add009099d45a4f98212cf99662dc61956147db925b22b290df352d8edd92938e2dc6118c6510fe849e699d80aa256e7dacd9be7d3b6670
  | 7, 0 => 0xdf0605d7daef8eb2da6193ead717d1f4ce6c705ecd1a0691c8bc1351c8901368c71ce7d4b313b80cacf257f6a097e2039f9a649690717f2f8048d7967dacd9be7d4e94aa60d528e860128e28595bf14b569c0c2d4e9cd5044b992bdd41e4e9c0418bafcc3f074be33a0d165439f6e67134901c96344d270631d42deb2a4cf9df2748436a249a578423b408a9202033551a1e1dce17019fdc11d9147d0d8d18330d6fd83d05e26ce3
  | 8, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000f000f000f000f000f00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f00000f0f00000000000000000000f0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000a000a000a000a000f000f000f000f00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xf0f0f0f0f0f00000000000000000000f000a000a000a000f000a000a000a00f0f00000f0f00000f0f000000000000f0f0f0f000000000000000000000000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cf0000000f0000000f0000000f000000a000a000a000a000a000a000a000a00f0f0f0f000000000f0f000000000000
  | 0, 2 => 0xf0f0f0f0f0f0f0ff0f0c0c0f0f0c0c0000000000000000a0a0a0a0a0a0a0a0000000000000000f0f0f0f000000000f000f0000000000f0f00000f0f00000f0000000f000000f000f00000000000f000f0000000000f0f0f0f0f000f000000000000000000f0f0000000000000f0f000000000000
  | 0, 3 => 0x3030303030303030303030303030303a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f00f000f000f000f000f000f000f000f5050505050505050000000000000000f000f000f000f000f000f0000000000f000f000f000f000000000000000000f0f0c0c000000000f0f0c0c00000000e0c0e0c0a000a000e0c0e0c0a000a00
  | 0, 4 => 0xf0f0c0c0f0f0c0c0f0f00000f0f0000c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f00000000f0f0f0f000000000f0f0f0f0000f0f00000f0f00000f0f00000f0fa0a0a0a0a0a0a0a0f0f0f0f0f0f0f0fa0a0a0a0a0a00000a0a0a0a0a0a0000a0a0a0a0a0a0a0a0a0a00000a0a0000c0c0c0c000000000c0c0c0c00000000
  | 0, 5 => 0xc0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f50f050f050f050f050f050f050f050ff0f0f0f0f0f0f0f0f000f000f000f005050505050505050f0f0f0f0f0f0f0ff0a0f0a0f0a0f0a0f0a0f0a0f0a0f0af0f0f0f0a0a0a0a0f0f0f0f0a0a0a0aa0a0a0a000000000a0a0a0a00000000f0f0f0f0f0f00000f0f0f0f0f0f0000
  | 0, 6 => 0xf0f0a0a0a0a0a0a0f0f0a0a0a0a0a0af000f000a000a000f000f000a000a00f000f000f000f000f0000000f000000f0f0c0c0f0f00000f0f0c0c0f0f000050005000500050005000500050005005050505050505050505050505050505c0c0c0c0c0c0c0c0000000000000000f0f00000f0000000f0f00000f000000
  | 0, 7 => 0xf0f0f0f0f000f000f0f0f0f0f000f00a0a0a0a0a000a000a0a0a0a0a000a00f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0aa0a00000a0a00000a0a00000a0a0000f0f0f0f0a0a0a0a0000000000000000e0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c30303030000000003030303000000000000c0c00000c0c00000c0c00000c0c
  | 0, 8 => 0xf0f0f0f0f0f0f0f0f0f0f0f00000000a0a0a0a0a0a0a0a08080808080808083030303030303030000000000000000a080a080a080a080a080a080a080a08f000a000f000a000f000a000f000a00f0f0f000f0f0f000f0f0f000f0f0f00e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0000303000003030000030300000303
  | 0, 9 => 0xf000f000f0000000f000f000f000000a0a0a0a0a0a0a0a0a000a000a000a00f0f0c0c0f0f0c0c0c0c0c0c0c0c0c0cf0f0f0f0f0f0f0f0f0f00000f0f0000a000a000a000a000000000000000000a0a0a0a0a0a0a0a0a0a0a0a00000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0aa0a0a000a0a0a000a0a0a000a0a0a00
  | 0, 10 => 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ef0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cf0c0c0c0f0c0c0c0f0c0c0c0f0c0c0cf0f00000a0a00000f0f00000a0a0000f0f0c0c0c0c0c0c0f0f0c0c0c0c0c0c
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xcd810c314003280431a5082c18718558219061c0156001018730014017080c101500101872c554003280448050010981120140032404311500403810c3d40040638080500343810c3140041628480500203810c15400406080805
  | 6, 0, 0 => 0xc3a00c940300080c3893e0180030e18fa500c00b84160c3866000c3a60c94030006203810c018004061c0861ec0020b0e192006001058714180300461018702018004061c0a200c002030e05080600101a00c740300080c31f3a0180040604f1d00c002030e0401c6
  | 6, 0, 1 => 0x10c830e180300081c32400c58004601c08600c01797080c3866001018702b80300080d6811201802c080c38100c0020d0e04300600101ab02240300540c38152018028201c08600c002030e04f00600101874c180300082c18700558004061d00900c00227061c3006
  | 6, 0, 2 => 0x101b602180300080c501120180030e044a500c002036a04300600103814800ab0008d01870c018203242808600e002030e018956005c20702192300080c0863a018004061d03200c002030e059806005c2030e198b00080c3b23e018004060449d00c001810c752806
  | 6, 0, 3 => 0x1018702f8030008f4381780180030e0592500c002030e0433b6001018774180300080c90112018004061c33900c001872804300600101870c00b300080c0b23a0180040e1923800c002030e044806000c3810c94030008dc18702018017080c3812ac0020726043006
  | 6, 0, 4 => 0x101873e00ab00080c38118558017080c3a00cc002030f04300600105830e2403002e101870c7d800b061c32500c002030f04480600103a00c900300080c3868001800406b408634c002070c7d200600fc19202180300082c1863a018004061c0b200c01197080c3816
  | 6, 0, 5 => 0xc3864a018b005e101870c018004160c3b200c105830e1800c70010187032003002e101810c758047061c08618c002030e06300600101870c022b00080431d48018004061c0c400c002030c74031600101874000ab00080e1810c018004160c38600c0024214043006
  | 6, 0, 6 => 0x101870200ab00080c3cd0c018004066c08600c0024c0e043056005c2030e043300061c0a500558017080c38112c0020702192006005c18702192b00080c381012d8004061c0ca00c0020702252006001c08648940300080c381925580040604e802ac002030e240316
  | 6, 0, 7 => 0x203a41c3006001018702188b0009443810c018004a00c38600c00b84061c0b2600101cf02180300080c3819c0180040e0592400c002030ec80316
  | 7, 0, 0 => 0x80c3810c002b8407503810c01c2030e0432400e5c2030e043007080c38a021803bf080c3810c01c2030e0430900e002030e803006a61018702180380080c3863e0182030e0431d00e10187021801a7080c3810c940384840c3810c01c2035a1c08600e101ab0e043007
  | 7, 0, 1 => 0x80c3810c00ab84061c0c90c01c004160c38600c11e830e043007080c3810cf00380080c381640182030e0430018e002030e043006080c3d602180380080c381120180030e0432500c1018724043007080c3810cc80380080c0863a019504061c08600e10187aa043007
  | 7, 0, 2 => 0x4061c0802aca02030e043007082c187021803802e10187021982030e0432900e002070219200609301870218038406403810c01c004061c30062d1c2030e043007
  | 8, 0, 0 => 0x2030e043006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 46
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe0f03e007f3f1c0db76666b600ffc0000000ff00007fffc000ffc07f803f000036007f3f00ce39f878f8ffffff800000
  | 0, 1 => 0xffffc000000000003600663600ffc07f8000ff000000000000fff9fff8ff00f00000003f000036006636ff00007f8000
  | 0, 2 => 0x7fffff00fff98000001c0db7000000ff0000007f0000ffc000003fe00000007f00fff03e0000000000007f8000
  | 0, 3 => 0xff31c60787071f0ff7ffe6f61f0fc1ff80c0e3f248800000e0f03e007f00e0f03e0000000000007ff8c0000036787ef6
  | 0, 4 => 0xfff9ff803f00fffff878ff00ffff80003fff003f807fc01c0db77fffff1c0d806666b61c0db76600360000007878c0
  | 0, 5 => 0xce39ffffffffffc9ff99c9ffffff807f3fe3f248fffffffcfdbf667fbfff0db77ffff61c0000666680ffffc07fffff
  | 0, 6 => 0x1c0db77fe6b6e00036007f36e0f03e00003f00ffc07ff8ffe0f008001909e3f24899994900ce3980000000f0007f803f
  | 0, 7 => 0xfff03e7fffff1c00366666b61cfff77fe6bf000d80660036ff0db700000000cfb9fe78feff00000787000000398078c0
  | 0, 8 => 0xffffffffffc01c0db76060b0ff31c6000000000c376066b600f03600663fe0fffe7fff3f00ce3ff87efeff0006000700
  | 0, 9 => 0xe0f000007f3f1c0db700663600fff9f878f8ffffffff803f0000360000001c0db7666680ffffffe666b6000db6666636
  | 0, 10 => 0x1ccfbffe7efefffffff878f8e0fe3ff87fffffce39fffff800fe39f878ff000d807f803600ce39fff8f8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe8f4be2aff3f3c5db76666b692ffd2550024ffab6dffffdb92ffd27fab3f2854b62aef3f45ce39f878f8ffffffd554e4
  | 0, 1 => 0xffffffd554e4a8f4b62aef3f92ffd27fab3fffab6dd554c0d7fffbfffbff80f4922aab3f2854b6226636ffab6dffffdb
  | 0, 2 => 0x2aab1bd7fffbd550e43c5db74444a4ffab6dffffdb92ffd27fab3fe8a02c2aff1bffffffd554e492ab407fab1b
  | 0, 3 => 0xba31c60787073f5ff7f766f6170b41d500c0c3a248911040e8f4be2aff3fe8f4be005424d7ab69fffbdb6ddebffa7efe
  | 0, 4 => 0xd7fffbfffbff45debbf878fc0054920000246d002d8054c03c5db76eefbf3c5db76666b63c5db76666b6458a29f878d8
  | 0, 5 => 0x45ce39fafbfbd7ab49dd99c9ffffffffffffc3a248bbbb5bfcfdbf6effbfffffffffffff3c0925666692ffffffffffff
  | 0, 6 => 0xbefff77fefbfe8f4be2aff3fe8f4be2aff3fd7fffbfffbffc0a008089909c3a24899994945ce39d050e092ffd27fab3f
  | 0, 7 => 0xffffffffffff3c5db76666b6befff77fefbf105d92662236ffffffd554e455dfbbfe7afeba21440787034500298050c0
  | 0, 8 => 0xffffffffffff3c5db76464b4ba31c60504042c5cb76266b6a8f4b62aef3ffafffe7fff3f6ddebffa7efe280004000400
  | 0, 9 => 0xe8f4be2aff3f3c5db76666b6d7fffbfd78fcffffffffffff2854b60044243c5db76666b6fffffff776f6385db6666636
  | 0, 10 => 0x7ddfbffe7efefffffffd7cfcedfebffaffffffef7dfffffbc5febbfafbff92ffd27fab3fd7ef79fffbfb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 87 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 87 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 87 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 87 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 22
  | 7 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf0de0ea0e2a9b6aede79a300c71ce7d4bd59e7d6bad819c4b35ba5d9b1f9aa30a22e638c9e5d4a478b6051ec84574ada7de1286562b20a1860d528e85b6882f04819b5bd425eb7692c3c2ef5291c484a249a578420203355
  | 7, 0 => 0xe388f41b9c90aff18dcd670d5f6186d85ae762a901e41728
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_121 roots_121 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 121 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 121 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 42 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 42 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_123 goal_123 := by
    have h0 : isConstB dom_123 goal_123 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_123

theorem low_123 : Lower dom_123 roots_123 goal_123 9 := S_123.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(20, 84), (22, 86), (24, 56), (26, 58), (28, 60), (28, 92), (30, 62), (30, 94), (34, 98), (38, 102), (40, 56), (42, 58), (42, 106), (44, 60), (46, 62), (46, 110), (48, 56), (48, 112), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (66, 98), (68, 84), (70, 86), (70, 102), (74, 106), (76, 92), (78, 94), (78, 110), (80, 84), (80, 112), (82, 86), (82, 114), (88, 92), (88, 120), (90, 94), (90, 122), (96, 98), (96, 112), (100, 102), (100, 116), (104, 106), (104, 120), (108, 110), (108, 124)]
def r1sG : List Nat := [20, 22, 24, 26, 28, 28, 30, 30, 34, 38, 40, 42, 42, 44, 46, 46, 48, 48, 50, 50, 52, 52, 54, 54, 66, 68, 70, 70, 74, 76, 78, 78, 80, 80, 82, 82, 88, 88, 90, 90, 96, 96, 100, 100, 104, 104, 108, 108]
def r2sG : List Nat := [84, 86, 56, 58, 60, 92, 62, 94, 98, 102, 56, 58, 106, 60, 62, 110, 56, 112, 58, 114, 60, 116, 62, 118, 98, 84, 86, 102, 106, 92, 94, 110, 84, 112, 86, 114, 92, 120, 94, 122, 98, 112, 102, 116, 106, 120, 110, 124]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [50707699489848, 118979962222704, 99188483569776, 85891534174292, 119135117923440, 31251496329784, 46567350752312, 85959984298082]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 1
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x28d2f14a
  | 6, 0 => 0xc9dcc0d191edaff84900c2cb47cb630814e06d2401993be9
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa8888aaaa8888aaaa8888aaaa888955540001555400015554000155540002828282828282828282828282828282855555555000000005555555500000000aaaa0000a0a00000aaaa0000a0a0000154015401540154015401540154015402222222222222222222222222222222255555555555555550000000000000000
  | 0, 1 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b555400000000000155540000000000000000000000000002aaaaaaaaaaaaaaad0505050505050500000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x4621b0646a2510709462516046210860462510604762506
  | 7, 0, 0 => 0x4625106
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 32
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffddffdbff00ff00ff00ffcc00eef0e2f3ff0000ffff00000000ff00f3f0f0f000fcfc00ccddccdbcaffffff000000
  | 0, 1 => 0x33ff110f1d0c000000ff0000000000ffffffcc00ee000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffffaaff66ff6cffcc55eef0e2f3ffaa99ffff5caaff66ff6cfff0f0f055fcfc55ccddccdbcaffffffaa93a3
  | 0, 1 => 0x33aa110f1d0caaaa00ff6c5c000000556c5ccc55eea082a3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 12 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 12 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_126 goal_126 := by
    have h0 : isConstB dom_126 goal_126 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_126

theorem low_126 : Lower dom_126 roots_126 goal_126 8 := S_126.noCircuit

def isoMv_125 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_125 : Lower dom_125 roots_125 goal_125 9 :=
  lower_iso isoMv_125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123

namespace S_127
def pairsG : List (Nat × Nat) := [(20, 84), (21, 85), (22, 86), (23, 87), (24, 56), (25, 57), (25, 89), (26, 58), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 98), (35, 99), (38, 102), (39, 103), (40, 56), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 56), (48, 112), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (66, 98), (67, 99), (68, 84), (69, 85), (70, 86), (70, 102), (71, 87), (71, 103), (73, 89), (73, 105), (74, 106), (75, 91), (75, 107), (76, 92), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 84), (80, 112), (81, 85), (81, 89), (81, 113), (82, 86), (82, 114), (83, 87), (83, 91), (83, 115), (88, 89), (88, 92), (88, 120), (90, 91), (90, 94), (90, 122), (96, 98), (96, 112), (97, 99), (97, 105), (97, 113), (100, 102), (100, 116), (101, 103), (101, 109), (101, 117), (104, 105), (104, 106), (104, 120), (108, 109), (108, 110), (108, 124)]
def r1sG : List Nat := [20, 21, 22, 23, 24, 25, 25, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 35, 38, 39, 40, 41, 41, 42, 42, 43, 43, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 66, 67, 68, 69, 70, 70, 71, 71, 73, 73, 74, 75, 75, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 81, 82, 82, 83, 83, 83, 88, 88, 88, 90, 90, 90, 96, 96, 97, 97, 97, 100, 100, 101, 101, 101, 104, 104, 104, 108, 108, 108]
def r2sG : List Nat := [84, 85, 86, 87, 56, 57, 89, 58, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 98, 99, 102, 103, 56, 57, 105, 58, 106, 59, 107, 60, 61, 109, 62, 110, 63, 111, 56, 112, 57, 113, 58, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 98, 99, 84, 85, 86, 102, 87, 103, 89, 105, 106, 91, 107, 92, 93, 109, 94, 110, 95, 111, 84, 112, 85, 89, 113, 86, 114, 87, 91, 115, 89, 92, 120, 91, 94, 122, 98, 112, 99, 105, 113, 102, 116, 103, 109, 117, 105, 106, 120, 109, 110, 124]
def mpG : Nat := 0xffffffffffffffffffffffffff
def pool6G : List Nat := [51811522795832, 99297167758425, 111253467052137, 91496213919856, 119088074023529, 86995357809748, 58469091202104, 91393537423705, 111408488535152, 87063807670370, 118984273967216, 99297167751257, 111184613357652, 91376355923033, 84787741745748, 119088074012777, 87063807670377, 60607681880632, 99091009328217, 89185922474585, 118950635070057, 86995357546585, 99142062199864, 60710761685560, 91600468923481, 111408487948912, 111408488993904, 99343521829944]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 116
  | 7 => 511
  | 8 => 270
  | 9 => 21
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x75933c78
  | 5, 0 => 0xab27c6989f6420e89ab965b753e7807c3a9e20c036106c952cca54f3
  | 6, 0 => 0x62f87f285e84c5425d3febd55a18aee6594311d4577445cb522f30925016a4144b06844d4a722e7148e1a3d047634dbb46d9b8fa465ddf73440f97d33f0b90a63cc1350c3bfe04363ac97a4c37ea445a3701c371361414ea33c63a182e8a85c52e785d9f2ca796472c18084b2a3aba8427f0c34627ee10e52699aa2d235ac9a5232f8d6f20083ef41fdbf58e1f2335d91f1c749d1c0b02c71ae8091f1a970b1d189174ea17f6bf5a177d525a17286eb21659790310dc75770dfbb8d40db140450cf4d5da0c57d5fe0a2f024c09a901a90734189b06d8021404ff16db04d4570d04a7472e04426fbe01e21a6a01c6b55201b1e65200de75a800bc781c003fdc58
  | 6, 1 => 0xf99bf9e2f74b0d6ae34217c4d1f42a7bd11e5610ce56ddd9c9439cb4c6b3c6a7c2483ff7c18e893ebf191d62bbdce0baba1a5619b96108cfb6abb9aeb627d574b4b3c42eb2536edab1454f7faa11fcbfa7c82e7da61acdada55a897c9f2ba79f9d3b74d09626f3f790635dc98cdb9e198c9852738a9ae1d28878f9e387c2b5428775d9b68179bb437a18671479a7042d76be0e3d75e3bde771c8d3b7710fa6db70f04002700aef377009635a6e70be3e6e30dc536ae1bae46a25b6ad6897a5356599a58a650d161864fa589364d7ee49
  | 7, 0 => 0x13db80c413aface3137d159a13525e1412dfbd1b12a578e8128de7e812380068113ef7131129b4bb112796b71092fa65102d92940f4dab8f0edda0e60e9ae28d0e977a600e68cf550e3a65150de6ddd30d314a0d0d1cb5990d07549a0c4ff4620c09eee00b9faaee0b802fe30b37ca880af91c830ad0f4b90a91bd830a5779500a16031a0a15f3e709fcc31209a901a9090bc32608ff05a50898c72f0894db8b0891d3ec081f7bf408188a6807c812d8079c6dbe079bf50806e6a5af06cb4f900693111505ea760e05bb124b0588ff13055a94d304daee2e02e3c52702c3a51a024a68570230888001eef99d01c0a2e700e6e35400bd3370002c61380026efe0
  | 7, 1 => 0x283e33262829122c28182ffd278b7ca527848d53275e02f4275bfc03274a0dc3273ffb7f27240e7a2686edaf26668a4325f32dae25ec2acf25c8bcd8246cacb822d2918722cbbd5721dee14a21af3d44209fd9b1208cfc2520784d89200418631f60509a1f4709081f459c611efb0e661ed15e401ec773911e8d2ca81e78be8a1df8bd821df2154f1d73a4101c71e4881c4519d01c1b4f211be289bb1bb1da031baa94c31b6db82a1b4e9a2d1a4dca1019f6988819d173c119823467190d62d618ec568a18233b1f1815c0da1749637516f9ee24168c013615e7beba15d297c91591bc1115192c5f14e9bf2214cf928c14a27132147ae8ee143a56b4141078c9
  | 7, 2 => 0x3dc520a43d8a41553d4d10723ced208a3cd24bcf3c763adf3c7613233bf15eaf3b8dcaae3b8014423af7f12a3a15bdcf39732b50395d73d23927368d386169bc3846089137b0ead237737a3936c9134d36ae23583652973f364a8554360bb4e535d31eca3582d5673580e82b352a871634f5a8ff34c0a98033deef8a33ca80563352c396328181fc31fa49f9318250eb30c1874830bb4465300855542f8cd8d72f712a4e2ec3067e2e30869a2e2d98992dfeff862d8fa4172d72c6fd2cd3970b2cc91d662c2bc37a2be0d93e2bcb97e82b92157d2b57f9062b0e75fe2adb17f52a5c92ff29e34875296b42942931c02929018c1128fb3b4428538302284b8a6b
  | 7, 3 => 0x55eca32755bcbfe7554d3e565525312454ff0d6654adcdd55497707f548f671254817d045422d80d53b74a9a536a91e253387eaa530a146a52b2bba452ab4345529eb81251ea0e2251bd31124fc893494fb93aca4f8194784f6993934f30de944ed3e7264d9065bf4d745a754cd089404ca055284c940c4e4c0ef5b44be803844b5bdbda4af7ca634ad77a584a700c2d497e448c496638ed485b9b8f485aadf048471d1647fa249147bfe513478b049c4776b23b471a17ac466de16745553f88441aed87434e2aa44234e402422bf5bf41dca50e419f93924126724d41199322406732c93ffaff393f674cd43f66c3a93ee014d13ec2225c3e96e1f93df1af80
  | 7, 4 => 0x6fe36aab6fc74e8e6f3fcb016f0d31046e93a4626e62e1246e295eb96dd475796d95e93e6cf2dada6cf2899a6cdf75ad6c543ca86c0ef7276baec7116b47c2456b2975c86b12ba756aeacc3e6ac05b686a5d6d8d6a43689a6983752668fe19c468c9207467a683cb66e94840665b3665662ec62465cb6ba365392d3d6526cf0a63f6989a632c73bd62fb621c62fa3f29615a61ae6105ed17603d677f601e498260171ebd5ff631175e79d2f75e248cf35e0501665dfd2e695ddd122b5dd449385d04cb7e5c5bc6d95be9bf4c5bbae5095b839fc65b2f385c5a3f1ea559b96e7759a76ea1595a8fb5593190ac58bae34858b34ed458990b0c56832d61567b1293
  | 7, 5 => 0x8e51afca8e0c591b8d4c72af8d44168d8c8f94688c7cc56f8c4661908bd4864e8aa5a0ec89fc1541897430fa88eb1ddf88dc4f8287af6dbb873df43686e9adc286cc72ee8698f625868ac88b8687d5498645f25585ad787d857a9b8084eed7ce84c913ff848f9194847892e482649a208142ead881039ef47f6653577f0d5c5f7e89b94e7e2c17d27e0543c57dd76e347dd44e6d7dadb6747d2177ed7bd4fcb57b303ff879bc33b478cfeaa478c5c47778a679a9786ac26e768628ac76030299758df98c74ffc07c74ef5a9e74e938d074e005d27429c6ea73a2ad4573728860728f054a72562a0c71ee1d6671e9d2a171c9719671bb6861713c407e70f04002
  | 7, 6 => 0xc53154c8c47e3942c39d3cfbc24e5a2fc2346079c17e92afbace1b3bbaa00935ba8a9739ba1a5619b94cd0e8b89a4bd5b6c11026b6abb9aeb5a4d64fb54488cab4acccbbb4098ec8b378ead8b0f7444badcb8c6badc0bf04ac9d4b7eac8b82fcac65e7a8ab392a54ab2b35feaa2b2da8aa0b4670a9ca24e7a82e5aaba6d67604a6a8f0bfa644a55aa53e5d47a4d55030a3120dc9a3095e3aa2d4b0bb9e6d2d9b9e6b8d929d68ba619d53e71c9cc227399b0d9c679a8eaf199a5d01ff9a552cae991a769d98980c91979656a2976f57a396c3850395738f3a94b35c5a93f25271926503fb9248a4349208ed7491c827d091a80fb1919a97cf9110daea90f6c0a6
  | 7, 7 => 0xfd4ed7b7fc5978d2f9a1a99ef99bf9e2f8d54773f6ba9977f4c4b163f3667e36f254c6eff246c421f2366f09ef22cc38e95de944e668c321e36e83d1e2a5312be11386e7dfdd4bbcde1a2cf5dd3d3700dd191330db57c61adaa84752da4cc548d9ec8cf9d98405e5d7ef4a94d7bd0ddcd786c149d725df11d723b091d6cee20ad66a4724d52311f0d43ee6d4d4309aa7d3a72901d3984e2ad2bf91f9d275bea4d144a0a0d0e5cc5ed0d19668d067af74d045cd86cf755041cf007eb0ce98c8f3ce85770acdd53e1bccb0237dcc88d239cc544fd9cb308965c9f3fa85c9b8d592c825cba5c813aa97c685a84bc66150c4c5fd924fc5464492c537b917
  | 8, 0 => 0x2629e4ba2603f20d252c39f92456a363242898c823d8dc0a23c8f7f12374e49922cbe4a521491ba6211ed87820d44a151f6c42e51f5f298b1f598dcd1f233dd11e52e8751d6cc1251bfa5e071a8a871e19adf71318d249fc1827512417f479d3179e9253168f19c11472a59a13e03d4013d5d67113b9b2991398ef5013525e141297dbf8127e08431212504610fb98ac10cf47f7105fae6e0f6354fd0d1f0d050ca67d530c96cc030b0609310b006cfe0abeb7b10ab35a530a6e173a0a4627ff0a1fa6d609362f25090539cd076dbcc505133d140455b239039fa6b50335e21d030b9f2e02b2e7c002794b7801dbcf08018e46f801203cb50028e6e6001a2430
  | 8, 1 => 0x5863acf8583a9aa156bc14ea55802c595566f34b5497707f5259d3f651b693ab4f3dc68f4ef8d9b44d654bd94d625a1e4c0ecdf84a1c659249ae78a448812873485d335648262bfc47aa86504747e7a8431145a44273a13c41dca50e3fb6052e3f3c68383ea9d6383e8e344a3e70b6583d6ce5633bef7fd43a4ff2593958a0f337db8c5935ca05f6357b3705351f28e7340a2dc3330faf92326090e2321af59831e4c1ee31b1172131579351313229d330f8a7682e4ff8b42e1d54c32de250752dba14ed2d8fa4172c6412602c54b4db2b7606152b6edaf12b6a57012b61d0852adb030f2ad6a3842a23fcd82a134ad92a03bd0c299e18fb28e43b1e283e1289
  | 8, 2 => 0x8addefd2887fc317887d9a7e85618e778379858d80bf2f298096d1e3802bb5fe7e29b6107dd906fd7caee35a7be06ce07b71e4607b6994847a72d5957a55ec897a11fe8b799058d578684b4e7761408c775fe21d7680845375a338447506df3b74a65cec74202eff73effae7730253f4712eded371246430709007b36f7703606efb5b9c6e9f6f316ddf391b6c9dac1a6af6840369a020e9697b9b7e6905f1de67c3833566a00faf6633c4bb65a3f96a657e3cb163c0dad3612176f45ffebdc45ed814615ec4e5225e46c38d5e10b92b5dfdfb1f5cd9d4965ccd19515c99a7b05c6d87de5be9bf4c5b03cc9f5ad63cb15a659f5159ad0f6d58d9d41758afec95
  | 8, 3 => 0xdeea97d0de635fcdde1a2cf5d64c5e49d4289873d4029aa7d3261dd9d1bae1c4cfe6bf07cf7e006acd8669b3cd75390ecb64243acb0bf4d2caada87dc7d6cdfec749d4ecc57678aac4c3a943c15b53dbc0b1d38bbf05185fbe3cff8dbd919daabca76cc7bbec2fc5bb73ec4ebb314856b917cd8fb91526ddb77b7096b54ee1f2b36f1e86b3491b5db3294770b21132e4b1f214e7b1b9b89cafb0dd90aba938e9aba72f48aa913bfaaa8f5ebaa9167427a69ea38aa6132c8fa53e5d479e5286c59d74f3089b35b8879b27299199563c299953801d98a02c33971b78fa9575775e94c2039893ef512a92251e76913b183990f3b9b08e51afca8cf5db518c11d1b5
  | 8, 4 => 0xf4a87c20f16dda4def83ac5cef3c85c6ee5c5056ed235708e90c618ae6c9add1e5439b84e4ee52bee3db6be9e1b418c1e02ff8c6dff6d8e6
  | 9, 0 => 0xf4ea3e47d54d50f2d292fa8ecd3d5fe9c2f82f95b777c4cfa11191f4904481bd7be7163e6aa615615e7a48b85c19f36451755fe33dd5d1c13d421e4431caa44b2a92cbe419d93785120d0f3e0a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffaa00faf0aa00ffffaa00faf0aa00ff000000ff000000ff000000ff000000ccccccccccccccccccccccccccccccccffffffffffffffff0000000000000000ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00ffffeeccfaf0eac00000000000000000
  | 0, 1 => 0xffffccccf0f0c0c0ffffccccf0f0c0c0ffffeeeefafaeaea0000000000000000ffffffff00000000ff00000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0aa00aa00aa00aa00aa00aa00aa00aa00ffff0000ffff00000000000000000000ffffccccf0f0c0c00000000000000000aaaaaaaaaaaaaaaa0000000000000000
  | 0, 2 => 0xffffffffffffffffffffffffffff0000ffff0000ffff000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffeeccfaf0eac0ffffeeccfaf0eac0ffff000000000000ffff000000000000ff00aa00aa00aa00ff00aa00aa00aa00ffffffffffff00000000000000000000ff00ee00fa00ea00ff00ee00fa00ea00
  | 0, 3 => 0xccccccccccccccccffffffffffffffffaa00aa00aa00aa00ff00ff00ff00ff000000ffff0000ffff0000ffff0000ffffffffccccffffcccc0000000000000000ff00ff00ff00ff00ff00ff0000000000ffffffff000000000000000000000000ff00ff00ff000000ff00ff00ff00000000000000ffffffff00000000ffffffff
  | 0, 4 => 0xfffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0000000000000000000000000ffffffff0000fffffffffffffffffffff0f0f0f0ff00ff00f000f000ffffccccffffccccffccccccffccccccffff0000ffff0000ff000000ff000000ffff0000f0f00000ffff0000f0f00000fffffffffffff0f00000000000000000
  | 0, 5 => 0xffffccccffffccccffffccccffffccccffffffff00000000ff00ff0000000000aa00aa00aa00aa000000000000000000aa00aa00aa00aa00ffffffffffffffff0000000000000000ff00ff00ff00ff00ffffffcc00000000ffffffcc00000000ff00cc00ff00cc00ff00cc00ff00cc0000ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 6 => 0xffffffff00000000ffff000000000000000033330f0f3f3f000033330f0f3f3fffffcccc00000000ffffcccc00000000ff00ff00ff00cc00ff00ff00ff00cc00ff00ff00ff00ff00ff00cc00ff00cc00ff00ff0000000000ff00ff0000000000ff00ff0000ff00ffff00ff0000ff00ffff00ff00ff00ff000000000000000000
  | 0, 7 => 0xff55ff55ff55ff00ff55ff55ff55ffccccccccf0f0f0f0ccccccccf0f0f0f0ffffffffffff0000ffff0000ffff0000ff00ff00ff00ff00ff000000ff000000aaaaaaaaaaaa0000aaaaaaaaaaaa0000ffffccccf0f0c0c0f0f0c0c0f0f0c0c0aaaaaaaaaaaaaaaaaaaaaaaa000000000000000000000000ffffffffffffffff
  | 0, 8 => 0xff00ff00ff00ffff00ff00ff00ff00000000000f0f0f0fffffffffffffffff55555555555555555555555555555555aaaaaaaaaaaa8888aaaaaaaaaaaa8888aa00aa00aa00aa00ff00aa00ff00aa00ffffeeccaa00aa00ffffeeccaa00aa00ffff0000ffff00000000ffff0000ffffffffccccff00cc00ffffccccff00cc00
  | 0, 9 => 0x55ff55ff55ff55ff00ff00ff00ff00ffffffffffffff0000ffffffff00000000eecceecceecceeccffccffccffccffcc00000000ffffffffffffffff000000000000ffff0000ffff00ffffff00ffffffffff0000ffff0000ff00000000000000ffff0000ffff0000ffff0000f0f00000ffffaaaaaaaaaaaaffffaaaaaaaaaaaa
  | 0, 10 => 0xffffffccffffffcc0000000000000000ffffeeeefafaeaeaffffeeeefafaeaeaffffffffff000000ff000000ff000000ff00aa00fa00aa00ff00aa00fa00aa00ffffccccffffccccffffcccccccccccc0000ffffffff00000000ffffffff0000ffffffffffffffffff00000000000000ffffccccffffcccccccccccccccccccc
  | 0, 11 => 0xff00ff00ff00ff0000ff00ff00ff00ffffffccccccccccccffffccccccccccccffffffffffffffffff000000ff000000ffff00000000ffffffff00000000ffffaaaaaaaaaaaa00000000000000000000ffffccccffffccccffffcccc00000000aaaaaaaaaaaaaaaaaaaa0000aaaa0000ffcceecceecceeccffcceecceecceecc
  | 0, 12 => 0xffccccccffccccccffccccccffccccccf0f0f0f0f0f0f0f0fff0fff0fff0fff0ff00aa00aa00aa00ff0000000000000000ffff0000ffff0000ffff0000ffff00ffffffffffff0000ffffffffffff0000aaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a00000ffffffffffff0000ffffffffffff000000000000ffffffffffffffffffff
  | 0, 13 => 0xffffffffffffffffffff0000ffff000055005500550055000000000000000000fff0fff0f0f0f0f0fff0fff0f0f0f0f0aa00aa00aa000000aa00aa00aa000000ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000aaaaaaaaaaaaaaaaffffffffffffffffffffffffffffffffffffffff00000000
  | 0, 14 => 0xf0f0fffff0f0fffff0f0fffff0f0ffffffffffffffffffffff00ff00ff00ff00ffffffccffffffccffffffccffffffccffffeeeeaaaaaaaaffffeeeeaaaaaaaaffffffff00000000ffffffff0000ffffaaaaaaaaaa00aa00aaaaaaaaaa00aa00fffffffff0f0f0f0fffff0f0f0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0
  | 0, 15 => 0xf0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5ffffccccfcfcccccffffccccfcfcccccffff0000fafa0000ffff0000fafa0000ccccccccffffccccccccccccffffccccff00ff00ff000000ff000000ff000000ccccccccccccccccccccccccffffffffccccccccccccccccffffffffccccccccccccccccffffffffccccccccffffffff
  | 1, 0 => 0xf0f0f0f0f0f0f0f0ffffffffffffffffffffcccc000000000000000000000000fffff0f0f0f0f0f0fffff0f0f0f0f0f0f0f0fffff0f0fffff0f0f0f0f0f0f0f0ffffffffffffffff000000000000fffffffffffff0f0fffffffffffff0f0fffff0f0fff0f0f0fff0f0f0fff0f0f0fff0ff00ff00f000f000ff00ff00f000f000
  | 1, 1 => 0xffffccccffffcccceeeecccceeeeccccffffff00ffffff00ffffff00ffffff0000ffffff00ffffff00ffffff00fffffffffffafaf0f0f0f0fffffafaf0f0f0f0ffffffffffffffffffff00000000000000ff00ff00ff00ff00ffffff00ffffff55555555555555550000000000000000f0f00000f0f00000ffff0000ffff0000
  | 1, 2 => 0xaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaff00ff00ff00ff00ffffffffffaaaaaaaaffffffffaaaaaaaaff00aa00ff00aa00ff00aa00ff00aa00fffffffffafafafa0000000000000000ffffccccffccccccffffccccffccccccffffffff00000000ffffcccc00000000aaffaaffaaffaaffaaaaaaaaaaaaaaaa
  | 1, 3 => 0xf0f0000000000000f0f0000aaaaaaaaaaaaaaaaffffffffaaaaaaaa000000000f0f0f0f000000000f0f0f0fffffaaaaaaaaaaaa0000000000000000ffcceeccffcceeccffcceeccffcceecc000000000f0f0f0f0000000000000000000000000000000000ff00ff00ff00ffffffffff00000000ffffff0000000000
  | 1, 4 => 0xaaaaaaaaaaaaaaaaaa00aa00aa00aa0000ff00ff00ffffff00ff00ff00ffffff0000ffff0f0fffff0000ffff0f0fffffaa00aa00aa00aa00aaaaaaaaaaaaaaaaffffccccffffccccaaaa8888aaaa8888fffffffff0f0f0f0ffff0000f0f00000ff00ff00ffffffffff00ff00ffffffff00003333000033330000333300003333
  | 1, 5 => 0xffffff00f0f0f000ffffff00f0f0f0005555555555555555550055005500550055555555550055005555555555005500ffff0000fff00000ffff0000fff00000aaffaaaaaaffaaaaaaffaaaaaaffaaaa55005500550055005500550055005500ccccccccccccccccffffccccffffccccccccccccffccffccccccccccffccffcc
  | 1, 6 => 0xff00ff00ff00ffffff00ff00ff00ffff00ff00ff55ff55ff00ff00ff55ff55ffff00ff00ff00f000ff00ff00ff00f000ccccccccccccccccccccffffccccffffffffcccc00000000cccccccc00000000ffffffffff00ff00ffffffffff00ff00aaaaaaaaaaaaaaaa0000aaaa0000aaaa00333333003333330033333300333333
  | 1, 7 => 0xaaffaaffaaffaaffffffffffffffffffffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000fff0fff0faf0faf0fff0fff0faf0faf0aaaaaaaaaaaaaaaaaaffaaffaaffaaff000000000f0f0f0f0f0f0f0f0f0f0f0fffffccccaaaa8888ffffccccaaaa888800000000ffffffff00000000ffff0000
  | 1, 8 => 0xff00ff00aa00aa00ff00ff00aa00aa00ff55ff55ff55ff55ff00ff00ff00ff00ffffaaaafafaaaaaffffaaaafafaaaaaaaaaaaaaaaaaaaaaffaaffaaffaaffaaaaaaaa00aaaaaa00aaaaaa00aaaaaa00ccccccccccffccffccccccccccffccffaaffaaffaaffaaff0000000000000000ffff0000ffff0000ffff0000aaaa0000
  | 1, 9 => 0xfffffffff0f0f0f0ffffffffffffffffffffaaaaffffaaaaffffaaaaffffaaaaffff0000aaaa0000ffff0000aaaa0000aaaaaaaaaaaaaaaaffffaaaaffffaaaaccccccccfffffffffffffffffffffffffffffcfcf0f0f0f0fffffcfcf0f0f0f000000f0f0f0f0f0f00000f0f0f0f0f0ffffffffffffffffffffffffff0f0f0f0
  | 1, 10 => 0xccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00aaaaaaaaaaaaaaaaaaaa8888aaaa8888ffffcccccccccccc0000000000000000ffeeccccffeeccccffeeccccffeeccccf0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3ccccccccffffffff0000000000000000
  | 1, 11 => 0xff00aa00ff00aa00ff00aa00ff00aa0000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaafffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0ff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000ffffffffaaaaaaaaaaaaaaaa00aa00aa00aa00aaff00ff55ff00ff55ff00ff55ff00ff55
  | 1, 12 => 0xff00ff0000000000ff00ff00000000f0fff0fff0f0f0f0f0fff0fff0f0f0f0fff0f0f0f0f0f0f0fff0f0f0f0f0f0f0ffffffffff000000ffffffffff00000055555555555500005555555555550000ffffaaaaaaaaaaaaffff000000000000aaaaaaffaaaaaaffaaaaaaffaaaaaaffaa00aa00aa00aa00aa00aa0000000000
  | 1, 13 => 0xffff0000ffff0000ffff00ffffff00fffffffffffff0fff0000000000000000000ff00ff00ff00ffffffffffffffffffffffffffffffaaaa0000000000000000ff00ff00ff00ff00ff00000000000000ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffcccccc00000000ffcccccc00000000
  | 1, 14 => 0xffffaa00aa00aa00ffffaa00aa00aa00ffffff00ffffff00ff00ff00ff00ff00ffffffffffffccccffffffffffffccccffffffffffffffff00ff00ff00ff00fff0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5f0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffaa0000ffaa0000aaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa0
  | 1, 15 => 0xff00ff00ff00ff00ffffffffffffffffccccccccffffffffccccccccccccccccff00ff00ff00ff00ff00ffffff00ffff00ff00ff00ff00ff0000000000000000000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000ffffffffff00ff000000000000000000
  | 2, 0 => 0x55555555555555555555555500000000ffccccccffccccccccccccccccccccccffffffffffffffffff00ff0000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa00005555555555550000555555555555ffffffffff00ff00ffffffff00000000ff00000000000000ff00000000000000
  | 2, 1 => 0xff00ff00ff00ff00ff00ff00ff00000000ff00ff00ff000000ff00ff00ff0000ffffffffffffff000000000000000000ff00ff00fa00fa00ff00ff00fa00fa00ffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa00ff00ff00ff00ff00ff000000ff0000ffccccccffcccccc0000000000000000ff00ff00ff00aa00ff00ff00ff00aa00
  | 2, 2 => 0xffff000000000000ffff00000000ffffffffaaaaaaaa0000000000000000ffaaaaaaffaaaaaaffaaaaaaffaaaaaaaaaaffffaaaaffffaaaaffffaaaaffff000000000000ffff000000000000ffff0000000000000000ffffffffffff0000ffffff00ff00ff00ff00ff00ff00ff00aa00aaaaaa00aaaaaa00aaaaaa00aaaa
  | 2, 3 => 0xffffffff00000000ffffeeeeffffeeeeffffeeeeffffeeeeaaaaaaaaffffffffaaaaaaaaffffffffffaaffaaffaaffaa000000000000000000000000555555550000000055555555ffaaffaaffaaffaaffaaffaaffaaffaa0000000000000000555555555555555500000000000000000000ffff0000ffff
  | 2, 4 => 0xff00ff00ff00ff00aa00aa00aa00aa00ffaa0000ffaa0000ffaa0000ffaa0000fffffffffff0fff0fffffffffff0fff0ffffffff00000000ffffffffffffffffffffffaaffffffaaffffffaaffffffaaff000000ff0000000000000000000000ffffffffffffffffffffaaaaffffaaaaffffffffffffffffaaaaaaaaaaaaaaaa
  | 2, 5 => 0xffffffff0000ffffffffffff0000ffffffffffffffffff00ffffffffffffff0000550055005500550055005500550055ffffffffffffffffffaaffaaffaaffaaffffaaaa00000000ffffaaaa00000000ffffffffffffaaaaffffffffffffaaaaffffffffffffffffffffffffff00ff00ffff0000ff000000ffff0000ff000000
  | 2, 6 => 0xffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffff0000ffff0000ffffffffffffffffffffffffffffffff0000ffff0000ffff0000aaaa0000aaaa0000ffffff00ff00ff00ffffff00ff00ff00ffff0000000000000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x180802004
  | 5, 0, 0 => 0xc280200811426120601422a0307808200450183c0401072834180505829406020082410a03038180a045
  | 6, 0, 0 => 0x1380c0c050581014e00018040a1d1302180001060142a250530002601060142a1160000c04240282c08c000188c440c0581180003108040a151030003e0301078180460000c020c0e87010c000980418050584580013008300a110430002c1b060142a1a60004c320c0285422c00018080215020258000f010042a180230002e16008300a156
  | 6, 0, 1 => 0x58020c028e434c001c0085c0c0282d8002f1b80418150530000602008546c0460000c3c0c0287408c001a808680c0a81180003010cc18150e30005e16008302a1a60188464060285408e00010c418050a81180003010900a151830005e021703016046000085c0c028105ac001600c042b060158002a010a418150230002c0c02854501a6
  | 6, 0, 2 => 0xd404010611008c0001808860c0281180038018bc041e063000064201004180460000c020c0285482c0020008640c0a8118000317888180b0230000602060147e0460000c1e020082c08c00010047c150c011800030780802040430006a3d008302a0460000c043c0605438c000188402051d811800030100474150230000602008544c1c6
  | 6, 0, 3 => 0xe00602090300ac001380c041e0281180013060142a2808b000062f0104818046001300401060142ac00018300a0b2581180001250300a150d30000649008142a2660012026010601422c00018088e0c028558004601808020504300c042119014160470004c020c0291422c000188432050a8118002701808021c0430000621008142a116
  | 6, 0, 4 => 0x1808aa0c0282c08e000180842540281180003108180a0b023000060f010048a0460000c041e0601408c0029858020c0a86980001060142a520230000602288300a0b60007c70030107818c001b80418500a8298002f09804181508b0000602060149e046000081a0c0282c08c002700802050a89980003011343c0c0230005c0c0282c3a046
  | 6, 0, 5 => 0xc240c0287408c00019780412060118003801808860c02b000065d06014160a6000e0060f010042ac001380c045402811800030b0040a15133000b801060142a0460004c020c02844b6c002d008020c0a869800380187818050eb000060200830b21c60000c1e020a8a008c0001808b0120601180003010a418152bb00006560780802046
  | 6, 0, 6 => 0xc04650601408c001c00c044d0f03180003060142a64023000c613090300a0460000c0401029884cc001708818050a8c180001060142a6108b000c013008300a15600058020c0285434c000180818050a97d80002170300a0b023000bc13008302a11600058020c0282c34c000b00418050d0218002e110300a0b0230000602060a038086
  | 6, 0, 7 => 0xc04120601408c000b00418052286980013008300a3b08b0007003010300a4f6
  | 7, 0, 0 => 0x8020c029c830047001c40437008142a0470000c5e4801004180470009c062f01054500470000c5e02009c02a0470000cde02008302a1c70000c040106014086e70000c020c028543a117000e00602368040a1570000c041906014d8047018080255060142a0480000cd60c02854d4047001a44e03010040a047001a02c01060142a1a70009c0602338042a0470000c0466008142a047
  | 7, 0, 1 => 0x1e40602008302a0470000c320c028543a0470000c04010614016047000002601060142a1160000818780a8a0300470000cde0106014b20a70000cbc0200830080870000c04013b8148a0470000cec0c028543a3070009c0602008142a2070000cea02148302a047000b0700301004180570000c040106140080870000ce82f0100418047001cc0401060142a047001800602008300a157
  | 7, 0, 2 => 0xc0281028543a047000e04e03010142a287000e00602009c00a1570009c060240014160470000c046700830160470000c04013f8142a0470009c067e010042a0470009c067d008142a0470000c5e020d8302a04700008020c3e054300470000c047b060142a0470000c0401061e82a0470000cbc0200830160470000c046700830080870018c2601060147604700008020c028ec30047
  | 7, 0, 3 => 0x86e0106014b2047001180602008142a047001a00401060148a1a7001a40602008300a0470018d0a13008142a04700214040102854300470000c5e020602c5004701808020c0282c081180000c0401420142a0470000c0401060142a837002080601028543a0470007cd23801808020c70000c5e02060a0080870007c7003008302a1d70009c060200854081c7000e006480100418057
  | 7, 0, 4 => 0x9c04010282c300470000d1802008142a0470000d1601060142a0a7001a00401380142a1a700008ec0c0282c300470009c040102860080870000c040c02855140470009c06020081408897018d40401030302a0480000c6a01060543a047000e006020d8300a1570000c0488008142a0470000c041b06014720470021c3e03010042a0470000c040106054341c70000c04010605408867
  | 7, 0, 5 => 0x1a0041b060142a1a70009c0602008142a9370000d2402008302a0470005cd002008300a157000bd2202008302a04700004180522874300470000c04010602c081c71380c0432030142a0480000c040c02a4050047000e006020601416287000e04e0317808021570000c04010623c2a0470000d1c0c028551a0470000ca602008302a0470000c04010601038087000e006020601450087
  | 7, 0, 6 => 0xc02050a8753a0470000c040106014089c70000c049b4a0302a0470018c2601060142a1170000c040102854089a70000c040c028e4500470000c040c0282d32047002600401060142a0470000c0c0c0282c080a70000d1c67030302a0470009c060202a5c500470000c04770285450047000e00401061e02a1870000c040c02a58500470018c4e13008142a0470025406024a0300a047
  | 7, 0, 7 => 0xc640c0282c3a0470000c043c060141604700008ec2e0601416047000086e01060148a047000e00602008300a2d70000c040106055460470000c04a2008142a0470009c060200814e40470000c04a106014160470021c7003010040a4570000c040106115400470000c024a060142a047000e0062f01004180870000c0401028553e0470000c043c0601408087002780602008300a047
  | 7, 0, 8 => 0xc0401028554a0470000c040106054383070000c5e02009dc2a0470000c042100814160470018c2601060141604700004440c02854300470009c06020081476047001a47003008300a1d70000c025d060142a0a7001a0040c02854501a70000c042100814080870018c260106014080870018c2619060142a047000e00602008300aa47000e0062f01004180b70000c041e060142a047
  | 7, 0, 9 => 0xc04010601556047000300a1514074300470000c040c02aa850047000e006a901004181570000c040c02855323070000c040c0282d1a0470021cd203010040a0470000c0401062a02a0470009c0401170142a0470021c0601028543a0470000c040106014761170000c020c02a9c3a0470007c7002008302a1870000c043c060142a0470000c5e0200830720470000c040c028554c047
  | 7, 0, 10 => 0xc040106055600470009c06023b014160470000d5e02008142a047001a05e02008302a1a70000c0401060155c047000e00602008300a3970000c0401060155a0470000c046703030160470009c06ac008142a0470000c041906014760470000c0c0c0282c3a04700008020c028544a0470007c0602008308a047000e00602009dc0a15700000060f010042a046000d404010605430047
  | 7, 0, 11 => 0x18d4040106054081c80021c7003010142a287018080c0c0282c081a80000c040c0a8a1400470009c0601029143a047000045c22060142a04700008022e06014160470000c040c028556c0470000c020c029643a0470009c06025a8142a0470000c0401062d02a04700008022e06014080870000c0401062cc2a047002c8640c028543a0470000c020c028756204700008ec2e060142a307
  | 7, 0, 12 => 0xc04bc008142a0470000c040106015760470000c040102855740470009c0602008142a11700008022e060142a0470000d7202008302a047000d40401190302a047001a47003010781805700008020c02855700470000c5e6f008302a0a7000bc020c0a874300470000c04b7060142a0470000c5e0200831540470000c0401061f02a0470000c5e02008312e047000086e0c0285450047
  | 7, 0, 13 => 0x7c0602060545004700008020c02b0c30047000bc0437008302a0470021c700317808021570009c06020c8142a0470000c0401063082a0470000c040c028a008c170000d8001060142a047000e0020c028543a1870009c06023b0142a307000e00602008300aaa7002fc0602008300a047000e00602008300a9770000cda01028543a04700004ee050a87430047002f8020c028557a047
  | 7, 0, 14 => 0xc04760601460087003200602008142a2670000cbc4801004180470000c0467008308a0470000c5e02638302a0470000c04c606014088970000d8a02108040a0470000c040106014161170000c5e3d008302a0470000cbc02008308a0470021c040102854300470000c040106014220870000c0419060142a1170000c0401061408a0470009c0601110142a0470000c04c4008300a047
  | 7, 0, 15 => 0x1380401060142a1a7000d4040106054081a70000c043206014e40470000c5e0206114500470000c047606014163070000d9435010042a0470000c0401060142a11717808023206054081a80009c0635010042a0470000c04190601408087000e00437008300a1570000c9001060143a0470009c06050a8a03a0470000c0270028543a047000e00602008302aa070000c04010285592047
  | 7, 1, 0 => 0x33c0602008142a0470000c5e024a0302a0470000c0419060142a0470007c700301004180b70009c0401029143004700058020c028543004700008020c02964300470000c360c028543a0470000d9ccd008300a0470007c70030100418087000e006cc01004180570032c0602008302a0470000c0413090300a047000e00602638300a1570000c041906014160470000006020083038086
  | 7, 1, 1 => 0xcbc0206054500470000c04d2008302a047002080602008142a0470000c040c28054500470000c5e020083088047002c8043206014e40470000c1805058a03a0470009c062f008543a047000e0060200878180570000c5e0200b442a0470000c040106114081c70009c068e030142a047000e00602060148a28700008022e060154e0470000c1805140740808700008020c0a86008d07
  | 7, 1, 2 => 0xd1c0606014160470000c04010635c2a047000e0062f01004184570000c043c060148a0470000dac0c02855aa047001a470270180802057000e00602330040a157000e04e03008142a1d70000d1c0606014080870009c06021901416047001a4060206014500470018c0621008142a0470000c0467060545004700008da0102854300470000c5e0200831a80470000c04010605408d37
  | 7, 1, 3 => 0xc041b06015c00470000c040c02855be0470000c04010282d3a0470000c020c02855bc0470000c040106015ba0470000c0421008148a0470018c2601060148a0470000c04016e0142a0470009c0602008154e0470000c04db060142a04700008020c02855b41a70000c040102a74080870000c020c02874082d70000c040c028a1b20470009c060200815860470000c04d8060142a047
  | 7, 1, 4 => 0x3900432060142a0470000c040106015c6047018bc04010602c081a80009c060203014160470000c040c0a8a0081c70000c02770282c3a047000e00601060143a087000e0f2030100418157018bc040106010340880018c9013008300a0470000c04e2008300a0470009c04050a8a0300470000c0277028740808700008027002854300470000c040106015c20470000006020f0300a046
  | 7, 1, 5 => 0xc04e8008302a047000e00602440040a1570000c040c0282dce0470021c3e3801808021570000c042e06014160470000c0401730142a04700058020c02854081a70000c040c028a0088970021c06020081416047000e0065e01004181570021c06020081408087002c84e02190142a0470000c04e5008142a04700008360c02854300470000c0476060154e307000e0060106014161d7
  | 7, 1, 6 => 0x4c020c02854340a7003b406023b0300a1570000c2c0106014080870000c6e01060142a0a7000f42601060142a0470000c0401060142aec70000c04eb060142a0470000c040168855400470000c042102854500470018c260c0285450047001a0020c028543a1a7003a806e9008300a1570000c2c01060142a1a70000c5e02198302a0470000c0401090300a04700008022e060148a047
  | 7, 1, 7 => 0xc2c01060142a0470000c5e021e0302a0470000c040c029c8500470000de201060142a0470000c020c02aa83a0470009c060200815e00470000c020c02a5c3a047000bc04010602c30047000e00602008302a1c7000085c0c0285408307000bc040106060080870000c2c0106014160470000dde01060142a047000e04e02008142a1870009c0602008142aee70000c040c02aac50047
  | 7, 1, 8 => 0xc0419060148a0470000c040c0282de80470000c0476060148a3070000c0423008302a0470000c020c3c0543a047000085c0c02854500470000c0401798142a0470000c042b06014160470000c0401120142a0470000c0401790142a0470000c4601110302a0470000c0401060148a117000e006020f0300a157000e00602008300a8970000c040c028ec500470000c04010605408d07
  | 7, 1, 9 => 0xdee02008300a0470000d0a2f010042a0470000c9002008300a0470000dec06060142a047000e00602008300a7270009c04013c054300470000c1805228a03a0470000dac0c0282c3a047000b00602008300a0470000d8e0c028543a047000e006020f0300a047003d46a02008302a047000e00602060152e287000e00602108040a15700008360c02854081a7000e0c613008300a157
  | 7, 1, 10 => 0xc047606014602d7000086e3c060142a047000e006023b0300a0b70000c0412060142a0470000c5e0f010042a0470000d1c06060148a0470000c0c0c02855f60470009c062f010041604700008020c02855f4f97000e00401170300a15700008640c0285408f870009c062f01004080870000d280c028543a0470000c047606014082d70000c040c0285450117000e00602008300a3b7
  | 7, 1, 11 => 0xc040106016060470000c040106016040470000c04013b81408087004040432060142a0470000c05000601416047001a40601060143a047003fc0602158300a15700008020c7f054300470009c06020081472047000002c01060142a1a60000c04fd060142a047000e00601060148a1d70000c0277029143a04700000042e06014160460000c040c02855e8fc7000e006026200418057
  | 7, 1, 12 => 0xc04010605409097001a0040106014340870000c0508060142a0470004c020c02854081170000c0401060160e04701808020c0282c340a80000c0401060152c04701808020c02868140880000c0401064182a0470000d5202008302a0470000c040106015200470000c050506014160470033c7003010040a1570000c04013b81416047000e006020c8300a1570000c04010601608047
  | 7, 1, 13 => 0xc0505060142a3070000c020c02874088970000c5e02008553a0470000c0401060142b0d70009c0602860142a0470000c04f606014160470000c040c02a9c500470000c050b008300a0470000c040c02856140470000c04e60285450047001a0040106014161a70000c2601060142a1170000c5e020083038087001a47003010300a2870000c020c0a874081c7000e0060c02854501d7
  | 7, 1, 14 => 0xc020c02854960470021c062f010042a0470000c18054b8a03a0470000c0401060152e04700178040106054300470000c020c02c403a0470000c050f060142a0470000c040c028561c0470000070030107818056000e0068e030300a15700004180505874300470009c0437008142a047001a406020f0300a0470000c040106014225b70000c02050a874082670000418050e86008087
  | 7, 1, 15 => 0xe00602158300a0b70004c020c02856260470000c0401288300a157000000602090300a0460000c900206014500470000c04010f0300a0470000c04010601408c17004480602008300a1570000c9002090300a0470000d0a5e010042a0470000c0511060142a0470009c062f010048a047000e00602008300aa770018c020c02854c2047000e00602190300a0b7
  | 8, 0, 0 => 0x8020c0285450180240000602008300a157381200003010045c0c02854090001380c040102854081a80000cde02008300a0b02400006480104c020c02812000b20100418050a8600900001808020c02854091680000c0515008300a15024000066f01004180502022000270180802050aa74090000180418058a0543a04800000062f0100418450238000602008300a157d012000030104c020c02914090001380c0401030142a048
  | 8, 0, 1 => 0x60233804181502380006023b004180522812000030100418050206811000590080232060142a0480000c0401060142b1802400000032f008020c0a811c000001808020c2805408e00018080206060141604800000060106014161d02380164030100418053901200003008300a150ec5c090003400c5e02008302a0480000c0401030300a040440012a02008300a150c012000001c00c0401060148ae000000c020c0287408087
  | 8, 0, 2 => 0x4e02008142a1802380006023b0300a15020c200003010041805228101500001808020c02854091c80000c0401060142b1b024000071a008300a150e8120002701a38040102854090000000c5e0206054500470000c0401060142a0408c0000602098300a15140120000301004180505810350001c1a00602008300a1580018c0413008300a150240000602008300a158c8120006801808020c028e409000001a40602008300a047
  | 8, 0, 3 => 0xc040c02c802a2802400070038f808020c028560000347008020c0282c090005909c0602008142a0480007c7003010041815024000071e17808020c0a812000030100418050abd009000018bc0413008302a0480000d1c02008300a04044000000301004181502071c00e401808020c0285409000000e00602060142a2870000c0401060163a150240004e03010040a15020c2000036700818050a8a00900001808022b060142a048
  | 8, 0, 4 => 0x700317808020c0ab8000003010f018050a811c000301004180505810610001c00c0413008300a1580000e4602008300a150240000602008300a150248a000274a80c04010285409000750e00602008300a1580000e4202008300a150240004e03010040a15140120004e01808020c02854090003180c020c028543a0480000c040106014083004400006d6008300a150e81200003011d818050a8a0090000000c04010601408897
  | 8, 0, 5 => 0xc0401060141628024000062f011d8020c0a8120000301004180514010110001c00d9c02008300a158001a470030100418050ac000062f0100419200a81200003010300a15140101500001808020c029143a0480000c0526008300a150240000003010300a9714011c000301004360c02854090000000c0421008142a04700000c613008300a150238024a270180802050a81200003010c80c0c02854090009200c0401060142a048
  | 8, 0, 6 => 0x3fc0602008300a1502400070030100418050a82a0000337808020c029140900001808020c02856260480000c048b008300a150240000602008c818052281200000010045c0c0285408e00348e00602008300a0480000c0528008300a150240007003011d8020c02856000030100418050a811f90001c00c020c028543a048003204e03010040a1502400070030100418059005600003011b40232028540900001808020c028564e048
  | 8, 0, 7 => 0xc5e02008302a180240004e030146802050a812000030100418050a811f10003180c040106014760480000c5e02008302a1d02400000030100418050a845c00b201808640c0285409000018080305060142a048000000601060148a1d02380252030100418050a8120000301006000c028540900001808640c0285408308000004e03010040a0b0238000003011d8180505811c00001380c04010281010e000180818050a8a03a048
  | 8, 0, 8 => 0xc04f6008300a1502400254030100418050a8120003801808020c028543b000019bc040c0285450048003b40602008300a150240000602008300a158b81200003010300a151439c09000019200401060142a0480000c04013b8142a1d02400000030106418050a811c00030980418050a8101500001808027002854081a80000006023b0300a15183800062f01004520c0a81200003010c818050a8a0090003400c020c028543a048
  | 8, 0, 9 => 0xc0401060148a04184000700301004640c028560010101808020c02854090003180c0401060142a1180000c5e6f0100418150240000601060142a1d6a812000631380c0401028540900001cac0401060142a0480000d1c02008300a450240000602008300a157d81200002008300a150c011f30000000c18050a8a03a0470000cd602008300a1502400006ce0125018050a812000000f8e00602008302ae000b80c0401060142a048
  | 8, 0, 10 => 0x602190300a0b0238000003009dc0a150e811c00030100418050a9840900034008020c02854300480000c040c02855e828024000c6030100418050581200003014b0020c02854090000180802c7060142a048000000602008142a9d023800c603010041805020220006301808320c0285409000018bc0401030302a0480000c0416008300a150240000613008300a150e8120000001a380c0c0285408e00019780413008302a048
  | 8, 0, 11 => 0xe00602008300a0b024000700301004560c028560003801808020c02810110000180818050a8a0083080000cec01060142a1d02400006010601640150e812000004380c04010285408e0301004640c02854080a90000d1c02060142a2802400070270180802050a81200000348e00602008300ae0001808020c028565a0480000c04d6008300a1502400000380180418050a875c0003010041805228a009000018bc040106054081a8
  | 8, 0, 12 => 0x1a00602008300a150d4000062f010041815020720003801808020c028546100001808020c0285408f98001a00401060142a040d40019c02008300a150c0120012e01808020c028540900001808020c02a5c2a04801808020c02854081a054800700347008020c0285600003010300a1514011f9000000bc04010605430047001bc0437008300a1502400000030b00418050a811c0003008300a150e8101500001808020c02810602d8
  | 8, 0, 13 => 0xc0232060142a1d0240000476008b818050a8120000398808020c02854090000000c040c0282c50047000004e03178080215023801fe3801808020c02856000000180818051401010e0001808020c028553204800008020c0285430040540000601030300a150202a000030100418050a812610009780c020c028543a048000e00602008300a151440000601060142a1d0c012000000192004010601408e004a80c5e02008302a048
  | 8, 0, 14 => 0xc020c02856681d024000003801808020c02821c013301808020c02854090007a80c5e02008302a0480000c0206060142a1d0240004e030108402050a812000030146818050a8a00900001808260106014160480000e3e02008300a150240000602008300a1546812000030100418050ab540900001808260106014080880018c0602008300a45024000066b010300a1514012000030100418054b8a00900001808020c0285664048
  | 8, 0, 15 => 0x20c028543a18023800000301004180555011c000001808020c02a5c08e00001a00401060142a1a70000cde021e0300a15024000700301468020c02856000030100418059b0540900001808020c02854340a80000c0476008300a0b024000c603010300a151401200003011d8020c02810110001c00c0401060148a048000000602009dc0a150238000602008300b350a8120006901808020c0285409000000e00602008300a0b7
  | 8, 1, 0 => 0x18081805228a008e0001808ec01060154e0480000c040106014161d02400000030131c18050a811c009501b380401060140900001808020c02874080880000c040c02a5c2a2802400006be0100418050a812000383180c0401060142b0005900c020c028543a048000e00602060142a2802400006020086418050a81200003011d8020c02854610000180418050a87408308
  | 9, 0, 0 => 0xc040c02854500470000c0401060148a0471c00c0401060142a0483180c0401060142a0480180a3401060142a0480000c040106014160470000c040106014080870009c0602008142a0474a80c0401060142a04801808020c028545004801808020c028540830801a380401060142a04801808020c02854081a80000c020c028543a047019bc0401060142a048018080232060142a048
  | 9, 0, 1 => 0x1808020c028543a04801808ec01060142a04801808020c02c802a048000e00602008300a157018082601060142a048
  | 10, 0, 0 => 0xc0401060142a047
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 67
  | 7 => 76
  | 8 => 85
  | 9 => 76
  | 10 => 67
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcdb00ffffcd983ff6f0000fc0000000000000003fff00000e3e0f1cf3f0f0f1e3fc38cfffffffffffff0000000000000ffff000000000ffffffffc00000000ffff00000ffff00003fffffc00fc00fff000000fffc3fff000000000fdbf00000000000000
  | 0, 1 => 0xf00f0fffff1e3ffc0f039c039cfdbfa0000000000000ffff0000000000000000000000e3e00000fe0fcff00fe033fc0f00000000cdb000000cd98333600000ffff00000000000000000000000000f00f00000000000000039c039ccdbca0000000000000
  | 0, 2 => 0xffffffffffffffffffffff0000ffff00000ffff000000000039c039ccdbcacccccd9ab336a00000000fdbf0fffffdfbfff6f0000000000000ffff00000000000000000cdb000000cd9833360ffffffff00000000000000000000000000fdb000000fdf83ff60
  | 0, 3 => 0xe3e0f1cf3fffffffffffff00000000cdb000000fffc3fff0ffff0000fffff0000ffffc00000000fffff1cf30000000000000fc00fc00fff000000fffc00000ffff0000000000000000000000fc00fc00000000000fffc3fff00000fffffffff000000003ffff
  | 0, 4 => 0xffff0000fe0fcffffffffffc0fffff0000fe0fc00000000000000000fffffffff0000fffffffffffff0000fe0fc0000fffc3fc000000fffff1cf3f0f0f1e3ffffc0000ffff00000000000003fff00000000000000ffff00003fc0ffffffffffe0fc0000000000000
  | 0, 5 => 0xfffff1cf3fffff1e3fffffffff0000000000000fffc0000000000000cdb00000000000000000000000cdb00fffffffffffff00000000000000000fffc3fff0fc00000000000ffffffffc00000000fc00f1c000000f1e03fff003ff03ff000ffffff0003c000f
  | 0, 6 => 0xffff000000000ffff000000000ffffffff0ff0f00000e1c003f00000000000000fffff1e3c0000fc00fc00f1c000000fffc3fff0fc00fc00fff000000f1e03fff0fc000000000000000fffc00000fc0003ff000ff0000fffc0000ffc00fc00fff000000000000000
  | 0, 7 => 0xffffffff324ffffff3267ccc9f00000000fe0fcf0f0f1e3ffc0fffffffff00000ffff00003fffffc00fc00fff00000000003fff0039c039c00000cccccd9ab336a00000000f00f0ff00f0033fc0f039c039ccdbcacccccd9a800000000000000000fffffffffffff
  | 0, 8 => 0x3ff03ff000ff0000fffc3fff00000ffff01f03ffffffffffffffc63fc6332435333332654cc95039c039cc18c2cccccd9ab336a00000000cdb000000cd983fff000000000cdb00fffffdfbf33600000ffff000000000ffffc00000000fc00f1c00fffff1e3ffff0
  | 0, 9 => 0xffffffff324ffffff0003c000fffffffff00000ffffffffc00000000e3e0fdff3f0f0ffffffffc0000fffffffffffffffffc0000ffff0000fffffffffffffc000f0000ffff0000000000000000000000ffff00000ffff00003fc0f039c039ccdbcaffffcd9ab336a
  | 0, 10 => 0xfc00ffffffff30000000000000039c039cfdbfafffffdfbfff6ffffffc0000000000000003fff000000000cdb000000cd983ff600000fffff1cf3fffff1e3fc38cffffffff000000000ffffffffffffffffffffff00000000000000000fffff1cf3f0f0f1e3fc38c
  | 0, 11 => 0xfc00fc00fff00ffff0003c000f0000e3e0f1cf3fffff1e3fc38cfffffffffffff000000003fff000000000fffffffff000000000039c039c0000000000000000000000fffff1cf3fffff1e3c0000039c039ccdbcacccc00003336a0000e3e0fdff3f0f0fdfbff3ec
  | 0, 12 => 0xffe0f1cf3f0f0f1e3ffffce3e00000fe0fcff00ffff3ffff00000000cdb000000000000000fc0003fffff00fffffffc0000fffffffff00000fffffffffffff039c039ccdbcacccccd9ab300afffffffffffff0000fffffffff00000000ffffffffffffffffff
  | 0, 13 => 0xfffffffffffffffff00003fffffc00fc00324000000000000000ffe00000fe0fcff00ffff3fc0f00000000000000000cd983336003ffffff000ffffff0003fffff000003ff00000ffff00000000f039c039ccdbcaffffffffffffffffffffffffffffffffffc0000
  | 0, 14 => 0xffff0000fffffff00ffffffc0ffffffffffffff0000fffc3fff0fc00ffffffff3fffffffffffff039c039ccdbcafffffdfbf336affff000000000ffffffffc0000039c0000cdb00cccccd9ab3360ffff0000fe0fcfffffe033fc0fffff0000fe0fcff00fe033fc0f
  | 0, 15 => 0xffe30000fe4fdff00fe677fc0f0000e3e0f1cf3fffff1e3fff8f0000039c00000ffff00003ff6f0000fffff1cf3f0f0f1e3ffffffc00fc0000000000000003fff00000e3e0f1cf3f0f0f1e3fffff0000e3e0f1cf3fffffffffc38c0000ffffffffff0f0f1e3fffff
  | 1, 0 => 0xe3e00000fe0fcfffffffffffff00000000000000000000000000e3e00000fe0fcfffffe033fc0fffff0000fffffff00fe033fc0ffffffffffffff0000000000000ffff0000fffffffffffffffc0fffe00000ffffcff00ffff3fc0ffc000000fe0000000fffc3fc00
  | 1, 1 => 0xfffff1cf3fcfcf1e3ff3eefc00fffffff00fffffffc3ffffffff03fffffffffffffffc000fe3fc0000fe0fcffffff9bbfc0ffffffffffffffffff00000000003ff03ff000ffffffffffc000ffc63fc633243500000000000000000000000000ffff00003ffff
  | 1, 2 => 0x3ff03ffcdbffffffcd9bf336f03ff03ffcdbffffff0003c000fffff039ccdbcafffffffff336a0000fc00cdb000000cd983fff0ffff039cffbfe00000000000000000ffe0f1cf3fffff1e3ffffcffff000000000fffff1e3c000003ff03ffcdbffcccccd9ab336a
  | 1, 3 => 0xffff0000000000000003f0039c039ccdbcafffffffff336a0000ffff01f0300000000003f0039c039ccdbca00000000000000000ffe0fdff3f0f0fdfbffffc0000ffff01f0300000000000000000000000000ffff0003c000fffff000000000fffffffc00000
  | 1, 4 => 0x39c039ccdbca0000cd983336003ff03fffffffffff0003c000ffffffffffffff0000ffffc03f000000000cdb00cccccd9ab336a0000fffff1cf3ccccc182b336affff0000fe0fcffff00003fc0ffc00fffffffff0000fffc3ffffffff00000e30c00000e1c00000
  | 1, 5 => 0xfc000000fe000fffffffc3fc0ffc63fc6332435000032640cc90fc63fc0032400333332654cc900000fc0000000ffff00003ffff039c03ffcdbcaffffcd9ab336ffc00fc0032400000032640cc900000e3e0f1cf3fffff1e3fffff0000ffe0ffff3f0f0f1e3ffffc
  | 1, 6 => 0xfc00fc00fffff0000fffc3fff003ffffff324ffffff0003ccc9ffc00fc00fe0000000fffc3fff00000e3e0f1cf3f0f0fffffc38c0000000000000f0f0f1e3c0000fffffc00fff00ffffffffffff0039c039ccdbca0000cd9a80000ffff001f0e30c0f0f0e1c00003
  | 1, 7 => 0x3ff03ffcdbfffffffffffffff0000fffffffffffff00003ffff0000ffff00000000000003ffffffe00000ffbfcff00ffff3ff6f039c039ccdbcaffffcd9bf336f0000ffff01f0300ff01fcc03f00000039cc18c2fffff1e3f336a0000fffffffff000000003ffff
  | 1, 8 => 0xfc000000cdb000000fffc33360fc63fc63fff350000fffc3fff0039c039ccdbcaffffcd9abff6f039c039ccdbcaccccfffebfffa0000039ccdb00cccccd983336a0000e3fff1cfff0f0f1e3fc38f03ff03ffcdbff00000000000000000ffff00000ffff00003336a
  | 1, 9 => 0xffff0000fe0fcfffffffffffff039cffffcdbcaffffcd9abffff0000039c00000ffff00003336a039c039ccdbcaffffcd9abffff0000ffffffffffffffffffffffe3e00000fe0fcffffffe3ffc0f1c1fffff01f03000001fcc03f0fffffffffffffffffffffffc0f
  | 1, 10 => 0xe3e0f1cf3fffff1e3fc38ffffffc00fffff0000ffffffff0fc000000fff000000fffc00000039c039ccdbcaccccc182b336a0000e3e0f1cf300000000000000000fffcf1cf3fcfcf1e3ffffeffff0000fe3fcff00fe1f3fc0f0000fffffffff0000000000000
  | 1, 11 => 0x39c03ff000caffff00028000fffff0000fffff0000fffc00000039c039ccdbcaccccfffff336ae3e00000fe0fcff00fe033fc0ffc00fc00fff000000cd983fff00000000000000000000003ffff039c039ccdbcacccc00028000afc63fc00fff350000fffd7fff0
  | 1, 12 => 0x3ff000000000ffff0003c0000e3ff0000fe0fcfffffe03ffc0fe3e00000fe0fcff00fe033fc0ffffffc0000000ffffffffffff0fc63fc6300000333332654cc95039c039ccdbcaffff00000000003ff039ccdbffcccccd9bf336a00000000cdb000000cd9800000
  | 1, 13 => 0xffff00000ffff0003ffffffffffc00ffffc000000000000003ff03ff000fffffffffffffffffffffffcdbca0000000000000fc00fc00fff0000000000000000000ffff00000fffffffffffff0000000000000ffff00003ffff0000000000000f0f0f1e3c0000
  | 1, 14 => 0xcdb00ffffcd9833360fc00fffffff000000fffc3fff0fffffffff1cf3ffffffffffffffffffffffffffffff0003c000fe3e00000fe0fcff33fe677fc9fe3e00000fffffff00fe033fc0f0000ffff00000cccc00003fffa039c0000cdbc8cccccd9ab336a
  | 1, 15 => 0xfc00fc00fff00fffffffffffff0000ffffffffff0f0f1e3fc38cfc00fc00fff000000ffffffff003ff03ff000ff000000000000003ff0000000ff00000003c0000fffffffffffff000000003ffff0000fffffffff0000000000000fffffc00fff000000000000000
  | 2, 0 => 0xfc63fc633243533333265400000000ffe0f1cf3f0f0f1e3fc38cfffffffffffff0000fffc00000039c039cfffffcccccd9ab336a039c039ccdbcacccccd9ab336afc63fc6332435000032654cc95fffffc00fff00ffffffffc000000000000000000000000000000
  | 2, 1 => 0xfc00fc00fff000000fffc3fff003ff03ff00000ffff0003c000ffffffffffff000000000000000fc000000ffb000000fffc3ff60039c039ccdbcacccccd9ab336a03ff03ff000ffffff00000000f0000ffe0f1cf30000000000000fc00fc00cdb000000fffc3fff0
  | 2, 2 => 0xffff0000000000000ffffc0000ffff039ccdbca0000000000000039cff9ccdbcacccccd9abfffaffff039cfffffccccfffff336a00000000fffff00000000000000000000000000ffffffffffffffc00fc00fff000000fffc3fff0039c0000cdbca0000cd9ab3360
  | 2, 3 => 0xffffffffc0000039cfffffdffbfffffdfbfffff039cfffffffffcccccd9abffffff9cff9cfffca00000000000000000fc6332435000000000cc95ff9cff9cfffcaccccfffebfffa0000000000000333332654cc9500000000000000000ffffc0000
  | 2, 4 => 0xfc00fc00fff000000cd98333600000ff9c00000cccc00003fffafffffc00ffffcfffffffffffffffff000000000fffffffffffffff9cfffffffcafffffffebffff0000fc00000000000000000000fffffffffffffffffcd9abfffffffffffffffffcccccd9ab336a
  | 2, 5 => 0xffff0000fffffffffffffc0000fffffffffff00fffffffffffff00630063000353333000140005fffffffffffffccccfffebfffa039c000000000ffffcd9a80000ffffffffcdbcaffffffffffffffffffffffffffffffffffffff00000fc0000000ffff00003fff0
  | 2, 6 => 0xff9cff9cfffcacccccd9ab336affff039ccdbcacccccd9ab336afffffffffffff0000ffffc0000ffffffffffffffffffffffffff0000ffff00000cccc00003336afc00fc00fff00fffffffc3fff000000000000000000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb75affffdfb5cffffdfbc3ffff9000fd0856900555556ac3fff048a5e3e0f1cf3f0f0f1e3fc38cfffffffffffffaaaaa953eaa4fffff9252a96a3ffffffffd55b09252ffff5695cffff56ac3fffffd08fd08fff005555fffc3fff0fffffffffffffaaaaa953eaa4f
  | 0, 1 => 0xdaf7daf7f74fffffff7efffdbffffffffffffffaaaaa953eaa4fffff9252a96a3ffffffffd55b0e3e048a5fe0fcff00fe033fc0f25082508cdb004444cd98333609252ffff5695caaaa00002aa4fdaf7daf7f74ffaaaaa143ea80f279c279ccdbca88888912a224a
  | 0, 2 => 0x6dad5695c555556ac3ffff9252ffff5695cffff56ac3ffff279c279ccdbcacccccd9ab336affffffffffffffffffffffffff9252925200000ffff56ac155b0b508b508cdb005555dfbc377f0fffffffffffffaaaaa953eaa4ffd08fd08fff005555fffc3fff0
  | 0, 3 => 0x48a5e3e0f1cf3f5f5f7effd7bc25082508cdb005555dfbc377f06dad0000a96a30000a953c0000daf7fffff7dffaaaaa143eaa4ffd08fd08fff005555fffc3fff0ffff9252a96a3aaaaa953c0000fd08fd08fff005555fffc3fff000006dad5695c000000002aa4f
  | 0, 4 => 0xffffdaf7ff6ffffffffffffdbfffffdaf7ff6ffaaaaa953ea80f00006dad5695c000000002aa4fffffdaf7ff6ffffffffffffdbfdaf7fffff7dfffffff7effffff9252ffff5695cffff56ac3ffff9252daf75605cffff56ac3fdbffffffffffffffaaaaa953eaa4f
  | 0, 5 => 0xdaf7fffff7dfffffff7effffffffff9252a96a3ffffffffd55b025082508cdb00000089102224025082508cdb005555dfbc377f00000000000000555556ac155b0ffff9252a96a3ffffffffd55b0d800fd08f7d005555f7ec3fff002f702f7000ffaaaa0003c000f
  | 0, 6 => 0xffff9252a96a3ffffffffd55b02508250808b000000081000240daf79252a14a3fffff7efd55b0fd08fd08fff005555fffc3fff0fd08fd08fff005555fffc3fff0fd089000a96005555fffc155b0fd0890a5a965c5555fffc155bffd08fd08fff000000a9502aa40
  | 0, 7 => 0x4af74af7324ffaaaa2043c880f48a5cae5f74fff0f0f1e3fe98ffffffffffffffffffffffffffffd08fd08fff005555fffc3fff0279c279ccdbcacccccd9ab336adaf7daf7f74ffffaaf743ffc0f279c279ccdbcacccccd9ab336a0000000000000555556ac155b0
  | 0, 8 => 0x2f702f7000ffffff56afd55bf0000250800900555556ac157f0d863d86332435333332654cc95279c279ccdbcacccccd9ab336a25082508cdb005555dfbc377f0ffffb75aedfa3fffffffff77f09252ffff5695caaaa00002aa4fdaf7ff5af7da3fffff7efffff0
  | 0, 9 => 0xdaf7daf7324ffaaaa2043c880fffffffffffffffffffffffffff6dade7e8fdff3f5f5ffffff7fc00006dad5695c555556ac3ffff6dad0000a96a30000a953c00009252ffff5695cffff56ac3ffff9252ffff5695cffff56ac3ffffb7deb7decdbcaffffdfbeb77fa
  | 0, 10 => 0xfffffffffffffaaaaa953eaa4fffffffffffffffffffffffffffffffff5afffa3ffffffffffff0b508fd08dfb005555dfbc3fff0daf7fffff7dfffffff7effffff6dad6dadfffff0000a953eaa4fffffffffffffffffffffffffffdaf7fffff7dfffafaf1e3febcf
  | 0, 11 => 0xfd08fd08fff000000a9502aa40daf7f3f2f1cf3fffff7effd7bcffffffffffffffffffffffffff9252925200000ffff56ac155b0279c279ccdbca88888912a224adaf7fffff7dfffffff7effffff279c279ccdbcacccccd9ab336afdadf7e8fdff3f5f5ffffff7fc
  | 0, 12 => 0xd8a5ffe8f7df3f5f5f7efffffce3e048a5fe0fcff55feaf3fdbfb508b508cdb005555dfbc377f06f5a02f7a965caaaaa9500000fffffffffffffffffffffffffff279c279ccdbcacccccd9ab336a6dad6dadfffff0000a953eaa4f0000000000000555556ac155b0
  | 0, 13 => 0xffffffffffffffffffffffffffd800d800324000000204008800ffe8d8a5ff6fcff55ffff3fdbf25082508cdb004444cd983336092f7ffff569ffffff56affffff025202f70005caaaa00000000f279c279ccdbcadddddfbeb77faffffffffffffffffffffffffff
  | 0, 14 => 0xefed48a5ff6ffff00ff53ffc0fffffffffffffffffffffffffffffffffffffffffffffffffffffffffb7deedfebfffffffff77faffff9252a96a3ffffffffd55b0279c2718cdb82cccccd9ab3360ffffdaf7ff6ffffffffffffdbfffffdaf7ff6ffffaaff53ffc0f
  | 0, 15 => 0xebe148a5fe4fdff00fe437fc0fdaf7fbf7f7cfffffff7effffbf9252ffff5695cffff56ac3ffff48a5efedf7dfff0f0f1e3febcffd08fd08fff005555fffc3fff048a5e3e0f1cf3f0f0f1e3fc38c48a5e3e0f1cf3f5f5f7effd7bc48a5efedf7dfff0f0f1e3febcf
  | 1, 0 => 0xe3e048a5fe0fcff55feaf3fdbfdaf79252a14a3aaaaa143c0000f3f2daf7fe0fcfffffeaf3fdbfefed48a5ff6ffff00ff53ffc0ffffffffffffffaaaaa953eaa4fffffdaf7ff6ffffffffffffdbfefe848a5ff6fcff00ff533fc0ffd08d800ff6005555fffc3fdb0
  | 1, 1 => 0xdaf7fffff7dfffefef5ebffbefff5afffffff5cfffffffc3ffff6fff02f7a96ffaaaaa953c000ff7fedaf7ff2feffffffbfbfdbfffffffffffffffffffffffffff02f702f7000ffaaaa0003c000fd863d863324352222204148805824048a55605cff5556ac3fdbf
  | 1, 2 => 0x27ff27ffcdbffeeeecd9bf336f27ff27ffcdbffaaaa8913e224fffffb7deedfebfffffffff77fab508fd08dfb005555dfbc3fff0fffffffffffffaaaaa953eaa4fdaf7fffaf7df3fffff7efffffcffff9252a96a3ffffffffd55b027ff27ffcdbffeeeecd9bf336f
  | 1, 3 => 0x2508009000000000000240279c279ccdbcadddddfbeb77fa00002508009000000000000240b7deb7decdbcaaaaa8912a224afdadffe8ffff3f5f5ffffffffc0000250800900000000000024000000000000000000000000000ffff9252a96a3ffffffffd55b0
  | 1, 4 => 0x279c279ccdbcacccccd9ab336a02f702f7000ffaaaa0003c000f6dad2508a9fa30000a953c024025082508cdb004444cd9833360daf7fffff7dffeeeee5cbfbb6fffffdaf7ff6ffffffffffffdbffd08fdadfff5c5555fffc3ffff25080000082000000081000000
  | 1, 5 => 0xff5adaf7ff65cfffffffc3fdbfd863d86332435333332654cc95d863d84232421333332654cc909252ffff5695cffff56ac3ffff27de27ffcdbdeeeeecd9ab336fd800d80032400111132640cc9048a5e3e0f1cf3f5f5f7effd7bc48a5efe8f7df3f0f0f1e3febcc
  | 1, 6 => 0xfd08fd08fff005555fffc3fff002f74af7120ffaaaa0003c880ffd08fd08fff005555fffc3fff048a5e3e0f1cf3f0f0f1e3fc38cdaf79252a14a3fafaf1e3d4180ffffff5afffa3ffffffffffff0279c279ccdbca88888912a224a275a00170820c0a0a081000003
  | 1, 7 => 0x27ff27ffcdbffffffdfbff77ff9252ffff5695cffff56ac3ffff00006dad5695c000000002aa4fffe8fdadffffcff55ffff3ffff279c279ccdbcacccccd9ab336a0000250800900005500ac003f0daf7b7dee5debfffff7eff77fa00006dad5695c000000002aa4f
  | 1, 8 => 0xfd08b508edf005555fffc377f0fd6bfd6bfff357777fffd7fff5b7deffffdfbdeffffdfbebffff279c279ccdbcadddddfbeb77fa2718279ccdb48cccccd983336a48a5e3e5f1cfff0f0f1e3fc38f27ff27ffcdbffaaaa8913e224f9252ffff5695cffff56ac3ffff
  | 1, 9 => 0xffffdaf7ff6ffffffffffffdbfb7deffffdfbdeffffdfbebffff9252b7de44948ffff56ac377fa279c279ccdbcadddddfbeb77fa48a5efedf7dfff5f5f7efffffffbf7daf7ff4ffffffffefffdbf0c0d250801f0300000150c0240ffffffffffffffffffffffffff
  | 1, 10 => 0x48a5e3e0f1cf3f0f0f1e3fc38cfdadfd08fffa35555ffffffff06d080000a96000000a95000000279c279ccdbcacccccd9ab336adaf7f3f2f1cf3aaaaa143e820cdab5fffcf7dfbfdfdf7efffffee7e848a5fe2fcff00fe133fc0f48a5efedf7dffa0a0a143eaa4f
  | 1, 11 => 0x2d602f7000deaaaa00028000f6dad0000a96a30000a953c0000279c279ccdbcacccccd9ab336af3f2daf7fe0fcffaafe033fc0ffd08fd08fff005555fffc3fff000000000000000000000000000279c279ccdbca88888912a224afd29fd08fff215555fffd7fff0
  | 1, 12 => 0x2f70252000a3aaaa0003c0000e3f74af7fe0ffffaafe03ffc0ff3e0d8a5fe0fcff55feaf3fdbfffffff5afffa3ffffffffffff0d863d86332435333332654cc95b7deb7decdbcaffffdfbeb77fa27bd279ccdbebcccccd9bf336a25082508cdb004444cd9833360
  | 1, 13 => 0x9252ffff5695cffff56ac3fffffffffffffffffaaaaa953eaa4f02f702f7000ffffff56afd55bffffffffffffffaaaaa953eaa4ffd08fd08fff005555fffc3fff09252ffff5695cffff56ac3ffff0000000000000555556ac155b0d8a59240a14a3f5f5f7efd55b0
  | 1, 14 => 0xb75ab75acdb00ffffdfbc377f0ff5afffffff5cfffffffc3fffffffffffffffffffffffffffffffffffffffffffaaaaa953eaa4fe3e048a5fe0fcff11fe273fc9fe3e048a5fe0fcff00fe033fc0f9252ffff5695cffff56ac3ffff279c279ccdbcacccccd9ab336a
  | 1, 15 => 0xfd08fd08fff005555fffc3fff048a5efedf7dfff0f0f1e3febcffd08fd08fff005555fffc3fff002f702f7000ffaaaa0003c000f00a50000000a300000003c0000fffffffffffffaaaaa953eaa4f00006dad5695c000000002aa4fffffff5afffa3aaaaa953eaa40
  | 2, 0 => 0xd863d86332435333332654cc95d8a5ffe8f7df3f0f0f1e3febccffffffffffffffffffffffffff279c279ccdbcacccccd9ab336ab7deb7decdbcaeeeecd9ab336a48214821324350000204148805ffffff5afffa3ffffffffffff09000900000000555556ac155b0
  | 2, 1 => 0xfd08fd08fff005555fffc3fff002f702f7000ffaaaa0003c000ffffffffffffffaaaaa953eaa4ffd08fd08fff005555fffc3fff0b79cb79ccdbcadddddfbeb77fa02f702f7000ffaaaa0003c000fd8a5ffe8f7df3a0a0a143eaa4cfd08fd08fff005555fffc3fff0
  | 2, 2 => 0x6dad0000a96a30000a953c0000ffffb7deedfebaaaaa953e224ab79cff9cdfbcadddddfbebfffa6fbd279cedfebcccceddbf336a000000000000000000000000000000000000000555556ac155b0ff5aff5afff00fffffffc3fff0258c2508cdb824444cd9ab3360
  | 2, 3 => 0x555556ac155b0ffffffffffffffffffffffffff279c6fbddfbdecccccd9abbb6fff9cff9cfffca8888a952aaa4a00004821120140000000008805ff9cff9cfffcaddddfffebfffa0000000000000111112240449000000000000000000000000000
  | 2, 4 => 0xfd08fd08fff004444edd83bb609210ff9c56948dddd56ac3fffaffffffffffffffffffffffffffffff9252a96a3ffffffffd55b0ffdefffffffdefffffffebffff9000fd0856900000000002aa40fffffffffffffffffffffffffffffffffffffffeeeeeddbfbb6f
  | 2, 5 => 0xffff9252a96a3ffffffffd55b0ffffffffffffffffffffffffff00630063000352222000140005ffffffffffffffffffffffffffb7de925289282ffffdfbe955b0ffffffffffffffffffffffffffffffffffffffffffffffffffff9252ff5a56900ffff56ac3fff0
  | 2, 6 => 0xff9cff9cfffcacccceddabbb6affffb7deedfebeeeeeddbf336afffffffffffffaaaaa953eaa4fffffffffffffffffffffffffff9252ffff5695ceeee44883bb6fff5aff5afff00fffffffc3fff09252925200000aaaa000000000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 104 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 104 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 311 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 311 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 311 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 311 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 61
  | 7 => 478
  | 8 => 338
  | 9 => 21
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xda4cc548c9b484bdb96faa80b889273caf2a9c3cade35c2e8f4a540a805a86237fc765b07f54d1e87d80248d7504097274d5269b6f1c74b160cce5f65f0f6cea5d84e5965c8ff9e15960bc74568425a6567b12935083ac374f80e5724d978732495b7d624953b4ad44f403db40e71a303fc038503cc953333b96a0e838bcf81c3651b67733e5e0d133deef8a32e31a0c32bfff732d70f4f92c6866752a048013280315b124d2b39223013fdf21fe232b20a58e4a1ffb60d41f8dc9211cb54f6a1c1f2cb61aa249d41a17f5721961564817f60dea14fb567e11cc76e70f16fb550ec8672109d210e406637479047c4d1002132b2d
  | 7, 0 => 0x1429867513cca60e133811941302902812344f2212244500120d0f3e11bef23911901412116af141110d86001100ace410c2f5050ffd77280f5e0e0a0e6fa2b50e18e35e0e150fb00dde8d690dd65cfc0d9fcfca0d9699ce0cf334f70cd582ae0bec25030b7e38150b47434e0ae507220add77920ac65b250ab1d04f0a899ff40a448bfe0a27a3d709928d3a0975d7d208c240fe08b4d95c07df2d3d07b3f6a507b04a660797afc707778738076ca8b507689f9506f1647006eb86ba061fa530058fd2730539131c04f27c6e04db7f28045ad592044d5f0d03ac647f039d8bc8038c13ee02dd727602d6b5970285c8da01d9bbc601c8edaf010f314d008cadbf
  | 7, 1 => 0x289afaa1283e1289283be34528370b7227c49a3a2795f4ba2773b8db26cf67d32604191425b09a14251ff9a023daaaca23bd7fd6233bb58922b8d011228314d12182218f21811b9d2175bda521491ba62143aa6d2115402d20df946220d7c66920ae554020a45b0a204a2fe5202c095d20173dd71ff503dc1ea4bd111e6fda161e4bb9171e14bd7d1db97ebd1d6a60901c355ec21c0f84c21b56186d1b1bdf051b06643c1afada881ae84c021a3925dd19edad7f1931313f19011df918780cfb179f56e0178e88c91784a5ec17756428175808f016d9da4616c7f71f16672ff0166030cc165248d9161f05b615c96317152e3375152a79fa1525436f15245098
  | 7, 2 => 0x3ca53be23c4c93663be1bdfc3bbfd1513abf5c353a7021c339c3ebeb39ac2e7f390150a33892a3183782deef3709458736c2c610367d70b236761c5d3649fda234b1ebf2347febe2347ab70e346607f833a2557d335a973e330fd5ca32b0d2f1327dfa05325fc72431b1172131ac721c3154b121313229d3311bb38730cc821c306723463061e1e0302180612fce003c2fc5c9d62fbed9f72f4f3ae72f3605002eb9c2762ea2529b2e4893422e3c25af2e1b1a982dd1e7c02d4a41062d3aff422d0d3d162cc663a72c6d3d172be83dee2b9b32122b6264c42b03ffa72b00915b2afb4ff52ae9ebb22a9d14172a71b0ff2a6230c029624d3a28c82b4228a03c07
  | 7, 3 => 0x52122e8051755fe3511fbe8b50d6549e5075d6a5506bb8a3500b2b294fce385c4f9572af4f794c924f52bb704e0ac3704dd8b96b4daf738d4d00fea84c83a5fa4c7768cb4c430bcc4b96cca04b2646134a77870c4a1c659249b1e552494dc8ea49247301491384b748eba98648d1af4748c5f0bf47ccfe2c47518ffe469826914634331746250cd24598f8e744f1bd3d446036eb445e0ad8440e2e5c43d6d2d5438d9ffd43865724432daa8d432d4a3a42b550e6428bfec142669154420439e541add9084183e57e41665d3f4127fb8d4062af313ff1df053fd212853fa32fae3f8a892c3f2e5e1d3ef440913eb9fe2e3e7ea2cb3da1925e3d3953f53cf239d7
  | 7, 4 => 0x6d5cf94d6cec92016ce793366b34f9f16a77f3216889e0736876799a6841a67f679e922067887f666768140266dc098066ad9f40669befb8669225b2662ab787662772626507beae63e0daa3639e754d630a18df6236c44d62369c916221ed7b620cfb82615284dd612176f4610723526101f15c60b4ef9f6039df886036b9165fd6473d5fc198275e7a48b85e21f32a5de5ef405dd98a345cbea7345c5e381e5c19f3645beaa7ec5bb5aa935b5bdba75b2597be5b21f82e5abda2825a9ac02b5a518d535a25d2055a1bef2859fde2ca586e969a5821f3d655cf1240551d04a65506e36754aff8ce53fe502253f4d42853877f18533f520a52e892b35283bea7
  | 7, 5 => 0x90cb445290bc028e8e6aeefe8e2deb678db185918da15e9c8d8eda678c492e8e8ba28f498a6c67b38a344baf8a34159e89a8159288aaf13186bc8eae86a6bff68647bd1d8639d35d8575eea385470bcc83bdb7d7823aeeab81f5e0378168d1ec80b062338096d1e380685adb7f34ac6f7cd4847c7caee35a7ca1a49a7c7c8b577bd8f4dc7b3f20127b3c6fc47b2cdee67b0f8c157ab94d377a43d354799058d578c5d11c78bfb35978b1654178af36c177f5cd5477dab3ce776d562d76cf6a3a7618654275eb62dc751f57d8746f14e6743ee0ce72f184877219f05b71f0a601719899b9708c04e06fe18a426fb99b076e0704176df22b9e6d97da976d929931
  | 7, 6 => 0xc49aaf2bc412c2bac17153efc0659019bf9eb5febf4c849dbe28080dbe0edd4dbda6d551bd0f724abb08f23eba1050b3b9113bbdb874fc83b7d46b43b777c4cfb5f12616b59331ccb47ea17ab21132e4b1098d02ae322b3fac2a84c5abc3169aaa5056b2a9ff5d3ea9c70475a98b533fa7e63acaa71f7285a6daaecca5aec798a44f2b4aa2d128c4a2af6169a11191f4a03607f49fac8b849eae061c9d4c36309c6c5b109bd756da9b08f7629a9a9c9d9a3a2cdd99e6ba9599d4205d9995b95897248a2996e1ddd596dbb838969f2afe966c1a7095e0fb97957fab21946084ed92cbdb9a91e15be491c74ca4915e54919112bb2190f27a0090e3d84a90de96e4
  | 7, 7 => 0xffdf9f6af55246cef0af8180ef3c85c6ea724ce4e9d5f3dbe7759e87e6d02b6de603d098e13c0a65de635fcddd7ff49bdb1f9f47da925f1dd9bfbde0d8b3a6c1d7fd374ad600ba5dd5c22955d4550fcad40fa247d3ceed02cd3d5fe9cc606acccb64243acb48f4f9c8462e56c819e380c5e5d902c57678aa
  | 8, 0 => 0x1aea0a4d1ab270b81a69146e19cec221194af0fa19056fde16410bfc15ecdf7b15837862143b447a13741cbf136e7e0313451f541344524f13172ba712afea6012034bf411aa665d1134d98b11337061100673930ff72b020fd78a7a0fc3b1df0f3fa5900f0eb80d0d0d0f390cd5cba30c8c6ab90c7be21b0c773f860c3965cf0c0d30c80bfe0a830a7b81a90a39349c0a2c15650958a75708f35af2089092cb07db97c807c4f17b072f7f9a06f8520306eb5efe069910f8068a0226068504fc060e483705dedabf052a6dd7048b09aa03b7b65303976f44036a1861029f3d0302364b0c02259117020738450177affb011ae94c0109c30d00e34df100274461
  | 8, 1 => 0x38e1339038b59803386f3fd638334b8d38066d96378e462f375cae6737599ab236b8da2f36703f89360eea82360b263135758c3a3415ef4933af252d330fd5ca32b0d2f1316d48f4316461b0313616a930dfb2f830bd7041306723463061e1e02fa0f73f2ecb0af82e8161812e4d59812dbc729b2d8ab2772cb507312c75d4d22c07c3d52b25da452a4383fa29cf964b29c1469029488055292cd5a028d33cda286ba29d281f54352795f4ba2770017726e82b0126bb185825050bbd24582c8423d66c01239cfdf3224ab55921d1e5fa2073dbac204a08291de9b2d51d48f2521d12c60c1cf51ab41ceb37d71cca14431c8ec7671c4f9d401b7a5e6c1afe2ed5
  | 8, 2 => 0x60de9ed760b4fdac5f0070025d9313835d5a6afc5b9c324c5abc8ed05a5db14f586cdc5d551c322b54faa4b6547a381d5408293353a138d552f4ce4052d9dbb35287781552307e335214412e51e8ca485184b150508cd7fe5024b8534fd860234f47666b4f23b3f54f18773d4eca5aec4d1f0d0a4c976bcf4beff0934a65ae6f4982a83a4974c04748ecdfec48729a874824f9f147fa03ff479eb2bf4729fcca46710d20462e36a14601619d45c4a49d44fac76444bce07c44a1f912443d19be43007ac44210a9cf41f729fd41082a16404f1c0b3f96d4a93f2f8ff33ef803273db6d5af3d79f0be3d4653de3d421e443ac240543ac0c3fa39b9f00639b58883
  | 8, 3 => 0x8cf9d90f8bf9ac1f8900296986b12f5d8679d8ee85096e75848e733982f60cfb8245fc6c81825f1680f86743808328c380761e00800163fe7f4caa8d7f3218677e22d36f7df89e587cd45cc07cd1c3137c5139427c35fc257b4f81ea7a915ed17a74076c7a4a86af79d6d6de796de2c7781bbe8877f911f8778082467703944876f5200b769239d87583527674ece8137433b9e770c409cc701cc08b6fe334a96dbc6b376ccea5ed6c53776b6bdfc9916bc50eb06ab65cf36990f250696c7d4d687be4eb6820446d67fd978d679d2e7c67887f66670c27f965a071736589e6d0653f8376650d018563e0daa362e4a82462df2e226256236e623d59bb61c4ca09
  | 8, 4 => 0xd2ef6187d0a04b2ccf2bfc21cdacc041cd2c68a3cacc134fca6f605dc7bf2e41c665ab70c57106b6c4d96a24c401c7bcc31a71ffc1c961a3c1a17268bf203be4be28080dbceb6dddbc493651ba0d321fb893fc46b7f3667ab2eae545b1c03c6daec60e88ae0840e0ad2b887fac03c689aba80171a9dcb0daa87d0737a854886da7d86a90a7d6ccb2a7b45779a729c84aa5131d6fa4c972f6a4bc5e18a3bc95ada2b5914ca0879d3a9fdffdca9c35912b9af4a6149a412a4699f35381980b978697ac1cb9973e175396d0746a9676bde99631d63d961097e3943c37c0936e5d7d92b76c1d924c0e4490be5f3490af3f80904481bd90063eec8d9263128d619613
  | 8, 5 => 0xf649ea54f4ea3e47f4d53b27f3e99500f2721ab8ef463ff4e2e68686e2a438f4e2699555df752a01ded08536dd4e61d9db9cc1d4d98aad38d980a4dad8a058a1d866e599d6069045
  | 9, 0 => 0xfbb07c3fddcd7784ac905a359222e77085e9baae823aeeab7b9511f563e0daa35c4f4d0e586cdc5d4d8b8bdc475dbbe83f2081f12eaf124025b09a14227957f715d5932113753dcd11f2fca40ebf39420c51f0e9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0xe422a8a18135118354c05006c12a605cc45514301402304a9808018c414805008c12a603c860416301003286090025118254c0b90c082c603d44350c302e81aa6a181200d8254c07a886a1860200000000030a32882980f3115450c0a104020a6028046095302001b082900450d8454c0790c082c605c8604d03028a0286298145188454c09a88c1aa602d4460d53018a1b08a980a0118254c06286c22a6020036095200
  | 6, 1 => 0x1c860416301001b0829000019430480000ca18240000000000010a32882980f2181058c0ba8689a060400460952006a2306a980e4014314c0b280a18a60414650c5302ea1a26818137095250c0790c09a0604003609520000328609007510d430c0790c082c60200050d4201401b04a980a00d8254c0610ca2126041465105301e430286180a00d8254c08008c12a401c860416302
  | 7, 0 => 0x50800000000000000c282c4040000000002000006408000118354808000d18a404000591520200034629010018534080400000000020060115202002128410080059048808006c12a404000281520100192629010001531480800000000000016514201003106890100000420400008c12a4020000000001001006410080000000004004a9284040000000001000148a900800800288040001228402000480a201
  | 7, 1 => 0x328829008000e354808000012a2000002802202000000000000000000008000101c402000000a1000000064080000d5414804000101c40200621152020022a8a1010000005840400c818a40400058c92020002c0a9010000a038808004020a40200650c1200002300710080188404808000701440200008d1202001004a90080014414804000020a200000000000100004829008000000000400c09a04040005905201
  | 7, 2 => 0x12a011008019030480400c421a40200048d42020012a4a100800d50508040005182404001640e20100000608800000e314808002c82440400620c1202002128410080000000008006499040400000000000002c8a9008001620080400400144040002914201003008a90080000000004000012a200006510d20100004091010001205880400c282c404002540e2020002c0a1008000041440000c2a104020002814202
  | 7, 3 => 0x240a1010000000000000629824040000000000003108a90080000000000000501c40200000000000022a8a1008000000000400c082c404000580e20200000000000000a344808000702c4020020108202002304a9008000000000000c0a1840200000d4101000148290080059450804002c81c40200000000020022a8a10080000414400006c12a4020000000000000046290100195414804000018220000200d5201
  | 7, 4 => 0x7081000000000080062a1a404004240220100100641010000204880400c41aa40400354d42010030a8610100012038804004001440200164d4202001300110080019028804000b100404000591420100000000008000a04880800002102000002814201000000000080000058400000000000400038802020002440101000160508080000014200003640a2020001c8690080019048808000b0044040003814202
  | 7, 5 => 0x328829008000002840000402104020045514202000000000100002048808008c1aa40200048c52020002c689010005903880400001822000005905201001b08a9010000a314808000d20a4020045514201000144a90080000038400004a824404000381220100212841010000000000800000000000000016102001aa09101000c9320804000c81440200604162020031a8290080000340408000b1824040000000001
  | 7, 6 => 0x14849008000a048804008c12a40400354d420200014011008000e048808000b1004020026002202000320510100000000004000021020000650c120100000000010001604880800c282c40200000000020002c0a1008000004840800001902000000000002000000b0800000030440000ca18a40400650c520200328071008001602880800c42024020000000002003020b10080000048400000b01c40200620c1202
  | 7, 7 => 0xb0800000241480400000000020002812202000048290080000000004000c81440400460d52020000084080000000000040086a184040016412202001004a901001813408080084a10402004540e20200210641010001631480800c418240200200d42020002c4a900800002544000040024404004350c201001006410080012344804000002c2000000016100000286a1010000043040000090284040065002202
  | 7, 8 => 0x12a0a1010000e050804000b1004020025494202000b209101000d50508080000000004002000e201000000000000016048804006a9a8402000000a10000000000008001203880400c2a1040200260022010003205100800160088040005004404000381420100310809008000a05080800c021a402000390520100232071008018840480800c422a404000000000000000000008000e324808000a81c4040045514201
  | 7, 9 => 0x3108a9008019443480400ca8244020004915202000000000080000000000004012a40400000c1100000000000100000038404004018a4040002905201000b28a10080016048808008c1aa4020061416201000008408000014314808000000000200000d4100003020b100800d8254808004012a404002000e201001320710080188304808000002c202003540220100000000010001503880400401aa4040046095202
  | 7, 10 => 0x1c829008000e4048040000000000000000a1000010009100800d842480800c41a2404001640e201003020b1010009525080800ca20a402000481420100328011008000032040000051aa402002010d20100000070808000e30480800ca192402000510d201003108690080194344808004001c4040032412202000000000100016028804000b0044040003814202002304a9000000000000800070044040004802202
  | 7, 11 => 0x10009101000124508040009028404003510520100328011010000003840000c620a4000000812202000006088000000000000000002c204001641220200000000000000000000800ca18a404000000a1000002c051010000e04880400c818a40400640c5202003004a90100000000008002c824404000640a2010021a861008018505880400000000040000000001001b04a90100181058804000b20a4020000000001
  | 7, 12 => 0x32886900800d5008808000502440400028022010030a0b1010008032480800002282000032414202000000b0800011541480400c082c404000001210000000000000000e414804004012a402006050520100032051010000003840000000000020000000002001a2681010018941480400c29a04020063416202002306a90100000000004000d18a40400000000010001c6290100000058400000718a40400048c5202
  | 7, 13 => 0x8288000000000000000720a40200028c52020000000000001803248080000000000006540a20100004091008000000000000c299040400000000010032a0710080016048808002c9a84040002802201000000708000000048400000a228404000000a100001a862901000d8254804008c1aa4020061416201002306a9008000231480800c41aa40200425082020020a8410080000038408000000000200200c8202
  | 7, 14 => 0x2c200000000a100000000508000000420400000012a200000010810000000840800000000000000c422a404000000e100000000000000080314808000a18a40400000000020000084080000d8454804000718a40400620d5202000000708000000048404000000000000164122020002c0510080190314808002c81c40200650d1202001008290080095314808000a20a4020000016100
  | 8, 0 => 0x80000048404000001c2040000002101000000a08100000200408000000000000000000010000000001000000000000000014202000001410200000400810000003840000000142020000002102000000a08080000000008000020a2020000014102000000000100000304400000020a2000000002101000000000080000200404000002420200000951000000009080800004144000000000000000000a102
  | 8, 1 => 0x504080000024204000000e10200000050810000002840400000242040000016102000000000000000048408000002c20200000151020000082880800000384080000102204000010c101000006488080000028404000002c202000000000100000090808000045440800002022020000000000000000000080000038400000018a20400000c1102000004008100000058404000002c20000000d5102
  | 8, 2 => 0x6408080000000000000002a202000010c101000000708000000200408000002420400000d410100000680810000000000000000000000000016101000000a08100000454404000012a20200000d1102000000000080000420408000002a2020000105101000008a08080000200404000002820200000021010000040081000000584040000014204000000000000000828808000005840400001822020000002101
  | 8, 3 => 0x10808000005840800000000000000114102000000a88100000000004000000000000000141010000001080800000484080000000000000001610200000000000000003840400000142020000000000000000b08100000420400000001420200000c1102000006408100000414404000001c204000000000200000608810000005840400001a82020000002101000000108100000420408000020a2020000081101
  | 8, 4 => 0x1081000000584040000192204000001210000000400810000030440400000242020000016101000000000080000320408000020a2000000014102000000000100000000000000001c20200000d410200000000010000042440400001002040000000000000000708100000050408000021820200000000000000086880800000000000000000002000000a10100000408808000025440800001002020000000000
  | 8, 5 => 0x868808000000000000000242040000000000000000908100000028408000001c204000000e1020000001080800004244080000210202000000a100000008288000000000000000022a204000000a101000004a88080000314408000002c202000000e101000004a8808000000000800001282040000115102000000508080000008408000002420400000151010000005080800000384080000004204000000e101
  | 8, 6 => 0x9080800000000040000000000000010c10000000608810000000000000000000000000000002000000000000000314408000022a20200000021020000064881000004204080000228202000000a100000000000000000000000000000000400000000020000007080800000284000000000004000000a102000000000000000058404000000000200000161010000000000000000284080000190202000000e101
  | 8, 7 => 0x508080000038404000010220400000d5101000008488080000000008000000420400000c5102000000508100000250404000001c202000008010100000090808000000000000002282040000016100000000a0808000000000000001002040000016100000000108080000000004000002c2040000016101000000a0810000032440400002282020000012102000000b08100000320408000001c2040000101102
  | 8, 8 => 0x1c20200000801020000000001000000504080000000004000000e101000000508100000414404000001c2040000109102000000508100000344408000012a202000001610200000828808000025040800000000000000000000000000908100000450404000021a202000009410100000050808000004840400001a82000000105100000000b0808000032440800001822020000000000
  | 8, 9 => 0x80000014200000010510100000000000000000000000001aa2020000000002000000908080000200404000020a202000000e100000000108080000058400000001c200000000000000000000000000003840800000000040000101101000000a0810000035440800001aa20400000000000000000000000003144080000000000000000a100000008288080000038404000002c2020000016100
  | 8, 10 => 0x100202000000e10100000000000000005040400000000000000016101000006288100000000000000001c20200000000000000009081000000000040000024204000000000000000050808000002840800001002020000014101
  | 9, 0 => 0x10000000000800000000080000000004000000000100000000010000000000000000000020000000002000000000000000000008000000000400000000010000000001000000000040000000004000000000000000000000000000000800000000040000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 9 s ws hint
  | 2 => checkCutEntry dom_123 roots_123 9 s ws hint
  | 3 => checkCutEntry dom_121 roots_121 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 41 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 116 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 116 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_496 : ∀ i, 496 ≤ i → i < 511 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 496 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 511 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 z7_496)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 208 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_208 : ∀ i, 208 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 270 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 256 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 270 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 (range_split z8_240 z8_256)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 21 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 5 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 21 → Z 9 i = true := (range_split z9_0 z9_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_127 goal_127 := by
    have h0 : isConstB dom_127 goal_127 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_127

theorem low_127 : Lower dom_127 roots_127 goal_127 11 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (340282018077772145313650310127007301632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [5, 2]⟩, ⟨.or, [12, 9]⟩, ⟨.and, [4, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [6, 15]⟩, ⟨.or, [8, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = goal_127 &&& dom_127 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_127.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 128 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_127 < 2 ^ 128)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = goal_127 &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hncT : ¬ IsConst dom_127 goal_127 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hwsD
  have hL := low_127 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_104782__k11_aux

theorem PEqualNP.Outside.V_meta_104782__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282018077772145313650310127007301632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282018077772145313650310127007301632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_104782__k11_aux.upper, PEqualNP.Outside.V_meta_104782__k11_aux.lower⟩
