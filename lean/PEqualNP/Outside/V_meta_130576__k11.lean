import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130576__k11_aux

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

def dom_44 : Nat := 0x111100001111
def goal_44 : Nat := 0xff0fff0ff000f000ff0fff0ff000f000ff0fff0ff000f000ff0fff0ff000f000
def roots_44 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xf0c0fcccf0c0fcccf0c0fcccf0c0fcccf0c0fcccf0c0fcccf0c0fcccf0c0fccc
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0xffafffaff000f000ffafffaff000f000ffafffaff000f000ffafffaff000f000
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xffcfffcffcccfcccffcfffcffcccfcccffcfffcffcccfcccffcfffcffcccfccc
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x2222ffff8888cccc2222ffff8888cccc2222ffff8888cccc2222ffff8888cccc
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xc0c0cfcfc0c0ccccc0c0cfcfc0c0ccccc0c0cfcfc0c0ccccc0c0cfcfc0c0cccc
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xaaffff0000000000aaffff0000000000aaffff0000000000aaffff00000000
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xf000ff0ff000f000f000ff0ff000f000f000ff0ff000f000f000ff0ff000f000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xf8c8fcccf8c8fcccf8c8fcccf8c8fcccf8c8fcccf8c8fcccf8c8fcccf8c8fccc
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xffefffeffcccfcccffefffeffcccfcccffefffeffcccfcccffefffeffcccfccc
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xe2e2efefc8c8cccce2e2efefc8c8cccce2e2efefc8c8cccce2e2efefc8c8cccc
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x22ffff8888cccc0022ffff8888cccc0022ffff8888cccc0022ffff8888cccc
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xf0aaffaff000f000f0aaffaff000f000f0aaffaff000f000f0aaffaff000f000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xf0c0ffcff0c0fcccf0c0ffcff0c0fcccf0c0ffcff0c0fcccf0c0ffcff0c0fccc
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xf0e2ffeff8c8fcccf0e2ffeff8c8fcccf0e2ffeff8c8fcccf0e2ffeff8c8fccc
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_44
def pairsG : List (Nat × Nat) := [(0, 32), (4, 12), (8, 12), (8, 40), (36, 32), (36, 44)]
def r1sG : List Nat := [0, 4, 8, 8, 36, 36]
def r2sG : List Nat := [32, 12, 12, 40, 32, 44]
def mpG : Nat := 0x3f
def pool6G : List Nat := [39737643507744]
def xsM : List Nat := roots_44.map (· &&& dom_44)
def goalM : Nat := goal_44 &&& dom_44
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x85c1e5a4
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4444000000022000000220101000001010
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 45 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30332
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x39ba6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_44 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_44 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_44 goalM u ys) : RunD dom_44 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_44 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_44 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_44 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_44 roots_44 goal_44 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_44 goal_44 := by
    have h0 : isConstB dom_44 goal_44 = false := by decide +kernel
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

end S_44

theorem low_44 : Lower dom_44 roots_44 goal_44 4 := S_44.noCircuit

namespace S_30
def pairsG : List (Nat × Nat) := [(0, 2), (18, 2), (4, 6), (4, 12), (8, 10), (8, 12), (26, 10), (18, 22), (20, 22), (20, 28), (24, 28), (26, 30)]
def r1sG : List Nat := [0, 18, 4, 4, 8, 8, 26, 18, 20, 20, 24, 26]
def r2sG : List Nat := [2, 2, 6, 12, 10, 12, 10, 22, 22, 28, 28, 30]
def mpG : Nat := 0xfff
def pool6G : List Nat := [22102036709910]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa000154015402828282844444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc2c7030c8c2
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf80e78fac9d7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_30 roots_30 goal_30 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_30 goal_30 := by
    have h0 : isConstB dom_30 goal_30 = false := by decide +kernel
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

end S_30

theorem low_30 : Lower dom_30 roots_30 goal_30 5 := S_30.noCircuit

theorem low_45 : Lower dom_45 roots_45 goal_45 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x222200002222, 36, 37)] (by decide +kernel) (by decide +kernel) low_44

theorem low_46 : Lower dom_46 roots_46 goal_46 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x444400004444, 0, 2)] (by decide +kernel) (by decide +kernel) low_44

namespace S_51
def pairsG : List (Nat × Nat) := [(0, 2), (0, 32), (1, 3), (1, 33), (18, 2), (17, 19), (17, 49), (18, 19), (51, 19), (48, 32), (50, 34), (51, 35), (48, 49), (51, 49)]
def r1sG : List Nat := [0, 0, 1, 1, 18, 17, 17, 18, 51, 48, 50, 51, 48, 51]
def r2sG : List Nat := [2, 32, 3, 33, 2, 19, 49, 19, 19, 32, 34, 35, 49, 49]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [56294992118274]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 4 => 23
  | 5 => 16
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xcc90d529b6e75c00b18ccb36a4e46f249e9958d1983bd00a926b019a8c966bf582c441fa7316d6a059bdf02d587818bd4508472e4213af5941107ce13bb6269235e5582229c5ac2a236823631f36c2751d9754f309dcbc060303a0a9
  | 5, 0 => 0xe49a92e5dc4a32a1a20b34f19e9958d19e4f78d69c3a66814b5405dd459eb59a4213af592e5ade2929c5ac2a26366b08236823631d9754f318e3986409277e36
  | 6, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0000000c0000a000a000a000aa0000000a00005000f0005000ff000f00000000f0000000f0000c000c000c000c5000000050000
  | 0, 1 => 0xa000a00080008f000f000f0000f000000000000a000a000a0000300030003000300000000f000f0000f0000000f5000500050005
  | 0, 2 => 0xa000a00000000f000a000f000af000f000c000cc000c00000000a000f000a000fe000e000a000ae000e000e000e8000800080008
  | 0, 3 => 0xc0000000c0000f000c000f000c
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x18833418a41418a3041882f47342641882c4184c941196a4185094184a9418826418828419c264188254188244188204
  | 4, 0, 1 => 0x1d8254199694a8a864186694188cb41890b4188ab4
  | 5, 0, 0 => 0xa8c41328ec20994620990a0188cb418834328c413154620e4ca3104c9500c264a0c51099403104c83c0826500c4142006209506209aea3104cb5
  | 6, 0, 0 => 0x188264
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 52 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe4296ca58169ffc03ff0b641690
  | 0, 1 => 0xa403ff0fc0296049bc0ff003d693
  | 0, 2 => 0xa403ffcfe42d00a5bed6cb7f2900
  | 0, 3 => 0xb643ff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc7839ecc780e1ff92b1e036d4000
  | 0, 1 => 0xe7b3feac1039e8c9281b5387c613
  | 0, 2 => 0xe1239ecfffcc00ffffdecf7f49a4
  | 0, 3 => 0x683df5
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 26 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 26 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 26 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 26 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_51 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_51 == dom_51) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_51 goalM u ys) : RunD dom_51 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 23 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 23 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_51 roots_51 goal_51 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_51 goal_51 := by
    have h0 : isConstB dom_51 goal_51 = false := by decide +kernel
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

end S_51

theorem low_51 : Lower dom_51 roots_51 goal_51 7 := S_51.noCircuit

namespace S_54
def pairsG : List (Nat × Nat) := [(0, 2), (0, 32), (18, 2), (4, 6), (18, 22), (20, 22), (36, 32), (48, 32), (50, 34), (36, 38), (50, 54), (52, 54)]
def r1sG : List Nat := [0, 0, 18, 4, 18, 20, 36, 48, 50, 36, 50, 52]
def r2sG : List Nat := [2, 32, 2, 6, 22, 22, 32, 32, 34, 38, 54, 54]
def mpG : Nat := 0xfff
def pool6G : List Nat := [215621181442]
def xsM : List Nat := roots_54.map (· &&& dom_54)
def goalM : Nat := goal_54 &&& dom_54
def NN : Nat → Nat
  | 4 => 9
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf5222b96d27dd8cdd19745bb8a4f6aa286e9c2f83e52eb7d38366c1b359d7af40ee9ea8c
  | 5, 0 => 0x86e9c2f8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00a000aa00a154015401100112a802a8000000011001100110011aa000000aa000140014001400142200220022002200000000550055
  | 0, 1 => 0xa000a000a000b540154015400000002a8000002ad5005500500050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x531b4a321452194832145321457214632145324432104
  | 5, 0, 0 => 0x53214
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 55 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffcfd4fc0aebdb4a6851403f
  | 0, 1 => 0x597ff424bfe8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe38ffffc20c2c30e38f3d03d
  | 0, 1 => 0x1c7ff23cfffa
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_54 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_54 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_54 goalM u ys) : RunD dom_54 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_54 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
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
  scr dom_54 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_54 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_54 roots_54 goal_54 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_54 goal_54 := by
    have h0 : isConstB dom_54 goal_54 = false := by decide +kernel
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

end S_54

theorem low_54 : Lower dom_54 roots_54 goal_54 6 := S_54.noCircuit

namespace S_57
def pairsG : List (Nat × Nat) := [(0, 32), (1, 33), (8, 40), (9, 41), (17, 49), (48, 32), (56, 40), (57, 41), (48, 49), (57, 49)]
def r1sG : List Nat := [0, 1, 8, 9, 17, 48, 56, 57, 48, 57]
def r2sG : List Nat := [32, 33, 40, 41, 49, 32, 40, 41, 49, 49]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [62917934325792]
def xsM : List Nat := roots_57.map (· &&& dom_57)
def goalM : Nat := goal_57 &&& dom_57
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4b3af45d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0000000303000003030000c000c000c000c0202020202020202
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 58 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf83f0b329a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff103339a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_57 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_57 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_57 goalM u ys) : RunD dom_57 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_57 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_57 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_57 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_57 roots_57 goal_57 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_57 goal_57 := by
    have h0 : isConstB dom_57 goal_57 = false := by decide +kernel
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

end S_57

theorem low_57 : Lower dom_57 roots_57 goal_57 5 := S_57.noCircuit

theorem low_60 : Lower dom_60 roots_60 goal_60 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1111000011110000, 32, 48)] (by decide +kernel) (by decide +kernel) low_44

theorem low_31 : Lower dom_31 roots_31 goal_31 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa, 18, 19)] (by decide +kernel) (by decide +kernel) low_30

theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa, 36, 37)] (by decide +kernel) (by decide +kernel) low_46

namespace S_55
def pairsG : List (Nat × Nat) := [(0, 2), (0, 32), (1, 3), (1, 33), (18, 2), (4, 6), (5, 7), (5, 37), (17, 19), (17, 49), (18, 19), (18, 22), (51, 19), (20, 22), (21, 23), (21, 53), (36, 32), (48, 32), (50, 34), (51, 35), (36, 37), (36, 38), (48, 49), (51, 49), (50, 54), (51, 55), (52, 53), (52, 54)]
def r1sG : List Nat := [0, 0, 1, 1, 18, 4, 5, 5, 17, 17, 18, 18, 51, 20, 21, 21, 36, 48, 50, 51, 36, 36, 48, 51, 50, 51, 52, 52]
def r2sG : List Nat := [2, 32, 3, 33, 2, 6, 7, 37, 19, 49, 19, 22, 19, 22, 23, 53, 32, 32, 34, 35, 37, 38, 49, 49, 54, 55, 53, 54]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [56294992118274]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 6
  | 5 => 72
  | 6 => 127
  | 7 => 16
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xef703036cd33a502845c07ba4a973ae63f220d951e463aae
  | 5, 0 => 0xd9f00b22d851d1dfd580fe3ad4d85529d3ecc7c7cdcb7877cb1e7674cad0e089c6123ee7c56e2f5ac22c4a52bdc77784bd3895d6bd370b4db59fecddb0de8765b04d3b1caf4377c3a644f84ba631d632a1cccc1aa0610c4095eb9fa1916de7729134e3a7900c4ea58c46f8e98a4af614885206a2864426f983ff6e5d822b93ff7dc689e77a6b5bbd793cec1370b27d536c060c726b3fb8bc682b9c8166947170601e2a465aedabc0570ef661518c533e518777d74f7ff5cc4cf3917749a574a347fe1e6f3e46243836ce09ea2bcad235274a1f2e25be53fc25920885245cbb2f242293fe219d163e1c1870671b0ce9d910d7a64f0fbb1d040ebbc847016f7f48
  | 5, 1 => 0xfba6b2a3f6acfcfef2af764ae9e6352ee58f5a5ce5812b16e404825be085f5a2
  | 6, 0 => 0x704b57ba6ec086196e98fec86e01e2966beba39968c866b268111a2b64ee17b563cc237f63a4733163069edd602887c15fd736de5f214d135d68cb145d0008a45cb2cf545c4907235acf0d6c5a3bd4ed566a03545246f923511544f24e181c254973cb5a47cf14f8459eca2344a985df416dcc4a3d08c2323c111c863c031f57379e153f355327d8336d847a31d366d83135faf82f7892332e91394b2c7c9cd62b4844bd2afc17e625dd97ca25cd91e925905e7a245cbb2f22afdb2821ce839f216887d11c0f70781b3fc826186a9eb316a4c3851617511114a6b234128b312f10aca41e0ffabc5e0fa80a5c09fa3b3c046f0bf602faf5b502524f2000d1709f
  | 6, 1 => 0xfe3581f2fc39995ffb295814f7197b69f365db08ec090fb3e9a5e9c5e80e2744e540dfade25e28a0e114841cde1e2226dbfaeb30d3806238d32be2dfd071de20cb1e7674c8be71d0c635aae5c2da6426c1d0a0cdc16b656abf413fccbeb385e3be4f6e8cbde63789bb2ae187ba154586b9c2216cb14e5d99b0102358afbb20acac3a71beab07f9e6aa19ff0ea912d827a9108defa6a2efcea52812d99adf2fac996aad239519b073941ee1eb93679564928aab738ffb421a8f79c49e8f028b4c8d251d1987ac8133863cd90784d010b882112b26802b286e7fb17ead7e36a1b87df95a5e7dac210e79d197a0792c266a75a9ceb274c71c5273259031
  | 7, 0 => 0xfc6186b5f7570b67f150752ed8f9f269bf98b147ba2e0454a3f876e667d0cec255bbd1f444608fe22932dee327b801ee2352f7d61249c6e811927a61003c1023
  | 8, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc003300cc0033ff0000000000ffff000000ff000033003300cc00ccf000f000f000f0cc00cc00cc00ccaa00aa00aa00aa0000ff00ff0000
  | 0, 1 => 0xff000000000000aa00aa00aa0000ff003300000000f000fc00f000fc0000ff000000ffcc00cc003300333300cc003300ccff00ff00000000
  | 0, 2 => 0xff000000cc000055005500550055cc00ff00cc00ff0000cc000000ccf000f000f000ff3300330033003300000000ff00ffff00ff00ff0000
  | 0, 3 => 0xff00ff000000ff0000ff0000000055005500440044f000f000f300f3f300f000f300f0aa00aa00880088ee00ee00aa00aaaa00aa00bb00bb
  | 0, 4 => 0xff00ff00cc00cccc00cc00000000000000000000ffbb00bb00000000ee00aa00aa00aaff000000ff00ff00000000ff0000aa00ff00000000
  | 0, 5 => 0xaa00ee00aa00eeff000000ee000011001100550055ff000000ff0033ff00ff000000cc0000ff00ff00ffff00cc00ff00cccc000000cc0000
  | 0, 6 => 0xcc00ccff00ff0033003333003300000000ff00ff00cc0000ff00cc00cc00ccee00ee00ee00eecc00cc00880088aa00aa00aa00ff
  | 0, 7 => 0xff00ff00aa00aaee00ee00000000ff003300ff00333300000033000055005500550000aa002200aa00223300ff003300ffcc00cc00ff00ff
  | 0, 8 => 0xff00ff00ff00ccaa00ff00aa00ff000000005500550000ff003300ff0000ff000000cc000000003300330000330000003333003300ff00ff
  | 0, 9 => 0xbb00bb00bb00bb11001100110011cc000000000000ff000000aa0000ff00aa00aa00aaff00ee00ff00eeff00aa00ff00aaff00ff00ee00ee
  | 0, 10 => 0xee00aa00ee00aa00005500000055cc008800cc0088cc00cc00cc0000ff00aa00000000ff00ff00ff00aaff00cc00ff0000aa00aa00ff00ff
  | 0, 11 => 0xff00cc00000000ee000000ee0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xa0c5014100c0894100c38140c0c10140a0c084406080804
  | 5, 0, 0 => 0xa0c12002a7c18202794417060492880a0c11d51014e0202a2029b040544170608d2880a0cc825101418230a20b83045944032a04a2880a4c1015060490b22a407830439468506080a88180808b5
  | 5, 0, 1 => 0x100c11a16a342830249440506097a885c0c1015101419a24a2028304b5442c06080aab0a0c1015200c10154a214835059539706980a8f06080a550a0c12402a2028346094b8304048aa206080a15
  | 5, 0, 2 => 0x4e141994ca9c1a6022d5b050605aa8506641115100cc8216ad07830405443306a00a880a6c092510141b262a20283324953850698d2880a0c13054e141a62caa41a80245440518080a850608d115
  | 5, 0, 3 => 0x100d40182a141821c455385060602bf0a0df025100c10e16a21e8302f1441706080a901e0c0925101418276a0c120022d4405063892880a0dd12510a418172a141a40249480f0608b28506e00b75
  | 5, 0, 4 => 0x608b0b22a201825e2d44030406228506589115100c10186a20196242d558304045a8506980c25
  | 6, 0, 0 => 0x100d902022d8429060940160a0c10122dd88080a0c10e6103c182500584290a0c11668e2028304058405060a3016101478304598403040459e610141b20249843d0a0c101600214835005440506e010166c202830405840506080c56
  | 6, 0, 1 => 0x103c182022d840506080ce64e20283046980270a0d301510141829a0593880a0c116610166030405844b0a0c101610a42830249844a0a0c1016101478302498283640809161124783040580080a0cc82510141990405a4080a0c1016
  | 6, 0, 2 => 0x112418250058405060a80164e141820245840506080a564e20182022d828304048a1610cc283040588051e0c10164e141824c0584050609416610141829e0593880a0c0926521418202458429060808b610882830405828f06080916
  | 6, 0, 3 => 0x101418202f1840304a008b63e2028304059b080a0c09261124283024984050608b0b600202832c49440506080946114c28304058405065410167e202830249a9080a0c10164e202834c0580101e0c101511442830405840506a00926
  | 6, 0, 4 => 0x20181242d48081e0c1016101418203098405060aa8160a0dc020245a485060809161014182a80584050608b12600141822c454405060490b61124182022d80080608b0b57e141820245843d0a0c09267e20182022d828304a00916
  | 6, 0, 5 => 0x10141be040584050608b1160a0c1012445840506080b96101418262059a080a0c1016100c101242d80030404591510141824c59840506080b7610141820305828304045916001418124454405060809e6100c146022d840506080b56
  | 6, 0, 6 => 0x1014182028580082e0c101510141d80405828304980916101419904998403049808b61014181244593851e0c101610141d7040588080a0c116644141820245840506080aa61014b830405840506080d6610141cf0249840506980926
  | 6, 0, 7 => 0x13882e0c1016116428304058405060493567e20283640984290a0d40163e20182022d880506080916101418203018808060808b6100c101165184032a0808b60a0c15002458405060493c620202830249840304045916
  | 7, 0, 0 => 0x2028304595f880a0c10161014182500593880a0c101610a4283040584051e0c101610141b2040588080a0c101610141820245840506093016101418202498005060809150020182022d4405060808b60020283024944490a0c1016
  | 8, 0, 0 => 0x80a0c1015
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3bd1cfffce10effceff10c730c10c31e0e038c1c10288d3cc031ef10
  | 0, 1 => 0xfce1000288d300fff1000c31e0e003100ef38cf3efc42e300fff1000
  | 0, 2 => 0xfce1c10d772c333bd1cff0000000c31e0efc73e3ef000effffffff10
  | 0, 3 => 0xfff10ef0310000d770c10c31e3efc73e3e0288100038cd3cc288f3ef
  | 0, 4 => 0xfff1c1038c100000000efefb100038cd3ccfceffff000ef102b91000
  | 0, 5 => 0x288d3ccfcedf10c732c33fcefffffff1000031effffceff1038c1c10
  | 0, 6 => 0xc10ffff3efc730000fff1c10fce1c1038cdfdc38c1000288d3ef
  | 0, 7 => 0xfffd3cc38c1000fffffffc42e300d772c10288d3ccc73e3ef38cffff
  | 0, 8 => 0xfffff102b9d3ef0002c33031e3ef0310000000e3ef03100efc73efff
  | 0, 9 => 0xefbf3efc73202338c1000fced300fced3ccfceffdcfceffdcfffdfdc
  | 0, 10 => 0x38cdfdc031002338c1c1038c1c10fce1000fffffdcfceff10288ffff
  | 0, 11 => 0xfce100038cdf10
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb137d8afc08275fc0ff004d3fffff30e8e0b2c7d756d8d7cc03f7d8a
  | 0, 1 => 0xfc082006d8d788fd3828af3ce8f503f00ffb2c00004ec8275fff828a
  | 0, 2 => 0xfc0ff009272833b3f7dff02c0075f30e8f54d3828a0007d75fffff8a
  | 0, 3 => 0xfff82ff03f008a9272833f30e8e0ff0eae06d8d7ccffcd7cc6d8d7cc
  | 0, 4 => 0xfffffffb2c000000000756db828afd8d7ccfc0ff750007d006ff828a
  | 0, 5 => 0x6fcd7fdfc0ff000032833fc0ff00fff82ff03f7dfffecff75b007d00
  | 0, 6 => 0x7d75fff828a4d3828afffff8afecff75ffcfffdb2c55446d8d7fd
  | 0, 7 => 0xfffd7ceffc8288fd3ff8a4c0820092728026d0d7884ff82ffb2c7d75
  | 0, 8 => 0xfffffff6ffd7ff000283103f00ff03f00ff0000000013008a4d3ffff
  | 0, 9 => 0x6dbd7ce0030002b000000fc0d700fd8d7ccffcfffdfd8ffccfffffff
  | 0, 10 => 0xfd8ffcc0270033b087d44b2c7d00fd88288fffffcefecff006d8fffd
  | 0, 11 => 0xfec8200fc0ff00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 90 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 90 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 90 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 90 then wireAt i else 0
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
  | 5 => 63
  | 6 => 155
  | 7 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfdb93c9ffcdbae08fc6186b5fbc0e648f75bdc30f369ed96f3177beae79e3ee7e793b512e59b5ebbe4224df2e1db7a85e1626cf8dde6883edcab91a3d818a8f8d3b39ee0d1fbc53fcfa1ef83cc7ec2d7bd7f879dbc713771bad3905daf5dab68adb02d8aaca377fda84e93f1a5e2e6eba1e6ffbfa06f108e9522cdfe92290c6481f950867335e43e6d6cc14567ba10b061039b115beb59115629b3f45217e40e4e74ad684d851dbd48a8bb043dab58b5356a32e52832294127b801ee2352f7d622b257691ec068cf1a5b5eb719f6a65f17b2bd1314aae80713586861120ca1b411927a6110f1d9f40db5e4a00c8ccfdc093d0377089ae14204d7f95f
  | 6, 0 => 0x63f25c0d62457c065f12804e5ed935a35d5db04459a155e65996289b57227ddb56baafed568436f9567cb6dc56438df555bbd1f4551d18f754cfd6d55496adee53a251f4534ad11c51cff4274f3d47dc4dd5ab3149a9e39043e8630840c6c3393d7cca673d22f5d73c61b9213baa6c9a37f33d3e37b848e436a95e29362910ed326207382aa13bac2a54025c2932dee3284bd6bb267978ee2182bb76216efda020430dda1b686767183709d6180b7bd41570480013d1ffbe13a671bc12c3ee3b12bc9db91249c6e81085cab80fe011240e9757710b0410e40835f194066ea6de03f2196303de45710311e4a20211824901e5f4470176ab7100804d26005678fc
  | 6, 1 => 0xca21c25cc5933e73c53e9485c1ead472c0aa4293be98f3a0bc45387bba7ef3f2b4d44326b437223baa84bb06a82ef62ba6bd2373a65d0e3ea5e2e6eba542467ea3c9ec13a13b8999a0dd3c669e3895129ceb4dcc997e9dea990c615595f8d0d39553dd50954c8cce92096e9e91f62c1391e8c0fb90aa02728fd40b788f1cbef18c44f85a8bf2a1508a68fb878767e8748603f16f84f7d11f81ac4a31811e803b8092c7077fd3c42d7dc654b37cd87af27c89c1b17be4219c7a847ae57a37419579ebcb457824b79974e14ff7744373fa72c2b7ec6fbbb0286f7eb70a6edab9be6ed249926e78821b6de3f2776ddf7d246d263ee76b56a6106adaf0ae66643a24
  | 6, 2 => 0xff793b59ff3c613eff1c5b1cfea998f5fab4a6aefa7716b0fa5cabccf8c743faf0ed9ce9eff69d78edb8bde4ece08e9deb919360e9d907e1e9b0a380e96d8581e55b1352e445f68de0ba0062dd1e0fa6d9d115ebd891550bd887ca38d3461684d2bf3f61cf4fe8d5ce10691f
  | 7, 0 => 0xfab4a6aeede69525d1cd36f1cffad924bef1a836a5e2e6eb9661eed3963660d182092a6e6e2182753ed527902659db28236d2b7b0ed4e76f0893e0840322b61c
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x42020003840400628808000610101014402c90088058a03100c00c52016280440202038804a2051008080620142908402000084000007080324c820180988403003248061062900a44062010501c402c903880592051008000000000014200c53108040c071008000000103014402c50388059203100b140a201
  | 1 => 0x3244000062080800c91010018220000214404006408080081101000822020030440400420808000a101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x51349120419020f38d3072cb2cb2892041c60c51440c2040
  | 5, 1 => 0x116d659b6994925086075d044711210544418d35610f215
  | 6, 0 => 0x21c91c7df8e272179e7e08201e074420875f11e75c704108
  | 6, 1 => 0x2087e885f70421d20879220879c7a02269de72681c125788
  | 6, 2 => 0x1dc78481e12381e91f4484887c789c79ea6172921f720212
  | 6, 3 => 0x2082294681dd11149e72011e8088041088a3808708a1181c
  | 6, 4 => 0x2012021f20491e45c7c796622894821211f7aa223
  | 7, 0 => 0x204104104104108204108104
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 1 => checkCutEntry dom_51 roots_51 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 72 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 72 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 127 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 127 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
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

end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 9 := S_55.noCircuit

theorem low_59 : Lower dom_59 roots_59 goal_59 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f00, 49, 57)] (by decide +kernel) (by decide +kernel) low_51

namespace S_61
def pairsG : List (Nat × Nat) := [(0, 32), (1, 33), (4, 12), (5, 13), (5, 37), (8, 12), (8, 40), (9, 13), (9, 41), (17, 49), (20, 28), (21, 29), (21, 53), (24, 28), (25, 29), (36, 32), (48, 32), (36, 37), (36, 44), (56, 40), (57, 41), (48, 49), (57, 49), (52, 53), (52, 60), (56, 60), (57, 61)]
def r1sG : List Nat := [0, 1, 4, 5, 5, 8, 8, 9, 9, 17, 20, 21, 21, 24, 25, 36, 48, 36, 36, 56, 57, 48, 57, 52, 52, 56, 57]
def r2sG : List Nat := [32, 33, 12, 13, 37, 12, 40, 13, 41, 49, 28, 29, 53, 28, 29, 32, 32, 37, 44, 40, 41, 49, 49, 53, 60, 60, 61]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [62917934325792]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 1
  | 5 => 49
  | 6 => 22
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4d2c3515
  | 5, 0 => 0xfc701dbdf74a8e9bf6b9c127f68c5e80f62dadc8f12dd4c8ee2c8a89e7647a3bdf6356fcd35a0f63d0a97b26cef6ce76bcaa5343b5137d59af7648c1aeea3562a02101d59e086b9a90e1a28d8b84ec7a887adca88383c93b832518838141b8e2782e51cd72788555702d2e8e6c1c5a5965a20920640dd24561c1332d5da0e5e152f7ffa04441741443e2c35c3be1a01d367fbd943544ae2130ead9672be07bb128938e0122a464bc1e5e90ba1d5a9ac7163a46dc120450360fac7ac70f6807b2082e2ac5
  | 6, 0 => 0xe8865fd0e3c1d732e335c3d3e054aec2d46c9046cc9e836fc7ac3e4dc57e2f84c50133acc2be4c71b9bca21db479dde1788d0285782e51cd702d2e8e6888f6dc653667d852aa1f2b30ead9672f8f29321944d73e03425ce7
  | 7, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccf333333300000000cccc0000cccc0003322332233003300cccc0000cccccccf300330033003300c0c0c0c0c0c0c0c2222222200000000
  | 0, 1 => 0xc800c800c800c80333300000000000000cc00cc00cc00cf333333330303030cccccccccc00cc0330033000000000088888888ccccccce222222222222222
  | 0, 2 => 0xc0c0c0c0c0c0c0d1111111111111110000cccc0000cccf322332233223322cc00cc00c000c000011001100110011ccccc0c0ccccc0c3300300033003000
  | 0, 3 => 0xc0c00000c0f322332200000000008800880088008a222202022222020ccccc0c000000003322332222222222ccccc0c0c0c0c0c0000333300000000
  | 0, 4 => 0xc8c8c8c8c8c8c8cb330333033303330cccccccccccc0003333330033333300cccccccc88888889111111100000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc20404
  | 5, 0, 0 => 0x18120d5545048347518550135461530485185081494614120d5191401214614f04851420491d4638120d5305081014508100752c5281214614204950c20481d461440815
  | 5, 0, 1 => 0x19108171466c204850812151d4615a0815194081554550204751850805d45081207519108101461540815199081214e08120751820486146142597518e50205464420565
  | 5, 0, 2 => 0x1850818145081587518221755450885c751820487d4615409754420481d464540815185782054638221751850403546150048518504d754614158d5185217354644120d5
  | 5, 0, 3 => 0x60c20485
  | 6, 0, 0 => 0x2c614204861850812076191142048618590204868c6142048618508a04860060812155005081207500615408151a214204860061420485006382048500614120d5185502048684614204860061420405
  | 6, 0, 1 => 0x18508120d6006142056500614221751850a5048600644204853061420486
  | 7, 0, 0 => 0x61420485
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffffe0003fcbf0065861e0ff2ffff9618780c34e0e4500000
  | 0, 1 => 0x8a08301fe40000d3cf0ffff9c1cfffc3c19600002283fffc505b9a
  | 0, 2 => 0xcf2c7c6ebe91940340ffe587bfacb0000069e1017ffff0e6586000
  | 0, 3 => 0x3c79600000000d0d4505a18fff00019616e6bffce0e0068000
  | 0, 4 => 0x2eb6fcf7defdfcffffc01fe5ff83ffedcd3af8000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd959ffe4d4ff03f007fe7ffefc0fd59c71b7b3c33e5e4f21312
  | 0, 1 => 0xe28db59f80480071c909ffffffffffffffc700502793fdf4f25b9a
  | 0, 2 => 0xf30686c3691940fc0ffffe7ffee38dbd80060007f33f5e7046cac
  | 0, 3 => 0x330287ff84d487109094e25a98fcc2421ff96f6bf33f5e01f8153
  | 0, 4 => 0x3fb3fdf79e7dfcffffea7ff1ffb3ffededb0d8041
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 27 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 27 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 38 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 38 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 38 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 38 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 36
  | 6 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xb4c9e99d
  | 5, 0 => 0xf71871dff1a752f6f0b6143aedb99719e95f0bcae822043fe527ce7ee3c1d732e335c3d3d46c9046d1358e858e9fc9138538e25f84c46055848fb5f97fba9cf9788d02857430f06f6a00ee96653667d86455fb3359e07bb952aa1f2b526bec414294d34c41b065993159427d2ed2432c2de2902e270d52a325a9ce351bde04401698f7940a78b9750658a45e03425ce7
  | 6, 0 => 0xdda09adcd3b21256c2a4578ba323d1d6938a29818cff9f0a6921a5eb66c80b75433ec291390efd9136487f0126460bbe1acbddc7
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x79a39af57ed55a05
  | 5, 1 => 0x33
  | 6, 0 => 0x156fb1a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_44 roots_44 4 s ws hint
  | 1 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 2 => checkCutEntry dom_57 roots_57 5 s ws hint
  | 3 => checkCutEntry dom_45 roots_45 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 49 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 49 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 22 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 22 → Z 6 i = true := (range_split z6_0 z6_16)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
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

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 8 := S_61.noCircuit

theorem low_62 : Lower dom_62 roots_62 goal_62 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5500550055005500, 4, 12)] (by decide +kernel) (by decide +kernel) low_54

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 2), (0, 32), (1, 3), (1, 33), (18, 2), (4, 6), (4, 12), (5, 7), (5, 13), (5, 37), (8, 10), (8, 12), (8, 40), (9, 11), (9, 13), (9, 41), (26, 10), (17, 19), (17, 49), (18, 19), (18, 22), (51, 19), (20, 22), (20, 28), (21, 23), (21, 29), (21, 53), (24, 28), (25, 27), (25, 29), (26, 27), (26, 30), (59, 27), (36, 32), (48, 32), (50, 34), (51, 35), (36, 37), (36, 38), (36, 44), (56, 40), (57, 41), (58, 42), (59, 43), (48, 49), (51, 49), (57, 49), (50, 54), (51, 55), (52, 53), (52, 54), (52, 60), (56, 60), (57, 61), (58, 62), (59, 63)]
def r1sG : List Nat := [0, 0, 1, 1, 18, 4, 4, 5, 5, 5, 8, 8, 8, 9, 9, 9, 26, 17, 17, 18, 18, 51, 20, 20, 21, 21, 21, 24, 25, 25, 26, 26, 59, 36, 48, 50, 51, 36, 36, 36, 56, 57, 58, 59, 48, 51, 57, 50, 51, 52, 52, 52, 56, 57, 58, 59]
def r2sG : List Nat := [2, 32, 3, 33, 2, 6, 12, 7, 13, 37, 10, 12, 40, 11, 13, 41, 10, 19, 49, 19, 22, 19, 22, 28, 23, 29, 53, 28, 27, 29, 27, 30, 27, 32, 32, 34, 35, 37, 38, 44, 40, 41, 42, 43, 49, 49, 49, 54, 55, 53, 54, 60, 60, 61, 62, 63]
def mpG : Nat := 0xffffffffffffff
def pool6G : List Nat := [65125579096578]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 46
  | 6 => 653
  | 7 => 1154
  | 8 => 334
  | 9 => 23
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf9ebae8cee83ca36ee2a376be776916be36f4dc5e067d8c0dcfafcf7dc801eccd80b9f85d7030240d4ab8b88cb4691fec9a19bb3c51a2e64c325e870bb0836feaae6660fa82a8520a653c0679d88f9099638fbbd8f4176b68f3c4ddb8e689db68bd6babf8a118e818721b14b81dddfea7f364f157495067e73b7b5ed640326285f9e99675daa2d75552304f35462d1f850c2ceb85053485c4e693cf041d7237e414c39dc389cce3d362b8fec288ff6181aaff7b904674300
  | 6, 0 => 0x1cc812db1c62c0501ad0e1211a2c019b19d398c418a6dcdc1863f2ad17fb08591744aad416f8d83916e6f9a216de452f1669915c15f966be154c81f415458b5f15345396146e34f01408870912be857a12be029d1256d50d125590d91117bc6710efe12a0fef87d50fb71aff0fa3f14d0f86f3620f6a61590f4b7f560edead9b0ec1f1ee0dce5bee0cf34a300c7f90720c7cbbab0b1419d90ade15380a8b3d1a092fdc4b08f32cc108d7f62e08c698f7085d7afa082ad59107f6bbe007be6f5a078a309c077a4967066e1286063eb569058a6c5f0588b30405856d6e05250efe040225c9020d6f6d01e34f9601b7e04c00eda6d000e27e570059885900308096
  | 6, 1 => 0x3a0e13fc3986481f3966b0c0392ea19b3917624a3776c274371d58de36e94a4636475bb635c38bdd339065b4336ae5e832dec13331f9a5e831d0bad830ca3f2a307b6ab1306eb64a301f85992f7574742f5cac4f2f1d11f12f19cddd2e46739e2e0e27082ddd3a4f2d89a10d2d299ff62ca7cc942b6424422b05a75b2a9652ee29bb3417299ab11f297546cc28e3807928d9480d2801900927bec6fa277482882748a4d826ff6e5d2663ef8b25e10cd32533c07e246088b4238d1626234953f321d3b8e221aa184b219e23d221273535211bfdbb20ca91ed209b5dd31f6e51341f6bd27c1efb43b41ef1c31e1e497ec11dde58651dbce7291d8a2b191d4a39ee
  | 6, 2 => 0x4f05119b4f02fe524e71f8a04e5f7f2e4e42feb34e4254334dcfd4224d0a609b4cbc9d3b4c856c514c42d4bc4bd345a04bd1e4964bcfdc944b6f12124b1039564a9515894a8e4c204a51b66149ab39584931c4c84922237148f4dc144831998e46dfbc75469e9841468426b745ade490456f08864504745c4484eb594407708143cbf64743a85bf342b186bb42636565424c63c7422ec186421f777f41fae92641aa2f17418d3bb641899559417c3781413b2198408c557d407ac302400e1bba4006d47c3f082ffe3f0828f83eecd2843e989d223e5595a93d8ca78a3d6089e83ca59de33c9ab4353c9a756a3babf7903b8256f93b7d1aa53b5b00e93b4ad34d
  | 6, 3 => 0x6a0153b269ad4ed0682adcba67b1ce2266b0f0fb66a8ca4a661b136a659ff939654958f6653d59ad64a5f41a640f4c9563c6059f63b8b5c163b1b2d1639bfd76634f199a6297960b61fa758c6176fb416085017e60769ba96042c6f55f60e3885f3d701e5f1d69795e4de1e55e2768495e177c725dfc74bf5dde24ad5dd632775da90e165c87690c5c0700345b7ec2495b61d4075b49d8815ad2262b5abbb5ff5956b601592c5f5458cda01a57b0af52575e43045738c89656f9e1b6567e85ca55f40bc654bea290549b23795497336353f080cd52efa0f8528b5007524ef8e35242a27851da2f9b51b32944515f4698514f012250a7aa535017d8814fb25125
  | 6, 4 => 0x80eea0f380c8ca4d80a2987a7feb13b47fc57ba57f3db57c7e66bd657dcaccc77cbca00d7bd8ec0c7b6032bc7b3832d67a36c1967a18ef867962f6f27939b6eb7915aecc790a865379050b217881905577efbb2077d65963775545c075bbd00f7569451075635802754b75e274e73060745f9790745170c3742f87cd74297a2b73e5da6672ef6dca72d56628724312b472339cc672233bed71eb314e7109cadb70f71bd170c7a0b870a906da707f65077034fcf66fe1d42e6fb186526fa4e7fd6f37797a6f0d190b6e88b7af6e089da86e06e44d6da7f1686d614ff16d1123646cf4badf6cbfb3a36c3103ce6be933226b20b3356a64b7a26a3f4d4f6a04cc85
  | 6, 5 => 0x9bf30eca9be07f0d9b3e98589aefd6e09a95faa19a5f11fa9a5248ba9a18807199bd0b2a9950f8339906d5429826422d97a7848896ac1a7e9471fe5993f3335192f0bfa991e0366891cef84e90dd6d589072c53c9063a2bf8fea7b9e8f96905d8f4176b68ee932258ed7d6108ea17c538e02b4fd8d73a31d8cbf2d5a8b9274b28ae209898a8145888a76c3dd898c3273895ab984891f5939891e122788e6823588e557b988e260c588c023b688b087ca87df22fb87cbf949878e82d68728833486f0702a8647a0c2862b1b57856d3047856b869a84f3d5a584eee45484e61a2d84e0f19984d9857284ca74788420e39983ff14ca83858d7e8305193681df196f
  | 6, 6 => 0xb5400809b5165039b3f7eeafb39f6cabb38e5076b312af53b2abe257b2953b58b1a27f24b1730d5db05fd823afcf25ffae6013e6adfa9f71adabdb8aad1f047dacf469e4ac146625abf003a7abd162b8aa976b14a9d951eaa98c6e46a989727fa9869806a9733060a8f44c75a8927121a83079daa8118e2ea77e0463a75463cca6bdbeb8a674dd6ea668142ea62176c5a4fddb7ea4a14780a45f9b77a43c0da1a3e2d3cda388a3e6a36732aaa32a0ce6a31b9160a2f4856fa2511afea219c46fa1ca3707a1bdb771a140a22ca094c7f9a08219669eb930479eb63d339e2dbe589dd15ec29d4c2b499cf512679cdd57e49c8890b09c7d7edd9c68e97c9c5e78f8
  | 6, 7 => 0xd195c33bd15eeae4d0f5a816d0c86897d0b07052d0993101d063443ad0370009d02f4ca9cf60d092cec1f621ce5c4368ce5c1ebbcdf128adcd5fdf35cd0a2ee1cc9df061cc2fe41acb4b4c0bca85d20cca8480aeca25b204ca188061c9a7b413c915bab1c827a0acc80a1a76c74d6610c7463b87c733e0dac67a1b22c510e136c4e4a537c412f503c3ebe547c322cb51c272d5b4c14a2b6dc106a32bc05b16c4bf167978beda9fd8bed8ed1cbe6b1834bbf1b074bbdb7d12bb1e1566bb037aa9bafcce23bacd8f6eb96a3e08b9558799b91c8937b90a3106b8b45d79b8926df8b87c6e15b85d01a7b74d6c78b6f029e9b68b058cb62c91b8b58891e4b5619911
  | 6, 8 => 0xe686e052e612d77fe60a4157e5c583dbe59c00d9e5787d88e57667b4e4e7bb9fe45a8104e383a160e2f2e8ffe2c3b4e5e1d96dd8e1ce3c1de1caf252e1413fe4e0a17c0ee052e4b6e006af77dfa0a119def36fa8deddd903dd6561a9dd5b4520dca52eaedca1e775dc343ffedbfb8d12dbfabe87dbf74273dac56327dac07e76da92a354da2ffd57da26f0e7d92490a7d90b6410d8d1f02bd8be031fd89722bed833d92cd70b2a6fd70a43a1d6df5d83d6487b6ad5f6e9a5d5d11612d5ace93ed5ac6935d56936b0d54361ead4af5d1cd49a4f05d42815d3d4050d95d3a7741bd32d0734d3225edfd2a96f50d2962565d2683299d2524aa6d21e525dd1af4a74
  | 6, 9 => 0xfc539f13fc4fb802fba16ea4fb875ceefb689d30faf5b15dfa905402f9ebbb94f9deee25f9bd7ce9f94acfaef911a158f7957ccff7705324f7560a7bf6bf3ed5f6b4165cf6734b00f660afb3f6203473f5dedc51f5851674f548701df44672f4f3b2e929f3603ad2f305638bf1db4f4ff1c98b8ef147946bf139598bf0ec7e8cf00038a7effe615fef8c90beef579a51ee853c4cee603f70ee23a80aedc5ba5aed8b8db4ed344b55ed2150faeca8226aec5b3c7cec4582deebe74499eb4cd050eb2e5493eaeb502dea9e4ae8ea2d35cfea29e71bea073ad1e9d26d90e8bfcc0ee88af6b4e80808dae7bda4cae79b645ae78c095de7378986e7156822e6b6a718
  | 6, 10 => 0xff7bebb7ff390f0bff124610ff0316fafec7dbd4fe71712dfe32bfb2fdf478e1fd3b5006fd018d6efcd413c9fccb27adfc9bd547
  | 7, 0 => 0xd3c03aa0d1a20270c2d1daa0c00178c0bef8a3a0be12c3b0b1419d90ae4e73e0a8c769f0a51d1c70a200d4a0a14bfd509baeccb097f425508cb9ce108c012b30895d5190883b66b086df8bb07cb813407983db6076928020750f5920740f97806dd0edc06d59e3706993a6b0694c235068118f1065f9305065b88aa0634607c05fecf0405c0e5f605ab6a770584bedf0531562204fa9f7d04fa6d9d04e90f2c04a25e9404715e16046715b20462e13504408d8a0408fbf9039059ac0371beab0361e5ad035e65d2035cac7703538b9602c7e1c60249c9fd018c5de90186cbf8015f401001387c5e00eab9c300d17a7300bcc88900a8eff1009978f5000aa7fb
  | 7, 1 => 0x1afdd39f1ae3b8971adb9ef91ab0fd301a8d1f221a7156791a36b9c319a7594a196c97d4195e48381924cda41908bab918da5da418ad216d18828e2118729be3185ae160183e5d25181b6ec817e672f8178afc101783d36c16a0d74d1682538b163e98e81635ced61628fe991620269715ebf2fa15dc9b7615d9e63015c5698315613a26149a4ea113d3a4da138bc72e136036f6135a76ff1357233a133bd65512fb73d412e04d561227f09d1194d57e113b774e10b47c7510ae49b3108dfb001082e40b106a746d0fef87d50f27162b0f1d523d0f17edcf0f1120150f05699e0ef2837c0eeac9300ee6ec3b0ed3af120e9fc5260e68f5ce0e5684bd0d6a4155
  | 7, 2 => 0x2abf74ef2aafe6892a5af2ea2a306da72a2ea35d2a1cd322293e2150293c0fd5292965062841347c282ec36b282e0aca2791efa1275d1a97274afbe926b85e4826723f6725fd7cc62557565f2526457124bc32c9249ccc6f2472aff523efb98523a12dde226e27462222da932217f0e52217b21a21f266ea21dffe0b219f004121883b572129344020d83d9920b45b682076b11e206d00e32059c65c201e8de21f062d621ee1571f1ec8cee61eabde4b1ea8a68e1e9f0c751e9e8b601e05f2111da776b91d9769031d6c0cd41d2bca441cd6aa731cb550921c9a958e1c803fe11c6ef0421c6686f61c0377111bdf53ba1bc92f131b5236211b38011e1b34c146
  | 7, 3 => 0x37ae747637a4a12e379e351a3787ec4e376f86f537444b82371fff31371be02136e796b636dc834836c90eb036aee92135e7ed0735a12634355a85df354c0f9d35103fcc34ea9d8534b3dda73487b4ef34824e4b340c055d33f9f79133f8b6f933e033d933df7b7b33bf90e333b3dc6c339a4d6d3326806b32caf5f4321e68b831f3ad7631d02a4431508250311656bb30f40e0b30ec4ec230dccd3f3056c7c930233eb0301c9a442fd77b4b2fcef3112fb224de2fada2282f6d94972f244e602f1e9b132e90eb9c2e57c3172e2cb24b2e1f778a2ddbe4da2dba570b2d7eac952cfd4cb22cbb319d2ca0cd432c20cee52c002f4b2b850daa2b6d142c2b446f8d
  | 7, 4 => 0x4a13c16a4a058ddf4a04c69849f4ecd249ec05f449e2ce24496af2514887d501483a13a94819470e4804f0f9471ffdaf470a823046fb883f46f8474e46c8d587463c242d45f3d85945b5993d45a4de7d4599525b44cd0392447f234344656a0c43a4a4f94383784743546aa643536f27432bcfda42dd4d4942b870d0421be04241be98b941b0f69c412ab64e40fbfef9409f8ab4403aa2ec3fbcee743f36e8fe3ee60e733e2a98cc3d5db2783d5342703ceaa2313c771e663c46429c3bfbc27a3bf339c23b7148763a5949ef3a5731083a4b34ee39c733353973a2c6394b5a233912ba4038df448338a6e37638615262384bbab83844dc303823d1e037e71910
  | 7, 5 => 0x57a0789d5798fa7857773057576511a956f73cc156c051df567890b05675c4ce5626438a55eaa36555b239a6555f10de5539a68b54cd4b4954b63af3548cc5b55478803b54306802542a9fec53f4c600538762b55385da585365b3445359b3fb534c3a7b52968a335271f78f51ccfdab518fdc6151612ccf515c734550fcb6f250fc017750f4e59f50dee382509453695089060c5081680750806d945017d8815011dd494fe884164fe1f4524fbc89ff4f968dac4f0a1a614ea2fe414e5e83854e42b01a4e26f8cc4deb64974cdc74604cc68be54c87034d4c45f2134c2e2dab4bf1bf454be0cdb64bd65d2f4b5a26174aee95694ae58e0c4ade5a0e4a97a093
  | 7, 6 => 0x668f7aaf6687aaea664606fd663d5a50661b4a8264a6aa8e63e8c97763cd2b8063bb0cd263b72ebb63965c28634000846310a53b62cf941d62b5130262b4f35b628e5c246245d47962387e786215efe16213732161ee159b61c7627361ac3cee619992166185ac446178d6cc6165094160e2c0de6098d66d605a30a85f7401d15f1e84675ef680bc5ef22cfa5e93807b5dd010335d97f1e35d943cd95d2be8765d0c7e285d09429c5cb715065c70c3ca5c335d235c31781d5c24f7f65bd06e325bb9c0fe5b96d7675b4fc2595b1a6abd5acbaf8d5aca5d735ab8a9c85a5b627f5a4d5e1c59db1ce459166efa58c2ef595867f0845852a2d8580aba2258039e4a
  | 7, 7 => 0x7465df5a743e22257413256c739d8e07739446207352c52f7337e89d72f0dfcd72eb7d2d72bc21e472bb29d372929234725325c4723b0e4171faf6d871cee00e71afb5527192f2c971541dde710fb16270dd4d1d70cc7a707098f8c1709626f5704a65906ffe82386fc2e2136f987e2f6eec8df16eddc44e6ed517ad6e8e79a16e7e54036e5c06856e3d60666d72199c6d6b03326d2479296ca5bfe46c873f416c426ec26bad69396b9ca6a46b7beadb6b515a5c6afb3f026ac5e7666aa680f36a6c21046a6356dd6a5e2e4969b46fdc6993e63769548d24691d7141689eda7667d8c5f867a812d06784932a6739e711672e598166e018ab66c0728d66a8384f
  | 7, 8 => 0x819b4b08819ab9cc813346f9812b52b680e8b9e880e5759f80b4f63780a2987a809600b77ff389307fea41f47fda735e7f7faf457f5dd4017f5d02fb7f2e03877ebcca317e9642097e8094567e5eb0787e2a12b67dc7732a7d6e9ad67cf6327a7ce80ba37c9f7e7c7c8d51b07c6b304c7c6007d37bb861a87a71d1f97a5716df7a451b037a164fd779fd2fbd79b0492e789e7b0c786e568b786dfc597862d6897848b1297837235677f91bf4777d315677651d84774c34fe77300fd376ce0c4676bbf7e376af784d768b9554763327937623de9a75f83f6675f001ec7590c5d17588598475694510755c77a17528822974fb6bb77480d24774730a65746d4f6b
  | 7, 9 => 0x8e5910f58e40209a8e3d634f8e2e01ec8e29d7d78dfeff248dc02d048d8ecade8d4289378cfb41138cd297818cbb321e8c8d4e388c6d6aa68c49552f8c3f0db68c3afb688bc200e88b63de518b61a7168b55b5f88b37c86b8b34a47b8b047cde8addff2e8ad418d18aa3ab568a9882dd89ae061d8960107d88fdd71788b602fc88a97277888b0dc68869664f883606a888320b9e8807150a87e29fff8783847087618c5c874a584a870c485c86ee220f86bddedc869ca76286533b7286453eb985c3ded6859249518574e5528549cd2084e7610984366cf7842aa8fa83db047683be51f683ac3348838cae8a8315c73282aabd63827719248232e66481dbb5a8
  | 7, 10 => 0x9c6d66999c481b699c18e74f9c17c1819b8431b19b6f9ad19b2024bc9b0391649adb35989ad55a4d9ab8455a9a5fb27f9a43ff869a3d974f99d9957e99c7083d99b2b20c99968d4e995be1e1991ca95b990b8d2699016ebb98a20661989508df9865c5e99836ef2698330b6d9812780897e2ad7a97d23c1e97b23759970f84cc97008ce196f04a0d96df47e096d5f4609677bd2a966b2a80961563f89553881e9516e305950c3c8094d5102294cc812b94b341539413414f93a98caf92db25c292db058492bb609592646ea391ecb7d991e71ad891e35b0091b3d82e9007e3a18f6d04c48f69047f8f57c6da8f577a9f8ecc8e8d8e7fa0178e6beaf18e5dd6d2
  | 7, 11 => 0xaf470c66af001399aee9412baedd696eaedbeef0ae448bcfae0057d2ad875726ad7136f2ad12a581ac340d59ac2a5629ab49c28aab141e4aaaf7e2b6aaf2fdf0aa9b5389aa667e4aaa18fa17aa0b2f28a9d9cce3a9c3fd1aa9c34916a9744f92a947f467a905a2eda8a72972a8255610a7352dc1a683dfdba6768364a59a240ca4b7b929a4a14780a4862226a45629cca448d6e1a3e854e4a3b74bbea3a12717a383bf56a37f1985a3749775a3165855a2d7ee85a280f5f4a24ca910a241a4fda18ed7a9a0e24c9fa0cb8f37a04acc1e9fe4afa69fbed9729f7bf9f09f67cab99e99c5e79e2dbe589dc5ba499daa7bcd9d7f59869d4e037f9c926e6c9c7ed980
  | 7, 12 => 0xba4c3e68ba2c99ccba16269eba036cdbb9fb3ed2b9dd9279b9d31f25b9c476c0b9a8cac8b9a82248b8e4a663b8d0cbecb8b4c543b8862f55b8852f28b881a6f5b877b3cfb82ebfcdb7a8f6efb729810cb6ffe075b6c0a23cb67c8603b65b783fb652a0c8b645a547b6205a17b60a28a2b5774ccab558942eb53755eeb514edfeb46a988ab458792ab3d6fdccb3c9c30bb3686ebfb364a28cb334208fb328f816b320141eb312af53b2b9cfd5b2a16f37b2a00218b29c2d66b299699db266d3c2b23ccd8fb2069b61b1f68607b1a60c98b1514e89b12e82a8b1200722b110a559b0ff93c3b0c888bbb0ae330eb0901621b05f3adcb0053e6bb001bd5eaf81c9c5
  | 7, 13 => 0xcaea07e8cabe2c2bcaac0d7dca110808c9f3d846c9c03996c900de10c8f8b2c0c8a97003c862bc51c802f5cdc7e93d08c7be95a8c768e43ac756aa88c74f6e12c7482f02c722c4afc66f5291c56d3fcec53b428bc48380a3c46975e9c45b15b3c42dcdf3c41122dfc40a10d2c3c143e6c3896cdfc3774e31c307fdf9c2f087e7c25a785bc2140df0c1fd94bec1ea6b0cc0a7fd53c09f023dc091d8acc0429fd7c03dbb26c01666bdc00d6b56bfad3a07bf866c7abee21df3bebf8ebabeab9042be5e60d4be4f2cdbbe443450be3fd5fdbe2f1037bd575833bcfe4169bcc50cecbc878051bc4535dbbb806acdbb742655bb0d12b6bac09e9aba6a638bba606b29
  | 7, 14 => 0xd8f685fcd8ac13ecd882a03bd857c640d852b343d825c4b2d823951fd7fa6810d7cc0a4dd7aaa508d7899138d78489b0d73f0427d716699ed6df5d83d6a70273d67fc5b4d670e276d5a576d8d57f7a4cd553e3d4d5348624d509cd6ed430d163d3e21b68d395b018d342f70ad34272b9d32f5de1d3208338d2dbcc80d2d4b27bd2b65212d22fb43dd1fc0f46d1e29601d1d8792cd1cce4d6d1bac628d17225bbd032c21ed02ba646cfd785f5cf9f3853cf8d19a5cf1f44bdcef7f5b3cee27a34ce8469c5ce7e9b12ce6d2a74ce4abb00ce1c65b6cdebb28ecd58f545cd18a10acd04bf21cccc8a9eccb4cdb1cc016825cb877e07cb81bbf7cb349801caf5ba38
  | 7, 15 => 0xe51fb213e50cd6afe4c24696e4966ad9e4844c2be45ad9c5e458c67ce3d75335e3a86636e398d376e38d9811e2edef62e2dcb27ae2d0f16ee2cbffe1e2a3a791e25da227e232b543e22e7a77e22293eee1989ce6e17c9520e176bb89e1649cdbe108299be0f74a87e0c6e272e0addcd6e054a0c7e00d90b2dfbfc015dfafca8fdf542156df363f3ddf138139df0bc77bde9849e3de8ede08de8c50e7de83114dde6d3adade4dbcd2ddff65f2dde97157ddde2f58ddc30de1dd4c907edce410a3dcceb28adc8e32f7dc56894adbace4cedbaaaeb5db94eee6db3dab48db38ad37da803c01da608674da34e9b4da1a3f7ed9ef6a6fd9c9b650d9c3afa4d93025d9
  | 7, 16 => 0xf1e0e140f1de31ecf1da7bf0f1ce1097f0f99d91f0f73096f0ba83bff08ade85f0799319f05f2b52f04df3e5f047ce9cf00879caefa703a7ef7db586ef5ebb5def57b8faef04ec8eee803053ee091011edf34286edb12642ed73f890ed72a74beca8da43ec452a34ec3809aaebe8a748ebc59603eba52384eb9304d6eb4bbbe4eb46a0beeb42ca52eb222eefeb06b059eae429e0eaa78c21ea5edef2ea18ce6ce9eb6b25e940a7a9e8e13f4fe8cf8ba4e8bab8e2e87f3dede87ba55ce872445be7f13eace7bd6f55e78aac1de77177a8e75621b1e6e489dbe6d3c175e6ce78c0e6ac0150e6a63264e6986665e67125ffe6334511e62b425de626c786e61c5f1f
  | 7, 17 => 0xff86098aff3f4c87ff3d1588ff0316fafe24198cfd9d1939fd5ca2ebfd0f6905fc7614e9fc664364fc549ae3fc06b925fc065462fb88fb78fb689d30fb50f6a5fb3e6e67fb31eed1fb2abd33fb26bad0fad43a99fabfd2c3faa5b738fa9f2120fa9321d7fa6aefcffa3ed838fa2b1dc8fa1d55e6fa00f519f9b38880f96ca294f8d74033f8a02ee3f8514a3ef82e5cddf82aba96f8272205f7d411bdf6f4507cf6bc4f51f6b5bc52f66671a5f5a8e5e4f5887efdf586dc29f4c78678f4933848f4880fcff45bea4bf43f2e9ef41c0488f3e6b6e0f3a1c7bcf36d449cf353e2dff2ec96ecf2d2cf3cf2b10a64f27f1edbf261a728f2318ac2f2091ed0f1fe0360
  | 7, 18 => 0xffff0634ffa77b3e
  | 8, 0 => 0x2c2bbc8a2aa950482a7d9d152900b4f726c74c06268e2ccc25e407c62595651925029ba324f1d90e21f40ce01fc6605d1dbf2e791d291e511d0c61251c3bd1d81c1a73291b9b06e31ae554351ad3e37a186b8f5c180f157b179ba56816ed244d16c885cc16811ae015571efa15303b88147ef837141f8fdd1412925b140ddc3213b478a213b094e9131d3b5412b5374511f546a610dfc44d0f52f7e70de1f81f0d60e47c0d2c2e290cda57470cd4669f0cc838990cbae5ae0af1fed60ae68dfb0a5133e10a4a180909efeca509d69a7109bdaa1609ab8b68093db680075d3abb06d33f7405a02dba052b8f9904338c7802c7e1c601dd076b01737d8800f26ece
  | 8, 1 => 0x5e4e7aea5c5597f65b8a9b545a910ab559bf3e13595bb8d458bcfd2355fdc57d55e7a0d655da7180556cf3eb53fb90b353d9433551bfab7250d632f74d5602a84cfebf194bba97004b550f714a258bc548be36e947f73761479295b94716cec644aae862443331984307780a41e4c45341a234a6409f8ab4409e34a43fd89f2f3f521ef63f1911403eca17bc3e8587753d7b1e3a3ce83b323c79d3023bcc4b8e3aefec363a4a87f93a2919be3a1aa6c239dbea5038d4e1af387f886f372ddac836fa74a836aa15773578c84e34bd92e333dbc03533ac494931c32ec3319de39330452eee2f474c872ee5f83b2eb1aa0b2ea681922c9d909e2c8995d12c461237
  | 8, 2 => 0x8c27a7848c0b847c8a1d4ea2881c49d687abe57286ac8c488646d6de860a001b85cf5b4385a3bc0f859d96c684fccbd184135e9584013fe783490ab082fc963681fea26d813e6f728128f3f3809d616c8077f7197db0481d7c3a52057b9abeb87b7c8fb07ac297f5778442a176b73a47761caa9c73e927a173be14ec73a4843a7239d8cd71e3fb2171cce63971060879700149d46fef2b266f1f7e7a6e6a20686dad8e6a6d7b8cdc6d16df326cd46e566bf5ec266bee9c076be3cd786afb3f026ad542766a75398c6986998d690b81846722ad0067108e5264ede01564d6e24c644d15206438425e61b0ce8d608a602b603fd0126013f4556001d5a75f938c87
  | 8, 3 => 0xb1f1f8aeb1838f47b141b29ab08dc948b0316723af8e44b8ad7136f2acd99b96ac719787abd45145ab2fae5aaaea7c7eaa9c248fa99d0106a906a98fa8fc3611a8f48ae1a8aceb64a79e5861a77db8c7a6ea9da8a61c3eeda59a5c9ea558841ea4c92733a3bebdf8a3bd12ada3ac4ce7a0c6aa12a0bdc985a08ce91fa039bc459deb9d439dd97e959d717a869cee05e09ca6bdbc9c31e4e49bea8a5f9b0132a19a1c14dc99661cd89914f27f98a953c097e410729790a9e095feb81b95eedff595cb9afe95b97c50958aec4594ffe11f94ea215094dbd1b49492ddb292e1305c91ffdd07917f8e9790dec3a290c13cd3909436918f0950aa8ed4acb68d842507
  | 8, 4 => 0xeb406b8fea0c031de8dba282e8a202a5e7311744e6527f1ce5116fb3e3412cc1e27df1c3e2182b15e183f5d5e042b81ddf4ab4fcdf38964ede6748a4ddce86eedd44ebefdcf66048dc604a5ad963f390d7a6873cd749a837d71460e3d676da41d6494dafd6363344d5be2d13d3e57a00d304bc80d2b37aa2cff609b7cdef810bca93785dc9d81675c87c4895c7abb727c66c1ee5c5825014c52d073fc3827a75c3753fb4c33bcbb0c3101f35c2d474bfc04a8d0ebfb0bb14bd880469bd4946fdbc41653bbb553d6fbab4727aba11faf3b9046fc8b8db3bf4b7acf0edb7794bf6b5d6d36bb49043bcb401a675b3f4538ab3c7f7b0b399a266b2c1d4feb22c729d
  | 8, 5 => 0xfffdfc59ffb3f673ff0a3806fdf4a2a0fc327fb3fb7112acf8ec2452f80adb2cf5b49804f3c7c4c5f071128bf029aa86ee18b783eb7c0bb4
  | 9, 0 => 0xf92dd199ee12c54de5f2c308d43a869fc43bc065c02871debc1d1430ba47a138b749d50ab03b1c5f8f8b65ae5d017f5159e4d2204e31041e46d957713ef2c9303e51fe3b358f846f2f71dd06242a74e0196926bf19570811167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffeeffeefaeafaeaffccffccf0c0f0c0f0f0f0f0f0f0f0f0ffff0000ffff0000ff00ff00ff00ff00ccccccccccccccccaaaaaaaa555555550f0f0f0f0f0f0f0f
  | 0, 1 => 0xffff000000000000ffccf0c0ffccf0c0ffffffff00000000fcfcfcfcfcfcfcfcf0f0fffff0f0ffffaaaaaaaaaaaaaaaa0033003300330033ffffffffcccccccc
  | 0, 2 => 0xffff00000000ffffaaaaaaaaaaaa0000003300330f3f0f3f00000f0ffffff0f00000ffff0000fffffffff0f000000000ffcc0033ffcc0033aaaaafafaaaaafaf
  | 0, 3 => 0xaa99aa99aa99aa99ffffccccccccccccfac8fac8f0c0f0c00000000033333333fffff0f000000f0f5555555555555555f0f0fffff0f0f0f0ffccffccffccffcc
  | 0, 4 => 0xffffffff0000ffff0000cccc0000ffccffcc00330033ffff0000ffff3333aaaaaaaa88888888fac8fac8fac8fac8eeeeeeeeccccccccfffff0f0fffff0f0
  | 0, 5 => 0xffccf0c0f0c0f0c055555050555550500303030303030303fffffcfcccccccccaaaaa5a5aaaaa5a500000000ffffffffaaaaaaaa05050505aaaaaaaaaaaaffff
  | 0, 6 => 0xfffffffffafafafa000000005555555500000f0f03030f0f0000ffff0000cccc00330033ffccffcc3333333333333333aaaaaaaa00000000aaaa5555aaaa5555
  | 0, 7 => 0xffff0000ffff030300000f0f00000f0fffffffffffff0000ffffaaaaffffaaaaaaaa0000aaaa0000aaaaffff00000000fafafafafafafafa0000ffff00005555
  | 0, 8 => 0xff00ff0fff00ff0f00000a0a00000a0affeeffeeaaaaaaaaffccffcc00000000000000000000ffff5555555544444444fffffffff0f0f0f0ffeeffee00000000
  | 0, 9 => 0xfffffffffffff0f0ff05ff05ff05ff05ffffffcc00000000fffff0f0fcfcf0f0ddddddddcccccccc0000ffffaaaaffff00330033ffffffffffffffff55555050
  | 0, 10 => 0x55555f5f55555f5faaaaaaaaaaaaa8a8ffffffff55550000ff00ff0fff0fff0faaaaaaaaaa88aa88aaaaaaaaaaaaa0a0fffff0f0fffcf0f0aaaaa0a0aaaaa0a0
  | 0, 11 => 0xffffffccffffffccfffffffffcfcfcfcaaaaa8a888888888ffff0000fffffafa000000000f0f0f0ffffffcfcfcfcfcfcf0f0f0f0f0c0f0c0ffffffffaaaaaaaa
  | 0, 12 => 0x55555555555550505555555577777777aaaaaaaabbbbbbbbffff0033ffff00330033000000330000fffcfffcf0f0f0f0ffff0000ffffffff00000000ffff0000
  | 0, 13 => 0xff00ff00ff0fff0f00000000ffccffccaaaaafaf000000005555555555554444ffeeffeeffeeffeeaa88aa88aa88aa88ccccccccccffccfff0f0f0f0ffffffff
  | 0, 14 => 0xffcc0000ffcc0000ffff0000ffffaaaaff00ff00ff03ff03ffffffffffffccccffffffffffccffccaaaaaaaaa8a8a8a8aaaaaaaaffffffff00000000aaaaaaaa
  | 0, 15 => 0xffff5555ffff00005555000055550000fffff0f0ffccf0c0ff00ff05ff00ff05ffff0000ffcc0000ffff0000ffff0033ffccffcfffccffcfffff0000fcfc0000
  | 1, 0 => 0xf0fffffffffccccffffccccccccfffffafafffffafaaaaaafafaaaaaaaa555555555555000000330f3f00330f3ffffff0f0ccccc0c0aaaaa0a0aaaaaaaa
  | 1, 1 => 0xff00ff03ff00ff03f0f0fafaf0f0fafaf0f2f0f2f0f2f0f2aaaaffeeaaaaffeeff00ff0aff00ff0affff0000eeee0000ffccffccffcfffcfffcdffcdffcdffcd
  | 1, 2 => 0xff00ff00ff05ff05ffffffff54545454fafafafaf0f0f0f00000ffffffffffffcceecceecceecceeaaaa0022aaaa00220000ffff3333ffffffffffffeeeeeeee
  | 1, 3 => 0xaaaafffffefefefefcfcfcfcaaaaffffaaaaffff0000aaaa0000aaaa555555555555ffffaaaaaaaaababababaaaaa0a088888080cccccfcfcccccccc
  | 1, 4 => 0xf0f0ffffc0c0cccc0033003000330030ffff0000ffff1111aaaaaaaaaaaa8888ff00ff00ff00ff0f00000f0f00000000ffccfac8ffccfac80011001100110011
  | 1, 5 => 0xaaaaababaaaaababccccc0c0cccccccc0000000000330033ff00ff0fff00ff00ffccffccffccf0c0fffff0f0fffffafaeeeeeeee00000000aaaaaaaaaabbaabb
  | 1, 6 => 0xffff0000ffccfefefefecccccccc000000000303030300000f0f00000c0cffffffff00330033000055550000555500000000fcfcfcfcfffff0f0fefef0f0
  | 1, 7 => 0xfafafafa00000000f0f3f0f3f0f3f0f3ffccffccffffffff00000000fffff0f0ff01ff01ff01ff0155555555545454545555555555445544cccccfcfcccccfcf
  | 1, 8 => 0xaaaaaaaaaaaabbbb0033003300300030ffccffccaa88aa880000000000000f0f0033003300000000fac8f0c0fac8f0c000000000fafafafaaaaaa0a0a8a8a0a0
  | 1, 9 => 0xfffff0f0f0f0f0f0555555550000000000000505000005050000003300000033ffffffff0000ffff0000ffff00000000f0f0f0f0f0f3f0f3aaaaa8a8aaaaa8a8
  | 1, 10 => 0xf0f0fffff0f0fcfcf0f3f0f0f0f3f0f0aabbaabbaabbaabb00220022002200220000ffff0000eeeefffcfffc0000000005370537053705375555545455555454
  | 1, 11 => 0x5555555555555f5ffffff0f0fffff3f3aaaaaaa8aaaaaaa8ccffccccccffccccfffffffcfffffffc0011001155555555aaaaaaaaaaaaafaff0f0f0f0f3f3f3f3
  | 1, 12 => 0xff05ff05ff0fff0f00000f0f33333f3fff05ff0fff05ff0fccccccffccccccff00000000050505050032003200320032fffff0f0eeeee0e0ffff0022ffff0022
  | 1, 13 => 0xffccffccfac8fac80f0f0f0f0f0c0f0c55550000ffffffff5555575755555757f0f0f0f0f0f0ffff0000ffff0000fcfcffffffff00000f0fffffffcccccccccc
  | 1, 14 => 0xfffff0f0aaaaa0a0ffffccccffffccccfffffcfcf0f0f0f0ffffffffaaaa0000ffffaaaaaaaaaaaa0101010101010101fffff0f0ffffffffccffccffcccccccc
  | 1, 15 => 0xfefefefef0f0f0f000030003000300030000fafa0000fafafffffcfcfffffcfcccccccccffffffffffffaaaa00000000eeeeeeeeeeeeeeeeffffaaaaffff0000
  | 2, 0 => 0x505050505050505ffffffff05050505ccccffff00000000fffffafaaaaaaaaaeeeeececeeeeececffccffccffcc0000fffffffffafaf0f01111111111111111
  | 2, 1 => 0xffcc0000ffccffffffffffffaaaaeeee0000eeee0000fffff0f0fafaf0f0ffff0000ffff0f0ffafaf0f0fafaf0f0ffffffccffccffccf5f5f5f5f0f0f0f0
  | 2, 2 => 0xfcfc0000fcfcfffffafa00000000fffffffffafa0000ffff0505ffff05055555555550505050050505050f0f0f0f0000ffff0000f0f0ffffeeeeffffeeee
  | 2, 3 => 0xfefef0f0fefef0f00000000000003333ffff0000f0f00000fffffefefffffefeaaaa0000ffff0000fffcfffcfffcfffcaaaa8888aaaa8888ccccffffccccffff
  | 2, 4 => 0xfefefefefefefefeffeeffccffeeffcceeeecccceeeecccc0000000000005555fefefcfcfefefcfcf0f0f0f0fffff0f0ffffcccc00000000ccccccccccccffff
  | 2, 5 => 0x54545454545454540000000011111111ffffffffffffffccf0f0f0f0fafafafacccccccccfcfcfcf0000333300003333eeeee0e0eeeee0e0ffffffccffff0000
  | 2, 6 => 0xaaaaaaaaffffaaaaffffffffeeee0000ffffffffffcc0000ffeeffeeffccffccffff0000aaaa0000fffffcfcffff0000fafafafafafa0000ffffffffaa88aa88
  | 2, 7 => 0xf0f00000ffff0000f5f5f0f0f5f5f0f0f0f0ffff00000000fffffffffffffafafffefffefffefffe00000000ffffaaaa00000f0f0f0f0f0fffffffffaaaaa0a0
  | 2, 8 => 0xcccccccceeeeeeeefffffafaf0f0f0f005050f0f05050f0fffffffeeffffffeefffffafafafafafa00000000ffffcccccdcdcdcdcdcdcdcdfafa0000fafa0000
  | 2, 9 => 0x30300000303fffffafafffff0f0ccccccccffffcccc5544554455445544aaaaaaaaa0a0a0a0faf8faf8faf8faf8aaaaffffaaaaaaaafcfc0000fcfc0000
  | 2, 10 => 0xffff0000aaaaffffffffffeeffee00000000eeeeeeeefcfcfcfc00000000ffffffffeeeeccccfffffafaffff0000fffffffffffffcfcfffffffffcfc0000
  | 2, 11 => 0xffffffff0000aaaacccc0000ffff0000aaaaaaaaafafafaffffffcfc00000000fffffffffefefefefafafafac8c8c8c8fffcf0f0fffcf0f0fffffffffffcfffc
  | 2, 12 => 0xffffffffffffeeee
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xd80c0a0205285c060501069408180280802a0d01864041050b8600a0205285c06050105941004028282aa030280814145040180a0a09a820240e0282941a110280814a0d07014041050403c1c05052834180b0502541004038180aa040180802005
  | 5, 0, 1 => 0x68b01c050528340605010ad4300c0582854a0401814042950b80c0a0214280c040a0009d410260301414a1701814040a5020940a0205283448180288d41a041101442a200181404015068100a020fa8343c0e02829410040e81414a0403014141c5
  | 5, 0, 2 => 0x2e030102800a0302808602a5068600a231a28100605008c9408050102866a0302808021350b80c0a0a192820080602869410041101462a08020180a2350680c0430002820082f0282941a0e028085ca0d0c02c142d5
  | 6, 0, 0 => 0x401080180282981a3f01814040a60680c0a02170f987a120181414326040100a0a1882581a3c028087609601808740a0004d8080302808502a6018140423098a981a040c0e40a21601814040a1c0a986e0302808621360200c0a16190a98400302868642a60200c0a31190d981a030280814356
  | 6, 0, 1 => 0x68103005258298060501028942a6040103005051258900401814040a60200c0a02140c581a0401814041060691c1602050f981a200f0600a0a60680c0a02081198100422860880560780c040a0010d86e0401814623260200c0a02210a98100d13014140962081030050507180008020180a0a5
  | 6, 0, 2 => 0x6810a8050102981a040c008a60060688030050114981a2001864040a6068601602050f98100d0c014143460689806050110981a510c014040a61000c0a02170a981a0302808a03e61e00c0a3b190a989e120181414326021380a02050a98104d020600a0a6068900602050018100d260600a0a6
  | 6, 0, 3 => 0x69900a020518d81a1e020141409604010c418028298c20301028006060697c1c05010298bc0d0c014141360688006050117581a5c01814040a60200c0a021196d81a5a020600a0a606860b2020504d8b0040c0086200623814040a1f0a981a200c01404576068800605011598aa040180814006
  | 6, 0, 4 => 0x681030210500181a0435808d40060680c16020d0f981a040c014d20a6040103068028298080205000122a60200c0a02170a981a2001814046760689030050507181a2001814046660403408450c01583005010287c2a60200c0416000a981a0401808ca0060691430050104d80803010c400366
  | 6, 0, 5 => 0x68801c050114188208130600a0a63a0344c18028298e60403014040a604034300a0004d808030108c002a606810300c029c98400302808e27060403408220282981a6f028081413600034300c0582941a220280814136040103005051b98b020018146232601814046d050f981a0401814046c6
  | 6, 0, 6 => 0x1200c0a02050c58bc0d3c0600a0a60697cee0c028298300b02808142a6240800605010b981a1806014341360681006050119d8081802808a62a606810de05050c981a040c014ca1c63b0600a02050a980605010687c2a61e00c043b000a981a04038180a026068600a0a0987181a043a814040a6
  | 6, 0, 7 => 0x69f430050102981a203e014040a6068101c0501141810040786014006069ec30020500181a2601808340060403440180288d80818028285a2a6040103044028698100d100380a0a6069e830050102981a4702808203e60000c0a020509d41a26018084600606880f20501029810040c1100a236
  | 6, 0, 8 => 0x68800a020520982e0f01814040a6240100605010b98080302808ca3164080c0a02050a98060b02808342a61000c0a02400a981a030d0c800136040340818028598100d020600a666040344018028698081802884142a6021ac0a02350a981a7f01814047e60203c30050507181a1802808203e6
  | 6, 0, 9 => 0x681030050123181a8b02808143e6040600a0a098a981a04038600a0261e83c06050120d81a8a01808140060681112050102981a0444014040a62780c0a020521d81a260181404656068108a180100181a043c814040a6068600a860504d81a8501814a03260680c0a02420f98aa040181404836
  | 6, 0, 10 => 0x6a141c050102981a040c164045364803408180288d81a2047814040a606810f8050102981a200181420326040340805118258e64402808141360683c1c050102981a0347008143e6068103005010a181a03028090613604034080e0282981a0446808140961000c0a021d02981a0e0280814136
  | 6, 0, 11 => 0x6810300a0007187a0301028009460403408050d02581a0402a4c14096068100a0249025810040c0e40a316069d806020500181a050106812136068100605418c98f00302808142a60680c040a0024581a2c100600a0a61300c0a02118a980605010a0262a6040347818028ed8400302808206d6
  | 6, 0, 12 => 0x401030050516d808182c808142a64b01006050106981a0f0181404106068808e05011418f61802808142a6068481c050102981a200c014042e620810060501199810200c1100a0a6068f01c0501029810040c2540a0a61300c0a020d0a98b00302808623e60688006050115d81a040280814826
  | 6, 0, 13 => 0x680c0a50190f981a0c02828121364500c0a02050a981a2c020600a0a6021143005010a981a0401814049a6068800605012658080302808206d6068111e050102981a2001815300a6068100605080c981a044b814040a61000c1602050a9806050d0c8262a61e83c300c028298bc040c014142a6
  | 6, 0, 14 => 0x780c0a020b10d81a2050814040a6068103005010b981a040280814156040340806028298bc0d130600a0a60684806050104181a0402808d4a060681030020b00181a0602808141360200c0a020d27d81a040c2780a0a60680c049d0027181a2002808a00960688006050126d8bc040c01414316
  | 6, 0, 15 => 0x340605010c141a0401809060061000c0a50190a981a0e02808143e604010300a000a981a4702808343e601814040a488a981a2023814143260c0081400098a987a0f01828640060688146050102981e1802808144360680c0a02082898082202808142a60401088050502581a042381404506
  | 6, 1, 0 => 0x69ec30590102981a030102800346068600a020d0f9810040c02862006068f030021d80181a0402808a00960680d4e050102981a200280814a660206018050d0a981a20018142c3263981088020500181aa501814040a60688006050129188208020600a2363a03408180288d8100d1001414096
  | 6, 1, 1 => 0x689006050108d81e0302808344360689830050507181a0450814040a6100380a02050a981a780c0300a0a62c01006a90100181a040106800096068800605010a18060501140262a6040344c180500181a610181404286020600a0a1887188208020600a1a62a88006050106981a040c01404a86
  | 6, 1, 2 => 0x20600a020b0a98401802808342a60688156050102980818028086236601814049d4e0a98080302940642a64280c0a02280a99540302808142a60680c0a02080f98c2180280814606068108e05050c987a0f028081409606880060b0104181a0451814040a606880060501109806020d000262a6
  | 6, 1, 3 => 0x1b8103005010c5808180282854b16068100605010a18400302808202a606ac006050102981a200181404af61e84830050102980605011c426706068100a02052998e60422014045362783c060501059808030d0c8002a61000c0aae050a9808440280814ad60689006050106981aac02808143e6
  | 6, 1, 4 => 0x68103005012e581a0305ae0040a6042cc0805050258980302808142a61e80c0a020509d81a180280814b760681030b60282981a040c01414b560687808180500180803029c4647060680c0a02052d188208020180a0a6042cc0818028298080302809062a60680c043b002c98080e02808142a6
  | 6, 1, 5 => 0x2014041a048a9810260c014142a6068600a024604d8080302808149f606a0406050108d8c2030280814bc60681176050102981a0305808a03e601814040a1a0a9810040c0180a0a604034081802a9181a0455814040a61e0600a021d8a989e120c014040a6068100605012e981a040c014342d6
  | 6, 1, 6 => 0x403430050d04d81a0422164040a60403408180290981a202382c040a62c010300c028c58060c05808142a6068103a05010298080302808202a60005c06050102941a040181404af606a04060501069808bd02808146e606810300c0294d8100d0c014461360680c3202050f98100d020600a726
  | 6, 1, 7 => 0x6814040a048f981a2001814a432606810d60c029a98aa2001814040a60680c160a190f98080c02828122a60681018be0502581a200c014045360001006050100541a0401808cc0060680c0a020b0f981a040c0317c0a62c00c04310004d89e1201814041a60181404501f0a98100d2f9dc0a0a6
  | 6, 1, 8 => 0x200c0471001c18080302808e2c162f03408180288d81a4c0181404c06399ec88050102983c040c014142a62c01006311900181e0302808144360688006052b8c9882080201414096020180a02050a980605010ed642a62c0803005010c58b80302808142a61011c0a02050a9810040c2fc0a0a6
  | 6, 1, 9 => 0x2f0340818028698400501028122a6068817c020502580605050c87c2a60681030590106981a2401814040a6598100a020530d81a200c2f8040a60403440180294184003028082c2a60688006050119581a0302808463e62080c0a021184d8400302808623663981088590102981a0461014040a6
  | 6, 1, 10 => 0x398100a02051258084702808142a6068100a022982581a7902808143e60680c1602050b58240302808144361000c0a023682981a040181404c76068100a020531981a0435b140a026398108a4402809824030280814c460406088050504d8b00d020600a2160688030051082981a2035814046a6
  | 6, 1, 11 => 0x780c0a021410d81a0437814041a60681044050106981a040c014461c60403408180294181a040181404656069ec300c028298100d120600a0a66580c040a003298100d02060460062c01080180280981a040c324040a62c0100a021882581a0302809903e61000c0a02118a981a0b0280814096
  | 6, 1, 12 => 0x2f03408060282987a08078600a0a6068808e050104181a0402884140960681030050d07181a20018140480606a1430050114181a0302808a0cd61000c0a02640a981a770280814cc60182c0a0a190a98100d02060340060697cee020500189e12018140452606860041a0004d8ec0302828642a6
  | 6, 1, 13 => 0x681030050120d81a040280814d161e83c0605010a181a0302840643e6068801c050106981a200c01404106040340818029958100d02828121360688006050134180803010e814006040801e1802829810cf020600a0a60680c0a02081418aa040181404ce6068108a180601581a810181404996
  | 6, 1, 14 => 0x6880068e01029810040c11014006040103005118a981a0302808841360408024180282981a0f01814042860680c0a022b8f981a2045814040a6068108e050104181a0302808a43e60403502180282981a03028085013604011a4180282981a20228600a026068800605012118060501040da3e6
  | 6, 1, 15 => 0x240800605010698060b010287c2a606810300501041810040c014342a6040101e050502581a7b02808140962f9dc0a02050a98060501028269f60693006050108d8300501068262a6068100605013418081822014141c6068100605140c981a4702808a03e62081030050114d81a030280814d36
  | 6, 2, 0 => 0x693006050106981a036b814040a6040344c180288d81a200c014141c61000c0a022b8a98bc0d020141409606811ac020502581a0302808463460680c0a98050f982e0302808144361000c0a02290a981a0402809aad4606810b202050258ec0301028002a6068101c050106981a4e0280814136
  | 6, 2, 1 => 0x6b6c1c050102981012020600a0a6068800605170c981a030280834346068108a050102581a040c0300a166068109c05050c981a040c01404da60681006024d80181a200181404d960681030d80282981a04228600a026398108805010698100d3c0600a0a6068600a02280f9806050102928436
  | 6, 2, 2 => 0x6b840605010298401802808a02a60680c04160004d81a4702828643e606b800a02050258300c02828262a61e83c30020500181a200181404df61e83c06020b00181ade01814040a60688030050137586e040181552026068105e050102981a0402b7014096208103005108298100d130600a1a6
  | 6, 2, 3 => 0x68100a0a0487181a040280814e262f0340818029c98e604220300a0a60683c0605010b98100d450600a0a60681006025200181a200c0140416604034080a0002581a040c014961a60680814000484d81a03028085c136040343005050f987a1701814040a62082030050504d8900401814041a6
  | 6, 2, 4 => 0x6810d622028098822601814042360681018050d02581a030280814e660680c04230004d8aa040180834006068100605170c981a04110140431606811ca050102981a1701814040a60681030057202981a3c0c0300a3b60200c0a0218b8d84c0301028002a60681006161900181a040181404d96
  | 6, 2, 5 => 0x40983044028298081802808a02a60403430050524581a2001814048360681006022100181a0305808203e60689006050119581a040c0300ac8606811ce050102981a0403014041a6018286400098a981a2023814041a6040803005050a987a0f01808340060780c0a0a1910d81a040180850006
  | 6, 2, 6 => 0x68800a020d02581a2001bac040a60680c0a1a190f981a810181404506068f0063b190018081701814040a60680c0a02053a981058020600a316040803005050c58081801068002a604034300b028298e62022014040a67480c0a020528981a1201814042e606aa806050102981ae8020600a0a6
  | 6, 2, 7 => 0x68108e050106981a0477814040a61203c06050102981a040c00814ee6068800605010418060501029da1360681030054302980605010407c2a6018140416098a981a0302808ca136018140431098d981a18028285a1362c08006055480981a200181404ec66598406050102981a04028082c096
  | 6, 2, 8 => 0x1a0302808203b6068815805010298100d021ac0a6a60681006050120d81a0402bc0140967880c0a02052f18100402828122a6278480605011418c2030282864606020600a02389c18902001814040a6028081409098a981a040c015e00a6
  | 7, 0, 0 => 0x2a83408030280814e00040103005050c58000d1e0600a021db1cc1a040c008140071e83406050102826e0d1000c0a0a1d8c9c9e0d0200c0a02283800e60422014040a62083406050106826e0d7a810060501029c000d2600c0a020533d01a040c014040a72c00c0a020504c54e0d79810060205001c1a0401814040a793834081802808143e7
  | 7, 0, 1 => 0x201a260c01414c3d0200c0a020b0a9c080301028001315383440f801814040a70681072220280814e58068103005010c5ce80401814040a153834480302808141c706881ee030280814e040780c0a020510dc1a200c014040a18b8001a0302808143460688006050102846e0d103d8060501069c9e0d1000c0a0a1938f4400f01814040a7
  | 7, 0, 2 => 0x200c040a0d00054e040780c040a000a9c820d0200c0a1a193960080302828642a70200c040a000a8c0e5806810d61802809c1a0401884040a003800b004018155202620be808030280814e0d101ac300501029c1004019a00a020538340803050c4640071e81030050102854e00068100a020d02581a6101814040a09b81006057c80854707
  | 7, 0, 3 => 0x6810060c02808e4e0d01814040a09bf5c9e0d01814040a09b835f80401814045070688006050106854e000680c180b010298000d0200c0a02083034480401814040a71001030050102854e0401814040a3f0a9dec03028081413153984081802808142a70680c0afb0102826e0001814041a098a989e3d0780c0a0205383440030280814607
  | 7, 0, 4 => 0x680c0a020504c38e0d020601805051a9c000d0181404501f30340605011c4141371e88024030280814e4104098060501029c1a2001814040a64393c1a0f01814040a73a0344c030280814e0d0200c0a020d0f9c1a0402808140915383408180280814fe7020600a02050ec54e0d1e01006021d801c100d01808140009b834c2040181414327
  | 7, 0, 5 => 0x1e81006050106854e0d018300a020d04dc6e0d0200c0a0218b81006057c808342a706810063902808e2e0d0200c0a0232871c780401808140015393c1a04018141432739834081802808a6e040c0140471050a9c1a04018081500003b2c1a030102800137068103005010295ae0d0200dfe0501029c1a204080c0a02053800080302868642a6
  | 7, 0, 6 => 0x340605010ed64c0d02100300501029c1a0401808140021b8001a2023814040a606810de0501028b6e001e83c06020500181afc01814040a09b80c160501028262a7068100a02050c412e0d0200c0a71050c9c1a040c4080a02053c041a0401814040a72f034f0030280814e00068101805050258b00d0200df20200398408030280814607
  | 7, 0, 7 => 0x68800605010699ce0d82080060501029c1a0301274140009b93c1a1201814040a706880060581808a0e001000c0a02280a98000d0f010300505303408450c1100a0271001006050106854e03028081431098a9c080302bec040a30383408180280814c370688006050102944e0d021ac0a0205025c9e200900c0a020538001a0403014040a6
  | 7, 0, 8 => 0x681030050102892e04018e40a02188a9c1a040c008140004b9cc081802808142a70697c08180102800e0d020617c0501029c100d1000c0a0211b834401802808146a78303408030280814e0401814040a168a9c060501029281315383430050102826ca7068103005010299ce0d018160a020504dc1a040c1dc040a00383408050102812c37
  | 7, 0, 9 => 0x681007080280834e04018144202050a9c080f01814040a0e3810069502808142a7068100605010c60ee04018141431190a9c1a810200c0a020538349a040c014040a7000344003028082cc0d022f80a0205025c7a120200c0a02053820080f01808140070681030050102998e0d020618a0501029c00040c00814001530344c031c814040a7
  | 7, 0, 10 => 0x1e8340605010287ce0d85810060501029c1af11000c0a02053834400302808149c72c01006020500054e0d01815f202050f9c100d020600a0a09b834063902828641370680e14050102826e0d84810300501029c100d0200c0a020b38201a0401814046670403440030280834e00068800a02050258100d020600a0a11b8001a0302828643e6
  | 7, 0, 11 => 0x680c0a020d04d94e0d0200e1405050c9c1a610200c040a003834400302be4043b70681030390280834e000200c0a02280a981a2001814040a2938f4820f01814040a70003440030280846c3c0200c0a021d8a9c100302808141315393c240401814040a70003408470280814c0806810300505069c100d0203c300505383406054300814137
  | 7, 0, 12 => 0x1000c0af90102854e0d01814040a1d8f9c1a0402808146a04b834080386808140077b01006020500054e0d01afc0a020504dc1a0401bec040a003800080301068002a6001600605010c426c0d86010060501029c08030280814312db800400302828642a60200c0a020540054e0d02188300501029d9603028081413153bd01a2001814040a7
  | 7, 0, 13 => 0x200c0a02050a886e0d02060d00501029c1a2c1000c0a02053836200401808140071e88006050102854e08068f00605010ede1c0d020600a02053904081802808142a70681030050102a1ef0e06810060501059c9e0d01814040a1f3a401a0401814042372c01006057c80854e410200c0a02051c1cb00d1000c0a0218b8dc08035f814040a7
  | 7, 0, 14 => 0x2060ee050102854e0d0200d7e05050c9c0605012741413153880c20302808142a70681006020500038e002c0100605188c98000d1000c0a02643036280401814040a70681006050106a26e0d0200c0a0205449c1004018e40a0218b834080302808344270681006050102a22e0d0200c047105001c000d0182c0a0a1930201a3c020600a0a7
  | 7, 0, 15 => 0x2081030050102862e73069ec300501029c7a0d0182c0a02053904080302808142371b90408030280862e040c014040a048a9c000401814047138300cd00501028262a706880300501028a0e080200d2a0501029c1a0401814040a71b97c081802808142a706810300501028dcf1506810060501029c1a7f0200c0a020d3a401a0401814041a7
  | 7, 1, 0 => 0x699008050102812e080200c0a020516dc9e2001814040a153834080334008145b706bf00605010287ce0d32010300501029ce60d02060b202053810060501028624371000c0a02050ec54e3d2c0100605010c5c1b161000c0a02053834084e02808150771e88006050102862e0d01814040a1f119c1a04358600a0235388006057d808142a7
  | 7, 1, 1 => 0x681007180102800e4f1000c0a02050c5c1a2001814040a4a3834580401814040a71e81006050102854e0d01814040a09c5de1c0d0200c0a020d3904080302808342a78703478030280876e04019a00a0a190a9c08030102862001538800605011c4142a72c08008030280862e3d0780c180501029c1a2001814041a173978080302808142a7
  | 7, 1, 2 => 0x68800605010299ce5e06898060501029c1a200780c0a022838f41b1d01814040a73a0340803028082cefc1000c0a02050a9c1b1c1000c0a020539041a7801814040a706810069e0280814e082c034081802829c080302808151b153978080302808143170681234180280834e0d1000c0a022804dc1a040180815190039601a180280814137
  | 7, 1, 3 => 0x688242030280814e0d0200c0b2001029c9e0401814040a153834081801028340070688008030294064e0d0203c300205001c1a851000c0a022838340605010282636706810071f0280814e0d0200c0a0205479c080302c34040a1538f41a040c014041670681030020500026e0d02060880501069c00cb01814040a653000100d020600a236
  | 7, 1, 4 => 0x200e44050102854e000688006050114981afa0200c040a0038001a0305808143e60681007080280814e3d6783c060501029c00080681030050d3020080301028002a7068100605010685ce000697cee050102981a031c815f20209bb2c080302808144378801006050102854e0d1000c0a020d1f9c000d0c014041a09b0f41a2601814040a7
  | 7, 1, 5 => 0x2c03406050106826e370680c0a020504dd200d1000c0a02053b2c1a2001814040a706880780302808a0e3d0680c0a0a1904dc1a0302808200a1f38001a2001814045760681007230280814e0d6780c0a020504dc82080200c0a0211b9d01a040181404237068100605050c86ce4f06c74060501029c1a201300c0a02053978820d020600a0a7
  | 7, 1, 6 => 0x7e01006050102854e000200c0a021d02981b1c0200c0a02053834400407014040a7068124c180280814e080200c040a18801c1a180280814131538f41a0f01814143270681007250102800e0d0200e14057c809c080306014041a153834080302808152471e83408030280906e0d10048060501141c9e0401814040a18b800b0040180862006
  | 7, 1, 7 => 0x69e0060c0280814e0d020e40a0205025c1a2001814141a193834400f018141432706b3c08030282864e3d06810300501069c1a040c110180505381030050102854707040344c030102800e0d0200c041a0004dc08030280814310e3904100401814041a73a03408030280834e08068103005050a9c1a3c02060040a00383440030282864137
  | 7, 1, 8 => 0x68100605010a014e04018163002050a9e1c0d1000c0a020538350a2001814143270688008180280834e0d01c9c0a020504dc06390280814131538001a1806014141363983408440280814e0d1000c0a024e829c1a850200c0a02283834080f01808340070000c0a02050f854c0d1300c0a0205071cb00d0200c0a1a1938dc1a040181414327
  | 7, 1, 9 => 0x681006050102a26e0d020607205010c5c1a0401814040a2138201a04358600a0a70688006050102a54e0d01814040a8384dc1acf1e00c0a02053834d6180280814137068100605050c994e0d1000c0b2901029c820d021bc0a0205380082040181404236748340605010287ce0d94010300501029c100d020600a0a18b8001a200c01404506
  | 7, 1, 10 => 0x688030440280814e0d01814041a098a9c1a201e00c0a0a19383408bd0c014040a70681030950280814e5806880060501141c08031c8141432153834400401814041072f03408180601414e00040103044028298080385014040a153834086b0c0e40a027020600a020504c54e0d3f810060501029c1a040c0880a02053834400302aa4040a7
  | 7, 1, 11 => 0x6a141e030280814e0d1000c0a02280f9c080302808142a58b8f41a040c0300a0a72c03408180102800e0d0200c0a0a1941dc1a20018157002053810300501028342a70203c30050102854e0d4280c0a020504dc1a3c0200c041a003835b6200c014040a70688024030282864e040c014040a15181c000d1300c040a003104b0040181404317
  | 7, 1, 12 => 0x681006b60280814e0d0200c0a02052d5c1a1e0200c040a00383408030102800b270000c16050102854c0d0200c0a1a190a9e5a0d020600a020538001a03050c800136000201a200c01414c003b00c0a02050a981a2001814040a173810072c02808142a70693008030280814e2001814040a152f1c1a04018165602053834081802808145b7
  | 7, 1, 13 => 0x480201a040c01414e0d020601805050edc100d0200c0a025238f41a0301028001373983408180280834e04018164a02050a9c1a0401814041a16b834080301028003670403408260c01414e0d0900c0a020504dc1a037c808140009b8001a040c0140450606881ec0302808a0f0e06810060501029c1a850200c0a0a19383408030280814347
  | 7, 1, 14 => 0x200c0a020d0a8c0e3d06880060501059c1a030280834ce09b8201a0401814047279803408180280814e7406880060501029c1a0401814041a97b834091a02808140971e8341e030102800e081300c0a02050a9c0803028083413153834080302808152e70681006eb0280814e000681030020d00181a200c0380a020538f0081802808142a7
  | 7, 1, 15 => 0x681088050102812e08068103005051a9c1b320200c0a020539601a2001814143270681006055c00814e0d020600a020510dc1a200181404501538201a03028084613706b6c08180280814e0d090100605050c9c003d078600a020530340803028082c4371e83440180280814e0d42848060501029c003d0780c0a020b3034080398814040a7
  | 7, 2, 0 => 0x6810060205000e0e0d0200c0a0205305c080302808142a5e3834080302808a03e706880060501028fce0d104cc060501029cb004018300a0218b8340602050ec0013706810060501068b6e000680c0a02080f98000d01814041609b03408050102812d472c03408030106800e3d06810060a19001c1a040180814160039041a2601814040a7
  | 7, 2, 1 => 0x680c0a020504e22e0d7e010300c02829c1a04018081400653800100d020141409601814040a098a886e0d024d0300501029c100d01814041a09b8340803028699c327000340a020502426c0d1000c0a0a190f9c1a0401815f60a0e3834080302be4043670681030020500054e0806810060501109c1a0401814040a173834300501028270f7
  | 7, 2, 2 => 0x68103002050c400e0d0200c040a11801c1a040c0380a02053835ec0401808340070688008470280814e3d0203c060205001c780401814041a153cd41a040c014040a73983408180601414e0d0200c143b19001c002601814040a1530001a04018142c3260003440030286864c4f06880300501029c1a200c014040a1db9041a030282864137
  | 7, 2, 3 => 0xf41e030280834cf40680c0a020504dc7a0d1000c0a020d3834086b0c008140071000c0a02050a8e0e0d0200c180510829c40040181404501538001a0401814042862083408180280834e58020600a02050a9c6e0d0200c0af9013835f00401808140070003406050108c26c0d1000c0af901069c00550200c0a020d34d81a0401814040a7
  | 7, 2, 4 => 0x2c0340605010c426e0d30810300501029c06057c808141315383440040181404167068800605050c854e1e0200c0a02050a9c7a0d02014040a04b8001a0401814044260680c0a02050687ce0d0780c0a02050f9c08030280814b2153834080301028006073981030440280814e00018141432098a981a0401814041a21b82008035f814040a7
  | 7, 2, 5 => 0x7a03408030282864e0401814040a154e9c1a038c008140009b834400402808140970681006050102a72f3806880060501029c1a040181414321f38340818028083409706a140605010287ce3d01814040a098a9c6e580200c0a0218b834be040c014041a72f03408030280846e04018140537050a9c1a207980c0a02053834080301068002a7
  | 7, 2, 6 => 0x2f03408030280834e0d01a380a020504dc9e0d020600a020538f41a0401814042371000c0a020504c54e0d0200c320501029c000d1e00c0a3b1930001a0427014040a63080c0a020504c54e0d0182c0a0205329c9e0d0200c0a020b393c1a2001814041a70200c72057c80854e0806880060501141ce60d100600a02053800081802808342a6
  | 7, 2, 7 => 0x1e8100605050c854e2001814040a0d0a9c06057d80814131538801e0302808142a70681006050119414f3c06880060501029d9e0401814040a1539601a0401814420271000c0a02050a8c0e0d1000c0a2101029cb00d0200c0a31193834093b0c014040a70681006057c80a0ee00068800605010b981a0402808143b04b83440030282862327
  | 7, 2, 8 => 0x680c0a02050f944e410200c0aa901029c4004018141432153984080302828642a7000348e05010287cc851000c0a02050a9ce80d0200c0a025238f41a3c01814043b70688008030280846e0302808143b098a9c1a1201814040a1f3834073d02808141371b81006050102854e0d1e00c0a02050f9ce808068103005053834081802808e20a7
  | 7, 2, 9 => 0x6810300c0282812e0806810060211801d660d02014040a04b834081801028d40070200c0a0a1d8c854e0d2f810300c02829c1a04358600a021db8340803010699c007068800605010290ee0d7e080060501069c820d020180a0205383408183b8300a0a75983408180280814e0d100f00605010edc0605011c414131538f408031c81404317
  | 7, 2, 10 => 0x7c01006050102854e0d020600c0501029c000d0200c0416003034080302808461c704034080302808a0e201e00c0a02050a9c080393814040a153810300501028622a72c03408030280a00ef60200c0a020d0a9c00040c0300a0a1530201a2401814040a70200c7205011c454e0d1000c0a0205401c1a0401cf80a020d38340803028099c7e7
  | 7, 2, 11 => 0x403408030106800e0006810040a000258000d0200c0a02173034303902808141372c034400302be404e0401814040a838a9c0041040103005053010d61802808142a70000c0a021d02826c73068100a0205025c0803029c41432153835f8200181404c872783408030280834e0d10010060501321c401201814040a1538001a1802808143e6
  | 7, 2, 12 => 0x4281006050102854e0d10060ee0501029c1a04018e40a026738f4100f01814040a72c0340605010287cecb0680c0a0205329c1a040180814004e3800060205000262a60681006050106838e000780c0a020510d81a2001814040a21bcf01a0401814040a70403408181c81414e0d3080c0a020510dc1a030280814ce09b83440030280814c47
  | 7, 2, 13 => 0x6bf008030280834e000689006050102981a0401be4043b003820400f01814040a70008030050102854c0867810060501029c1a030282864136538340803028299c3272c03514030280814e000681006021180181a200182c040a1f38344018028081409706810310a0280814e0d2f880300501029c080302cfc040a15380c0b1801028262a7
  | 7, 2, 14 => 0x15408030280814c581000c0a02050a9c9e0d1000c0a02293835f8040181404c877888006050102854e000681030050114d8b00d0200c043100381006f901028002a706bd80605010287ce0d01814049d05329c000d01814041a1f30001a3c01808760064803406050102826e0806810060501195c00040182864001533d01a040180814007
  | 7, 2, 15 => 0x68100605a080814e2001814040a1f0a9c1a8501d000a02053984080301028002a70681006050106906f0e1e83c060501029c820d02014040a04b8201a8101814040a70681006050102886e0d020617e0501029c0058020600a0218b03408030280814c471e81006020500054e4106810060501059c1a031c814041a09b8001a1805814040a6
  | 7, 3, 0 => 0x200df6020500054e0d0200c72050d0c9c1a04228600a02053c381a0302808141370680c0a020504c68e0d01814040a1f0a9c82030280814131539601a0305814040a7068109c390280814e080200c0a02118a9c081802808146a153bd01a0401815f20271e834080302808a4e0d10184060501029c10200900c0a02053800c2030280814606
  | 7, 3, 1 => 0x6880080302808a4e0d2f8100a0205025c1a20018161a02053881ec0302808142a70200c040a1d80054e0d1000c0afb01029c0004018140416153000400302808342a606810060b010287ce000681006050119581a043b814040a04b8f408030102862007000100605010c46cc0401814040a15509c1a0334014040a09b8001a040c014142d6
  | 7, 3, 2 => 0x2080c0a02050c426e410200c0a0a190a9c0803011c414001538001a040c014420a600034086b02808d4c0d10440060501029c100d0246830050538344004018140457702060d0050102854e080200c0a020d0a9c00040280814091530340803028081545706d1008180280814e0da1810060501029c820d0200c0a0211b83634180280814137
  | 7, 3, 3 => 0x403408182201414e0d1000c0a0205071c000d4080c0a0205303408031c815520270200e90050102854e41068f00605010edc000d0182c0a020d313c1a0401814045270200c0b470102854e0d0200cd005050c9c1a1822014040a09b834400302808e20a78703408030282864e0d01814040a188f9c003d0900c0a020530368c0401814040a7
  | 7, 3, 4 => 0x200c0af9010ec54e0d0200c180501059c1a2001814040a2338340818938300a0a7000201a180282826c000200c0a02118a986e0d0200c0a02a5b8340818a5014040a70681006d80280814e7320810300501029c1a040180814004a38201a7801814040a7000dc08030280862c080689806050108dc081802808142a37383406050152414137
  | 7, 3, 5 => 0x680c16050102854e0d10010300501141c003c01814043b1530009e1201814040a60680c040a0004d94e0d0206018050504dc1a040180814ce003904080302884040a7040344c030280834e3d0681006050126dc1a040c014041aa63820240401814040a7208100605050c464e0d020600a0205281c1a200181414501938100605010287c2a7
  | 7, 3, 6 => 0x2082006050102826e740680c0a020504dc1a0401814040a7eb978100d020600a0a70681006020d1f800e0d0200c0a021410dc1b210200c040a00380c180501028262a70680c173d0280814f3806880060501141cb00d1300c0a020539d07a0f01814040a706810300c0282834e0d0203c300c02829c400302808143115383408039f014040a7
  | 7, 3, 7 => 0x6583408030102800e0d01808141a0004dc1a0f01808140009b8f4100d020600a0a72c0340605050c826e0d0200e440501029c1a040181496020d3834082601808140071e83430050102826e0d1000c0a0205465c000d3c00c0a020530f41a03028082c137068103005010286ce0d1000c0b1801029c100d01814040a1f38001a260181404236
  | 7, 3, 8 => 0x20080f0c01414c9006a28060501029c000d3d8600a0205303478040c0300a0a70403440040c01414e760200c0a02050a9c7a0d0200c0a02523834780306014043b70697c30770280814e000689806050106981a200c014040a09b834400302808203e72f034080302808e4e3d0683c300501029d200d0200c040a0038201a8a01814040a7
  | 7, 3, 9 => 0x3406050d0c826c08068103005050edc005e068103005053034061902808141370408006050102854e0d0200c141a19001c1a040780c14320038100605a6808142a72c03408180280834e3706810300501029c080305814040a153834401802808141a7068801e180280814e0d67810300501029c7a0d0200c0a161938340803050c800137
  | 7, 3, 10 => 0x688006050104014e0d1000c0a020553de1c0d0200c040a003834780301028001370689806050102854e0d020600a0205329c100d01814040a48b8340803012741400706d3840030280814e0d103e8060501029c1a04018300a026438350a200c014040a71e83408030280850e0d1000c0a0205335c000d1000c16020530f41e031c814040a7
  | 7, 3, 11 => 0x688006059280814f5306810060501029c100d0182c0a02053834780f018081400706d4808030280814e0d0200c040a004a9caa0d0200c0a020d383408d20c014040a70403408180282838f5106880060501029c7a0d01814041a09b8001a8a01814040a601814040a098a8e0f5006810060501029c000d021143005013000b0200181404316
  | 7, 3, 12 => 0x681030050102a0ee0d1e010060a19001c080302808142aaab834080302808203e70680ea8050102826e0d1000c0a020d04dc1a0302828641315383440120c014040a701814040a09b2854e0d100f0300501029c820d0200c0a02293834080302808148370206072050102854e0d0200d520205001c10580200c0a0218b82040030280814317
  | 7, 3, 13 => 0x3983430050102826e00068104405010298080302808347e1538dc1a0401814041a71e83408030286864e0d01814040a1684dc1a0402808140909b834400302c0c040a7068801e030280834e04018141432151c1c1acf0200c0a020d383406055c008143e70247406050102854f5606810300501029d20580200c0a0218b83408182200814007
  | 7, 3, 14 => 0x688006050102978ee906880060501029c000806810300a0030350a2001814041a70003406050102922c0d020600a020d0a9c1a0402808141a04b834080f02808140971b81006390280862e3d0200d7e0501029c000d0c008140009b0340605010282757700034086f0280814c0d0200c0a8601029c1a031c814043109b9601a040c0300a0a7
  | 7, 3, 15 => 0x6812b2180280814e900200c0a02050a9d960401814040a15380c0a0205068262a70780c0a020504c54e00068103005050718003d01814040a4a35601a040c014040a70003440030294064c0302808141315181c1b4e0200c0a020538350a040c014040a70680d2a050102826e041300c0a02050a9c1a0401814040a66b83440040181434327
  | 7, 4, 0 => 0x6d7040030280814f0e2c0100605010c5c1a04018e40a21013834060501028265b7a883408030280814e580680c040a0004deb60d0200c0a0205383408031c814623272081006057d80814e0d1000c0af901141c08bd0c014040a1538340803ad014040a70200e80050102854e0d0200c0a0208029c1a030102800134e3834080302808154f7
  | 7, 4, 1 => 0x681030050135414e0d021ac300501069ce80d0200c040a003834060501028a03e70684808180280814e0401814143215181c1a0401814055d053834401201814041a70681006950282864e0d100f0060501069c1a0401c9c0a020d3810063902808342a70200c0a0a1904c54e0d1011c0a02050f9c7a0d1000c0a022838001a040c0300a1a6
  | 7, 4, 2 => 0x1e00c0a020504c54e9006898060501029c1a040181414322db810060501274142a72c0340803050c800e00068801c05010298820401814040a0e3834080501354140971e83408180102800e000680c0a022804d81a3c02014040a04b8f41a04018082c0072c03440180280814e0401814141a190a9c080f018141432153834081802808154c7
  | 7, 4, 3 => 0x27834400302808a0ee906810060501029cb00d01815f20209b8350a0401814041a706810300c0282854e0d428f00605010edc7a0f01814040a21b83408180280834ce7068100602051f800e0d100600a02050f9c1a049980c040a003835ec030102800137068803c030280814e000680c041a0004da1c0401814040a15383440030280814b27
  | 7, 4, 4 => 0x3440180280834c0806930060501029c1a0401814960205383406050102826437208201a040c01414e0d01814043a0504dc000d01814049d4e30001a0401814a03260246830050102854e0006a1406050114181a200200c0a021739041a1802808141370681006390280a00e0d1000c0a02050d9c1a0401814040a5e381006050102a542a7
  | 7, 4, 5 => 0x697c30050102826e0806810307702829c1a040c0300a0a18b834060205000262a7068108e05010287ce3d06810060501141c100d01814040a1a38341e0302808144370206088050102854e0006810061a1900187804018141432153834982601814040a71000c0a020514054e3d06b3c060501029c1a040c008143b0038001a040c01404166
  | 7, 4, 6 => 0x200c040a000a8e0e0401814040a15305c1a0401814143221bd7c1a0302808141370403408180282812e0d021ac300c02829cb00d1000c0a020d3800300501028262a6000f41e030282864c0401814055e050a9c100d2f81030050538f41a200181414327068800605010282ce41068100605011c9c1a0401be4041a00383430050102812137
  | 7, 4, 7 => 0x680c040a1880026e0d1000c0a020d0f9c1a040182864001538001a0401814048362f03406050102826e58068100a0205025c000d020380a02053034401802808142a70696808030280814e0d1000c0a02051c1c1afc1000c0a0228380010040c014142a6068100a0205024c6e3d0681006020d001c000d1000c0a020835801a0401814040a7
  | 7, 4, 8 => 0x60501028269c15383440030280814ca7
  | 8, 0, 0 => 0x1601a0401814041a7000dc1a0401814040a70403408030280814138000f41a04018141432700034400302808141a700034400f01814040a7000359e0401814040a704034080302808142380003440030280814137000f41a0f01814040a70003408031c815f2027000001a040c014041a6000f41a0302808141370003408030280814367068f0080302808142a80003406057c80814137
  | 8, 0, 1 => 0x35ec0401814041a7000001a040c0300a0a6000f4080f01814040a71e834400401814040a8000340803028287632706880080302be4040a80003408030280814ca70003440040181414327000350a2001814040a70681006395f814040a804034080302808141a81e834080302be4040a804034080f01814040a800034081802808142a72c035ec0401814040a80003406050102876137
  | 8, 0, 2 => 0x27834400401814040a800034080302808342a7000001a03010280013606880080302808143b80003408030280814607278f41a0401814040a804034780401814040a800034080302808150771e834080302808143b800034086b0c014040a700034401201814040a700035f00401814040a700034403c01814040a700034080393814040a7000340818028081431700010063902808142a7
  | 8, 0, 3 => 0x34081802808146a70003408030280834ce700034400302808143e7041601a0401814040a8000f41a04018081400706bf0400401814040a8001601a2001814040a787034780401814040a800034240401814040a70003408037c80814007000001a040182864006000001a200c014040a60003406058c0081413720834080302808145b8000350a0401814040a706bd8080302808142a8
  | 8, 0, 4 => 0x871601a0401814040a820834080302be4040a8000340803a4014040a700000060501028262a62f1041a0401814040a8001041a040181414327000201a0401814041a7000001a0402808140961b83408031c814040a80003440f601814040a70003408030102876007000001a040181404166000001a2001814041a6001041a030280814137481601a0401814040a8000201a040181404237
  | 8, 0, 5 => 0x68101e031c814040a8001601a0401814043170001006057c808142a70003440030280814317000001a3c01814043b60681006390280815078068100639028081413800000080302828642a6003d01a0401814040a704034080302808142a800034080302808143e70681007271c814040a800034080302be4043b7000001a0401814042361e9041a0401814040a800034400302808142a7
  | 8, 0, 6 => 0x100605011c4142a71e834080306014040a800034080305814040a7068f008031c814040a800010060501028762a7000f4080302808143170001006057d808142a72f034080306014040a800080080302808142a700184080302808142a706a1408031c814040a8279041a0401814040a80403408030280814318000f4080302808142a720834080302808143b800034060c0280814137
  | 8, 0, 7 => 0x34082601814040a71e834080302808141682c03408031c814040a800034080302808347e700036420401814040a700034091d01814040a700000080301028002a60003406050102826ca70003408030280814ce73a035ec0401814040a80003408181c814040a7480201a0401814040a806810060c02808143b804034082601814040a80003408030280814947000201a2001814040a7
  | 8, 0, 8 => 0x347803028081413700104080302808142a7000340803028093a0a71e83408030280814138000340803028283432700034080f018141432706bd808031c814040a806810072702be4040a80003408031c814041a70003408030282864137000340803a0014040a7002401a0401814040a70032c1a0401814040a70003406050102834137000341e03028081413706bf0080306014040a8
  | 8, 0, 9 => 0x34081822014040a700034780401814143270010408030280814317000344003028081450706880080302808141a806880080f01814040a800034080302aa4040a700034091a0c014040a700034780f01814040a700034080302808152a7068800803028081413806810063902808142a81e834080302808141a800034080334014040a71e834080f01814040a8004381a0401814040a7
  | 8, 0, 10 => 0xf41a040c014040a7000f41a040181404167000340803010280013700104100401814040a7001d01a0401814040a700010060c02808142a7001601a03028081413706880240401814040a800034060501028269c706880780401814040a800000100d020600a0a61e834780401814040a8000001a1802808141363a0201a0401814040a820834080302808154b806a14400401814040a8
  | 8, 0, 11 => 0x2c034400401814040a8000001a04018143432600034081802808143b71e9601a0401814040a8068100639a0014040a81b9041a0401814040a82c034080302be4040a80003440040c014040a700034080302808147e700034093301814040a700035ec030280814137000001a030280834136000340803010283400700034080f0180814007001601a0401814143270403408031c814040a8
  | 8, 0, 12 => 0x20834080302808141a820834080f01814040a806881ec0401814040a8000340803aa014040a700034400401814041a7000340605010286213700034080302828642a7208340803028081413800034060b02808141371e835ec0401814040a8000f41a0401814041a706880080302808143e8000100605010285470700034080302be4041a7000347804018081400700034060501028262a7
  | 8, 0, 13 => 0x10060501028342a7000101e0302808142a706880080302808142a8000100605010285460700034080302884040a70003408034a814040a7000340803028286232700010060501028262a7000001a040c008140061e834080302808142a80003408031c81404317001cc1a040c014040a700034080302808142d70681006057c808142a800035e60401814040a7000001a200181404506
  | 8, 0, 14 => 0x68101e0306014040a8000f0080302808142a7000001a20018141432600034080302808150070032c1a03028081413706810060c0280814138000001a04018140450606bf1ec0401814040a8068800803028081431800034780401814043b706810072706014040a8000201a03028081413700034080302808145b71e8340803028081431820834780401814040a8001601a040180814007
  | 8, 0, 15 => 0x209601a0401814040a800034080301028002a748034080302be4040a80003408183b814040a700034060501274141371e8201a0401814040a80003408030280814437000007a0f01814040a6000f41a2001814040a7001041a040c014040a7001601a0401815f20272f0201a0401814040a800034400302be4040a700035ec04018081400706810060c02808141a8000001a040180834006
  | 8, 1, 0 => 0x681006050102826ca820835ec0401814040a8001041a0401814041a700160080302808142a706b3c080f01814040a8000340803010286200704034080302808143b8001781a0401814040a70013c1a2001814040a700034400302808143b700020080f01814040a700000081802808142a6068f0080306014040a804034400401814040a8000340818028081409700034be040c014040a7
  | 8, 1, 1 => 0x208340803028081431800034080302808141c700034080302808e20a7000201a04018081400700036200401814040a70013c1a0401814040a72c034080306014040a800034080302c34040a7003d8080302808142a720834080302808142a800034080302bec040a700000080302808342a600035f82001814040a700034c20401814040a7870f41a0401814040a804034080302808141c8
  | 8, 1, 2 => 0x3408031c8141432700034080385014040a70003408180280814137208201a0401814040a806a14780401814040a8068800803028081450800034080302c60040a706810060c02808142a81b9601a0401814040a8000340639028081413720834091d01814040a8000001a0302808143e63a0f41a0401814040a800010060501028622a700035f80401814040a700034080306014041a7
  | 8, 1, 3 => 0x34080302808341370003478040c014040a7000200803028081431700034080302c94040a70003408035f814040a700000b0040181404316000001a0305814040a600035f40401814040a72c034080302808141381e83408031c814040a800020080302808142a706810063902be4040a800034081802808141a700034080f0c014040a700000400302808142a606810060c0280814318
  | 8, 1, 4 => 0x1e83408030280814438000343c0401814040a70003408030280814b27000001a0302828641360003440040181404507001601a040c014040a700034780401814041a7000001a2601814040a6068100605010285460806810060501028262a800010066802808142a72c034780401814040a800034080f01814041a7000201a2601814040a7
  | 9, 0, 0 => 0x681006057c80814e00068100605050c98000d01814040a09b03408031c814040a70403408030280814e000688006050102981a0401814040a18b834080302808142a706bd808030280814e00068100605010698b00d0200c0a020538001a040c014040a6068f008030280814e0d0200c0a0205069c1a040780c0a0205383408030280814137
  | 9, 0, 1 => 0xd0200c180501029c000401814040a1531041a0401814040a70003408030102800c0d0200c0a02050edc1a200200c0a020538f41a0401814040a7
  | 10, 0, 0 => 0x1a0401814040a6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 67
  | 10 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf1ef193726e38cf1ef19002000000e00e207c003e0ffff1dffff0010f04f01f801fc00c1ac19c0390010a16a11c8f91c73f1ff1df83ffc1f
  | 0, 1 => 0xffff1d00200000f1ef19f8390010ffffff00200000cfacfbc7f903f00e00e207c0ffefa16a113726e38c0e10e607c603efffffffc0390010
  | 0, 2 => 0xffff1d0020ffefa16a11372600000e10e6ffdfffff000000ffdf03f00000e20000ffefffffff00200000f1effbf83903ffa16a113726ff8f
  | 0, 3 => 0xaf7af730e0e063ffff1dc0390010a16a11002000000000003fc6ffefffffff0020fc0f5e95eec8d91c730e00e207c003e0f1ef19f839fc10
  | 0, 4 => 0xe2ffdf0010ffff1dc0390010f1ef1907e603efffff1dffffffffa16a1100200000a16a113020e000e1ee19c0390010ffffffffff03f0
  | 0, 5 => 0xf1ef19002000005e95eec8d900703053043806fc0fffffffc0390010a16a1137261f83000000ffdfffffa16a11c8391c13a16a113726ffef
  | 0, 6 => 0xffffff37e6e3ec000000c8d91c730000003806fc0f0000e2000000000e10e6f819fc103e53e63fc6ffefa16a1100200000a16af337261c63
  | 0, 7 => 0xffff1dfffffc1f0000000000fc0fffffffffff0010ffff1dffffe39ca16a1137260000a16af300200000af6af337e6e3ec0000e200001c63
  | 0, 8 => 0xf04f01f801fc0f0000000000e00cf1ef193726e38cf1ef19002000000000000000ffef5e95eec0190010ffffff07e003e0f1ef1900200000
  | 0, 9 => 0xffffffffff03f0f0df0df819fc13ffff1d00200000ffffffc7f903f0dfbdffc03900100000e23706ffef0e10e6ffdfffffffffffc8f90070
  | 0, 10 => 0x5e95eec8d9fc7fa16a1137260380ffffffc8f90010f04f01f81ffc1fa16a113020e000a16a1137260380fffffffff903f0a16a1137260380
  | 0, 11 => 0xffff1dfffffc10ffffffc7f903f0a16a1100200000ffff1dffffe3fc000000f81ffc1fffffffc7f903f00e00e200000000ffffff3726e38c
  | 0, 12 => 0x5e95eec8d900705e95eeffdfffffa16a113fe6ffefffffffffff03ff0e100407c60000ffeffb07e003e0ffff1dffffffff000000ffdf0010
  | 0, 13 => 0xf04f01f81ffc1f000000f819fc10a16a11002000005e95eec8d90010f1ef19ff3fff9ca16a113020e000c1ac19c7ff03ff0e00e2ffdfffff
  | 0, 14 => 0xf1ef19f8390010ffff1dffffe39cf04f01f807fc0fffffffffff0010fffffff839fc10a16a1107200380a16a11ffffffff0000003706e38c
  | 0, 15 => 0xffffffffff00105e950cc8d90010fffffff8390010f04f01f801fc03ffff1df8390010ffff1dffff03fff1ef19f839fc1fffff1dc7f90010
  | 1, 0 => 0xffdfffffc1acfbc0390010ffffffffffe3fca16a113726e38c5e95eec8d900100e10e607c6ffefffffffc0390010a16a113726e38c
  | 1, 1 => 0xf04f01f801fc0f0e00e207c0e3ec0e00e207c603eca16a113726ff8cf04f01f801fc0cffff1df73f0010f1ef19f83ffc1ff1ff1df839fc13
  | 1, 2 => 0xf04f01f819fc13ffffffc0f90070af6af307e003e00000e2ffdfffffc1ac19c73f039ca16a113726038c0000e23fc6ffeffffffff73fe39c
  | 1, 3 => 0x3706ffefefeefbc7f903f0a16af33726ffef0000000000e38c5e95eec8d9ffffa16a113f26ff8fa16a1100200000c1ac19c0390010
  | 1, 4 => 0xe00e2000000000e10e607c603e0ffff1dffff1c73a16a1137260000f04f01f801fc0f00000000000000f1ef19f839e0100e10e600c00063
  | 1, 5 => 0xa16a113726ff8fc1ac19c039001000000007c603eff04f01f801fc00f1ef19f8390010ffffffffffe3fce1ee1900200000a16a1137e6e3ef
  | 1, 6 => 0xe20000fc00efeefbc03900100000003806fc0f00000000000000ffffff07e603ef0000e200001c63000000c7d903f0fffffff7ff03f0
  | 1, 7 => 0xaf6af3002000000e10e607c603eff1ef19ffffffff000000ffdf03f0f05f05f801fc035e95eec0d900705e95eec8191c10c1ac19c039fc1f
  | 1, 8 => 0xa16a113726ffef0e10e607c003e0f1ef193020e0000000000000fc0f0e10e600000000a16a113020000000000037c6e3eca16a1107200380
  | 1, 9 => 0xffffff07e003e05e95ee0000000000000000001c030000e2000003efffffff0020ffef0000e2000000000e00e207c603efa16a1137260380
  | 1, 10 => 0xe00e207c003e00e10e607c603e0af7af737e6e3ef0000000706038c0000e20000e38cffeffb002000005e95eecfdf1fff5e95eec8d90070
  | 1, 11 => 0x5e95eec8d9fc7fffffffffffffffa16a113726e380cfbc1dc7ff0010fffffffffffff00e10e6c8d91c73a16a113726ff8f0e00e23fc6ffef
  | 1, 12 => 0xf0df0df81ffc1f0000003fc6ffeff0df0df819fc1fc1acfbc03903ff000000c8191c130e00e207c603ecfffffff73f0390ffff1dffff039c
  | 1, 13 => 0xf1ef193020e000f1ff1df839fc105e950cffdfffff5e95eec8d9fc7f0e00e207c0ffef0000e2000003e0ffffff0020fc0fffff1dc0390010
  | 1, 14 => 0xffffff37260380ffff1dffff0010ffffff07e003e0ffffff37260000ffff1d3726e38c10110408001c03ffffffffffffffcfbcffc0390010
  | 1, 15 => 0xefeefb07e003e00010040006000f0000e20000e3ecffffffffff03f0c1ac19ffffffffffff1d00200000e1ee19f73fe39cffff1dffff0010
  | 2, 0 => 0x50950cc8191c13ffffffc8391c13c1acfb00200000ffffff3726e38ce1ee19f73f0390f1ef19f8390010ffffff37e603e01e11e608c01c63
  | 2, 1 => 0xfc00ffffffffffe39ce1ee19f73f0010ffffff37e603e0ffff1dfffffc1faf6af337e603e0ffff1df839fc105e95ee07c003e0
  | 2, 2 => 0xe2000003e0ffffff00200000ffffff37e60000ffff1dffff1c135e95ee00c0006050950cf81ffc1f0000e2000003e0ffff1dffffe39c
  | 2, 3 => 0xefeefbf7ff03f00000000000ffefffff1d07e00000ffffffffffe3fca16a11ffff0010ffeffbfff9fff0a16a1137260000c1acfbc039ffff
  | 2, 4 => 0xefeefbf7ffe3fcf1ef19ff3ffc10e1ee19f73f001000000000001c63efeefbf7ff03f00e00e2ffdf03f0ffff1d00200000c1ac19c039ffff
  | 2, 5 => 0x4e84eac0d9007000000008c01c63fffffffffffc100e00e237c6e3ecc1ac19f83ffc1f0000e20000ffefe1ee19f73f0390ffff1dffff0010
  | 2, 6 => 0xa16a11ffffe39cfffffff73f0010fffffff8390010f1ef19f839fc10ffff1d37260000ffffffffff0010af6af337e60000ffffff3020e000
  | 2, 7 => 0xe0000ffdf00105e95eecfd903f00e00e200000000ffffffffffe3fcffeffbfffffffc000000ffdfe39c000000f81ffc1fffffff37260380
  | 2, 8 => 0xc1ac19f73fe39cffffff07e003e050950cc819fc1fffff1dffffff9cffffff37e6e3ec000000ffdf0010d1bd1dc8391c13af6a1137e60000
  | 2, 9 => 0xfc0fffffffffff03f0c1ac19ffff0010508508c8191c10a16a1107200380af6af337e0e3e0a16af33726e38ccfac19c7f90010
  | 2, 10 => 0xe20000e38cffffffff3fff9c000000f71fe39ccfacfb00200000fffffff73f0010ffffffffff0010ffffffffff03f0ffffffc7f90010
  | 2, 11 => 0xffffff0020e38cc1ac19ffff0010a16a11ff3fff9fffffff00200000fffffff7ffe3fcaf6af300200000ffeffbfff903f0fffffffff9fff0
  | 2, 12 => 0xffffffffffe39c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffff9fffefbecfd8fd8abd0d9e0ff80e0afd04be0fff001fffe0000f80f81fa81fd40c58c59d17b24b5a37a308cd58e79007f1f502fb41f
  | 0, 1 => 0xfff00004040000fd80c1fbfa49e0fffffe0404920aff8cf9fffb6ff5ff8ffeafd1ffffa37a31772ee38c0270260404020affffffd57fb6bf
  | 0, 2 => 0xfff00004056df5a37a31772e8208027027542f261f000f1ffbfad9ea000ffe0001fffffff0e004040200fd8027fbfa020aa37f3f772ff79f
  | 0, 3 => 0xa10a17732ae186fffc59d57f24b5fd8ad0abd0c9e00000002a804940fff0e0040526155c85ce88d11c73ff8ffeafd0dbeafd8fd9fbfbfdf5
  | 0, 4 => 0xffffbfa920afff001d57e0000fd8fd800009000fff001fffe4940a37a31552ea28cfd8ad1fbfae9e4e7fe79d57fa6bdfff0e1fffe4be0
  | 0, 5 => 0xfd80c0abd049e05c80c088d008600073060004900afffcf9d57f26b5a3752f772f5793000001fbfb6df5a37a3004058619a37a31772feffd
  | 0, 6 => 0xfffffffffefbee00000088d10c71000f1e0001b41f000ffe0001b6bf027027ffff6fff3a73a62e84db4aa37a3004048208a375cf772f1c73
  | 0, 7 => 0xfff001fffe0000000f1e0001b41ffffffffffe920afffa31fffee38ca37001772e0000a37ffe0404920afffaf1fffeebec000ffe00019e7b
  | 0, 8 => 0xf80f9ffa81fd5f000a100000a00cfffff9772ef38cfd8fd80000900000000000016df55c85ce80511433fffffeafd4dbeafffff804049208
  | 0, 9 => 0xfffffffffedbeaf80f8ffa81fd53ffffd804049000fff0e1fffe4be0dd8ddfd17b34b7000fff732bffff027027ffff6ffffffffe8cd49a6a
  | 0, 10 => 0x5c8fde88d1bc7fa37a31772ee38cfffffe8cd4920af80f9ffaabfd5fa37a31772ee38ca37a31772ec388fff0e1fffe4be0a37021772e4380
  | 0, 11 => 0xffffd9fffffdf5ffffffffffffffa37831552e2284fff001fffe69e4000001502b2415fffcf9ffff6ff5ff80e0afd04be0ffffff772ef38e
  | 0, 12 => 0x5c85ce88d018625c85ceaad15d73a37a317faeebccfff027fffe020a02700004040000ff8ff8afd0dbe0fff001ffff6df5000001fbfa0000
  | 0, 13 => 0xf80f81faabfd55000001fbfb6df5a37f3e0404920a5c85ce88d11433fffff9fffffffda10a11732ae184c58c59d17b24b5ff80e1fffb6ff5
  | 0, 14 => 0xfd8001fbfa0000fff001fffe6184f80f81fa81fd40ffffffffffb6bfffffffffffffffa37a31772ee38ca37a31ffffeffd000001732a6184
  | 0, 15 => 0xfff5cffffe10025c800088d00000fff0e1fffe4be0f80f8ffa81fd53fff001fffe0000fff001fffe0000fd8fdffbfbfdfffff001fffe0000
  | 1, 0 => 0xf1ffbfbfdffc58fffd17bb6bffffaf1fffeebeca37f3f772ef38e5c85ce88d01002027f3e0405b61ffff0e1d57e02a0a37021772e6384
  | 1, 1 => 0xf80f87fa81fd4aff8af0afd0ebecfff0e0afd44be8a37ff9772ffffdf80f91fa81fd4cfff001f77e0000fd8fd9fbfbfdf5fd8fdffbfbfdf7
  | 1, 2 => 0xf80f81fa81fd51fffffe8cd59e7bfffaf0afd4cbe8000ffffbfbffffc7fc79d57f26bda37021772e0208000ffe2a81fffffffffff77ff7bf
  | 1, 3 => 0x1732b6df5fffef9ffffeffda37fff772fffff000a300000e38c5c85ce88d17df7a37a31772ee38ca37021552e0280c58f5fd17bb4bf
  | 1, 4 => 0xff8ffe8551b6bf02702004040200fff001fffe0840a37a31772ea28cf80f81fa81fd55000f1e0000900afd8ad1fbfae9e400000600000002
  | 1, 5 => 0xa37b37772ef38ec58041d17b24b500000000000000f80f9ffa81fd4afd8fd9fbfad9e0fff0e1fffe6be4e7fe7804048208a37a31772ee38c
  | 1, 6 => 0xffe0001fffffffef9d57fa6bd00000000000000000f1e0001b41ffffffe0404920a0005ce00011c73000001fbfb6df5fff0e1fffe4be0
  | 1, 7 => 0xfffaf004048208fff0e6afd44beafd8fd9fbfbfdf5000001fbfa49e0f80f87fa81fd425c85ce88d11c735c85ce88d11c73c58f5fd17bb4bf
  | 1, 8 => 0xa37a31772eebcc0270260404020afd8fd9732af184000000000124150270260404020afd80c1fbfa49e0000001fbfa69e4a37021772e4380
  | 1, 9 => 0xfff0e0afd44be05c85ce0000100200050e000114130000260000020afffffe0405ffff000ffe0000920aff80e0afd04be0a37831772e6384
  | 1, 10 => 0xff8ffeafd1fffffff0e0afd44be0a37a37772ee38e02702004040208000ffe0001f7bfff8ff80400920002752e0405161b5c84c888d10c71
  | 1, 11 => 0x5c85ce88d13c77fff0e1fffe4be0a37a31772ee384c7fc59d57f24b5fffff9fffffff500000688d10c73a37a31772fe79dff80e0afd04be0
  | 1, 12 => 0xf80f8ffaabfd57000f1e2a81fd5ff80f9ffa81fd5fc58c7fd17b26bf0000000001041102702004040208fff0e1f77e43a0fff021fffe0208
  | 1, 13 => 0xfd8fd9fbfaf9e4007f1f502fb41f5c8001fbfb6df55c87ce88d19c7bff80e0afd16ff5000ffe0001fffffffffe0405b61fffffd9d57fb4b5
  | 1, 14 => 0xfff0e1772e4380fffc59ffff24b5fffcf8afd44be0ffffff772e920afffa31772ee38c00010600001002fff0e1ffff6ff5c7fc7fd57f26bf
  | 1, 15 => 0xfffef8afd4cbe80070060004000a000af00000ebecfffcf9ffff6ff5c58c59fbfb6df5fffa3004048208e7fe79f77fe7bdfffa31fffe8208
  | 2, 0 => 0x50e00011413fffffe0405961bc58ffe0000920afffaf1772ee38ce7fc79f77f67b5fd8fd9fbfa9000fffffffffedbea18018608801842
  | 2, 1 => 0xfd80001fdf5fffffffffef38ee7f001f77e0000fff0e1fffe4be0fff001ffff2415fff0e1fffe4be0ffffd9fffffdf5ff85eeafd05be2
  | 2, 2 => 0xcf800016ff5fffaf004048208fffffffffe920afff50fffff14135c85ce88d0186200050f502b3417000ffe0000dbeafffe79ffffe7bd
  | 2, 3 => 0xfff0e1fffe4be000000000004940fff000afd40000fffef9ffffeffda37001fffe0000ff8ff9fffbfff5a37811772e2084c58fffd17bffff
  | 2, 4 => 0xfffef9ffffeffdffffd9fffffdf5e7fc59f77f24b500000000010c71fffcf9ffff6ff5ff80e1fffa4be0fffc5804040000c58c59d17b6df5
  | 2, 5 => 0x5c84c888d10c7100000008800840ffffffffffffffff80e1fffa6be4c58c59d17b24b50003a60000db4ae7f061f77e43a0ffffd9fffe9000
  | 2, 6 => 0xa37a31fffee38cfffffff77e920afffffffffe920afffff9fffffffdfff001772e0000fffcf9fffe0200fffaf1fffe8208ffffff772ef38e
  | 2, 7 => 0xff8001fffa0000ff80e0afd04be0ff8ffe0400920afffffffffefbeefffff9fffffffd000001fbfa6184000f1f502bb41fffffff772ed38a
  | 2, 8 => 0xc58c59f37b65b5fffaf0afd4cbe8000f1e0001b41ffffff9fffffffdfffaf1fffeebec000001fbfb24b5c58d5fd17b34b7fff001fffe0000
  | 2, 9 => 0x3060000900afffaf1fffecbe8c58c59fbfb24b55c85c888d11c71a37a302704c388ff8af1fffaebe4a37fff772ef38eff8001fffa0000
  | 2, 10 => 0xffe0000f38effffffffffffff000001f37b65b5ff8cf804000200fffffff77fb6bffffaf1fffe8208fffffffffffffffffffffffe920a
  | 2, 11 => 0xfffffe0404f38ec58001fbfa0000a37a31772fe79dfffcf804040200fffffffffffffffffaf1d57ea2acff80e1fffa4be0ffffffffffffff
  | 2, 12 => 0xfffffffffff7bf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 56 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 56 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 353 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 353 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 353 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 353 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 41
  | 6 => 1319
  | 7 => 3449
  | 8 => 789
  | 9 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfcf6d2d1fb259efdfa210620f8c04f70f812f2b1f8001c75f6874ecadf112302d8ef099cd06ae0cccaedc440bf64bc4bb7bad9f3aa977de28e91c2e08e6f41a08b867d688a23bdbd812c09df80984774802ba7de7268a73066f030eb5cb847b65a1bd85e4253fef03f3f987733f774fb32dec1332fe2e1ef264306421bc771ce19be3b9a191b57fc178bb61c161a717c0fb7636b0e9ab9b907be6f5a07a070a506f786ca
  | 6, 0 => 0xae57f3c0ab1918c0aa447d20aa1a23b0a6305e50a32a2b60a3176b4096fc944094c31780946bc41093a5cff09134cc808f12b6408e602eb08c71f3a0858c35c0835a92907d0354107cfacdf07b906cb078ca566076c11bb0740f978073fa10a071f767606c31f2506b3bbf906311ecd061412d1060394ab05f74ccd05ed127805d0877405ca5c9205c54fb805032bab04c7ca1804b966b6047140130469921f0462e13504338c7803d9e05803adaff203a9ed5e0372b321035e65d2033a8e2402dd43430258faf40220f75e0211667a01ef402801e272b901cdfcee01b73ad001a99c2c013d82e601034b7500eab9c300ce5e9700cc359400c78cfd0090f864
  | 6, 1 => 0x170e8d5c168e6636167f900f16597d231642f6d3163ee1681603466915e6266715bc7c0e159d35c6157d3028156d31c6152f375b1508f45314c7b5df13ecf13913ce5d7c13b094e913516148132955e71317483012ea8603119178f61171be9010d6f39d106d9edf10693bdb1060ff8e105f86c70fbf8a010fb606520fb527a70f9aa6350f343e280efd143c0ef30eb70ee5da550e891a880e6c4d7f0e33c7b90e2146200dff31450de108610db32e660d587b960d397a6a0d2893920d15d59f0ce71e3b0cd9d58b0cbfa4d10cbf6fd10ca1613f0c432ff80c3ec02d0c190d3d0c05aa5d0be2fe130bc24eb10bae7bf60b8dbacc0b6797eb0b502d3b0b10de74
  | 6, 2 => 0x22daf01e22d4d29022afdc65227c8dde22725c46225252072225952121f40ce021ef2a4121d0f70221a1424721a047ca217b5016211b7d8820d921aa20a27d2820a15582209552c1203b7d741fc6605d1f9093c11f232a691f062d621ed347951eb8fe721e8136e51e089aa51df8237c1dd32fec1dc540761d87017f1d110b981cc882d31caa7c901c8cf7e51c26b0b51c0b82c21bf111221bb9f6c01afba9e41ae554351ab8d2911aa6e7581a8610df1a7156791a24a5611a11f63f1a1190ba19e0fc1619d4430a19a4c687196bc417195ec2421932068f1916213618f365be18ed1c2018729be31804400517f6b86417e672f817da74f317d7dd8917ba9f93
  | 6, 3 => 0x2f24192f2ebb94102eb1aa0b2ea6c05d2ea681922e80e4e22e8068b32e1cff142dd677a72db8abb72da689872d70bd1f2d5657222cefc57e2ce7ecba2cb720f62c94a2e22c0bd2b62bedc5d12b4fd7bb2affed782ab3b9702a1cd3222a12626529cf848529a84542294b9c15292965062923be04291f44a828f21774289ee2672896a13f2884ead12879f2202841a3c92813b01f280f6f562787c606276130b027608b4c26ce9e052664207026275c2e25e1dcf925b74a8c25a4e36725741bdd2564980d253e0ff1252becaa25011cd224f7fe9d24f4002f24c05e7424bcd5272498e3c42491aea7247d56fb246bb9af24630c9223b495b323b403b2232f66fe
  | 6, 4 => 0x3ad34d3a3a1aabcc39feb07539fb5db839f45ca439ec431b39bddf0e396c6d24394dcce83914307638f94e0138d4e1af38ca0fb73844f3333814eae737dc851537dbe35b379e56a737974eda379525d737214ea13721255037110ded36bdca2435d48763352d248a350f064734bd92e334ab51283472d5b834553b073414e901340c0ddf33f9f79133ebb15f33d88edc3388549e336b2f933315598e3308275533049af532fc7e7c32fb39c532caf5f432ad2da3325db47932124cbd3209c3cc31fe9b8531b1d81d319de3933127429831136cea30a4e53f3091bd3b30652898302988833008d22f3006061a3005149d2f5d589f2f5223272f4736d72f3679eb
  | 6, 5 => 0x483aaed34826d24547dfc2e847d0ab9d47aa693847930dce477cd94546c7d167469c21b6468652ba46591a3d457ea8f945613d824544850d453e9138450b2a4044d9b4ae44aba1844459c9ea43aebfc643a5743a439cf8a64328493442b868b2426edfed424cbe8942419610421e5f37419260b741826078417a81cf41513a494126cadd4090fe93408c6225400f26153fba1ba73fb9c1a73faef32e3f98aa6b3f5f38003f4d07a43f25fd303ef2b3803e5ad27f3e3642b93e2fddfb3df477883df1a9803d7b1e3a3d3176853d22d0e43d01d3cb3ca6471c3c9524c83c69c2423c629d9f3c4b3a123c07c4dd3bea3da13be7c2303bcc4b8e3b6aac833b3e05de
  | 6, 6 => 0x554eb64e5543cca055438dd554fa7fb954e6364a54d669285498a3665488f0e55446ba0354306802541919465408743453d5692a531c7c31530ba99f5266192a521c677651bee76f511632b850af605e501da6ce4fc671494fbaa2be4f8270bd4f4052394ea440044e838fd64e7066244e529e0c4e26f8cc4dfab27e4debc70e4dd85f284dcd36af4dc98a5c4d78ad1c4d0be7164cf67dea4cdc74604cd1cab54cc547214c40965c4c16f8264bd6da334ba69ee04b6882954b16292c4afed89d4aab043e4a630d794a0933684a08c08b49e0771349dd534b49bc92b34999319349922e874975d9dd48facd0148bfad1f48bf4a8848893a7a488630844858a761
  | 6, 7 => 0x63c0c202632cfd8b6303053a62facecc62b5130261e42cc661d3a00661117cde61113cc260e1875960d4f61360c57b6d60bcc3d560804f1e5fe9a7e15fc62c505fc3552a5f9296b55f61c7985f3c4d2a5f3247a55f0bb3465eab866d5dfe1ab55df00ec85dd275755dd0206d5d84cd0e5d8006905d7d07125d78b3585cfef6285cfeddbf5c90a7605c70c3ca5c17ff5c5bec13055bd60b9a5bd06e325bc011675b95c95a5b8f66295b6308595b40cec25b1f2c0e5a64a0d359ffe42e59e4d22059c89d9a599ab27c595285b659474440590cc30c58e114e058bcfd23585b5e1857625e2256f7255756ef620a565d1eb9564852af55e04c8655ce615255a092c8
  | 6, 8 => 0x6fea8aed6fd531076fabed2b6f9ce50a6f8e38ce6f6286ba6e70900a6e44386e6e3cbd376e1e97fe6de07b1d6dce3ec56db2b9e06d9b8b716d89a1566d4dade96cec7b7c6c7b7d946c5811a16b9cc8fc6b94f1996b7beadb6b4087c06b3ae2d26b38aa326b2365d66ac73ba76a82d5bd6a7da2d46993e63769904ec96960a7c2695412c268dd50496847839f6806dac167d7645167ae2a0667a812d067a3239a677fee3067734ea967569a3666bf861a66ad06a5668cd2c6665b31a366427f57662c2224661467a16612d50665ff6a2e65cde1a265b81d4c652a93a965228e8064f7fdb164d7174b6477ee3f646062e3642c2a2764182a7d640d966a640a84c8
  | 6, 9 => 0x7f85c0f17f5d02fb7f58ca547f39b5777ed03c5f7e8691c77e73597b7e5dc07f7e05c0207da68a6a7d9e80da7d7c07117d0f36be7cf92a927ccd22c57c8d51b07c6b304c7c2cfebf7c1e2e7c7b5900357b4845a57acc2fde7abcc7e47ab6d2f37a99bfab7a519b537a51955a7a41d41d79552fdf7921e2777909560878f43d9078cb254c78c4538778b92b0e780ba59977d890fc778442a176e2eb47769a211c768b444d761caa9c75be51af75b8442675ae4a48755c77a175518df374f8ce3e74cd0b7f74391d8f73edac9673903bd3734235cf72e9001472b0ab21729f1ce271e07b3570dec19470c44dfb70bcf987707ce1c6702e614e7020915d700229a7
  | 6, 10 => 0x8b7e7e938b74a8138b7197cc8b46b42a8b1286288af808018add3a2b8abef05a8a5041d08a37306789fd17fc89b065388999c68c89521f4589271a78890c933988a9c96b88878ec4882c14f787ee984887d687c8878dc7b687191cef86953ac3866e13f28581fbd3851b8e4f84fccbd184dbad8484c3a2c1849f7a558464003e844379378441318d843c341583e9a35383db047683a3b11b833bb76a8338e670831cd3b982f2aeea82d999888290aace829024de826f8f2382424d83823172d8821c79c081c41b7181b37dd28172cb4f8137fded81054ecd80d0679a8086d34c808545538051fc707ff7b4db7ff33fb47fd9ddf77fd575557fb4ad627fa51152
  | 6, 11 => 0x9867275397c16bca97b4e96297b48d7e979a14f1974788b39733840296cb06bb96053d6d95eedff595ab193294c70af894b8ff0b94b1cd8f944b70029442585893d39cdc93c6f490930f24a492c55bc992ae18db92a960439299b7df9258566c923c27779223604e9206f90f91e71ad891d8f23591cf34e19180cfe590e8dc4d90d037819080b92d907825619070b4e6903d04668fd610858f508dfb8f31b5d38eb3ed388e93b46d8e575d658df4a0e68de4840a8d70b4db8d5005f68d46de9a8d30fc4f8d1603ca8cd0b74c8ca78f498c9c9ec08c6d6aa68c4938178c26fb1e8c0b847c8c08f9ec8bf30cc48bf1f29d8beb307e8bdbed7d8b8de4ab8b891212
  | 6, 12 => 0xa57ea11ca57172c2a5363430a5256f38a4e0dc78a4a50f78a47d430ba4647bb4a447572ca43b8d1da409ce84a37f1985a3461937a33abc68a32ed9e6a313108ba303ad69a2cfa69fa2bb5719a24bd05aa20ff1f9a2097803a203d315a1e9ee43a1982f9ca1693c21a143bc1ba134a17ea11bc242a119c962a0a0ba2ba09dc54ba00507bb9fbf95cb9f6f8e069f45ef699ea42f679ea165819e3c3eec9dc8fcab9d752dca9d6617ed9d13f6189cf8d9929ccc00a99cc4a53f9c7582ed9c3aa9f19c18e74f9be92ce99b546c429b1ed1ab9adb35989ad686ad9a75c6029a1c14dc999a53f7995be1e1994584f4992b1cb89920dd6698bd5abd9897e04f986e8e75
  | 6, 13 => 0xb223d33cb22365b4b20b2ad6b1f40b26b1947520b0dd2fccb0d2ee23b0b54cb4b088540fb06e9943b06e2521b04c36d4aeeaa1d9aee53f86aecd83d4ae24fb59ada75d31ad7cdb6bad3cf944ad1ff0fcad03e4aeacfbc7c8acd99b96accfe04eac890261ac802b6dac463922ac420587ab99d814ab8c287aab8bfbb6ab61960dab4c7c27aaf2fdf0aae696f4aaa3d9c1aa9b5389aa7810b9aa3a54b9aa32caf5aa2a4a0ba9c3fd1aa9b38033a989f473a97a21bea95ff3f4a9300306a92485a3a8fc3611a8b14626a79e5861a79d7bf2a77a2b23a75e81e7a7377556a707fc47a6f75191a6c91c96a66e22c0a61cbb88a60d9a40a6069ca6a5c1ad00a59a5c9e
  | 6, 14 => 0xbc974a8fbc8bec38bc22825fbba463c7bb53afffbb432797bb0d12b6bae3eb25bac21057bab6ad22ba170c41ba16269eba0cef06ba04a7adb9ddfc11b9d31f25b9968a82b9915239b98347cab9540628b94ed2d9b937eaefb935711cb9328be7b91a75eeb903f315b8d130a2b8a6c9fdb8a2977fb893f4d3b8852f28b8729aa7b7b1303db7a8e706b767c71db75d4683b72cd8cdb6a2ce3ab65a4c58b63ea31cb5d660c9b5af601eb51bbf42b5159512b5002e66b492da4fb48a7b3eb4887c9eb47ae3efb4560299b44ae3c7b4346eecb424e05ab41a2918b3f4538ab334208fb32936e1b31d3a47b314d856b3035b66b2fb5536b29f7598b242d147b226b871
  | 6, 15 => 0xc7d2f104c75cace6c7592a5dc71afba0c6e32144c6cc4800c6c50d7ec67aa608c636ada6c622ba7ac607d091c603bde5c602376ac5f3e4d0c5f19258c5c9a184c581dd72c55c9430c5059a55c4c111bbc4acc54ec48b5772c4494e70c3cea6dcc3a8bd27c3a5fa49c3908a91c374f720c315fde2c312285ac2d7c48cc2d474bfc28e21f4c272d1c1c250929dc1f2a3d0c1ea6b0cc1db766bc1cdb3bcc176fd74c13f21c1c125c4ecc0baa699c0b14276c09e976cc0920075c090af63c07ff2a9c074b014c021bcacbfd27134bfb47d19bf50f10cbef5053abe860fa8be6c464cbe54910abe32f81abe1fb40bbe157cabbd575833bd2c366ebd214cc0bcdd1bfa
  | 6, 16 => 0xd3e57a00d38e7c74d37e4266d377f15bd3525cdfd313f0f3d2dbcc80d2aec811d2a2f8b8d28fc653d2834135d282fdced2022d92d1fc0f46d1efde25d1c5a1a2d1c2ba78d1948ab7d18e0737d13f2b10d0dab363d0a9241ed0338f3bd00ced1acff4183dcfb188eccf994254cf933ecbcf8ac294cf61d17ccf54d149cf0f754dce8469c5ce6d2a74ce06edc4cd98f110cd8addbacd76140bcd736896cd393586cd2287b5cd16893cccf88536cc488516cc3768e1cc1b0ff5cc0050b3cbcc49d4cbc20e84cb74888acb4a0d7ecb3e53c3ca46d7f1ca446f72ca1c25c8ca011f7dc96074fbc8f94fa6c8e01c85c862b433c83f717cc827eabec80b3e80c802f5cd
  | 6, 17 => 0xe0c081c2e0b6631ae0b332e1e0a2dbade0137ce6e0018971df9b56a5df8dbccfdf3a5626df363f3ddf2b3b89deea4cc4deb61762de6748a4de3c6f9dde167681de0d5dd5ddb208b9dd973eb9dd82b20add6a3e2fdd638b64dd2400f6dcb9649cdca18347dc9dd399dc1127dedc076a3adbe06c38dbcd1d99dbc78eb0db67315ddb185260daacf3e4da97fb86d9f9fb5ad9afbb96d9626f78d94b064dd920414dd8cc380cd8c6c7b2d8292509d824f272d8201544d80cac5ed78489b0d73a3982d6708a27d66f893dd62622b1d5f6b48ed5c45fb3d581c8ddd502dbafd4f99842d4deb343d4d1b38dd4d0a61dd4aab64ed479babed46ed2a2d43e1e0dd3fed8b6
  | 6, 18 => 0xedec7a55eddb106dedb5bad5edb12642ed587587ed055d2dec9c2465ec575226ec452a34ebf32e29ebdfbca7ebdce7faebb7756cebb2e6e3eb459fd9eafd6f8deaf6a99fead85204ea43782fea01a1aae9bc24cae9ad0a2de95cb649e8f6bee2e8e3a96be894bbd9e880bc46e7d06f1be7808e7ee72e1dd4e70a3fa9e6c4baebe66420e1e6527f1ce6416763e5f646c1e5d6cabae593f362e55980c8e5116fb3e4f837f9e4edeb9ce458c67ce445cbaee3fbdb86e3ccd4f1e3c99959e3a86636e39955eee3753b27e3688fbce3491bb0e3259c4ce2a96459e26c9cc9e254ebf9e25296f1e1d78511e1a652b9e19b5acee199f9b6e1989ce6e180571be1112029
  | 6, 19 => 0xf854d9caf81895e4f80adb2cf7cb070ef77d835bf76b7698f717a27cf6ec4512f658095ef619e14ff5e864f9f5b44b12f5aeb4b4f53f700bf524d58ef5023cf3f4c47380f4a3b4a2f4998b8ef4933848f48f3cfdf42e0de8f41e6d13f3d80e27f3ccd4a1f3c7c120f3803ce8f36996e1f353e2dff30edf8df30c2f1df2dedaeff2d2cf3cf270a1cff25acdc1f23f7728f20c17daf2025d22f1d662b5f1954d76f18a3245f146211ff145765ff1389fc6f0718728f06ecab0effb7c2aefc54f8befb44acbefaec6f4efad061aefa9baeaef3b0e1aef1ee62bef1a61e2ef0af343eef86935eec41fbbeebbb013eeb753cdeea00210ee9b8fb0edf709cbedf3b601
  | 6, 20 => 0xffce287bff7b3cefff4ea662ff240698fef8b440fe884b10fe80f1f0fe49bdb9fe358bb8fe2195f3fe1a7a9efe101942fdf9659afdf4a2a0fdd44ea2fdaaae0bfd8dfdc1fd7ebe1bfd6c36aafd5ca2ebfd2ae4c0fd03f230fcb153c6fc9291c7fc9152aefc813e75fc4653c9fbee7411fbe63620fba9315afaac8e15fa828643f9ed939af9db85cef9a0b4cff97145d3f8ed6037f8ac8431f88e5610
  | 7, 0 => 0x513661c04e44fa104d4175504d064d104aba5f9049fa28c0498d9680474133404670a8d04625f89043d33b90431f9f9041fe20b04142472040897420405c0820405184003f28e3f03e863b503e0152903ddb4b703d42f3f03bf2a5503afd08103ad58cf03a7a7ad0359d3360312e37b02e9db2402e65fec02e42d530294dda5028e48480265ec6202463e470245bf83023e5ece0233d5140229a82902210919021e7fb0021a30de020b38b501e36a0e01dfe0b301bb2cb601b60d1501b3c5c501add9cb0176a6160146f41c0118105d00ed6bfc00d64fc300ba8629009917cb0095b9cd007b5b3f0045ce3a00412c3d001d03d1001528ba001147780010041b
  | 7, 1 => 0x9ab8b6809a18b0b09980d66098a34cd097a53e0096b9a3409646595095537f90954f174093db6800931d263090e0f7708f88e9108f222b908c04d1d08b9ef38088ec9d5087d456408582cce08485be908359101081475360812e9d208028ac807f9c36c07f8a01807c6446507b7fb5607a1618d0788554107850d3207692435075792e8074e33b2074a9e190741a7a4073f35800735b008073325e0071ebcc6070b6e2707005dfa06dc1cba06d1977a06d133fa06a947f1069c91820674bcee06465de5062fbdac0620bd3c05efd9fd05e1a34405dba0bf05d7f35005c6c8a205ba2d6c05b2eac50560aa720533fba60532d237051978250516df3e0515e1b1
  | 7, 2 => 0xcbae5ae0cb2e1170c98ed0c0c9328990c8fcf4b0c8b0e8a0c7d955a0c521a4a0c4d96010c4cdfcd0c3025590c11c00d0bfab2b30bf5a6cf0bf1fbec0beb6bb80be15d200bd38b9f0bd00f4f0bb37bde0bae5b370ba8a9e60b9ee2060b7a8be00b70e1e80b66943c0b5d6d290b56d81a0b36b2cc0b24a2690b2376850b2284d00b0c86980b0ab8450af1588d0af0a0cc0ad0b8df0accf95f0acc9fe20ab1ebd10a9cd3050a75aa570a6ce67f0a668a080a5222730a4a18090a3b1b5a0a3a77c00a3643350a2d480b0a2984140a2632930a1c88f40a110a380a0f27a80a0eeb570a0ded030a05e1bf0a01adfb09d41c9d09ca1cde09c8d28f09bdaa1609acfb6b
  | 7, 3 => 0x10873aff1056c74b104dd56b1044947410368887101e59b5101cf3100fd8b3870fd1d4910fcf05c80fb89c5c0fb836860fb19ba80fb172a50face0c90fa2c61a0fa21c940f5e8c8c0f52f7e70f5104630f44efe30f4449ac0f232de10ee2931f0edabba70ed4fd100eac46d20e8d5e740e86711a0e7871670e76aadd0e61175a0e5a0b6a0e4e69e10e499dbe0e4468b30e41de8b0e3c2cda0e375c160e04134f0dea00600de050250dde4b6f0dd8c59e0dd5dfe80dc46a8a0dc2251c0daeef0b0d91965d0d7423f60d60e47c0d52fdb80d4b6ee40d235c840d1892a30d16ec7b0d0593ff0cfdf2310cfd43c00ce6740c0ce477310cd494d50ccafe550cbb9b49
  | 7, 4 => 0x1585bdc9158342ca15671eb715653d68155737d015571efa15465c6515303b881515e26114fe03e214e168cb14c1c47914bee2c514b7c4bd14701acc146907d9144ddb3d143441dc1425a526141f8fdd1410a8211407416d13fda56313f6735013ec0a3313cfeb2813ad7a421370e80613525f60134736e71345c7c5133790e512f5bc5712ed65f812dd98a112b6212112a6ab241288b0461255565b1251543412489037123727b51231c29f122fef111229b727122391de11e861ff11c9fc59119a20571182c6e9117d403911743303114bc14c113fcc38113c00b611369dae112ec5f5112b6c90110fc78210f31c5810c9a57610c79138109959ad108cbea2
  | 7, 5 => 0x1a1046591a0a201f1a09085a1a0397ba19ed676819d6e25419b9c868198257a3198146271981400219729319196926bf1968ee0f19587814195708111929eff6191c88071907eea119006e1d18fa400b18f4e10a18f4153718deb18b18da7e6718b26e2218917f941870286b186b8f5c185e09bd184e84e31846bc12183e413117ec8ed517e17fa417e0543f17d900ce17bee38a179a106d17919cb61769b970176707ad1745f476171bcf5d1714a0de1712d160170706f516f4db1e16c4ecbb16b7c13416b0e23816a13f01168319a4167ebc1d167e891b1664fbd5165d391e16541029161dea57161b6076161a947e15b88170159dc5ad159807a915930133
  | 7, 6 => 0x1fa4671a1fa0cc501f904b671f7674491f3d47111f3a7b921edb695f1ebc9cbe1eb906901eb1f0a11ea7e76f1e9a33da1e85d81f1e82e74f1e73f7591e6e6ef41e5c74251e4df89f1e4d301b1e2227861df5c4f81dca328c1dbf2e791db4e5cb1daf8ff81da3b7e81d87017f1d815c911d7fe65b1d7597041d64beba1d48e0fa1d1a31a91d0c61251ce0e3d91cbc6c011cb8e6d31c9476741c62a87f1c54452b1c3b06d41c1bc4741bf318101bb8628c1badd8461ba9074c1ba123781b9b06e31b8f4bc21b8240731b7ed3771b67bfdb1b5aa7ce1b58745b1b23c71b1b0cee2b1b0c122d1b0b6a861aed17821ac426e21a939d131a812e9f1a76b50e1a28899f
  | 7, 7 => 0x2465f4e2245dbecd244ea43024300927242a74e02400cca023e95a4623da46b823c6de8523aa133923a5bdb723947046237b121b234c64d62343ced9233bab092331768c231b292622b1a1ff22b12ef022b0f35f228611c72284b3332274db0d226708832254b62c225227cd224e8fbb2245a57f223fc74c22272e9b222383cc21fcd0dd21f5914321c06e8b2185dc3721701c6821677a512161cccc214d3e85213b82992118d8ca2112506520fb4f1320e5768320dc7ec920cb0c8a20b6d82820b14afe209739ee20810b41207298f22051b98a204cfb9c202b40b22016bee32014b8841ff8840e1fe205301fcef5c61fce16b31fc1b3651facd7a31faca3f1
  | 7, 8 => 0x28e07b2128de42c928bf5a5028b7dffc289b697328997e9b28992b9b2898a3ce2885da4d28708577285eafc8283bdc1f283594dc27c9fb3927c003a927bf8f0327bed2c027925cca27872db92773e4862737a5c42726dd47271201df26db802f26d06c1026c65b7f26be4e0926bb68d4269d048526931444266bee682633160c262fa6ea262eb20e26215e4f2613f6fd2608b5c725f5829225e363e425e2d44e25d1e1fb25d1910e25cd4ba525c5d19325b63c3525b3d89d259aed972597e269258c62c5257d279f25613c15255eaa50255cb14a25492096254384522525ce5d250f141b25029ba324fce11724d5ba0324cde72424a4de902485e17f246a0b8a
  | 7, 9 => 0x2dd5e4112d9502332d930dd02d7caf5c2d6062742d4ca52a2d0b08af2d043b3d2cf21c8f2ce31b062cd9cdf92cd48a3e2cd05e5f2cbfb75d2cb153e82ca651be2ca5acfa2ca409f32c9c3fd02c85fe972c8560fe2c60eef42c5a651d2c4612372c2286aa2c13df762c05dd8b2be99b302be0a9502b411ce62b3e9fc02b351a482b3290202b2f01052b18b8892b08aee72afe6ca92afbe5a92af5abde2af4c4e42af160712ae3339f2ada82fe2ad101ba2aca669f2ab634c12aa950482a9ca8a52a8f35402a7d9d152a71985b2a5f79ad2a389bcb2a20277c2a19d09b29fa197129ebfa5729e10d8429c95011297cc0d4297400f829354f5d292cb8d4290449ee
  | 7, 10 => 0x329dd2933295e376328aacd032681bf4322057b631ed32dd31ecc84931ca8802316e3c87315e00dd315dcac2314ce6a13107d3ae30fab30230e763cc30dffb0730da716d30c9794130c2219f30b6d0b3308ead5a308a8d7e307ef276307c57413060a1793044b910303247ff302c87ea302a0ae330056c842ff39f242fedd83d2fd90f922fb4080e2faa7f832fa0d4092f9ebac62f8869d82f8670182f71dd062f6827ca2f5c13f82f4cd03b2f3d7c162f33f4072f2664432eef37182eee210f2eda534b2eb1aa0b2ea6c05d2ea15e5e2ea07b222e80ed852e80e4e22e796cff2e78deb22e46958b2e41b0332e1d68462e1add622e19b6e22e11824d2dfd8d01
  | 7, 11 => 0x36bba0ba369528c336936f6836727dff365b88e6362303d43622fc1e3620a03035e7bfcb35c8c22235c4726635b5495b35ac22d835a4da96359ae37e35907712358f846f3582312935803b4d3576bc213574f6883564cd08355f55463548a1e8353ffe89353f36783537df6e3532e67c350939373503913f3502d30835017f8435010cb734d3ac5d34d1c21a34c7ce2534c3851934b0ca3234aeaf243496861b348ee9a33465f32b345c48993457b942344dea6b3434cfff342453793403b3df33b8069c338f1ca7338c9ad23382681d337098c0335d1b19333fecef331102a833102a5c32f5b1f632dfb21b32bf0f6a32b0148932ac8e8132aa624932a1551e
  | 7, 12 => 0x3ba992c83b84c5443b6671ed3b62a3043b61c9ab3b4b9e023b27d3a13b22fa393b02a7df3b00c11a3aefec363abb03d83aa128873aa0418d3a9deb413a8916763a728eb63a6372fa3a46f6ad3a1fbb533a19b1163a15bb3439f7320a39bb472c39ababce3980b9763977cb6c395f96ae3946c717393591f5391f6c3e390e478e3909f25438f9f1d038f7929f38f3011538e99df938d4e1af38d450d138c12eb93899b8e13893beba38879a07387cf5323872f208386f850c38256ec9381516bf380acf453805db1037f83cf437f131a537c5895e37b5a9723781b790376a4f69374701c637410a95372ddac83722316637221fa73709d18b36fc90e836d1397b
  | 7, 13 => 0x40811af040677ecd40587af6403c5470400c1e22400b1532400633023ff414543fda13d13fd339723fc6f07c3fbce14f3fbb12fc3faa646c3f96f1e83f70f8fc3f6527fd3f633f803f20273f3ef2c9303ed70dae3eadf8b13e9bfd6b3e8fb1d63e69686a3e575bbc3e51fe3b3e4848ff3e4480d63e43c7443e41d5433e4085f23e294fff3e24e9a83e098a5f3e066e433df9cadc3de6cc3b3dd895033dc8296e3da22b0c3d71fd593d6b71c53d58ffe73d4d12c53d35d18c3d1f58a03d1bf2473d1bc8603cfa499c3ced2cc43ce2044b3cb7623b3ca5244a3ca233863c9e943e3c7bdb083c5fea2a3c30dda73c2ecbf23c2a625c3c08061b3bdfcf813bd23dc4
  | 7, 14 => 0x45256a4c4516de6e451526ee450f94b9450ee83a450d58f644e3171544d8eb5a44b0b53e4488eff6447f138f447979074477af8f445383ff44333198440316cc43ff470e43f9671443f8662a43e12dec43cb05f943c11da543bdd24743b94c3243a70ae543a5743a43a556004391d65a437f917b434d002343327a6c4306b86b42fd434042f9159c42bfc82842a5c7fd429bb670429786a64289f6904281d551427c32d842774b7a426f3ddc425cce834258c7cf424c735b423d3c4e421019e5420bf0ba4204569241e0677f4197cdb141953c0c418799c541814761415e1ded41163ed4410a728440fd5c8940f40ffa40e06b1a40b04b7940a56f454087a18d
  | 7, 15 => 0x48fb1f7348c22d9b48ae4b2648acad0948a98b88489e7dbe488d5190488041ea486b9cc54860daab485e935b4852601f4818e69f481091ad47f7376147ef23c547dc3ca447db185647c2ddf347c0936847a0981e47989971479295b9478cd2884749d350473a6d9247308869471064684702ce7c46f3f1d646da15bd46d9577146cfadf846b0993046a5aa934697f60b4693135f468eb98e468e95ab467eefa9466cb1ec466217a9465ec4094659855646548687465232c34646e00c462f7c8a462698db460067fd45f4fb8345e0591d45dd1c1545c7b7eb45c4616d45c1774245bd00e645b5059c459ded534591ff1b457ce1024566e4914561370c453113c3
  | 7, 16 => 0x4f2308104f1c75a54f1775264f09552f4eea42664ee29ddf4ee201a54ebdb7684eabf50f4e83f48d4e5a8cf94e31041e4e2ff7f04e06022f4d7c1ea04d6d7cb44d5415874d3805ca4d297e064d2885244d20604a4d121f5c4d07c19f4cfebf194cefaf374ce2a00e4cd3f7294cd088264cc3be474ca53e9f4ca0b7c64c8b8f134c59db314c36b62c4c1021324bef9b8c4bb6a0f34bb0e9804bafb81c4b9c124d4b9779ef4b8ade454b854a4c4b7f25034b6d7f204b550f714b4480574b0a2f084afc40bf4ac781234ab44fb24aacdde34aac3dc34a9c663a4a8e4a264a6d27304a07ce4749cef82749b03c2b4994a8ba4949db1c492a98ed4911807a49099720
  | 7, 17 => 0x548e179a54566bc65431b23f5426b2c653ed427d53dc75bd53ae9375539e25065396465d538a35da5385715653756e9b535d66b7532862f0530f7a3a530dd69552fe543752fd234e52f219fd52e515da52bc8da352b64cc852a8d84b52996d67529581cd528cf0845288c9f2528577355270ec6c524b30b65247c3ba52368d0152084b2c5205fd8a520551e45200f47051ed12b951e1ba9751db4f1a51d54e5151cea8ce51bb968e517c0ac9513a3aeb5117b41550d632f750d022c950b9f53e5073a0255047ee3f5047ce8950429db5503e3f22503566cf502eaa455028bc575013ea855008758d4ffb3acc4fbba7894f961a4d4f5a6fd74f47ef4c4f23cdd5
  | 7, 18 => 0x58fc5c9c58d6963f58b5a95e58adaaa058acce9758a0143c589f735a5896b7bc5874c9ef58612ef1580cf4005806ffc057f84be757f2be0f57efa47657e16b4457db40a857d412c657c41e7d5789f01b578258d0574a3c075718f8f7571799295710d06857106ce856f51c3656f3747f56d73f1f56abf8c156957bc45679d043566287ea565e118d56590b95563a36375618d38c55fdc57d55e7a0d655e3586255d9162255cb81cb55ca845455b28f385583620955825803557f665755784b9c557784d655733494556115e655440dc2553eb09b5529dc49551ac638550f9dbf55096b6b55073dee55055c33550243ad54eadee754cd266354acc0f054a19877
  | 7, 19 => 0x5e0ae56f5e0044cb5dee6b6b5dd275755dc59eaf5d9f04085d995c535d4631575d08d8905d017f515cb8336e5cb2738c5c90af7e5c8c99095c8704475c7c04cf5c46243c5c4617e25c44aa665c431f5e5c2c90b25c0880fd5be7e2d45be046585bdb091e5b99d9e55b791fcb5b6d297d5b3f064e5b3580d65b26af105b212d615b1b4a615aef23a75aedd26d5ae16f5c5ac9bce35abd5ff15a9fbe915a96d7c95a910ab55a762c4a5a757c235a746bef5a69bac65a656b815a64b4d15a5f46385a24f22f5a1effc55a06035559e4d22059cd3ac959cb464e59c808ea59bf3e1359adaf26599d706c599470e7595bb8d4594d48655939c4b3593222475914c835
  | 7, 20 => 0x61cc189c61b6381c61b0ce8d61ac1b626184e4f56173e3f2616dfee36161546261597ca7614251e6610ca97860e5b79460d6c19560d24f0f60ce7e49609ba71060916599608a602b6088d7de608375a0606da59b606b7518605ea918605c2bfe603fd012603482b56013f45560078b9c6006ceba5ffed7895ff8b2ac5ff7d54a5fe54eea5fe0e3785fd0ec5a5fcd3a315fc3552a5faaa4325fa760c55fa1c3e15f8b3a0f5f83829a5f71edf25f66e6445f6459b65f4a5e6d5f3dfddc5f39deca5f3975ba5f16df6a5f165cf25f0fe0325ee0352e5edefe145ed1d7c75ecff8945ec6a52c5ebea3bf5ebaaa545eb355125e88f3ec5e4e7aea5e1f89135e1b83ba
  | 7, 21 => 0x66c315d266c18c796684cbfb667cc29c6678e4496673126166704cbc66606e58665bf8d06658320f6653a3d966531f0b664bccff6640f86d6635611e6625159d662141df6602e2d765f7ba5e65c078d865af630c658d85756564da55655c4e5a6555e603655258d66539ae46652a93a9650c780064ef0a7e64b2cedd643aa1216438425e6430b85d63e43a6763dc693963aa72a863a97e40639d7a81639a5bfb6397fc726382fcd0637bd03b6376351f6369b18d63609ad2634e7c64633cbe4b6305ed4162e9c1c962d575d962bc2e5c62b7af9162adb27b628c736e62884bf96241b5f7623567bb622d0e0962264d1e622425c66221699061eea8e661d9161e
  | 7, 22 => 0x6ad963c86ac0678d6ac0491a6aaf498a6aab1d2a6a82762c6a80edbd6a7bb2e16a48b7fe6a161b426a0ced6c69da458569cae70769c1909169be6e3d69bc6b2669a04c35699d81266991695b69904ec9698ddb246986998d697c5b60697493476966de1369506ea26944a172693e0e7b693978f96930df5d692befcd691e0169690ef28568ff83c268ef1c5f68ec45e968e6746468e5b1bd68e057d568ddca6368c3f13e68badc8d68a3fc9b689777d868832f49686feb9a683c236c68377a746802e48c67f8c41b67c3a34567bd3c87679b211f6793ee466793dcd0677c5e46677670876773c1ad676e541967390eda6722ad00670425a96700530566dcb789
  | 7, 23 => 0x6fc2e55f6fac034d6f93c2616f81dd546f7e8f436f7dddb36f7c69036f6d0f5f6f508a4a6f43ea976f34fbca6f1f7e7a6f035f6f6edf7c9c6e9fdaee6e6dbd796e6656486e573b846e3d1e5c6e2c414c6e22d0096e0cd92a6e0c2cba6e09f0ed6e07b1dc6e04cb746de2735a6dd70a656dc5812b6dbdca856db48a826da936f06da3d86c6d89a1566d7fe69e6d7663b46d5f47046d4f0de56cfba4ef6cd1684b6ccc2be56cb4bf456cb455396ca7da4f6ca0349f6c7367036c6b07056c544dc86c24c4ee6c0ecbaf6bee9c076beb50a26bcc8d236bb38dc86ba70ca76b7905a66b78b4ba6b5844706b3a5b5e6b18645f6aefe1a56aed43bc6aea83286ad97ffd
  | 7, 24 => 0x73e7ee5673dc775a73c4e75773b7125c73b59d93739f2b39738b1b1673722950736e148d736c3eab7367d9167357c994734c9f7673372e187310265e72fc7b9c72df4d3a72d87a3472d86db472d68a2072b32e9c72ab5f4f72a64171729b2e077274b948726be43a722f6230722b99a17224cbf971fe46de71ece1b871ebea7c71cce63971b0c72e7199924471976acb7189229c71853a97717d774a7168899b71686d2e714e40227114f9d671113c9770f3945670f1e4c370e9e96e70e8ab9670e551cc70cd5ae470bcf98770ac39d17084376f707dcbb8707db2cc704d38c870397887702759d970261a7b6fef05cc6fec830e6fd9346f6fd5c76f6fc727d9
  | 7, 25 => 0x78fb876978dfefdd78db4aa878d90a2878d8d13c78c8bc00788c2ff5785ddb12784a37a478101b43780e15a1780b1c52780206cc77ecd18a77c708b577c666a777a41140777fb7e9777ab6b9776e799377562ee5771e700576fe0e0e76efe9c576e48b8376d0c1e376a6eed276883f0f767a2845767a08517677772d766edfd8766a83c4765f42f5761777c47612f56075f5621175e8794b75d3bace75c50ae4757cf46475619d9a753c1a057527fdbd751e3e4b75171e5574f44fdf74e4177e74d9cfda74d6685b74ce106174cc570674aef2837467e1ec74653a047455c33e7440dbf174391d8f743129e8741f249474197fa6740bdf8c73ff5c9c73f750a3
  | 7, 26 => 0x7e9e811e7e5accbf7e4c27237e151cff7debd82b7debcb257de629e77de5e2f37dd684707daf3cfa7d9e80da7d7c6e9c7d5ada337d4a419d7d0f974d7d00d2c87cf70da37ccc37567cbd2ffa7ca098227ca027e27c85f1297c5fd8d37c3f68397c2e85b57c2395e47c1ebfe47bde17317bd8a2127bc28ab37bac4d1a7b8055d47b7c8fb07b594b057b16567f7b103aa87afcd7057afac6a87acc2fde7ac3e1087a9eb29b7a8f954a7a8d2c777a578be17a45e6c37a372d217a183b9c79ff987879f15f8f79e542cb79e334b279d5350479b25cf8799b0f3d797b37ee7976ef1679717365795921fc79402663792ecc977928a430791d7bb779125abc790b873d
  | 7, 27 => 0x83324e8f83079e2782e3654682dd11be82c9e5be82b0af5c8296f98e828b485b828ac9e382553602824705c4823fe56f823c15fd8236f38f81f9b0d781b1e9f881975c2381957b358167be3481573a69814c09da8147aab08140f53c813e6f728130b7408128f3f3812181df810ceb77810ac0a180f9bccb80de33ee80d3e75480b18522809d3ff5808a579e8086b7e68081de638077f719806943d1805199b480458e7c8032d812803070bd800156d07ffd68267fca39d47fa22deb7f8349fe7f7cb5047f6c93bd7f68fc7a7f5769d47f4a638f7f46c4c27f348d087f295a5c7f29300d7f1dbf9e7efbe1d87eeda02d7ede64a67ec9c7b37eb814087e9f37be
  | 7, 28 => 0x882c96a28820d24187feb64487f2185f87d4a50f87cfd3d487b698fb87a85dfc87957091879112a487888bea876c51a887693cd5874f8de9874b35dd873c288b87276c6e86fd050c86cdb6b7868e67f08675f627866c70af865fd91e865f7def864345b386412037862c1b4b85cf5b4385ca9cb485bf743b85b2a22d85b1d8b385a3bc0f85a1f14d85721f6a85646c2b85546476854f78ba85437c8084f3169584f2d5e084eb872d84db259e84c9baf484b77d6d84b1beab8490d644848b98f38453f5e784135e9583facee083f73f8a83f6625883cbd3c083caa13d83b377ea83b31a7d8394a9d4836cfbc98369a809834bdbd48346395b834096fd833c7e94
  | 7, 29 => 0x8c0b557c8c040a918be58ad68bd6858c8bac2b128ba664528ba102998ba0f5dd8b90331e8b8ad6f08b3ffa088b3b80918b37033a8b2f2b7f8b226ac38b05a18c8ac1d3288aa2abe88a9de2f18a7a9db88a7098338a3b11f38a22a43e8a224c288a1656d28a11cf1789e9d6fb89dea0d689dd480289dcda8889d7460b89cb82e589c7447a89c6ccf389c21aea89bf680789a51b118997b887896975d6896408b2895d1ba78956cdf18952d7948951f32e894e9e1a893198eb89284873891c294589148cd388f1ad7288ddb23a88d6051288c3bb4f88c355e788b87acb88b703e6888e78d4888486d1887b09918864a7b78856635b883d2e4d8838fbc3883893c9
  | 7, 30 => 0x9063d3a49061903f9019827d90130928900e35ef8ff96af68ff3586c8fedd4588fb9a4b28fb464b68facd3798fa4fb548f8b65ae8f7b5de48f6f7fe28f6a7ab58f6301f08f58e8148f53b3b78f533e868f4ddcde8f4be6f88f2f8aec8f2d48e08f0731238ef1cae28eef5d038ed3aa658ed298248ec7b0ec8ec351418ea204f78e6302838e5c42998e4b49138e3915568e2e82d68e26e5f78e032ec18db72a9c8da5d4788d9ceb668d9225708d915f9c8d8d45648d8425078d7869e68d4cb4338d3e72748d31a8198d11a7158d0a84aa8cfb942e8ccad26d8cbb13f68c86683b8c839dfd8c7cbb378c7b7f7b8c5fd6378c4dad228c39f18b8c2a30e88c1f086f
  | 7, 31 => 0x950631c194ea47a994e8795694d828fb94c484a094bfb2a994bc7e70949a1183949410e39492ddb294818a609475b1e394726a869466b5f39430bc9b941f7fc4941f261e93f8852093d56e6b93d10f4893cfe37993bfa21293a6db73938b73e29380534b93593a8c93539955934ff48a934f2dc4934451679340ec7093384e8a9334660a9330767c9325a68a92fb6e8992dc81ee92b68468929d2dac927712139249b326923619c0922628d2921708f992063f1191ffdd0791f26bdb91f0135a91d7069f91d39d7891b813ea91b41eab91b18ab19180cfe5917a50eb91710276911b2d6990ec00ed90ceedea90943691908e3f9c9076eb639073d5f2906c0573
  | 7, 32 => 0x995d02aa995421089950b968995097ba9944d26b993a58619937be1a9914f27f990ffb6b990e95b298f5fe4c98c6cc959889b7f1986e80b7984dd538984429e79843ad9a9832fbc7982c533e980f33cf97d1cea7979e95799781008d9773f442976c8913974a5a399747c87497369858971329b996fce5c696d72ef996d0132196ae3f2d967edfc8967c8c2e9679336096732c7b965c9589964d688c964c72dd9643a52e9631868096305e1096243b3a9619386495feb81b95eedff595dd264195d797f495cf62b695cc8b0495c7433b95c3b19895b0bda2957a44279575de8b956b848a9556175c95522fc3954d6df6954c1bfa954a07bc9527d4eb95225003
  | 7, 33 => 0x9d1ecbc39d14bd429cf5ef209cee05e09ce503cd9ce4fca09cd5fbe69ca6bdbc9ca61f269c8a9eb19c85c6c99c69df519c3dd2539c3461a49c31e4e49c28d49c9c1719c19c14133a9c13384c9c0945a09c029e899bea9eb89bd8f2ff9bd7494f9bd4a9df9bca36619bc5abf79ba8ca2e9b9c0f759b9703f59b837b049b7828919b65def89b53b7ad9b4c72869b2dce579b2d1b189b2a611f9b0f88e99b0132a19af3a5179aeb76b19ad1805c9ad127379ac02de29abae1599a91b62d9a9074229a759f419a67f3379a5e5fd59a56ee569a4707359a31aaa69a1dcd2a9a1dc3629a05b94e9a030f4099f1845d99e6df9499ba47d09976ff8e9972845b996dd3cc
  | 7, 34 => 0xa12c51eaa12496a4a1146739a1120b5ca104f34fa0eca533a0e18795a0cfbfc5a0c3716fa0b62e74a0b0d0eba0a58af5a09e3af8a093d74aa0855b69a06bbb55a06a0ba9a05bb1f0a03a73baa037fffea0230024a01eb416a0195ee5a006866a9fab95ca9fa3366c9f9effc39f9d3cf39f8a2bb69f8844ec9f7f2c7f9f79eb649f56ae149f47e0f69f2debc79f2bfd249f1dec7a9ecf60d39eb2adcc9ea09f1f9e8fb9389e7b41be9e7167139e6f30de9e5cb9a39e5702349e56811f9e454e899e33d4ec9e1a9bc19e05ebda9dfb72369ded5ece9deb9d439dd249f19dcf7e389da9a9399da52f9b9d8462029d70dda59d5e72479d3f16bb9d3e8f329d3df807
  | 7, 35 => 0xa715035ca70aed3fa7070867a6ea9da8a6bea662a6bc5e71a6b0199ca697cd48a6964205a6365dcfa61f1203a61d60eda5f97e97a5f1ecc4a59a5c9ea58febe1a57de989a57dc04fa54b1580a54714f0a52cb950a50155e6a4fda607a4fc923aa4f94880a4f18a74a4d4300ea4d35194a4c25faea4b1ae6aa4a067c7a497a2f7a42a62aea414243fa3f77b9ca3b4a789a3a86329a39c9fa5a38e7a68a375a935a3731f65a36b1ebba33be304a333f748a3267a2ca28a69a4a26fa34ca26b8c33a26ac316a2669696a22b0974a21667e8a214873fa20c5869a1e53f60a1dd1a12a1d8129ea1cbe675a1c22db6a1b636a0a19ac5dda1607947a14a8c27a13bd84b
  | 7, 36 => 0xacfdeca1acf6fa26acebc603acd6670dac8550d0ac64da7bac203c81ac08d977ac0816faac08012babf9e0bdabd61055abb8bae8ab94a992ab8d1fcfab65e7feab4af440ab08f5d1aadb85f3aab955c8aaaa4cddaa82d705aa800584aa6baa8baa61b361aa452991a9c2e99ca9925c3da9851227a9801ee4a9536d8da930a090a92fbf4ba922bafea8d0e661a8b760d2a8866956a8757e8da86f31f2a862bd1da85b9c23a84a90f6a84315e6a82ed5cca82101fba7e3b322a7dc468ba7db6d6fa7d19474a7cdcf4da78974f5a778c454a7752a14a76cd643a76b4f4da7658412a76199bca75d781ea75d1072a743d37ca73369e3a72e4336a721479da7153f15
  | 7, 37 => 0xb151f1d4b1406cdcb121f9ccb10ed706b0e8eb41b0e12fb9b0e041dbb0df65c9b0dcdba1b0c810ccb0a4fd2eb09a7092b08e6291b086c2b3b07b4d3bb052e304b03e9455b03e1077b03b1c5fb0316723b01b90f4b00c731fafe6852fafd5efccafd59b76afca72fdafbbda67afa392a4af957413af8b5905af7e5c2daf6a54ceaf63e32daf614502af552038af44da2daf2bc6ccaf25680daf2514f9aee08379aed25b4aaebd30bfaeacd1bbae8390e2ae7c8ff5ae7a07f8ae61e737ae49084eae45eeb5ae43e66cae40f7faadf95653adf473f8addc392fadcd7a96adbb5be8adb23f2dadb0dd5dada685f3ad8298d1ad6de368ad3be70cad0ca4b8ad09eef0
  | 7, 38 => 0xb63e8ff7b6358400b62871f1b60754e6b5ff4747b5e1844eb5d9db1ab5d6d36bb5ca4c10b5c668b8b5ba85f3b5aa3aa8b5a97b27b5902909b57154edb554a760b54a1540b545ff79b53b688ab4f8b10bb4cd2c46b4b27f72b49043bcb4822283b47e588cb46b6fb3b448d8a7b4265a72b4122ae2b401a675b3fa7eaeb3fa45c0b3d5df57b3ce53b4b3a27437b3842a74b35f22cfb34d471eb34b0235b3162dc0b314d856b313de72b3129c5ab309b317b2ed23ebb2c1d4feb2a50143b28cc84eb275c1e6b274a0a9b26a3914b26a02deb265860cb2246d74b1df46c2b1d723d4b1be2af7b1b80fbab18896bbb1838f47b177d426b176d427b165918ab15d99f1
  | 7, 39 => 0xbae981f9bae2b179badb5254babaebcfbaac00b6ba73ea1aba6ddb7aba5115b5ba47a138ba35e8acb9f8d31ab9f8020cb9f6f76eb9cdd598b9ca7d3ab9c6a8d1b9baf3f4b985498cb9720104b96455b7b962521db95bf854b954389eb94ea2e4b93a9098b9238bb6b91f90c3b91637dcb8fa157bb8cf998fb8cc0d4fb8bf1ce9b89bc33ab8997bc3b88ec8b7b8896dd1b87d87beb87a7005b8388016b8203568b802dc33b8003a7eb7fafb32b7da88b1b7d3b0e4b7bc432ab7901f62b7794bf6b7654bacb749d50ab7491c53b7401fceb73c8f19b72f4b60b72bfc32b725744ab703982db6e2d1dcb6e02c80b6b24b4fb6af85aab66db2f5b657f013b650d6b6
  | 7, 40 => 0xbf9201d8bf8fc338bf8928b0bf851e63bf7262babf653cc4bf52f044bf36d5aebf1f539ebf1a8222bf1361a9bf12365abed1f422becdb28fbea0c900be9f0fa5be76a2b3be6b7a3abe4929dbbe440462be1d3d89be19d08dbe14a030bdec6969bdbed188bdb59ca2bd9d51f4bd96a6fabd63b217bd5c6ceabd569d44bd3d2eeabd2dda18bd2b8fb4bd16353ebcf80b4bbcd904bbbcb390d0bcb0d49abc8cd216bc885194bc57fc22bc4e049dbc3b9256bc23a6a9bc1d1430bc0e880fbbf2c6b6bbecc5edbbe9f6dabbe6e79bbbcd479fbbb4f983bba3605bbb82aa29bb6bf353bb6714abbb49c479bb37a523bb35131dbb2c7caabb2415dcbb151e4fbb067030
  | 7, 41 => 0xc57fd30dc55adcc7c53eb494c532c1fdc4f17c22c4ebc643c4e571b1c4c331fbc4828b8bc46e9559c43bc065c406c3f6c405f0aac3e5b604c3d630ddc3b875f4c3b8384fc3b3d5e0c3b29ae3c3ad4d7bc39b87c4c38bd864c3827a75c368bb42c342c211c31c48dac319e2a8c3101f35c2f492eec2c63dc8c26e9b1ec22b236ac1fec366c1e28e7dc1b1df49c18fbe0fc18ac36bc16eae9ec162dc3bc1438dfbc1413232c13b6663c124aa0ac110bd6ec10c93d2c10593c9c0e46e0dc0df4715c0c3705dc095a6c8c08bbe84c08a7c9fc070cfe0c062bd7dc04a8d0ec0324461c02871dec0178e5dc0172bc1c00c792cbff35f0ebfc70d9dbfc6f6c6bfb0bb14
  | 7, 42 => 0xca5b00bfca546425ca1edfc3ca06b25cca011952c9fd730bc9f8ee7ac9e8e892c9c45eccc9b22508c9791836c96b6926c93615f1c92a3b87c928a34fc9184316c8f98b0cc8e7f68ac8da031cc8b2c17ac899da57c8897092c87d6749c87c4895c872647fc86aea85c860298ac85246a6c81824b5c8144c74c8084020c7e4a5b2c7b58e37c78b8079c775e74ec75c52b8c75ad77fc758fffbc75463afc746e14dc72a8082c7049024c6da6003c6d9a3e1c6d90c65c6d3fd0bc6ca0f67c6af14d6c6a4af7cc69e7be3c686c8f2c673f56fc661e568c65854a2c64c00a3c64be26fc62abf24c614d73bc5f87b2fc5d82793c5af28e6c59584b0c58dfe2bc5825014
  | 7, 43 => 0xcf5274cdcef74cf6cea83e58ce846d20ce6b0b63ce56e7adce43ae61ce317d5ace0e116ece07748ecdf859f1cdefb0f9cde9f7c0cddbad98cdd100f8cdc18071cd996f46cd6d5593cd52d7cdcd4ae39fcd4223a3cd4018c1cd4016e2cd330f57cd2585cccd083060ccffafb3ccfdcb2eccd70c5dccc52a17ccbf29a0cc930831cc7a28d9cc5e9a47cc5b0663cc5ae4b1cc4e89a5cc42fc48cc32d0cfcc32a41fcc2a050dcc1d501fcc0378cbcbd0e45ccb9f4704cb9f0c58cb82d94acb7d8f0bcb7d4e04cb7c3922cb78ebb5cb6e3367cb69ce5ecb5012d4cb3ae2cbcb113012cb0d1dd6cb0b828dcafc3a61cae7dc61cac188fccaa503a0ca9ce0aaca809efa
  | 7, 44 => 0xd3f33c5bd3eac63ed3d3e2c2d3cbe778d3c51035d3c3865cd3bc9f88d3a8e0f7d39eec29d388e184d37f5ec2d36a3b59d35e178cd35d4250d3571d07d342b7c3d338bdb8d328d626d31e59f0d3133664d305e4a5d2f50777d2f274dfd2d200f6d2a6e32cd2975b97d28c47b6d281ea23d2467e2cd24558f5d2451f34d242598fd21d77dcd21a4e1cd207a687d1f4f67fd1f34e4ad1d4b423d1967357d16d4da8d16ca0bed14beaced130e37ad11415f4d110c9c8d10ff778d0d31777d0c81c38d0b92cb0d081d75cd06fa9abd063bfc6d0412371d03c2c0cd033d5bbd008a737d00843b7cff609b7cfed907acfb83305cfb828aecfaa60cccf73c5f6cf5db29b
  | 7, 45 => 0xd80e30dcd80d56e6d7db0a89d7d6d4e3d7ad4458d7ab8a96d7859a9bd7806269d77f99d2d7781e3dd75e8d0fd750f878d73d32fed734ab98d71e836ad719f753d7154d41d71460e3d7076ef5d6e7a459d6e2b88bd6d828a2d69eb6ddd698d3ddd6951e9fd6827ea1d656c907d61a4d78d5fe0fffd5e6dcbdd5e22a4fd5b41e40d57fac65d57be9eed5791cf1d55ef992d55aa58fd558a97bd5443201d5340983d5220327d51f7162d510f6f0d5080b7bd4fd8888d4f171c4d4f0f799d4e7b833d4e60e6fd4dfb9a3d4b264a8d4a7688bd48ce960d47d3279d475a5e5d466f399d45ce9b0d44f5a7ad441c802d43a869fd41890d1d4144138d40806fed3fcff7d
  | 7, 46 => 0xdcc5e0e2dcc2d6ebdcbab869dcab9081dca985b1dc9f67b7dc990143dc8da6cedc79da45dc771e0fdc604a5adc564442dc46d9ccdc20ac21dc15be7adbff3966dbc0f0fcdbb0404fdba0175fdb7ce4e3db73afb5db61de09db43c94ddb27b5cbdb24685edb17f248db11c9c5dae3d806dacbece6dabcacbbdab1896fda7c2b47da7ab10fda6a175ada61dd2cda5d6fb7da5196cada50817dda4f6143da38631bda011e1ad9fa4268d9e0ee8ed9dbfdc0d9acecf1d99e0f2ad9978dfed99606dfd98f9349d984ba31d95bb36bd95b6233d9487087d94804e8d93d87e6d914583ed9027bc7d8fec991d8ed43cdd8c624d8d8c3bfbfd8b7b395d83e9696d80e38fa
  | 7, 47 => 0xe27552aee2737ef2e26d9beee25821fce24c29f7e2314fc8e220fcb9e1f74cd8e1f35799e1d7e8aee1c39079e1c1c407e1bd0f07e17cf3aae1560784e12ddecce0c595e2e0bbb95be081fa10e065da1ae04d6edde02d5405dffb16f0dfcfdd27dfc07311dfb96348dfb1d947dfa83d6ddf99d6a4df990e6edf92eca5df85cadedf739b43df6ad04adf4f26fbdf4ab4fcdf382235df2e95f1df26c378dee4c313de9da6ebde9b1a5dde8a8201de786353de73d4fbde53bb01de50ece8de4d1d99de49630fde41b497de29c0e1de165839ddb73e3bdd9bd171dd82ff5fdd6aec7fdd61b642dd5c2e0fdd3b4b0add076004dd06e3d7dcf66048dceb956adccf3521
  | 7, 48 => 0xe85a7ff3e843adcfe818f2fae8148b0ae7deeac6e7d59b1de7baf5ffe76c92fde74840b9e738f1a8e7311744e72b167be7289307e7253829e71705cde6ed781be6e91886e6cd35a2e6c57e21e6babf96e6b6f618e67fed19e6711f6ae662da01e645392be6047c7ee6029dcae5fd94e7e5f2c308e5e1b3ece5c34f03e59d9ce0e59d96b3e542f83be5159907e5116fb3e507ba77e4a90531e4a63fcce48f5f95e46f7636e457f5b0e42ad462e41a242ee414a759e3b83e5ce3a0bcb6e38f2d78e37f5dabe3764d97e3518b52e3412cc1e31177c2e3106e12e30df211e2fd77ace2f07cd8e2d452cfe2d1c9bae2ba2073e2b96760e2a82170e29557f5e283c095
  | 7, 49 => 0xed07d29eecfead04ecf958ccecf6989eece2a26cecc5cb2aeca2cb5dec99ef6dec9042d2ec87d0bfec6e369fec6672b6ec64835cec41d777ec20b13cec1d97a3ec15bfe8ec027d90ebe840e4ebb2e6e3ebaed3bfeb9e1ad9eb9e1840eb9651bfeb938e81eb8f5511eb80d15beb7e1f2aeb7c0bb4eb584f55eb479942eb458c56eb406b8fead8cca8ead47602ead3674beac36ef1ea8706daea698b8eea6043fdea5d0618ea51b237ea181b8be9f1eafae9e08265e9d791d3e988d2c6e9840b59e97494e8e95e0499e94bd022e93d90ece935373ae93213fee9060583e8ed086ce8dba282e8dae9bee8d441cde8bf8377e8adb9a5e8a202a5e89b9af7e881f5cb
  | 7, 50 => 0xf1784439f16b38adf165d328f1612f51f15919fff136cbbdf12bd3c4f1232c5af1167821f100029ef0e4d49bf0d31038f0c49457f0be3d76f0b437f1f0a4ef4bf09b91cef09a5191f088e90ff083cb7ef07657baf07522b8f071128bf0640af3f05897d3f04f03a7f041e202f02d76b9f0296f4df01156c3efaeb364ef95be8def82c92eef66b6a7ef3bb4dcef335fc1ef2c4c96ef015542eeeb9e09eeb3c792ee91d2c2ee894606ee848777ee80ce0bee60f2f9ee36c9a5ee33f0d4ee28865dee12c54dee04b134edf00c4cedc1f2daed7dc820ed7b3b92ed6973f8ed678808ed62bae4ed57df0ded41d782ed2d3eceed26731fed19c6f9ed115675ed105b43
  | 7, 51 => 0xf65218f3f651af0df64018c6f635a2a4f62cdb18f60c94a5f6076e1cf5e05daef5b4f1e4f5ae1a73f599514df58012f0f54f98ecf5471d38f53f700bf5373f08f528dac4f517e2e5f4ee3618f4d2a7daf4c930adf4c2a98af4b303e2f4a423e9f4a1f9dcf48e01d5f4867d50f4782ca3f469dc77f4349880f4081177f4065738f4037259f3ee0630f3e6b4a2f3caa704f3ae568df3a8a818f3a1f4fef396896af3733036f37209e4f36f07c6f367d1f7f36766d2f34cf26cf3498f0ef33e5e7bf2e960fcf2d5ebe0f2a89e3df288586bf280ddebf25261f5f251d529f23004eef227a074f21bf636f21939acf2155286f20fcb3bf205c88bf1a4b920f195bf85
  | 7, 52 => 0xfb2e4632fb25c08afb10d8c8faea6e76fad792e2facfb439fac76b08fac169d6fab35057fab0dfb1faac740bfa9e9b60fa56b6befa4e962dfa4dc5dbfa338982fa25ad8bfa10e2d2fa0187f4f9f0e2f7f9e090e5f9da4dd5f9c44b15f99239d7f98fd556f98dd786f97762a1f9611aa0f9554771f9552142f92dd199f91c22e6f8e9349bf8d9e37ef8988515f8866667f874971ff855aad0f84eb846f848f742f821a1bdf81aa65df80adb2cf7f28f48f7d9adb1f7c8bf38f7c46fa3f7c43d1bf7a4bd00f79cbb55f7813a1af7717167f768559bf75ba0adf75b3d8ef7568747f75095bbf73896def6fb34a4f6f4ac3ff6d56233f6a9cb55f68e4a3df663a79e
  | 7, 53 => 0xffe5f8deffe565dbffc10572ffbe385cffbd788dffb3f673ffaa18f5ff945926ff7f6c7fff46578cff213a97fee6a5c8fedd3cb7fed227d0feb66fecfea4321afe971ab2fe935de6fe90b031fe8c40d3fe83d4c0fe7e7e7afe770e46fe740ce3fe69f639fe52e151fe474f89fdf0164bfded189ffdeaed64fdaefc54fd9d02e8fd90ee05fd8c0391fd87d69ffd73f514fd676c26fd4bdda6fd3ce5b2fd03f230fcc3aa8ffcb34f47fcaa14ddfc8bca0cfc7d7b9efc3bbf7bfc327fb3fc2c86cefc20dd5afc02cecffbc1bc8dfba57992fb9c1d90fb6f852efb62f4eefb5a568bfb43e5fa
  | 8, 0 => 0x147387c8144456111439cce413ec0a3313cb5eb4133606d912d88d1712a036a6128177ed126f593f126ac74e122bc8a911c9fc5911b6e00f116093e11106cdc710eee49c10af5719109989db108a8de8106602d20f970d4b0ecd7e060eccb7400eb2ba8a0e9187990db3a33c0d4c5b2b0d359d660d31a8270d2e3d660c5bdf350c11c00d0c041eab0bedd9ed0b8bbf6b0b15b6280ad13d330a9f6c030a6ce67f09c8d28f0907828d08cb2a350801277907f908f707f0d02407a3890607852a5a0769545207540f0806940e5505c078cc0544cdf604d4576d04be9b5d0499b2c10402104d03e5727602e9db24020fff7e01c0cf2f0132a60a009cec3f002f4827
  | 8, 1 => 0x288a2e3427a4a97827928aca278193422563fe1924ba3ed6249d63ef2492319723d4986c23937e852358f6eb22f2b39022e30d8e2238b79e2232fccd21d460ea21b4474221a9023c2136416c2085ba6f204508b51f96edc61f505e561f28e87e1eb180c41da0f8bb1d43fbd41d42c60e1d22f2e51cc1ea541c91f0b51c8d2d2f1c1160c61c02e4e51b96e8611b54b30e1b36540e1a52295d1a51558f1a3039c419edd2a919c2d80519b15e6819959b0d196926bf194eea6e194d07b41917953718ed5c0818bc18ae18b98c20189246be17c02815178028051773f9151742223f1741648717237154167ebc1d167506e1159b56a614f312d414c25be7147be17a
  | 8, 2 => 0x3f643da43eb72f933d9f9c853d9cd9ed3d41059b3d0bb5b13d084ce73ce7d84a3cc117773c8ae61d3c5cd0913c05e1c63b9517d93b8c25f93b6b92a33a9cdd1a391430763889bf723860df7e382614fb380b1a5e37fc88ca37a1d1e4376a4f6935db239335a833393544324d34dfdb9934d1c21a33c0c90033833edf3354954533513a6032db8bcc32c96d1e32c6a5cf3265f7993263f9b831b30d7c315f0dca307f0a6530797d6f3069bd2d2ff1212a2f21b87a2f1583e82ea7d59d2dbb214e2d5cd03e2cf45da32c8c60822c33b3742bf8d6b72b7a0cc62b5379482b384c952ad2a9b42a9cb8fe2a5066c52a339e292990644b292e66d9292c0d9728a5bcb4
  | 8, 3 => 0x5123e0195111b38450c1bb7d50ba5f8b50a840dd509f8ca3509cfade5046c4424fed6a864fc5f4ae4f85907a4f4e6d214f1c75a54f01e97c4ed13bb34e14e5134def43ed4dcff4e94d476b1d4d2e4be94cae6cf64c8d80f44c50a0f34be20cd84b8b4c2a4b0d46544a93910d4a0c99e049e5240849c137dd4937a4af48bfad1f48a30f484749554c46e757da46d9577146cd9c5045d1eda145c57163455fb1d04541e848452bb7f6440fed9243fdcee443ee7c4343cfd02243cb072843a4cbbe438a0115436b49e5434d744142ed440f42de074342d860fb42a809fe419260b7417604ab414c6349412582f040f62fdf400015073ff1a89f3fd242ec3fc0243e
  | 8, 4 => 0x689750756874221a685bd80f682054d967a3692b679e3ab8679b211f67360e8c6716b47366c315d26640f86d655e0be1655be55d64bb1a6863ff7f4763e020e463d8096f63ce0236630363cc62a89ff7619f6a4561318505611f665760f5b64260c081b760965ffb604bbc7e60364b425fecffb25ebd6c475e4f53365e471a635c6c86d75bf8a09c5b7badac5b1760205ab5abb15a9a33625a4482815a18a3d959428c4e58652e3d57c4634856a65876567057c4563a3637562852a05619d07f55daf933555e780a552f3dc75514da2a54bb11625400b90d53fc1e2653e9ff7853ad13b65325690852fd234e52d41b9452b2351452652dd551a2f1b551646639
  | 8, 5 => 0x7ac3e1087ab727867a98c0657a5bb7ea7a5ac6337a51c3047a076bf279fc07f67985c0977937382478e4f5a278d7caf178ba6f2e76e1ad9c76cf8eee76abcfae7673e45e7663a7c676518918764d3db5764401fc75b7bbb075a337077596bf2d759045d87584e27374e1c74f749a204b742c1b037414985b740279ad73f742fa739f2b3973793d247357372d7278be20724ff73c71cfa26f71801e44712a2db970821968706ffaba705b213270519bba70227bd66f36b6b86ee55b736ea16f056e3ca8b56d97aec66d42739e6ce0bd3b6cb455396bf2d3266bbf6b7e6b3d020a6aeac5db6a866f276a314b076a20792e6a0e5a806999900369904ec968f8c50e
  | 8, 6 => 0x92427637923c76759150519691360aec903af60b902d5b0c8faa1b9f8f95124e8ea1b5b78e349d828e3118c78dbf9f568d29a2818cac4f718ca877188c5ba5cf8b9a7c8c8b3625d88ac1d32889941c668969c355895dd9a188f2ca4188c8f86088c3fb8588a3b6dc87a846248726336286bb2776868841c1861a5c8185b3ccb185823cea857f377784d2c175848b98f38402ce3783b31a7d836a9b7e83199136824f20f6824ebd7681a2fbbd816c4ed8814773118124f5e781127705810644fc80d29a3980b18522804dee4d80292f7580067e947fdfe9057f2d59fd7ed5e67c7e67abc27e2a903d7dd7bdf57dc3c7c37d57e2b57d2b63477b4367897af98ef1
  | 8, 7 => 0xa643b4c5a5ef21d7a5dd0329a5c5513da57263d1a54e664ba549f6c7a52b97c7a4c9dd97a45bcc45a451de4ea3dc3944a3d3d878a304b735a1ad3066a184c90da156df12a07a6a93a05927dda022680c9f9b20929f57d0349f36c9de9ee8568d9df24a1a9de491ff9ddb52d89dc6e8679cf9c3bc9c6b500d9c4dfd449c26fc249bed4a379bce994c9bca85189b87d20b9b4c7f429b237b579a8d182a9a7af97c999e3acc98fd6fd798a7fe439839f57d97b3be8397a2ad88979476b8977c745d97181da9964fc4fc960bbbd995f9626495a70165959b5dd2956af0e495546bd09542aab1948431fc9477c9879452b81d9406f9df93a06ffc93080b4c928a0576
  | 8, 8 => 0xbdb79b24bd541193bd15572dbb389c78ba7a062eba322c81ba2b822db9fc0058b9a45e1db981579cb96ac126b9653685b940c30cb93140c9b806c79fb800f691b7f96484b75d58fdb750509fb6df5327b6c9277eb6b375dab67e4a96b5f481dbb5e0fc76b5611d4db535655eb51da5ecb41a71fab3ef6d88b3a2f845b35ff266b19e29acb0fdc4c9b0bd8805b0b06ff8afe37ca7af7aafbbaf359018af0a244eae6ff2a8ae5dd3faae08364cadb8d1c0ad70b361aba98afbaba7945fab858806ab7128a0ab2b8525aabb0592aa6baa8ba9536d8da92e1f67a91c00b9a8fdcabba8dc75baa888922ba84de7dba7de7870a7787976a7420870a6bea662a64e8b36
  | 8, 9 => 0xd118e234d0bc3a17cf7791e2cf54f589cef2f817cedaf033ceb7c1d8ce904c00ce63f497ce16f6e3cddc3d11cdc8ba32cdc54d36cd52d7cdcca5cfb7cb78c448cb5da1a9cb41d630cad7f953ca965058ca94fea2ca5896e9ca1e5d15c9ad816cc972257ac92fe007c9123a57c90dcec6c88323f1c7fd48dcc77d5d96c76b3ee8c6dc9e7ac6579413c6457565c638f60bc629c73fc58557c3c5742e9cc5547d17c5164b1ec492f2f4c48f09f6c478a8efc2157f87c1ad5ec7c18ac36bc169a7a0c1522335c11b76cfc0edcc81c09467eac08ae272c088584ac060a091c026c9e4c016ba9bbfeb7902bfd6d0e9bf75efa6bf36d5aebf0f5fd6be769f18bdf4d4f6
  | 8, 10 => 0xe892c0b4e78c552be72b167be6c3db03e6a45857e6918e0be66acd38e62388c3e5f93c5de5685c65e5563db7e4ee680be45de151e4386609e3a3bb46e337d007e286305de1f09bdde1edd638e1c02f6ee0b0bd65e03fa7b4df1b03fddf0b1436de2570bcddf5fcc6ddb2f137ddae2572dda3d69adc06615adbe0235adb7c6105db4ac3addb08c38bdae1e332dabcacbbdab6ff36da067d68da025fd3d9e2caf7d99ad6ebd916e5cfd80e38fad7cf11d9d7c3a15ed7a32b09d753c3f4d6a4388cd69e5019d647465fd58f793dd5053b33d48d31c6d428db12d4034cd6d3f99519d3f12e28d3ba0645d35f5289d358ca24d2c7c583d277431ed271ba71d23eabb7
  | 8, 11 => 0xf98cef47f8437cc5f8350b36f8037aa5f7a272fef779aaaaf75ba0adf6b22f67f6b00b97f6a010b9f63e7977f4ed8e48f4da989ff4c886ecf4b6683ef4643038f45693a4f452118af42e45c1f3c7c120f36e4cfcf29bf981f24622c7f2084b3af1de1c4af1dccc71f198da04f179c596f0715766eeeb9e09eee28738eecba126eeca28f2eeb98278edacebaced6973f8ed070007ed03ec8bece124ddeccf062fecc677f9ec9f0221ec85e6b5ec663512ec4ae460ec01c0ebebe13684eb7d2b56eb6b0ca8eb5bd121eacf38b1eace13c6eac36ef1eaa4dc92ea5d0618ea36d74ae9f6ba3be9e3dfc4e9a9cac8e9877a69e98254f0e95ac8b5e9430aa7e8f3ed30
  | 8, 12 => 0xff89d50dff652815ff257e59ff123350fee73185feceb7ccfe87aae0fe09dc14fdf7bd66fd1304b1fcd4c3e5fc4e4806fc453af5fbadfa39fb8cf931fb25dc2ffb1f7172fabb6945fab21684fa359d84f9d0f0dd
  | 9, 0 => 0xfe971ab2f9554771f61649e1eab44034c708d5a6c68acfd0c0a94172b40748eeb158ad0fa4234630a0e187959437159c8ff96af68302b3d677cbd18269904ec962a89ff744efaef6448b58423d084ce73ba4536017a485a0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1c204000000043440800000000000480000531052000000c0b192606000001504882400c090a0118186499058c9403ec9800b182806000001120480800c2212011818014950105303ec21a0b2188060041544424c0c00a4a9882981800000000000700308848246060062105410c0c00c622a42981801844240e303000004281c4000000000000004000000000002f650005901403eca180b21a8060000000000018000000000001801804548530300302a22126060041514214c000000000000020000000000002
  | 1 => 0x31882824606006010d018c0c006480403181800004508520000192a020a606000001643082400000000908480000450c52090000080a00412000000031440800001a801100001095010d303000000b10a40000000d4214800000021a861000000021505200000002081c4120000141214800000010240104800001540e209000008a01c412000000204880c000000c0910180000000000080000086a184120000000400424000010a01100000002141220000000860244120000000000028000c82c64981801804340e303
  | 2 => 0x42824406000000203880000c028a649818000010500209000006000c4000042540414c0c00ca20a01181800000000000000000002022040020402038c0c000301c0918180000314122090021a8600460600001010388240064a808698180000058c0200000000702441200464c9048c0c000c82c86981800020181230300212070246060060105038c0c008c9a801181800005010d200000000b2124060032406048c0c000020009104800000000000d000000301c40000000c00388000000202801000018032412303
  | 3 => 0x609804000000000018424000010280901000c1324c0303000000301c406000014c4248240000208011018000a03812303000008600441200000d521480000c4a028018180000450022090000042980400000010541080c000010a8690000194324023030000000102204000001632480c006098003181800000180e20900000a020a406000014c41480c00000040910480081008063030000003024412000000e048800000029882904800c1424c030300000862004120000105400824006481c091818010901812303
  | 4 => 0x300868246060032402048c0c00c022a64981800002504120900000a21924060026416324c0c008602c8698180000300122000030a648246060000000414408000018a801048000035412209000008600c4120000000048400000028a86104801180540e3030030086814606000014c4048240000202409010000050508209000008a90a400000014041480000030140918180000500c52090023240824606000001504880000001aa4290180000324122030028a0b19260600000950088000000280429000000000812200
  | 5 => 0x2420400354d4048c0c0000290629048000001812200000000100c4000000105038824006c90a0918180000000021020030082824606000000000002c0000192821018001a32412303001326001c606004350c204c0c00c029a8498180002058c93030018260014606000010d0088000000004031048018943002303000000a81c400000008510080c000020203104800d905905303000000b18a4120040500018c0c000012a09100001192140e30300300828146060006940324c0c000018203100000950180e303
  | 6 => 0x100c4060053140414c0c000018260104800000000000c000004a81c4000000109420824008aa2864981801495010d30300232648046060020402048c0c00a0a80649818000040412209000000300440000000c5430824000022a4290180000410062030030284a0060600560c9414c0c004a80407181800004000e2090023240a006060043514324c0c000008209104800005010d2090000062804412000000a01880c000c82c829818010005901303000006280440000264c0018c0c000010a86100000c130012303
  | 7 => 0x3006480c6060000085018800000019203101801953244130300034a620a6060046485048c0c006c902031818000041412209001b24081c606000014121480c000029082904800003041220000000a22124060000000038400000301407181800c90080e303002120100c6060063115104c0c0080992801818000043500209000040301c60600604c9018c0c000000086084801090080e303000008000c412000014032480c000020a091000018c414023030032a64824606000000001840800c028a849818000005900209
  | 8 => 0x8201c406000008500880c0086992861818019443402303002820b1926060036485008c0c00c4a9882981800810180e3030021a8600c606000080e048c0c0086a128618180000104c020000004030146060063105204c0c000020a86104800150500e303000002081c400000080a038c0c000020a429000018532402303000006081c400000008541080c00c0192071818000005905203000000702440600264c0048c0c000020a011000000002812209001322081c6060060509008c0c008682c861818000015012203
  | 9 => 0x6a8244000026500038c0c0000208051018009910412303000008680c400006250c018c0c00000aa091048000202812303000004298240000000c530080000c4a1807181800c0058c1303001b24082460600001404148240086a180518180000050122000021aa4a186060046541324c0c00c628a8498180000500c5200000000b1024060050016324c0c000021a601000010900812303000000502440600000c9320824000000407104800952140e30300302648246060040514104c0c00ca20a071818018035485303
  | 10 => 0x2120301c6060045514038c0c000000c0510480000001051090000020804412004254c414c0c00000a8071048018d4240e303000004a80c406006250d430c0c0000208091018000041402209002326480c6060020406048c0c0000218031000001505012303001020702460600000000444080080a1280181800001040220000232428046060000041048800000010a03101801014000e303001328000c60600000c503882400002026290480000214c420300000608044000045540324c0c0000000030868000040402209
  | 11 => 0x232a29926060043140434c0c000022a03101800002140e203001b24281c606000014042482400c49826018180115058c930300132800246060063105028c0c000029282901800005050420300000628244000000114008800008c90203181800004140e200001320702460600604c9008c0c000021a09100001192040e303000006281c400006250c048c0c006c8280918180000350122000028aa019260600001140388000080a0005181800c90180e303000008681c4000030540324c0c00ca99280181800c953105303
  | 12 => 0x828044060000000314424000000082880000004300e209000000000c2000000000028424000021a03101800000080e203000000b10a406000000040442400001aa0910180000535092030000064a02406000010903880c00000002088000000450c9203000000010a200000010d43080c00000008008000000050122030000064982406000000002840c000022a071048000030406209000000000420000000c003880c000022a409018000032402203000000001c212000000001840c000000060080000000080a203
  | 13 => 0x86804406000011403880c000029286101800003000a203000006498a406000014043480c00000140710180000425012030000000182200000010941480c000022a6290180000001081090000000024206000009503880c000000086880000003250c20300000a299240600000004344240000212031018000040412200000004082440600000c502880c00001a8011018000000040103000000020220000000004304000000000208848000030006203000008081c406000010d02880c000002a09101800000500e203
  | 14 => 0x86804412000005503880c0000192801018000030412209000002080440600000c102880c0000212091018000050509203000008281c406000010c04880c0000202051018000035012203000008600c406000011510480c00002126290180000000811090000084804406000000602880c00002026490180000000c1109000004a824406000014c40480c000018a07101800004300e20300000001802120000015038824000000082084800004300a203000008600440000000000084240000282649018000040406203
  | 15 => 0x6a0044120000000314400000021a649018000045002203000002aa00406000009540080c0000180091018000030402203000008000c40600000c130080c00002128010180000350852030000000188200000009530080c000018a091018000030412203000006481c406000011532480c000010280101800003250520300000a0a18406000010d04880c0000082071018000045085203000008a982406000001503880c0000202801018000000005100000002a824406000010003880c0000000640848000035500203
  | 16 => 0x800244060000000310424000010a809000000030406203000000010a206000010d20480c0000082051018000035481203000006081c406000008110480c00002000510180000204062030000064980406000010543080c000020a0510180000414c9203000000020a206000008103880c000021a62904800000590d203000006001c412000010110480c000002c629018000032441203000000b2024060000100048800000002c20901800004540e2030000080824406000011530080c0000298849018000020402203
  | 17 => 0x80804406000010c038800000021a0710180000254412030000086004406000000020042400001800910480000215002000000082a00406000005530080c000018a011018000045081203000008a1824060000141314824000022a07100000003040220900000a4a0240600000550488000000000820818000051509203000002082440600000c0018824000028a861018000040402200000008a18a40600000d420480c000020a0910180000354412030000000092206000014520480c0000028071000000035041203
  | 18 => 0x60a18412000000000840c000018207104800000000e10300000a4a1a406000014930480c000002c8610180000404062000000086a00406000014042480c000021a09104800004040e2000000062902406000011410480c00000826010180000430122000000080902406000000031040c000000042884800001540e200000008680c41200000c120480c00002184090180000424c02030000086a12406000010910480c000021a0710480000058c120300000a498a4060000014038824000018a609048000000104100
  | 19 => 0x200206000000043040c00000008488180000000c51030000000102206000000030440c00000006008180000000c91030000000202206000000043440c00000002088180000000c9109000008000c400000010930480c000018286101800004000e200000008a98a412000010943080c0000028091048000031501209000006a024412000010520480c00000008488480000314c0209
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x541404c0904806008020440e0400f0080e0140d0300b0080a0240801c02018050080400c0200400
  | 5, 1 => 0x1802400040020041700816
  | 6, 0 => 0x14300bc2e0702d02c2c0ac2a0a42809c1c0982509023088050842007c050781d0281c06c1a06405
  | 6, 1 => 0x110430e00a1081d07441100010003f0f83d0f03b0e8390e02e024250dc270d8350d0330c8100c41d
  | 6, 2 => 0x145615424004101500514c521445013c4e1341d1301012c050181011001128491202c11c1d11845
  | 6, 3 => 0x1b06b1a8691a067198411940b1901004063188611805f1785d0a01c1705b168370d8590785800057
  | 6, 4 => 0x1f47c1ec7a1e40a004461e03c110771000a040761d4741a4731c8581c4701bc3c0ec0b1b8580706d
  | 6, 5 => 0x245d004310ac62228892203021c6f2184200409214100408420c820d8651ec582041b200381fc7e
  | 6, 6 => 0x24c921181d0dc00244901d03c0747623c410a0301bc8e1c48d00028070582307e1784822c1d0a031
  | 6, 7 => 0x2801027c00278001b058094480701d2749c0789b0c49a1e01f0ac99260970a02f258952505700470
  | 6, 8 => 0x2b8881bcad2b0280c8882ac892a8430701f040222a46e0a4a829c33014a6294a4074a31c83a288a1
  | 6, 9 => 0x2f024024bb2e8252e4b81bc6e0d8b70d8b625009228b52d01a124b32c86f2c4b0040782bc5a04001
  | 6, 10 => 0x40543187327cbf278c51bc01310a20ccc330866304c01203727430160bf0147f2f84f17c552f409
  | 6, 11 => 0x260960700d018cf0247b3381a33469330cb024ca1103c1784f000c92e8c608cc831c270146c19841
  | 6, 12 => 0x360d710c3c35836268ae228d50a0d410cd32f4a53483502435204b71d072344d020005024bc0884f
  | 6, 13 => 0x320e031c3719c9c0840d0049037c2537825040050acab37401370951ccdb36891300d916c3628409
  | 6, 14 => 0x3a02918810354e73986e0003d0403301429394580042c390a70c8e31e03202c88108e21b0b6090e1
  | 6, 15 => 0xd8ed0183724c24004541fc100c05c040ec19c820002e268eb0941d31c5b3a800160100407f35ce9
  | 6, 16 => 0x3e0390f0320b0670881d324b80cc1f2b4f73d85e3d4092acf43ccf20c8323c4a50f0953c0dd3bcee
  | 6, 17 => 0x28413f4013f06e2288136cfb3e8b8040f90009d090bd19c700707316c3d124013189400066014e7
  | 6, 18 => 0x4243e0f4f3045082542b0c1072ac7d1141f0050600492414050750440c0a4090120100040ff13cfe
  | 6, 19 => 0xc41e3540515448088bf02c220010f0c09d014232e10e004821c000434091090c0b10b02ca74281a
  | 6, 20 => 0x8830450361d05444c450f07d02cdb09c6644880015112203300081000331a40a0e1103fc7f0245d
  | 6, 21 => 0x8c30160d12ed11078e20051b468481cc934642222824460212c06d45cab098c826116454f40a4e2
  | 6, 22 => 0x31c361f441024354800b250020cd1f195191fc2218c280d8100cc7010d1e1311d0e01d1bc1013d1c
  | 6, 23 => 0x49082004ca08401450bc458401fc9848c10374412292233c281dcbf0009e36c0a4646e0242b3c921
  | 6, 24 => 0x4b40b150284b12b2fc0910c8e13058140014a83c0d4544a4220292822127498e2338e21601049409
  | 6, 25 => 0x4d935004ad4d0dc00533079324c4e70241c024db4c0893f8104bc9827810124c816c73004d94b810
  | 6, 26 => 0xc80b4e4df07874040011886f0dc88004320a0d54e0e9118010e9372d80510001004cc094271b040
  | 6, 27 => 0x4f8252693d1bc01004bf4f0931fc05348010001b120060c0304ec36264df0193a004674945101841
  | 6, 28 => 0x1b94513d4409040005433b43b16142089415001a22c012d8010792941cbf088f51b8bf0913f38809
  | 6, 29 => 0x2b4880403152806104661405207c1c4dd380285e0c54952036040b622147004ab12046051290c546
  | 6, 30 => 0x188060c0bc0c48016001018b80dc24000a622c5d09c6c0a0092814f0714e5354c52c01114010040a
  | 6, 31 => 0x286e0c08a2589154c733f537005521ec8802d513b45c02d4207c000040b2355009481024663fd16
  | 6, 32 => 0x3a4100141010957228cc0dc0907445220bf55955189090149408c2b39c6901431004fd4a4225501c
  | 6, 33 => 0x2d02257833040332685e0995d3fc303555c0c8690b07400554370a556d5a3700a2b55920558024eb
  | 6, 34 => 0xc89d0844f0689a58d621bc25161611f4980296054c691cd5f1a8db50c0037c5e004810e53219832
  | 6, 35 => 0x204900e0092acff1bc3310c8102d6639cb4024e20281c09165014e35907f120a2004362ed2507467
  | 6, 36 => 0x4c41606f5c0541056f5b8b4028220c16d5b0ff19d6b1cd6a5a410088225a0744903259c0a254d9
  | 6, 37 => 0x18cf21989b150050d4c7108810a00016000004a500171084c62f0240405a0041024c0529c322ec8a
  | 6, 38 => 0x1fc052504f088541ad2c1f40a59ce73f4095dc3c160c73fc0a5d92a5d4950245811174194cf5cd72
  | 6, 39 => 0x40880fcfe5e9040d5170056f0dcdc209003c4882f16e07c6f089690288b5e4051b07716d135e009
  | 6, 40 => 0x1d8512397d5f067154090244e2f4040c8100e43c5b4db2b4dc0157b0140529c37220400dc2e0b0d4
  | 6, 41 => 0x1000422028d25fd7e
  | 7, 0 => 0x1f801248571bc881200061c011ad8660ce94941d0e4c16140a1bd836118160d826045801580000f2
  | 7, 1 => 0x64c09000920e5923f591604920899060409004b663d8e1041d09c0a634bf630e262ce662989620e6
  | 7, 2 => 0x1bd9d025876701f41d9b60d9a6350749c0a0dd801a999660c760d970059660cfd65422571943f433
  | 7, 3 => 0x698c7000580002207492605a607492695a468ce9689a1024b61981f661a0160003c80a61d9f0299e
  | 7, 4 => 0x3c9ab6740a0998d6a9a90a87e6a009639a73f40117c0a2fc22644c80147e1bcc70a98e098006106e
  | 7, 5 => 0x6cc0066805570306c8090008a1ed8c089af6c5b0075af6b98f6b5ac024f2248221605829ce202cb6
  | 7, 6 => 0x1a4570b80a41d0999e4ac2963809611ba001b96e0396dc060a9b607809029b5668956d14608841
  | 7, 7 => 0x711c3709817044813c92075c013cf20000a3481d6b9bf6f801074bc2e0c80019b6e9bd6f06e6ecb6
  | 7, 8 => 0x41ae040056787e6a58166cbf028b6729c916180161981a8362d9c871c100e5c62d87f0e42a601c5
  | 7, 9 => 0x3c81d1bc7e6c5906440038825001257342607cb608826731a5604221b02609826678010003672d9e
  | 7, 10 => 0x695d2040066f8770e5801ed8f6c59e399a774439040b60741d41d8f7408473c22738001517c6400a
  | 7, 11 => 0x2d9070145e0a9d9000b6025d875c2a0006e758dc41c096048408800678dd754df61dd4699d363dc7
  | 7, 12 => 0x631b764ddc0799b0b0220001d3700a1b9c22142a76c7b2e180768380d43171c106782261c2200458
  | 7, 13 => 0x6c8e9781be04181764000055c3a4006c9df071631b992739bb3440a779dd67837605842fc266fd46
  | 7, 14 => 0x6041f089e86104f7887479c292ede6795e4089e3660736c4090142a0a401000050142a029e2685e1
  | 7, 15 => 0x2d84302ce97c19b00484221877bdee679ed2acf26ddec071d70a8007ace67a8580746e170f27a59d
  | 7, 16 => 0x21000041a621009041bc7d0107ccf20c0887b4016053b76d876b492015f2669a62fc7e60df100197
  | 7, 17 => 0x1608463dfa10c1d0996b2d9f77e409570c837c7e31c1041df816187018747dd9e398057d9e8659f5
  | 7, 18 => 0x49c364fd701b869605fe7f5835c927795827f0250886e0a9d60018060c050047e6dd4c750e97ecb8
  | 7, 19 => 0x13c580046f7744717dc23a4586c99b211d50d85810401161817b0392106b090e2014586786624ce2
  | 7, 20 => 0x801c77141060db202405040e904039001ff098bf09400001811fc220003863c0a01401794100758e
  | 7, 21 => 0x1a86f80da539826808361986e80400494096dc6e161e51600960dd429cb6399f675db1249ad0a586
  | 7, 22 => 0x9822681a500410601a72fe06005b97b9833f60519c096ada6811837b998005c916091681a363dc7
  | 7, 23 => 0x644263740171c1e6a8921600960c6f02810370b681d80211a65f0052201d0a9c4605f02d9b62d801
  | 7, 24 => 0x22c097f5a6000260acad61cb61ecbc6e4e20a458814b6204007320a634df34400212098200069058
  | 7, 25 => 0x3c9c2738392109202443200540020f605fe0142683867160df63e0d831c063d835718e82ce902810
  | 7, 26 => 0x6981d49c017f8b66140a2da1179587001c22d92760cb86e9847999b07427211c28418f6c80521009
  | 7, 27 => 0x7081d0282539996708e961c6a0280a7e5850058721800371f17f8394dcf22558f0a801160840140a
  | 7, 28 => 0x4107075b7160056c86a3a5d9005ee60da7024fd6c8dc0c4390420a8500984d8f162083c8221be12
  | 7, 29 => 0x742301858708bf0e4856001d858002d8582d8e6344050a806796151483937c0063c39649e50018b
  | 7, 30 => 0x2da11026030a0542595c6a458041ae8699d4ad8f8641038892860363a58f1ec0124a173c867854e9
  | 7, 31 => 0x90e9658b6001a6004061ed250acb6610220799b028ec028586040078c0a015cf6346b86c7e60d07
  | 7, 32 => 0x195075987d8107f983074b604183708f260c580c1cc63def1500a6b58f0a5f56980b6c9962480a
  | 7, 33 => 0x7587758222d87e6359860c380e61f41c3950ce90298d1ba1e07401874b60401a161af0247f8701d
  | 7, 34 => 0x7b80a606227098363467014fd60ca760c0a015e6004f21f85807ce602600886207c4f278c2a0746a
  | 7, 35 => 0x1f8bf8440a6f0ba3987e249810405f249b2015c237cfd891a50040a88c690280a005877f1072fc6c
  | 7, 36 => 0x6d90861c1d161be7f000794740e4fd1a81d66db960c000041d0a5de121871b8ad1a9a170a0100187
  | 7, 37 => 0x2d8f20022669c106d82217805000330199e0d810200060000501a256819e661806a839029d516001
  | 7, 38 => 0x2487b639c524809160016a442478390880107409075a70288463406028e989c5861da661c816098f
  | 7, 39 => 0x6341d07c001f9cb87e2a0d9081600108a29738854956d0cc926599d8a009004e90187b0745719822
  | 7, 40 => 0x66ce6220bf0001d0c9d9210bb0982f19858228fd87c7e028056386f2fc000158f160b60a8e937c1d
  | 7, 41 => 0x9810605ba16cf27081e6b86a0881d041af0747e1ed96895e68386e0192502800660b60162b25925
  | 7, 42 => 0x1ec581fdf229c22249de074f237c0074c1c898cc6e8090060e795b967426720bc1ec247758d029a5
  | 7, 43 => 0x8b40116187028bc5ccf21bc7e3c80a2e0586c8106f8c831e2c80800679b92fc0a66d8f161c2025d0
  | 7, 44 => 0x160f2668f201409394f279439074054205707591398b62d8a90022e65a14794010283637dc267981
  | 7, 45 => 0x16001160580880a1a82263dcf6c41d85022675ce0401f7680560c0a7c858605d36e9876100169a2f
  | 7, 46 => 0x1600067839709838c00a04006000b602c2b738283744f24826160b60000560d9600587694840007e
  | 7, 47 => 0x8115c074361fa322205841c7e60c26098697f9810e46e87054014092da25014928c4107e41d25197
  | 7, 48 => 0x63462001b263d9e3ca3400088001960019d2202a075f1074b880c05679c2708e90998066d8364633
  | 7, 49 => 0x698e60763408983161b1248001ac1017da300428679e5070090747e6fc22699fb49d81041b908866
  | 7, 50 => 0x74290dc1015c0a6123800237002363987e69e350142c098dd3c987001a67f092251816101d6dcb6
  | 7, 51 => 0x3455c000840884766db96ac587d9b71a8007d9981b87e160e902639014000000a00195705ba67184
  | 7, 52 => 0x7c4166d80025cc001878ec360283a700003c82601a3a3a4373f4260747e75c220f06a6e984605ee
  | 7, 53 => 0x58f0752500409639fe3a4050002e5711e6119e72da98f1ca70907679c20040a000220147e0045e
  | 7, 54 => 0x6046b00410679ae61c312b4df0e5a60000a700b6709ce001820018f41c1d6ddb90298e0c59124822
  | 7, 55 => 0x8781f088658fd07678060759a0763e041831b80061cd4025d902a3d015ba679b9398261ec88014f2
  | 7, 56 => 0x28367e1a7900097d801000e90a0e62d8391a85824980684ad07600604016e429609f01ac093a4e2
  | 7, 57 => 0x8801f6c9f609ce96dce971d8c64424074051bce76598f3f4260746f61c220a5c4679a96e98400022
  | 7, 58 => 0xaa12908290d8dc635c7000396e4365463400039658390e583074093980590484028df6659209d9b
  | 7, 59 => 0x7400005076e8e9611fd9118731c1d2595c73033738ad90c7b63c002d8dc2e22d074b607c5802a08
  | 7, 60 => 0x81c1d089fd3a5871f8bf8d8e260dfe1f9077a46a34433070277acb66118d0e4f221196732296e984
  | 7, 61 => 0x4e5ce3718f19c582486b0e40a698b66ae2c029ef858000e4008f5ad2e0012218c0e422041fe72c01
  | 7, 62 => 0x1f8096c843089cf67447919076386f019b20000a7081d41cf8858f22d81d248290d8bf69dbb09a45
  | 7, 63 => 0x7b8010a80a000cc63d077d82961400089e584c0a91dc22d9c2002131bd9b001ef659270e42700598
  | 7, 64 => 0x2481d644fd029991ac80611b007c962d801399876786b0005e6f409160057d4773a4000e42a3c9c2
  | 7, 65 => 0x85c3761c000a4250298d3c81041c2908822260067dd9e014f20886c02805619e93c9d5161838fd85
  | 7, 66 => 0x43c007f4092d805679077d8c70298f0d8586046f7d8fd0e40937c1d1a4bf068227f9c1812080740a
  | 7, 67 => 0x14bf60dd413c482ec260742602c01921e36358f6dc39075b92481f6f8dc7786f3f429004478598f
  | 7, 68 => 0x8ec3c1605866d8122076041a41619864e2266dab1a5fa635b90c02a028690e471652116bcb832422
  | 7, 69 => 0x1bd2b1158462c000758302e0e02a3c0e5ab49e1c0400a8d4587cd9b7580a0058e16108160b67f1af
  | 7, 70 => 0x398013f51e161879240a4ae136d527695980741d604010c0582b46b0019024a3a839e00e44259801
  | 7, 71 => 0x6b8923880a1600649db91607e1a8281b827605af37c05005a2004263a58f029d4750f22d9ee0161e
  | 7, 72 => 0x634098518f0142c16c3902809028920a801074393a59d67ce92fc0a6e439708f2002180a9e62fc10
  | 7, 73 => 0x28b61999d2b9cf3887b750e92d8010143984c5e1ad873c9bd1b0f2679c28cdde02a182d8091eda6
  | 7, 74 => 0x678e6248a7089af238a76c826001c772dce9298307d96024100740002410004397389360c0a0e485
  | 7, 75 => 0x418102603348000d8362119f09010160b621001709db41c0a64000399276e9845705e0019e1a410
  | 7, 76 => 0x3998f2280507da202c101b8586a40a01582005fb074bb60d9309410249b10d800641278644f5a0e9
  | 7, 77 => 0x60d27694013c9073f5ee0241d074f20887b370b86b9c10148a63db26046f08a4b01583910e92f009
  | 7, 78 => 0x90127024f2075e2098260059d2d81d41c000b15c0142989410075fc005b21b800074bb30e043719b
  | 7, 79 => 0x6c0586dc001ac102e01e8ae4c1ac0a0e58110454004b63c8b6151a50899101592414ab708101ace7
  | 7, 80 => 0x7d8e62d8f2099ed634002d9814941d9360c074221a58107dbb024f60d5bc026196e983611b1638b6
  | 7, 81 => 0x399987dc800890b38a4e7a81d001a7028098ddf6320c767d877bc36074e92d9c215c84001da60c28
  | 7, 82 => 0x7d18f0dda549c1f669071a99a0e4fd8d45e19cbf8fd81001e30b005679ad2125063c2c6d19093cb6
  | 7, 83 => 0x2486b16022860092d81d13cf27e59b6982260c4860484705872d91e71db7605ec61439074846005e
  | 7, 84 => 0x1ec1e8080108d87075a649d9102a3c699830006e0ccdf374a1944226399e249d92fc1f0d8e9161b1
  | 7, 85 => 0x610921a8e97d8107099b19801675dd02653005846e46b6c65209a002e0b60998d06829160bb0287e
  | 7, 86 => 0x297c605ec028260001d66000606080d9e5070f266c587058f0e62b29c54695dd6ddb10898d6c41d
  | 7, 87 => 0x29871601f0195c955ae0299b63c000d88a9500966ce973981210883760e7a9c7248a73999801822
  | 7, 88 => 0x161b7000010a14073c7e10d8f210056ac2a2f010654e67087e604449447b7399e000586b82866256
  | 7, 89 => 0x7c81037c010019e001f820010160e98601060c3137c6e1f81d3a401699f66444566c7f7d8e266c58
  | 7, 90 => 0x6c4008a435000b67e4068ac92078007ba0c7080516258160b667a57024101bd148512778c002fdae
  | 7, 91 => 0x6098f6c9c707425634311501038810001f0015c29658315c9200183088928f0df0280a0409201409
  | 7, 92 => 0x4b608824001e60019e6940149dec1ce1484dc2739a1161c2678015298f0001060d8761005005c7
  | 7, 93 => 0x6e9c261001005bb160058558d971930a9de66192029810041d370e696c58014920240a6583931e5a
  | 7, 94 => 0x6a4377ba5e261c20425d07424000011bc58014101b0b60b15c398323a5ca63e59000012498122175
  | 7, 95 => 0x6601d7f006760fd1b998550013700097c581f98e24a0f678e62b4e6160331bc103c81f6acdc709fe
  | 7, 96 => 0x1f927694f2029ee6e63d49ce609ce90880960d8069cb6024b6161a56b41d9806e41dae71410025be
  | 7, 97 => 0x248003c98f0047e1618e016626342963c1f6a5871adc96781d2e0002da6189c6a7bc5811e01005cb
  | 7, 98 => 0x661c71a87e2498602826708007ac000a4e26c8df07405000806609437d84099b01bc26001c700467
  | 7, 99 => 0x398586e4397fa0421198705c861c2c15d870e4bf0e59e8980061d836640a001f6040f21a85867439
  | 7, 100 => 0xfd62d7c9940a160067958380192042262e00941dfa2d82656c803ca643986e0280198c923f5d2
  | 7, 101 => 0x41cf60c96998bf098e907e07076006007b63d30249810419e0143972c008ec920e41d600e607624
  | 7, 102 => 0x3998d0281d62cdf2d9d36001f00029399b20758f3981d01488004f20c0220987b018fd005951b9a4
  | 7, 103 => 0x87c0071c098fde63f46c839ef61191000010e5c267805678222481068c10639e5640433a66773810
  | 7, 104 => 0x65a07611b072d9e1fcf213dc23a458210b63c801708b679c006618d85c7e63810765870780a9a1b6
  | 7, 105 => 0xe59e07c101f8921619e0a000041a7160f21ee691a410824003c810089a63715c6799b075c217c0a
  | 7, 106 => 0x7d5e170858041879ac09398dc3c82a708f40e614398f21b01d704e69a98d709c0948b60401d87810
  | 7, 107 => 0x26c320ab6e9c73a64061c582fd9e258801a8267bc581619e3c9b241cdf6f61c
  | 8, 0 => 0x2711607e83c1d9c01d001a70001d9c2709bdb386e5c9b8009781d9b41d0166e63e6d608260281d
  | 8, 1 => 0x97182018006066e08a1b708e97f85861e759b67465a7316196979836281d9c670972729701d02858
  | 8, 2 => 0x9cd8a9da710001d248000767370a6e979b370a6e6cc1d248009b4580026d9c0099700a0740060892
  | 8, 3 => 0x765e9d8dc0e65c37058160090740007439160399c58d9c6759dc586945862a70571cc9c19e07400
  | 8, 4 => 0x165e9da0f9c81d62a5c0759d9d65c0420f65a751601d9be6d9c0b6629b3160006c5870981d099b3
  | 8, 5 => 0x1a59ce729ba75628f297058001b31601d9b66e9c1b30761b0741d001c26cc006799e0021b0e5b7
  | 8, 6 => 0x9b826075b39b458006713c9b361da69c5829be1b24a7500275040e962805002703ca1b60c3961da6
  | 8, 7 => 0x6c65c9c5c23a66d1621b678580019161e6f6dc260158371e749c25e66dae6cdb36dc1d0741d2d805
  | 8, 8 => 0x9dda773273162700018f6067497a1b9dc1d86c1d63d8a161b3161c797a763c9a7679cc9c85808858
  | 8, 9 => 0x1601d9b6709dc1d000099d41d161827f9871fa5e16276161829ce5e9da5c62a5e6cda762a729725c
  | 8, 10 => 0x60e5c9c2759c6772480a97a763a40a9bdb360a729c25c24996002720760f695a59b800025fe01587
  | 8, 11 => 0x25c6ce761621b9be5c9d2759798d1625e9d81d83e5e9d8580755c708dc162740258d0000002a5c
  | 8, 12 => 0x9a5e16058028f2674929718a9c9b3002729cc09000001601d9bc580000086c390e4589bc1d9c858
  | 8, 13 => 0x76706cd9e0001d075b16cc589b9919b81d9be6d60d8366d5c9d1820765e9dda5674589d27397a1b
  | 8, 14 => 0x9d0099799e9799e97a76040009dc1d6065c83dae6ba719d2770740097a750758d9c01d9d4589be6f
  | 8, 15 => 0x60e5e9d8b6646729dc0083e706cc056ce5c9c0229b4002d80571e7071c006cc05006732da746b9b3
  | 8, 16 => 0x1627001672160101f80561da69bc1d04277160f260a770740060dc23a6730021b9c01d83e1b1618a
  | 8, 17 => 0x9ddc70767183c580760f0067216058679b79d66f9c2707fa701626f678581f9816ba5e83dcc6081d
  | 8, 18 => 0x6940102a0f07582709963725c1618f9be7424800570585701d001b3075b39d00001a5e0741d97275
  | 8, 19 => 0x58283e7786c580741d9c1c208a5c0007e162749da1b979a70166e9ce5c0e401658399b5b397a76
  | 8, 20 => 0x2703c8399de5e9cd839c0050019d162759ccf20e4589ba730741d001fe0066d6cd8783e716ce72
  | 8, 21 => 0x971830e5b19cc589c05800000089911601d9bd8d6c59b160016465c1615c83c2666e7163c0524805
  | 8, 22 => 0x1410628f29d27361da60741d9ce5e9d0050425e9d9a61625c24981708003c81d67a0f160229c41d
  | 8, 23 => 0x240a01a5c6dd9e000229b8b69c9b39b5c23a5c29c0e99d4056b81d0759d60d82075839b85860409
  | 8, 24 => 0x1cc9d5cc608059c671000b6074056ce77075c7000019c25c16000
  | 9, 0 => 0x1601d014050140501405014050745816005014050741d0745801405
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 1 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 2 => checkCutEntry dom_62 roots_62 7 s ws hint
  | 3 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 4 => checkCutEntry dom_46 roots_46 5 s ws hint
  | 5 => checkCutEntry dom_44 roots_44 4 s ws hint
  | 6 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 7 => checkCutEntry dom_45 roots_45 5 s ws hint
  | 8 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 9 => checkCutEntry dom_61 roots_61 8 s ws hint
  | 10 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 11 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 12 => checkCutEntry dom_57 roots_57 5 s ws hint
  | 13 => checkCutEntry dom_51 roots_51 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 10 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 46 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 46 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 653 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 640 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 653 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 z6_256) (range_split z6_272 (range_split z6_288 z6_304))))) (range_split (range_split (range_split (range_split z6_320 z6_336) (range_split z6_352 (range_split z6_368 z6_384))) (range_split (range_split z6_400 z6_416) (range_split z6_432 (range_split z6_448 z6_464)))) (range_split (range_split (range_split z6_480 z6_496) (range_split z6_512 (range_split z6_528 z6_544))) (range_split (range_split z6_560 (range_split z6_576 z6_592)) (range_split z6_608 (range_split z6_624 z6_640))))))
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
private theorem z7_496 : ∀ i, 496 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_544 : ∀ i, 544 ≤ i → i < 560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_736 : ∀ i, 736 ≤ i → i < 752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_752 : ∀ i, 752 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_784 : ∀ i, 784 ≤ i → i < 800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_800 : ∀ i, 800 ≤ i → i < 816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_816 : ∀ i, 816 ≤ i → i < 832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_832 : ∀ i, 832 ≤ i → i < 848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_848 : ∀ i, 848 ≤ i → i < 864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_864 : ∀ i, 864 ≤ i → i < 880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_880 : ∀ i, 880 ≤ i → i < 896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_896 : ∀ i, 896 ≤ i → i < 912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_912 : ∀ i, 912 ≤ i → i < 928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_928 : ∀ i, 928 ≤ i → i < 944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_944 : ∀ i, 944 ≤ i → i < 960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_960 : ∀ i, 960 ≤ i → i < 976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_976 : ∀ i, 976 ≤ i → i < 992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_992 : ∀ i, 992 ≤ i → i < 1008 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1154 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 1152 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1154 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560)))))) (range_split (range_split (range_split (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624)) (range_split (range_split z7_640 z7_656) (range_split z7_672 (range_split z7_688 z7_704)))) (range_split (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768)) (range_split (range_split z7_784 z7_800) (range_split z7_816 (range_split z7_832 z7_848))))) (range_split (range_split (range_split (range_split z7_864 z7_880) (range_split z7_896 z7_912)) (range_split (range_split z7_928 z7_944) (range_split z7_960 (range_split z7_976 z7_992)))) (range_split (range_split (range_split z7_1008 z7_1024) (range_split z7_1040 (range_split z7_1056 z7_1072))) (range_split (range_split z7_1088 z7_1104) (range_split z7_1120 (range_split z7_1136 z7_1152)))))))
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
private theorem z8_256 : ∀ i, 256 ≤ i → i < 272 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_272 : ∀ i, 272 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 304 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_304 : ∀ i, 304 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_320 : ∀ i, 320 ≤ i → i < 334 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 320 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 334 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 (range_split z8_256 z8_272)) (range_split z8_288 (range_split z8_304 z8_320)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 23 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 7 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 23 → Z 9 i = true := (range_split z9_0 z9_16)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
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

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (17357717319975501004 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 0]⟩, ⟨.or, [5, 1]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [14, 13]⟩, ⟨.or, [15, 9]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_130576__k11_aux

theorem PEqualNP.Outside.V_meta_130576__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17357717319975501004 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17357717319975501004 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130576__k11_aux.upper, PEqualNP.Outside.V_meta_130576__k11_aux.lower⟩
