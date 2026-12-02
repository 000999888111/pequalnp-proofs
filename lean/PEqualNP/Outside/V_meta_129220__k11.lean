import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129220__k11_aux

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

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x7474000074740000747400007474000074740000747400007474000074740000
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x6644000066440000664400006644000066440000664400006644000066440000
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0x1177117700000000117711770000000011771177000000001177117700000000
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x7777777744440000777777774444000077777777444400007777777744440000
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xffff55ffaa000000ffff55ffaa000000ffff55ffaa000000ffff55ffaa000000
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xffff33ffcccc0000ffff33ffcccc0000ffff33ffcccc0000ffff33ffcccc0000
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xffff0ffff0f00000ffff0ffff0f00000ffff0ffff0f00000ffff0ffff0f00000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x7674000076740000767400007674000076740000767400007674000076740000
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x177017700000000017701770000000001770177000000000177017700000000
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x7777777774740000777777777474000077777777747400007777777774740000
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x7777117766440000777711776644000077771177664400007777117766440000
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xffff05fffaf00000ffff05fffaf00000ffff05fffaf00000ffff05fffaf00000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xffff03fffcfc0000ffff03fffcfc0000ffff03fffcfc0000ffff03fffcfc0000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x7777017776740000777701777674000077770177767400007777017776740000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_23
def pairsG : List (Nat × Nat) := [(2, 18), (4, 20), (5, 21), (6, 22), (16, 18), (16, 20), (17, 21), (19, 18), (23, 21), (23, 22)]
def r1sG : List Nat := [2, 4, 5, 6, 16, 16, 17, 19, 23, 23]
def r2sG : List Nat := [18, 20, 21, 22, 18, 20, 21, 18, 21, 22]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [25387938746898]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff0000f000f0cc00ccaa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc30ee27c4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff6ea6544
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_23 goal_23 := by
    have h0 : isConstB dom_23 goal_23 = false := by decide +kernel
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

end S_23

theorem low_23 : Lower dom_23 roots_23 goal_23 5 := S_23.noCircuit

namespace S_27
def pairsG : List (Nat × Nat) := [(2, 18), (9, 25), (10, 26), (16, 18), (17, 25), (19, 18), (24, 25), (24, 26), (27, 25), (27, 26)]
def r1sG : List Nat := [2, 9, 10, 16, 17, 19, 24, 24, 27, 27]
def r2sG : List Nat := [18, 25, 26, 18, 25, 18, 25, 26, 25, 26]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [29803232236050]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 3 => 4
  | 4 => 10
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfb547973c68f89c3457b742332e4859b
  | 4, 0 => 0xfe59022bf4087a7b9d277db16a5fbd6e4a5e9c7542d5d9c83e65793b39a0613537c7aded2543baa6
  | 5, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa080a08f0c0000c0c0c0cf000000a0a0a0af000f00c0c0000a0a0000
  | 0, 1 => 0x3030303a000a0000f000ff0c0f0c0000f0f5050505f0f0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8573653341332103
  | 4, 0, 0 => 0x823e4853d482534853c4845348b53482134253a48250482594
  | 5, 0, 0 => 0x82534
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc8be0c97c0ccbc6c8330
  | 0, 1 => 0xdac0839f9c07337f8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x54bffab7d654bd6ab552
  | 0, 1 => 0x15254829ffc00ab7ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 15 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 15 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 15 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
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

end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 6 := S_27.noCircuit

namespace S_43
def pairsG : List (Nat × Nat) := [(0, 32), (1, 33), (2, 34), (8, 40), (35, 33), (41, 33), (35, 34), (42, 34), (41, 40), (42, 40)]
def r1sG : List Nat := [0, 1, 2, 8, 35, 41, 35, 42, 41, 42]
def r2sG : List Nat := [32, 33, 34, 40, 33, 33, 34, 34, 40, 40]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [38633820135456]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xbc0e117b3869959f36835fef2eb7e5eb
  | 5, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0ff0000000f0000f0000000ff0f00000000f0000000000c0c00000c0ca0a00000a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xa464748464446884
  | 5, 0, 0 => 0x7484
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 44 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfea057fc3a0b5172
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc20f7fff0831032
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_43 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_43 == dom_43) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
  scr dom_43 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_43 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_43 roots_43 goal_43 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_43 goal_43 := by
    have h0 : isConstB dom_43 goal_43 = false := by decide +kernel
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

end S_43

theorem low_43 : Lower dom_43 roots_43 goal_43 6 := S_43.noCircuit

namespace S_51
def pairsG : List (Nat × Nat) := [(0, 32), (1, 33), (2, 18), (2, 34), (16, 18), (16, 48), (17, 49), (19, 18), (35, 33), (35, 34), (51, 49), (51, 50)]
def r1sG : List Nat := [0, 1, 2, 2, 16, 16, 17, 19, 35, 35, 51, 51]
def r2sG : List Nat := [32, 33, 18, 34, 18, 48, 49, 18, 33, 34, 49, 50]
def mpG : Nat := 0xfff
def pool6G : List Nat := [56294994092064]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00000000f0000000f0000c000c000c000ca000a000a000a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 52 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf00cf0f8cfc2
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf6bcf4a9c542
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_51 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_51 goalM u ys) : RunD dom_51 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_51 roots_51 goal_51 5 := by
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

theorem low_51 : Lower dom_51 roots_51 goal_51 5 := S_51.noCircuit

namespace S_57
def pairsG : List (Nat × Nat) := [(0, 32), (1, 33), (8, 40), (9, 25), (16, 48), (17, 25), (17, 49), (24, 25), (24, 56), (41, 33), (41, 40), (41, 57)]
def r1sG : List Nat := [0, 1, 8, 9, 16, 17, 17, 24, 24, 41, 41, 41]
def r2sG : List Nat := [32, 33, 40, 25, 48, 25, 49, 25, 56, 33, 40, 57]
def mpG : Nat := 0xfff
def pool6G : List Nat := [45256760369184]
def xsM : List Nat := roots_57.map (· &&& dom_57)
def goalM : Nat := goal_57 &&& dom_57
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf0043509
  | 4, 0 => 0x4b3af45d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x30003000300030080808080808080b03030300000000c0c00000c0c000200020002000200
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x4634
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 58 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf8ce6ae001f0e08
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xdacaeaf579f88a8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_57 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_57 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_57 == dom_57) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_57 goalM u ys) : RunD dom_57 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_57 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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

namespace S_58
def pairsG : List (Nat × Nat) := [(0, 32), (2, 18), (2, 34), (8, 40), (10, 26), (16, 18), (16, 48), (24, 26), (24, 56), (42, 34), (42, 40), (42, 58)]
def r1sG : List Nat := [0, 2, 2, 8, 10, 16, 16, 24, 24, 42, 42, 42]
def r2sG : List Nat := [32, 18, 34, 40, 26, 18, 48, 26, 56, 34, 40, 58]
def mpG : Nat := 0xfff
def pool6G : List Nat := [46360583741472]
def xsM : List Nat := roots_58.map (· &&& dom_58)
def goalM : Nat := goal_58 &&& dom_58
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd2fd553f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0000000141400001414000280028002800280404040404040404
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 59 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe001e0f98e16
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf4d9f2d98ab6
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_58 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_58 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_58 goalM u ys) : RunD dom_58 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_58 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_58 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_58 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_58 roots_58 goal_58 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_58 goal_58 := by
    have h0 : isConstB dom_58 goal_58 = false := by decide +kernel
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

end S_58

theorem low_58 : Lower dom_58 roots_58 goal_58 5 := S_58.noCircuit

def isoMv_60 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_60 : Lower dom_60 roots_60 goal_60 5 :=
  lower_iso isoMv_60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58

theorem low_31 : Lower dom_31 roots_31 goal_31 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0, 16, 20)] (by decide +kernel) (by decide +kernel) low_27

theorem low_47 : Lower dom_47 roots_47 goal_47 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f0, 40, 44)] (by decide +kernel) (by decide +kernel) low_43

theorem low_55 : Lower dom_55 roots_55 goal_55 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f0, 16, 20)] (by decide +kernel) (by decide +kernel) low_51

namespace S_59
def pairsG : List (Nat × Nat) := [(0, 32), (1, 33), (2, 18), (2, 34), (8, 40), (9, 25), (10, 26), (16, 18), (16, 48), (17, 25), (17, 49), (19, 18), (24, 25), (24, 26), (24, 56), (27, 25), (27, 26), (35, 33), (41, 33), (35, 34), (42, 34), (41, 40), (42, 40), (41, 57), (42, 58), (51, 49), (51, 50), (59, 57), (59, 58)]
def r1sG : List Nat := [0, 1, 2, 2, 8, 9, 10, 16, 16, 17, 17, 19, 24, 24, 24, 27, 27, 35, 41, 35, 42, 41, 42, 41, 42, 51, 51, 59, 59]
def r2sG : List Nat := [32, 33, 18, 34, 40, 25, 26, 18, 48, 25, 49, 18, 25, 26, 56, 25, 26, 33, 33, 34, 34, 40, 40, 57, 58, 49, 50, 57, 58]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [65125581070368]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 6
  | 5 => 94
  | 6 => 145
  | 7 => 22
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb85f676ca606bd527d2ca5216e6b5eb35b742fce2f086147
  | 5, 0 => 0xa8a0e90ca7d46140a6f5d577a558b22ba52a0f5aa3a178299fcf81cd9e3d1669993f5a4d94b85f899179596a91752b1991715b768cb380168c01d3f8889fc2ef84e5d0f27bf4df69720115156f2cf4196e5a87dc6d0ef0556b6a66e265c7be41641c25aa60c3122b5ffc89cf5c10f262573cfb2e518fca974f4e51d14e9fa99d4c1250dc4acf28f346c5bcb44681cc06462b7d4e4281d5cb40677a1a3d8a7e9e3a6c66fc3858689d359ae65f30c6c19f2b49df18293fc9ca27882bf82551b650253c66e62078eecd201e6a521c2b91e01b3f5d0d16f98a8415d2c02013c34dbd0970e87a0886f90b061686e205fb8c9105bb7c08053ff4f8020147a000821998
  | 5, 1 => 0xf65a05e4f5ae51f9f223f341f0415244ef5321c2ee65425eeded11d2eba2d732e55c07f1e3ac8f3de20e8e02de0521c3ddc13115dad1101bd15eb9ecca1c9840c72c7746c6d5942dc5e7f1edc24164b4c217b8cdc1b308e7bb87914dba506588b3b99276b1591820ae877c75adf1cfd5acee45f9ac4fd0d0
  | 6, 0 => 0x696d0a13670c46a461422f3f5ffd09795fa284fe5f4ab62b5edd3ff35dd032dd5d38c3005cf4d2525bf39d3a5bafac8c5a1c091953f08e0653476869519c681a518fca97501b71054c2eb4744bc13e3c4a5987c14677704444c40fa443e5a6ea3e7591563e70bac73de9876c3a9ef4f83a63e2f439760cc4385ec8e5380242eb3794ccb33483af6e3416765831a80ded2f4793972c72e1272b7939922adb6a2a2ab476292476f5f62313ceb72061a4831f67255c1f65d2121d328cd31c2d5a561c2b91e01c2883c71bc5544f19c45e5415ba0beb15862d3b134e83c40fd568ce0fb6f6d10f63a6900e5af45c0d6ebd4709310292090c821006a72c5f029e0a34
  | 6, 1 => 0xec490353ea01995be6f491ece414ccf6e3671ea8e2496314e021f484ddc13115dd36efa1dc3b20a1d9ec5d2dd88f1b14d579ca03d50c53cbd3d117a3d0fd7416d0c36bd4cf7e460ecdeaa29bca1aedeac75c9e4cc72c658fc1a9de74c0b515ecbffd4df6bf8fd7bebf67a6ecbb78fa15b6520438b6097297b5f0be62b1857134ac88a463ac2d6267a60b8ae6a5a38837a576a76fa3954a7ca30732c0a2965c229d1f6fec98b6b74b961dd611925c6e2e92590b099257979f9113e543907948c58f8041d08e23c4498c9020d68be91fc38b8e7110883e11d28747e98181729c49812576f3766ca3b67493c4e0734caeea6dc3019c6d380ad06b26dd0e69e39a5d
  | 6, 2 => 0xff7f26a1ff13f26afe8d4fd5fdd207b7fd61eb87fba20aa8fb19a5fafac9d792f9d48034f7ceb243f6194ea3f61500dbf18240daf0dd32ccefef908cee82f3c0ee6432c6
  | 7, 0 => 0xff8168a2ff13f26aebb17d13e4fac21bcf7e460ebc640ccdbc5f363eb5f0be62a967b5099d544d899374a8b29113e5437d6da2187a230fa47407ca1a6ecbae435bafac8c43cbfcf33d562263104786800f0260ba0d6ebd47
  | 8, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc030c030c030c03a0a0a0a0a0a0a0af0c00000f0c0000c000c000c000c00f0f0f0f00000000f0f00000f0f0000c0c0c000c0c0c00a080a080a080a08
  | 0, 1 => 0x505050505050505f000f000f000f00909090909090909e0e00000e0e0000e000e000e000e00808080808080808c0c0c0c0c0c0c0ca050a050a050a05
  | 0, 2 => 0xf0f0f0f0c000c00003000300030003505050505050000f0f0f000f0f0f00f0f01010f0f01010000f0f00000f0f00000000f0f0f0ff0c0f0c0f0c0f0c
  | 0, 3 => 0xa000a000a000a00c0c0c0c0c0c0000f000f000a000a00303030303030303f0f000a0f0f000a00f000f000f000ff0f0f0f0a000a00f080f080f080f08
  | 0, 4 => 0xa0a0a0a0a0a0000f000f000f000000a0a0a0a0a0a0f0ff0f00030f0f00030000000030f030f0000e0e00000e0ee0e0e0e0e0e0e0ef0a0f0a0f0a0f0a
  | 0, 5 => 0xf000f000f050f05101010101010101f0f0f0f08080808000070700000707005000500050005504050405040504007000700070007303030303030000
  | 0, 6 => 0xc080c080c080c08f000f000f000f0f00f000f000f00000000000050f050fa0b0a0b0a0b0a0b00e000e000e000e000000007070707f0f08080f0f0808
  | 0, 7 => 0xa000a000a000af0e0f0e0f0e0f0ef0f0c0c0f0f0c0cf0f0f0c0f0f0f0c00f000f000a000ac0c0c0c0c0c0f0ff010f010f010f010000f0c00000f0c
  | 0, 8 => 0xf0000000ff0f0c000f0f0c00f0f0f0f0f0f0c0cf0f0f0f0c0c0c0cf0f0a0a0f0f0a0af0f0f0f0f0a0f0af0f0f0f0a0a0a0a000000003030303
  | 0, 9 => 0x202020202020202f0f0f0a0f0f0f0af0f0e0e0f0f0e0ef0f0f0f0f0f0000000000000000f0ff0f0f0f0f0c0f0cf0f0f0f0f000f00f0f0f0f0f0f0f00
  | 0, 10 => 0xf000f000000005050505404040404040404300030003000300f0f0f0f0e0e0e0ef0f0f0f0f0f0a0a000030300000303000050500000505
  | 0, 11 => 0xe0a0e0a0e0a0e0a50005000500050000c000c000c000ce0c0e0c0e0c0e0cf0f0a000f0f0a00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x60870d4063058a406084884060838640614200406080804
  | 5, 0, 0 => 0x60901f38a0c10e3c3d41823a247a83043879c5066c48634a64a021219411812188a97043848f506082062ca0c70c123d41821c24aa8328084805064c7090ca3848f244541900a1032830a3848f5
  | 5, 0, 1 => 0x43908a22a0c1263c1941824c253a83049831c506087094aa0d20e121941851c2402820c70d115043848646a090093e45419d1218928220103115063848644a5c7090c4941891e6892831c8460a5
  | 5, 0, 2 => 0x60870a5ca0870f384556821218d2821c240115060908a34a6410e0c714182422c52831c2432c5062c48624a0c1093ead41821c255283043801c5060848652a0c1091e6941821c194283042c48f5
  | 5, 0, 3 => 0x60872738a386090c4541900818928304384b35060848664a087090cc5428e12188a83043ce1a5603848622a0c70c0c71418220107a83042401a51c18e1222a0c28e0c7141981218928304bc4865
  | 5, 0, 4 => 0x60880400a0c6090c69418c162432890c6891155a3848624a0c721144941851218d2830424335506c048634a0c126123d418638689282123cd115068049f24a087090cd141821c793a83047431c5
  | 5, 0, 5 => 0xc8e12189283042433b5063879c24a0c10e74194182722432831c243385042c48622a0c1096e7d418e1200928304d848650608f0634a0c1094e6941820c70d283042c31c5
  | 6, 0, 0 => 0xc10e1e71410e12187916840c10e1219818e1218f92604407090c45a083042431a60638486384981821c243406060848634fd8003043848050609f0e121981821c8448667a087090c4581821c1879c606f010e12198182203831c6
  | 6, 0, 1 => 0x60882012198194043848f606c010e121980031c18e12500087091e4564030438486606f41090c6981821c2434762e0c10e1219818230384866071810e12198019043848658a0c10e1219a203042431a606f618e1219810e12185116
  | 6, 0, 2 => 0xc1091e69418e12103126060870638698182403831c6890410e1219818e4230486600384862445650304384866060848614698182121879a6070c10e123d81821c2420f606501090c7d800360384865920c10e0c718182202431a6
  | 6, 0, 3 => 0x820c7090c4980031218d125980c10e3c1980030438f065000c11d1219410e1218d11604807090c45a203043848f6980c10e129da603043831c6000c10e129d4003043831c506087210c71a083043848f6005c10e121941821c2434b6
  | 6, 0, 4 => 0x6090890c698003042c4865060908b121981901c24312606087090d4581821c24350606087090cad81821c18e4f606090090c698182203848f6073810e1219a2031c243126920c1090c69810e42243116073410e121981bd043848f6
  | 6, 0, 5 => 0x6501101219a483043848f606087090cb981821c18e546000c7091e49410e1218f916a60c10e1219a4c40438486604384863845a4c104384866a40c10e1219818e12185126980c1090c69818e12187926000c1090c6941821c18f9c6
  | 6, 0, 6 => 0x980c10e123d8003043848f50608721123d81c3043831c65a0c10e1219a64404384866920c7090c498194043831c606087091e698182403848f60608486386980021c18e115060880e1201800304604865060880e121981821c247d56
  | 6, 0, 7 => 0xc10e42296203043831c6064028e1219a0830474486606390890c49a48328084866820c10e0c7180030418e1a586087090c4581821c24356604384840c458003048049f50638486344981a01c24312628087090c45800304402065
  | 6, 0, 8 => 0x60900e121981821d70486606087091e7181821c247db606084863569a6030498486606087591219800304984865320c10e12198194042431a606f410e0c7181d80438486600084863445402d0438486506087090d5d81821c243166
  | 6, 0, 9 => 0x1c3042431a6
  | 7, 0, 0 => 0x6087090c3d81822038486606f410e1219a20304384866820c10e12198003042431a5070c10e121981821c242066065010e121980021c243115000c10e0c7141821c2431f606087090c71a60304384866000c10e121941821c844866
  | 7, 0, 1 => 0x6087090c69818240384866920c10e121980031c243125000c10e123d41821c2430a6
  | 8, 0, 0 => 0x304384865
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xca8c3e1fabe388bc03f0019518040fff00007807fe03ea31081eaf8820
  | 0, 1 => 0xa838eee7d7c1c3c17f323e018e00cfac030782e2003eb710998a581ad
  | 0, 2 => 0xfffc02000001e0c2a0e301ff5fff0f00ffc887f801fc003ffffffff87c
  | 0, 3 => 0xc52c0107d6e20033eb00400a477b3f05ffc118283e3ffff0041ffff870
  | 0, 4 => 0xf57c70067d7c003d5f1cffe01ff830003fdf87f801bbfff1cddffffe72
  | 0, 5 => 0xcfaf8fe8001c647fff10001f4007f00000c68541c1700000f1e0a47780
  | 0, 6 => 0xfadc42067d7c1fcc141f000007fdff57c7d198283838000efffe0bff80
  | 0, 7 => 0x30507017ffff9fbeb7ff99ffffffc30507017d6e21ff3ebe3e21fe007c
  | 0, 8 => 0x50007fd47ff03fffff99fff884cf57ffd17ffff9cbfff1c4400077b3
  | 0, 9 => 0x5203117fffffcbfffffddfffff80000003fffffe1f3fffe0e1ffffff0
  | 0, 10 => 0x7c78001c7742a000980a47030fffc7377ffffe881480066150005d
  | 0, 11 => 0x1fff8e620a8382818282033fff10d9ea5ffa0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x98392a1aa1a588bb03f5c91012040fff228dfe07ff92a0251888809220
  | 0, 1 => 0xabcb4eee787c9c00c08223f81bee4cc0d93000000002a325198c989bad
  | 0, 2 => 0xfffb2ad8818140eaf2d3bbfe1fff4ff0fffa81f8006c00375c9df9fafc
  | 0, 3 => 0x44049105464a3333c1a460ae6d733fc3fff31878363fffdae779e1f270
  | 0, 4 => 0x5434b116787c9c150d2c45f87ffe70004d520078002bf3f7dddbe7f672
  | 0, 5 => 0xcf0fd7a01810447ffc8a3607e001b20c04c6d5e5a370c3c1b1eae6d733
  | 0, 6 => 0x88090206787c9c0c3c1b1e00128c45434b919878323800375c9f81ffe4
  | 0, 7 => 0x10302017ffffbfbf33ffd9ff9fffc30f0285d464a3333c3e6e20780018
  | 0, 8 => 0xf0005fe07ff93ffffffffff6ddffc3fff37fffddefffdae760009220
  | 0, 9 => 0x5434b117f9fffdbf3fffddfffffff00000007ffffffffffeef7fffffff
  | 0, 10 => 0x4420004a312a3251988e0d230ffffffffffffffc0cc00260780019
  | 0, 11 => 0x1b87b6628b0b02810602233b3375d9f81ffe4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 93 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 93 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 93 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 93 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 147
  | 6 => 212
  | 7 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x71fd0d557101c8c76eecf4856ecbae436ad4e921690212fa68a4bde0670c46a4670125ba64e4939764caa73c642394a4635f846d623e14e25fa284fe5bafac8c5b794efd5afaa1bf599dcdbd55a5bc875347686950a8cb805034b3544ea4802c480b13b7437fa8a7400634443c9cdc5e3a0b656339ce784a39760cc4369e1a4535f56ada338667e631ebfe9b31a80ded2f91c9742f4793972bf8c8992a3a5d1529de22a228a5e313255e59782061a4831fc6872919da4062186170d2178a201d1717e8fc16e1e88816bcaf5d167381c415d68d4615427bc50fb50d6c0fa49cb20f63a6900f350b180f0260ba0ec24c770c16d21b0658de2f02f5773902b6be69
  | 5, 1 => 0xe9ee5edde97dba26e906cd10e778ff23e62e0954e5f13f96e5cff3aee4fac21be4c1ab10e3f08d34e1cc03b7e0dd89d7d9a41d9ed97fc8e3d91be07fd88f1b14d808787fd6440ce0d6146af8d5957919d558ecf2d3c0077ed2d3d01bd0fd7416cfcce195cf7e460ecdd8f30ccd6d4550cd363325cbdfaa51c4034cd6c3e5d254bfc65702bfb7ce64bf6bd287bbbceac3bb78fa15badb6f9fb66ab86db6097297b0c9d09db06b75e0ab4b065ba576a76fa273290ca1366c639ff4b43b9d21b5ba9a6e4a0c967b719a9350153092faf80692949db79113e5439107b4e18e23c4498bc1a5578990b983862358968330e1037daeae6a768557eb75053a43737de4b3
  | 5, 2 => 0xfea69ebffdf21ea0fce7d46cfb64177ff9f1f218f945d06af923814bf840a0b2f8071f16f630f00ff5a25667f51a150cf4d6245ef0dd32ccefef908cedcc4aedececff89ec490353ea8e91b8
  | 6, 0 => 0x48d48d6a480b13b746fc9e734638bc034446364143cbfcf34370c8e142ab7d4b42ab3da941a37f50407f287e400634443f6af7753f6479383dffed743d5622633d45a29b3cfbeaba3ce606333c55fb053aa69dd83983e33f396d0f6e38c9eb16378eeb7936af15f834c5507734996d14330ef52230d9886e3060454f2d2ec19c2c4877812b11d46e29dfe90327a96b3424bd8a78249d610824076732213b33881c69f4651c311d641afd6b9b1a7060ed1550288014ecd21f128d66fb125ffa721227ae88104786801036f8d60f0260ba0e6d31dd0e310d2b0bbb60490a625f7c0911589f07e169e406b4a1570620e99a044cb8d60447e2470387678202ba013b
  | 6, 1 => 0x8a001e7389a9dbc08902944a8850daf38114018c7f95e64c7f60166a7ebb14a77eb9f2877db7c2577d6da2187cdff2217bb003667a230fa47990861f795292f678f12a1a7713062575b96b537407ca1a73f2fc8a730a829271f4eae17010d4096ecbae436daaec266cb2dc4868b6b4d468420393641c84cb638b81de636b1eaa61acb0385fa23d215f90f1ee5f5742815f4421ba5ebcee5f5e63dae35d6d0d235d0e41fb5d06a59a5b25c0045af908cd59092ccc58f63c6558f1d00358550ce056fd873c552b40bc54a8fd2553de039153660379523241d650fd74fb4db527d74c2c264e4c0bcfb04b7aca9c4a25c1144a002b7b49ce25c8495a244b494e4b35
  | 6, 2 => 0xe59d0667e4fac21be17805f1df9b2bafdd329d31dceac13fdc502ae6daf47542d929f383d7735298d6e04b7ad6dc53aed6572792d57ca830d4ec02b3d2dbdfc6d2502e8fd0b1d339ce1d5439ce10085dcdef792ac84a408cc6d05b76c5dd817cc59e75ecc5700b44c4261685c3c051f7c03d848abe681753bd59f062bc640ccdbc5f363ebb341e12bb2aee5ab960281ab8ac1506b3e83135b2a3e9edb0895a51b038cdb0aa1a58f5a967b509a828d88ca62f7472a533b691a4a5e337a3ff4a9ca3f04d9fa2c94220a15648f7a01711039f150c9a9dae82859d544d899d513c9f9c1bdd46949eeb849374a8b293621e3d92e607d592cc13e3903d756d8da57248
  | 6, 3 => 0xff8168a2fd1d9b12fc9147a8fc4496c0fc34942dfb02aea3f9248aaef33df63bf1098be0f0dc2aa3efa8af33ef6113a7eec460d1ebb17d13eaddddefeac8395de8c92918e7ec2142e6d7b8d7e63fe7e1
  | 7, 0 => 0xdf9b2bafdd329d31bb341e1289a9dbc078f12a1a771306256cb2dc48638b81de4638bc03
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x10a2070021480c0062081800c01030001020600320400000708000000003001902060001840c006208000002100001802000001840000010818000a100000000080020040c00000000000e103000802040002840c000000080000002
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x6b16a3a42841c01214a70002038006084a418820
  | 5, 1 => 0x39d916818829e01384ce541e0005c329ca00b025
  | 5, 2 => 0xaaa7470821505cc394109b8324882738407004a5
  | 5, 3 => 0xc4e04142508401092213942038620924ed08931
  | 5, 4 => 0x58204052d394e55a8410c020
  | 6, 0 => 0x541408053029230044a101605830470293008605
  | 6, 1 => 0x94f028605200e53c420444e0291906402034029
  | 6, 2 => 0x41025414f0284a509ce03840929ca5842092c0a5
  | 6, 3 => 0x2c207814a0814a160005294a5296108160739601
  | 6, 4 => 0x960e84005738a50dca12940c0b2012a21070401
  | 6, 5 => 0x114a5280b0084f171ce109447008075060a00201
  | 6, 6 => 0x3c0e13a11000410140a750025
  | 7, 0 => 0x5296052c210
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_43 roots_43 6 s ws hint
  | 1 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 2 => checkCutEntry dom_57 roots_57 5 s ws hint
  | 3 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 4 => checkCutEntry dom_51 roots_51 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 94 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 94 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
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
private theorem z6_144 : ∀ i, 144 ≤ i → i < 145 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 144 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 145 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 22 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 22 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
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

end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 9 := S_59.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(0, 32), (1, 33), (4, 20), (4, 36), (5, 21), (5, 37), (8, 40), (9, 25), (12, 28), (13, 29), (16, 20), (16, 48), (17, 21), (17, 25), (17, 49), (24, 25), (24, 28), (24, 56), (41, 33), (44, 36), (45, 37), (41, 40), (44, 40), (41, 57), (44, 60), (45, 61)]
def r1sG : List Nat := [0, 1, 4, 4, 5, 5, 8, 9, 12, 13, 16, 16, 17, 17, 17, 24, 24, 24, 41, 44, 45, 41, 44, 41, 44, 45]
def r2sG : List Nat := [32, 33, 20, 36, 21, 37, 40, 25, 28, 29, 20, 48, 21, 25, 49, 25, 28, 56, 33, 36, 37, 40, 40, 57, 60, 61]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [49672053858336]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x788d0285782e51cd30ead967
  | 6, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000cccf30033003300330000000000cccccccf333333300000000cccc0000cccc00030303030303030308888888888888888033003300330033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x1323d5e46ac6885
  | 6, 0, 0 => 0x47915
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff00fffff83c000ffffffc000000ff00358033cad1cac8007c3f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1f001afe3a3c0006de53fe486be0ffe5319173ca53cac81c5c3f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe3c1d732e335c3d3653667d820f2b41e145017b2
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xa
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 1 => checkCutEntry dom_57 roots_57 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 7 := by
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

theorem low_61 : Lower dom_61 roots_61 goal_61 7 := S_61.noCircuit

theorem low_62 : Lower dom_62 roots_62 goal_62 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444444444444444, 16, 18)] (by decide +kernel) (by decide +kernel) low_60

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 32), (1, 33), (2, 18), (2, 34), (4, 20), (4, 36), (5, 21), (5, 37), (6, 22), (6, 38), (8, 40), (9, 25), (10, 26), (12, 28), (13, 29), (14, 30), (16, 18), (16, 20), (16, 48), (17, 21), (17, 25), (17, 49), (19, 18), (23, 21), (23, 22), (24, 25), (24, 26), (24, 28), (24, 56), (27, 25), (27, 26), (31, 29), (31, 30), (35, 33), (41, 33), (35, 34), (42, 34), (44, 36), (39, 37), (45, 37), (39, 38), (46, 38), (41, 40), (42, 40), (44, 40), (41, 57), (42, 58), (44, 60), (45, 61), (46, 62), (51, 49), (51, 50), (55, 53), (55, 54), (59, 57), (59, 58), (63, 61), (63, 62)]
def r1sG : List Nat := [0, 1, 2, 2, 4, 4, 5, 5, 6, 6, 8, 9, 10, 12, 13, 14, 16, 16, 16, 17, 17, 17, 19, 23, 23, 24, 24, 24, 24, 27, 27, 31, 31, 35, 41, 35, 42, 44, 39, 45, 39, 46, 41, 42, 44, 41, 42, 44, 45, 46, 51, 51, 55, 55, 59, 59, 63, 63]
def r2sG : List Nat := [32, 33, 18, 34, 20, 36, 21, 37, 22, 38, 40, 25, 26, 28, 29, 30, 18, 20, 48, 21, 25, 49, 18, 21, 22, 25, 26, 28, 56, 25, 26, 29, 30, 33, 33, 34, 34, 36, 37, 37, 38, 38, 40, 40, 40, 57, 58, 60, 61, 62, 49, 50, 53, 54, 57, 58, 61, 62]
def mpG : Nat := 0x3ffffffffffffff
def pool6G : List Nat := [69540874559520]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 3
  | 5 => 88
  | 6 => 1277
  | 7 => 2246
  | 8 => 551
  | 9 => 31
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xefc0dfd4bb15f815a906cdac
  | 5, 0 => 0xbae7f28cb7bad9f3b6eed59cb61f8c0fb611333eb06e5058abc083b9ab429f14a6759409a653c067a4a48c63a32faa679ccbb95d9b3bc9cc99a7360691a3b17290d1103a8ef611027e2718976eb321426ddb9c206b3286a169cac7fa6690e20d65ea5bd165a62a786403262860ec1a1e591f020156b570ad55a462da5481b7a45462d1f8502713244fe325e34b4b40ce46f1d26740ba5b353f60368338b6d6a13564f7c72bdd269f2bcfef962a8ea77428d7f3c026430642243b6aaf1fb4cf301d93b8f51bc771ce195e22e11839e63517b14a9c13ff266f127f6851124f6a3610f86d900fe15c6b0c3dfa7309a725a9085356be07ede7d10445c24800df2f26
  | 5, 1 => 0xfc52f972fadf2db3f6874ecaf5c9c823f4e3c551f3d2015cf33f2420f2745928ee83ca36ee057db1e776916be3bc6c5de1e2ea60e1041e18e067d8c0dcfafcf7d9d9a1aed7f79ff4cba49ca0c457eadfc41394ddc18d1308c08cc7b2bbfec185
  | 6, 0 => 0xd2893920d213aee0cbba5410cba81f60c43be350be80e590be0bde20bdcf70e0ae671d60acdd7010aa3eb5c0a839a020a7f4ee20a1e31510971eb5909209a7108f12b6408a1350b087b7645087a858d08398e840804ae4c07522af60711348a0694e74a0684269e065bbaa00630e6d2061ec7a906071a810590edaa05810d2f05250efe051d64840509f16404d08f6604c1482c04aa2d2e0444e5d103e97c2003900594034596aa0301199b02fb5a8202f6649302ed76e002c60e0202c5e49b024712d802305aa501e272b901df523f01de292201b79ac201833613011f4cd200eda6d0008c0e4d008435c80067ca2d005dded400598859003609f00003f0a3
  | 6, 1 => 0x1c78fc451c7212bd1c5f19eb1bfa5d851be006e11b4d36de1b3c0fdc1a9bb37f19e4ae9f19af0e961965eb4219643bb019406fd3193c86db18eabcae18e3578118b470281892feb31851741417ce027417ba9f9317b900e117b8a2fa173f9e6016ad709916ab8c8d16597d23164683e816386bb7160e076b15e1b1d9156e6c4d149a449b13f6d8f113810b82133c48a312b7be2112982eeb123431741206649d1161ee0111538aab114f6c781121147011159fb1110c790110d492d8100832e00fb71aff0fb57c4d0f9a1f1c0f2ae4900f29b30c0f191d670f14b91e0efd143c0eb44c9e0e97c6920e3ea8600e2146200dcbf05f0da39ff50d6ae7b90d664ca0
  | 6, 2 => 0x29552d74290a431228f54f4928e5b18c2813a49027c0e716279749852760b4ec275b50f7272f0f472691cc9f26871db625da809425d2d38225881c89255be68625291a0f24fd9f7c24c4e1b524c2625e249b79c9248d6b56247597512475901f24727454243360aa243138152402d8e5239eb01e236dd296234953f32335d0772329397622f092d422d5a26e22cc56e822b4ef6f22508f1621ee1b6b21c96edb2181ac4721696fd62162de5f2143f46721400b6f2118ea5b20d921aa20969784208a8efc20765c63202e49b9202215df1ff2102c1fd528dc1f9759a01f1991791f04320a1ee36c6c1e7a7d451e5d01b71d8a86601d31115a1d11b6e41c79e1de
  | 6, 3 => 0x379a7acf377c4b01375db78837471223372d1cb937077a4236ce6788369f127c368538d5368022d536214d0035bd9f70358d181c355d2eb4351634a535038441348687fd34702ab83459d0a2343ae5eb33d535213374c581337438283347c5973342feda3309a5be32eafe2c327b2c4f3233660d320f42823209c3cc31a58f1a3153568a313736ce30e9362030c1584730afa3e6305bb512304efedd304bdc16300c74c92f5212f42f37218f2f0903a02d6929782d1da2cd2d0183c22c8d664b2c50c9b72c4600972c42e6152c37b6d92c2d59f52c17a89a2c125a952bc7bccc2b2cbe0a2af417682ab3b9702a8d3c732a39884f29fe059729ccf36f299c90d6
  | 6, 4 => 0x42be4ce642ad9c6542abdcc44274edd64266b52c424c63c74231626b421e5f3741cccfc1417ae7e74167ae824149192e41204cd840c7652a40bf34ea407ecb1e40428af7401ebbc63fec79283fe31ccd3fba1ba73fb305403f8a94b03f613c1c3f43c51c3f2a9de83f25fd303eef30343ecf22ff3e88bd693e4409803dc3b37d3d5352743d08f82f3cd6190a3c5782983c3e6a7f3c35cc373c2097f63be654c73bd98a393b7d1aa53b6c5d693b46836e3b353bd23b06f2b03af0e5d03abc37383a9af2043a36eaa13a203a3939a7776639877aa9394422b5391dfb2d391d77bd390e29e538aa9742389380493852837138085b9d37e8f49437bf24ef37be5c91
  | 6, 5 => 0x4fde0d8b4f6b3f0c4ee4194c4ed09ba44ec582bf4eaa945f4e838fd64e812cbd4e4c7e254e2ee3624dbfdcca4d8edfa44d7b96584d7a79ca4cdd37524cc9953f4cbc9d3b4cbb38264c73adc54c6c043f4c2bdac54c1a197a4bcfdc944bca47d24b3b0b414b0b819b4b00f49d4acaefcf4a922ae44a82c7324a5305234a4de9fd4a4282984a1541be49b49ffc49a4ba1c49731193496b331649681476493f824648fe97d448bd923e474b801246d2beac467afdf84671338c466cddad46175dfc45ade49045ac58af456446fe4562475545187c36450253fc44fd82e444825392447ce3554471cfab43aebfc64383331d4379895843739da442e842e442d4bebe
  | 6, 6 => 0x5c1939e35be5f12d5bcfb6185b7701195abd99c55ab50d465a85c6545a55b4ae59db6b995977a76159628bb75953184e59356f4c591f33c3583d204357e1921f57e0018357b6aea6578f1a45577a3bc45738c896572b719a570bad4c57082dc756bf4ca6566049e3563267f656010aee54d79b8b5483357b5438e600541d37855415b54f53e2d58d53d84dea53cd093a53533bc7534c0adc53465784533a9370532cafce5321809252d59a135295af78526214bd5254311b522befb05216040d51ee931651e9f12f51bee4cd51b8249051b2fb11517696275172b5c7514f93ba51326498512e679850fbe2dd50f60e7550b9012a505d1074501cb8ef4fe71338
  | 6, 7 => 0x68938c7168896a9f6869fe136864e561684c19ca684aa46f682bbc9867ff537667b12ee3677ea6c8676894d7675cd9c96754697766fd441266bf861a663af16d663244216620eac7661467a165de5ea665bc40d065b25ae865917be4658f189865728722653036f864e1e033649ace45646823a9641d25ff63c81e34635e23ba635514a7634f199a6333031662a9f781629d13496286edd2625429c762335cfc61da81d3619a7607617fa5af60fbb54460cbe38e60c6f5da6059dc2c602f5336602dec6e5f3c4d2a5f1b5bad5ef75d435ef18b635ee6a4a45ea3a23d5e63ce775e1f1a8e5e16e6725d92f88e5d6f028e5cf85b635cb1f8725c8d5bf85c86ba0f
  | 6, 8 => 0x770682a876d70ce87685a232762a2c5f7622642575e0048b752d40767501cecc74d433ae74a6b477742181db741998e57413f70e73c8706373c5427073a501df73687264733c942572ef6dca72c0e35c729f344a728b5a4e725f96f772001d4271eabe5671a6f7d57193359e713103a37122c1ab711da68570adc0e1706869f5703bd37270294bff7020915d6ffc65236f7ba8756f700aa16e31b4d56dee13f76dad24f26d54df376d2c65886d07fd006c8769bc6c2e04506bdd8cff6ba085af6af164976ae2ee776a2cd0e56a10d7266a0f5fc76a0e8e2c6a0153b269d4070c6995a67d698fb10a697bbfc969556a89691a935468ff711e68cf682268ca7a6e
  | 6, 9 => 0x83858d7e837725b182e425b182e309bd82d9fcea82cfbae68271d89f82435b5281f73c3381b4b7bb81725c5c8151324680fdd74280a2987a8085455380090b597ffb67bb7ff5f2167fb7d8ea7f30a7b17f20c21c7f14a0bf7ed447877ecd52bf7e78e3fe7e5709877e1a33e57da81a9f7d0c6e287d0567c67ce152ef7c8d09807c84406a7c686d067c06f5ba7bee4b857b22afb97afabe2f7ae0a11d7ad7290e7ab6d2f37aaf71917aa014097a8545fa7a388db179e1437479dabe1879cf110c79cd58d779b1332779407f317922f31978fa52ae78e8519a78e4d34078a8ae86789cc4ca785b082d7838e1fb782415f17814f70277c8fa8d776a2b53770eedf8
  | 6, 10 => 0x8eed5e658e34b9628e04a8628df461dd8d42e7fa8d3ec3548d26ad948d1551f88c88f5dc8c78e2518c49bbdb8bc99e298b8912128b5e4aef8b5093dc8b298df78ae68e518add817e8ab8a4588aa13e2d8a82c8e58a44b6498a35add18a0383b389f5a01189ea70d589a887e58989ed4889551f398888c9e78886c1b48874d7d5885a7020883ba60a88272ad88825b57d880c8fed87eceaac87de974887bc30738746b330872b58d1872446b0871d752f87191cef86ed6e1286e6ffce86bf5bc3868545f2861db87985d77ba385d0c11d85b7a7b2856a29a685548ba68523290084eb9674849e8bfa8444869b844466218443281c8440503583cf1ab6839bc22b
  | 6, 11 => 0x9a6cae7b9a62429e9a45627399e5b93a99bd0b2a99b24a8199b18e3299adb55e99a836bc998067a999548a71990fafca98dffa5298cab36098bb05f7988802aa9882dad4985795a9982d5d9c980c8b649807703e973a34a5970b8ffa96adffd9965eae4396053d6d9602e23c9551e4b295466c8e95315aae951eee9b94d7ddb094abc926941d323393f632e0936a0d26934e5c3b932ed418932d128b92f90c0892a4c2c1927cc259920ed1ea91db2e5091c49528919f1c239174222991494ae390fdd2b990f9298090f8b79390db7bd290ca7f90905df4b48ff8c2168ff06f408fd91ed38f4176b68f3fca548f35e3838f346e288f2090c88f0610868f01c566
  | 6, 12 => 0xa86b0790a8282a32a7930183a776b124a7725502a75ab01ba6cd14ffa6bbc524a65948dca62b449ba60971ffa6069ca6a5e3a278a5d3dd92a5c5f9f0a55d564ca5564fb6a548a086a5469e41a53abce4a5363430a52c1265a516ce65a50df199a4e0dc78a454ee3da44c50eda2b342f0a18ecca8a144b21ba1203fb3a0f22662a08f2054a08daa15a030e2309f3db9399ee3e6f89eba0e189ea6c2f29e57a73c9e39e7db9e31851a9dbcb8849db8a1379d8eef8d9d6d66ee9d6591c79d5569469d4094e89d290ee49d268c0c9d13f6189d0dc53f9cdd57e49cb770629c3b77659c2c34299c2050619c0552589bf6c37c9be9aed69bcde1109b50edd69b161e40
  | 6, 13 => 0xb40e6540b3fa0d13b38de71cb385203fb3096afcb28084bbb27fcfc3b262973eb21eeb5cb219bac1b1d5974cb1c586fdb1a26e11b1a01951b14a5a40b12fbdbfb1062ec8b0d2ee23b0a7326db092519eb076dd38b0594173b03ee8f2afedceafaf7a35b8af6ade8caf5a01beaef48801ae4cf411ae0e0b74ae09661fadda80f8adcf72ebada7956fad59d44aad0f32d5ad0b0da8acb56b5fac9fa023ac9ab39cac50f999ac2f58f6abf2ec2cabd87a7dab99d814ab826085ab44faedaaf4824caacf9c70aa93b566aa75fbc7aa5f12aaaa2e95c8aa1bd188a9d212b8a9c359c0a9c20269a989727fa98398f3a954c517a946d5aca8b3ae99a8897697a888765f
  | 6, 14 => 0xc070a348c05fca4bc03ed133c026245ec013bb33c0115246bfb47d19bf2ec3e2befce039bec685c2be15a683be157cabbdfa5249bdf559b3bd7f55ebbd68f4d0bccc1bffbc4fe7f5bc48b084bbfd91a7bbeebb1cbbe99ff6bbdb7d12bb37a523bb06dffabacc42f9baa6b062ba9697f5ba82b152ba4015f4ba346190b9cee9f8b98347cab91288e6b8d9d61db8d8d8d8b8cf992db8a170beb8a03c6cb87a61ccb877bcf7b853a286b83b4c9fb810369fb763de43b6f269b1b6e6a108b6c08047b6a8db5bb66d692fb63d8776b630e526b5b90ca3b5a82bdcb574b6a1b5400809b4f221bdb4de2b96b4a24706b45d4b20b459acfab4346eecb434601db42da63a
  | 6, 15 => 0xcdfd02b4cda7723ecd601f3dcd150e54cc6c702fcc607374cc1b0ff5cba49ca0cb4022ebcb2fb928caecfae6caeb9b70cab245f2caaaa58dca8b9f7aca7a46caca2d055eca19e8ccc9f06c15c939b27fc9398b9cc8e7fd48c87ee576c85f8551c8437500c8123b26c7dbf01bc7d897a9c7c87273c74d6610c743236cc692bde1c61f3d79c60655a9c5fd5e6bc593066cc58e3f6bc5767f7ac523b194c4fd7ae0c4b3f15fc492daffc4651f01c45ceee0c3ebe547c373c35dc3448d2dc32c3494c315fde2c2fcd5dac2eb25ebc2c0fa54c2bc93a0c25e6102c255a32fc22de39fc212a738c176fd74c15ea773c126196ec11888b3c10ee1edc0cd3770c0920075
  | 6, 16 => 0xd96fbea0d92989bdd8e66236d87adef8d82c239ad8035d24d7d91963d7581097d6e03414d6d9003bd6d3e515d61f3003d609916cd5fbc634d5eef9cad5ede292d5d00d53d59e56b2d58eb930d5690508d4f8d4aad4ddc7fcd4c88be7d4c085fdd483bf89d46ed7e8d4516868d4514a98d43e90c7d43d47ebd41e9489d415de9ed3f250b1d3f1ff27d3443281d3225edfd32242abd2ffdc7fd26f14f4d21f5a97d1ddd35fd1c5a1a2d18e0737d185c0f5d161a9ead14c0bc3d1260529d104bb79d0826a55d0683dd4cfe19cc8cfac1d1fcf54d149cf4d317ecf4bcb17ced57ba7ced06081ce93469bce7c5296ce5c1ebbce2a8a63ce1dc8c9ce132102ce053d60
  | 6, 17 => 0xe5bd2872e5a082d1e596a70ae5519088e51f0fa3e51701ade505fcc5e4dc52b0e477a166e44106b2e3f1c5ede3b4b723e334ff3ae3253131e31a21c7e2f3729ee2f2ba58e283b555e262014ae22d262ae20761abe1fd7feee1f00fbfe1ce3c1de19fb2dae161d4e2e15d96a3e0dfe1bfe07c7bbde05c5bc8dff51ae1df78c8a8df71f0e7df1583acdeddbc76ded069d8decf2359debb27d4de9a69cfde73f250de339acbddd391e7ddbee5a8dd92a514dd60da2bdd5b94bedcf21790dc95a83adc8aa770dc1190c9dc03ad27db9a6e40db8e4254db68c6e5db64ddeddb64790ddb58d672db2b33cbdae0771bdab4de7ada14dabcda03dd17d9f9fb5ad9f65986
  | 6, 18 => 0xf52ebca3f4c57374f4be49f6f46b506bf45bbd1ff437a56cf42c5ba6f3de0fe6f34718d4f32877f5f2beae2ff2b852c7f2763dc4f2385600f216ff64f20c17daf18bd8ecf1750596f167db4bf0d0d5daf0cfafcef0aac9f2f09dcfaef009c34aefb7e551efad403aef4ea1feef22032eeeb95814eeb213ebee9183c3ee7edb5bee70be08ee6e57a9ee46e2d8ee23d08bedf013deecba8419ec448b46ec35fc6aebefbe7aebe74499eb3883ceeb299d55eb20b322eb0e089eeb0cd6e0ea65a2bfe95bf40de95a0973e8f80c1ce8cd5146e8cc2b3ae8af74c8e8800051e8134a83e8063eb6e802e826e7796d93e74c990fe736159fe707d935e69b815ee6243c57
  | 6, 19 => 0xffc21017ffb0d7b7ffaa177affa4edfbff7d737eff7b3cefff4ea662ff4d01f5ff246985ff0fcbb8ff0316fafefac24ffe80f1f0fe560c07fe0eabd9fdf6ddb0fdf472a1fda84878fd59e929fd066cd0fcc34916fc8408ddfbeca1d7fbbb58ddfb3b3221fb3b1451faad2b10fa841a07fa52ce0cfa438e44fa114ba6fa0f9c6efa013b57f9deee25f9b47882f9860e9af94acfaef9084673f8ad8fe7f8a879e7f7b5ea12f7a692e6f79af572f7317530f70c4724f6aedf0ff69881caf686f241f6825feff6633cfdf645591ef637757cf6374b34f62b4b74f6296e59f6163552f6135ce8f5e0b8fff5a0b63ef57d1054f56b55ec
  | 7, 0 => 0x672c3e80644efc80621d8240620bd3c061ec7a906094b0a05ee8e6e05e596b505c6c8a205c0e5f605b329cf05aa94bf05a5dd660584e5c605810d2f057823330573298d056af0ba0567fa51055e9a90050cdc2204fa6d9d04ec2fca04ddb57304d4175504b1bc0e0478c491043f6445041424720408974203d7f99c03c8775403b1e82a03afd081036a74280335143e0331cac602f9ec8602db817802d61de202d3625402c57eb2027a6b3d0265ec620253480f023729040229321f020a349501e1719001dfe0b301dd076b01be086c01bcd51601ace7900188bf720186bbbe012a4ec100c5aea200bcc88900a0b27c0059d3fb005285830025265100114778
  | 7, 1 => 0xd152e4a0d0b05da0cfdf2310cec1ba70c76b2fc0c5f52d20c4ef20b0c1de1fe0c1b94cd0c0600430bdcd57b0bd00f4f0bba67360bb355150bac83940b9db11b0ae4e73e0a9cd3050a9645a50a839a020a7344020a6f545e0a668a080a5db90d0a51d1c70a5133e10a4e06c40a4b0a760a2632930a200d4a0a1992710a01adfb09f0a3aa09b242de097f4255097a53e00971eb5909309eed092d9a5f0918ed4008c6990308c04d1d08826e6c088051fc0853b25d08436986083381a50825ce0e08198c99081475360812e9d208028ac807cb813407c4a82307942f90078c515207690b4f074a9e19072330e406e09c4206d1977a06a71773068d4b130682030e
  | 7, 2 => 0x140640e713b6ff7f13b639f413b00349138eec7e138bc72e1335f19a131aa0e812d6319e12d17d7312c399d112b7be2112890f441274662d1255565b1229b727122391de121028171205328f119dd04e1182c6e91174cb241149f222112ec5f5111b7f221100bba2108dfb001082e40b106602d2105d6031105736f1102d5d291012c72f0ff89f480fcf05c80fcc143d0fb89c5c0fb57c4d0fb19ba80fb0fbd70f8f22d10f7f57400f6c8fe30f5e8c8c0f4d50c40f39a9d20ef2837c0ed51c0e0ec4bc360eb3ce750eabbbcd0e82fdc10e25de390e17fd410ded9b600dea41370de5470a0de050250dc46a8a0da37dfd0d4b6ee40d2f75e70d223ba40d16ec7b
  | 7, 3 => 0x1ca1fc5c1c9385c61c92106b1c59b8491c3932451be90dd61bdc203c1b8f4bc21b4255d41b3926621b350e5d1ac426e21a8dde0a1a76b50e1a5f09bd1a5695661a0a201f19f7a8a219f1274919ed676819d3606619bfab7f19af0e96197293191937c60519324a89191c880718ac88f91893c35118917f9418889a7a185ae1601850d39817ebe64817e758dc17e17fa417e0543f17cbc60d17beeedf17bee38a17bc20f017b900e117919cb61782dbd417744cf81772d462176707ad16e4f06916942b501672636b166f327f16031c4915e3d4b915befc2915b8d2ee15613a26154ef378152d86e314e8740b149a449b146f7d5b1425a52614236703140984d7
  | 7, 4 => 0x2328989d23219c8522f43aa022e4e37422b12ef022b0f35f22877ab22284b333226fc5be223ec96b22272e9b2222da9321f0ebfc21d6d25821af1e0a2193e1a32181d30c216f8e3821677a512161cccc215485e02145779a214525f5213b82992118d8ca20e5768320cb0c8a20b14afe20814bc4207c3c6c202d9691202b40b22014b88420044b421fe54a321fcf4aa11fc1b3651fbd0bc71fbbe0da1fa9b9161f904b671f72fc451ed3372d1eb906901e99e7201e9742441e90cba41e7778011e56cbc31df3a9141df000af1de93ccb1dd645d51dc7c5df1d9ebe2f1d7fe65b1d74d0ba1d64beba1d3526381d1a31a91d11d4f41cbc6c011cb356241ca71189
  | 7, 5 => 0x29ebfa5729d7aeeb29cbf64b29c9cb4929bfe79b29979e4e297400f8294cfc67292d555f292cb8d429230497291bc8c328c5433128acc3f328908bb72870857728559e252850803028412658282ec36b2808992627d6774d27c22b5627b96f1f27872db92773e4862769357d273c4f3c2739c3052730f4cd2724f3bb26f3e09026e2372a26bbad5026b85e4826b01136269d04852683b2fb268316fa266d2ce4266204cb25f87f7325eb7b9e25e1efd825dc9c2625d9f48e25b6ee0d25836aef256a2da72565128125613c15254f9c34251cb87a24f3d61424c45f2824bff095244697012431381524308e452422aaa323b0b507238e4feb237396c42345d171
  | 7, 6 => 0x30fab30230f1220030ec4ec230dc60d230bf5dbd30b5147d30a9414830a656f9308f3f3f308ead5a308a8d7e305bb512303247ff301c9a442fcef3112fc1b40a2f953ec82f5034ff2f3d7c162f2d333f2ef0ffff2eee210f2ee6a1a12eb1aa0b2e80ed852e80e4e22e802b212e5969022e5701362e54e6e22e19d2062e19b6e22e08640a2dfd8d012de3d37c2dd5e4112dca65fb2db8ca292d6929782d48cd4d2d1da2cd2cfd4cb22cf5eb502cd99b922cc6b4a22ca054372c60eef42c42fb072c028ebf2c002f4b2bf466b42b8962062b7e36a02b77caf02b343acd2aef28452ae868082ae6ef722ae33e892aca669f2abf74ef2abd67d12a9e670e2a71985b
  | 7, 7 => 0x39f5ae2a39bb472c39ad638a395f96ae39473ca038f9f1d038bfc9703887ec9c38879a073865c14c384956683821731d3809d1e037fd769b37b130ac3799ffed374100aa3735bf5a372231663700f52a36fc90e836f1a5a336f03f6536586b76362ed30d35e23bea35d968a535bfff7d35bd9f70355a85df354c0f9d3532e67c351634a534d3ac5d34835fc4346c53a434647388342730a5340e40b1340c055d3403b3df33e9102333b8d61b33b3dc6c338b145733598140334ba8e4332ff0823326b3bc33102a5c32f5b1f632db9deb32c69f3432b0148932ac8e81328aacd0326889ca324f8518322a4df631f3ad76313194053120f069310a34483107d3ae
  | 7, 8 => 0x435368dd433fa33f4336437e42e48510426ac36b4266a4e9424c63d0423d3c4e4222f01b41eec1fc4197cdb1417c5d42417ae7e74177097541588a4440e17c7f40d524be4038f65a3fe11e263fe0c39e3fdd96333fda785c3fcfecc43fbcee743f96f1e83ef14cd93ee60e733ec683df3ebf5c103ea9be103e245d843e209aba3dfd6b8f3da80a963d7093d53d68e4823d1bc8603d10b9f73c9f81c53c4e2a8a3c43a1fe3c1d557b3c10696e3bfff8103bf3ddfa3bd23dc43b9f76a43b92186f3b4f8eac3b27d3a13b1437703af9bf113aca73853aaffb383a9e17353a9cdd1a3a99cd023a8e31643a84352a3a5309ac3a48df3c3a1fbb533a046aa139f7320a
  | 7, 9 => 0x4a5305234a4de9fd4a4282984a058ddf49ffafd249b6faac49a0cb71499b52454988577f49693c0a495faea7492e513d4906e25f48fe15a548eaf00048d0566f48b2d4b048ae4b264897f0584888af374887d501486b9cc54860daab485598bf4830af334828eedb481bd5564819470e4804f0f947b74cd34798997147960fd4478a6e5d4778a60f471e576f471022a146c5dd0646a5aa934697f60b469151e1469007da466a84624600690545cd2be045bd00e645b5059c4599525b4591ff1b45638a25451b6b0e44c5818044832bf2447f4c80447ec06144637b7c44462f2144290d3c4421a80f43f8662a43bdd24743bcd98743a70ae54398ddee436960f9
  | 7, 10 => 0x5073a025506f73195048c82e5047705c503e3f22502eaa45500cce505008758d500332434ffb3acc4f968dac4f84e4414f75793c4f5a6fd74f3f67de4f09552f4ef1dd984ebdb7684eac70544eabf50f4ea8e2ec4e8def1e4e7421054e5a8cf94e40162e4e2ff7f04e2ee3624e2e2ce84e162c9e4e0fa8f84defa2b84d8edfa44d6d7cb44d62d0cc4d19e5974d121f5c4cd2cb034cd1a6274cc3be474cc021bd4cacc4fc4ca38ea54ca19e834ca0b7c64c8244f54c7f88724c08940d4bfbeabe4bef9b8c4bce73ae4b943de44b60c5b44b5abdb94b59e9114b4480574b39c8124b3060ba4aee95694ae9d66f4ae809a44ac954934ac781234a7819a44a6b23fb
  | 7, 11 => 0x596cd661595711a15943b16558fc930758c7185158bd7e3858ab8d105892eb4b58304ff0582eca5258224c15580aba22578f1a45578136a35778fdd0574a3c0757323b6f5718f8f75710d06856fc166256cd3b8556c28bb956ae68fc56951586565e118d56337c84563267f65593c9de55816693557784d6553eb09b5539a68b5522f61054d939e754ac508054617bf9545cd27953f6003c53dac537539fb7ea5396cc885373c67b5350cf73533d603a5301c4ca52f219fd52d59a1352bc8da352b2351452996d675270ec6c523ac82c52352cbc521859bc51ccfdab51c24eaa51a7318a518fdc6151790cd0515b0c33514d96cf50fc0177509f8ca350816807
  | 7, 12 => 0x601407685ff7d54a5fef18d95fbe902e5fae7b465faa9ff55fa2262d5f597bfa5f4dc09b5f1912f05f084a655ef22cfa5ed1d7c75ed0c0195eb288b65e88f3ec5e86d97f5e7bfcba5e3900465e2b0c335e1f89135de69a595da183575d8ff6bf5d75ad0c5d470a605d42352f5d10e5535d0c7e285cc01deb5cb2738c5caae01b5c90af7e5c8c99095c59178c5c47f1045c46243c5c4539315c44b3105bfeb0c05bde49cb5bdb091e5bc475985bb9c0fe5b99bffc5b8d4f6b5b6d297d5b3c93485b212d615accf53e5abb7be85a9cf1fb5a96d7c95a8e64465a79a54a5a75721d5a656b815a5f46385a4b484e5a2799af5a20f6e85a107d7559d2e0925970d775
  | 7, 13 => 0x686734ab6845e964680afefb67d6a2c8679a9a75677670876772202d676f473c675d008e6742a7d36724a5556722c013670a5f7466f7795566ae5133668c78806671fa716625159d662141df6603f64965eca50865af630c6599d4446555e60365448388652bc5bd6506604864ef0a7e64943412645c98eb644adac264428297641d01ce63e8e7d063d45e7463c6203c6390d3ff6383c832632745226305ed4162e9c1c962d8cb5d62cb7f0262b0a607629c0816629b960b6287a976628562b1627d29de6262777d6245d47962415fa361bfa8be61ac1b6261ac135561a7f2f161959ca0616dfee3616c99a261597ca760a9d91760958030608a602b601d50b9
  | 7, 14 => 0x6eb51e9f6e9f0d0f6e66b58a6e6656486e550da16e3d60666e3433cd6e2912af6e1080b46e0e8d8c6e09f0ed6df716036deaba066dcd307d6dc766ec6dc5812b6d9d58d86d939a626d89a1566d7b8cdc6d60d6bf6d25116d6d2479296ceab7316ce2ddcd6c9372ab6c5e9d666c55ce416c453e1d6c3bd3fd6c30dafa6be3a51b6be1a7606bab9a0f6ba8875c6b6f4ef26b5844706b5255246b4674a76b3017626b2ac9b66afb3f026aecaa166ae458686acf03966ac4e77d6ac103f16ac0678d6aa680f36aa02f9d6a9f8caa6a8b8af16a7461816a61a2966a41b0736a01125f69a94191699d8126698f8f7769548d2469506ea26944a17268832f49687c0e71
  | 7, 15 => 0x765f42f575c905bf75c117c07581a3da7571a8db755c77a17537454075319faa7527fdbd74f972b174e4177e74bf00757480e8b0747932367440dbf17412504373e5a4f873d7e3bc73c9e75973b1119373a86ee7739605b47394312f7371dd9673609e9973241c627322a3cc72f25dc672d87a3472b1197d72a64171729292347289d0a07283f4cf727e079d724243a371faf6d871faf0d171d3a02871afb552718e72627162bd45715adeae71541dde7101265370e8ab9670ddc82b70cd5ae470767187703bd37270065eca6ffe0dc56fc303256fc2e2136fc1dd5d6fa224ac6f9d17036f987e2f6f8df3716f72cbd06f6efb416f508a4a6f2eb18f6edf7c9c
  | 7, 16 => 0x7ca027e27c9266867c8616337c85f1297c7e1f537c6b304c7c3ca1177c34289a7c1e4b627bd9c1ce7bb3936c7ba6e0cb7b6af9b17b5ee8917b483cc37b38ee6a7b07922d7afa5c747adde4597acc2fde7abbaecc7a9eb29b7a966ff47a8096417a5e8d467a4f336e7a2269da7a0eec327a02aabd79cc443a79c81d30798d444f7981f19c79732626796641d9795752d27928a430790a25d578ec302a78ebe05e78d0df78789e7b0c7877a19e786dfc597862d68977d2564377c666a777c0a3b577917805776f492b776a2b5377540ede773a431a773a3b4c7732362376f54e9076e3013076e199d176dea87076b692d3769f1642769ada32767a08517669dadc
  | 7, 17 => 0x8394a9d4838cae8a838237c8834c2324834bc157834619258342e145832f88fb83079e2782e87a7982dab29782c9e5be828ebe06827719248232e66482045bf681b1675e81a30f9181a29664819b4b08819a19fb81957b358176b02c8168cc8a8167be348160c73d8147aab0814109e7811da4dd8119fa0281116368810ac0a180fcaa6180c6784c80a2987a8077f71980576af3803b48607fe1132b7fcd9c997f7cb5047f5b88137f348d087f18940b7ef423fe7eeda02d7ea436517e9f37be7e9acbe47e78e3fe7e6bc8717e6b005c7e62c7897e37c5be7e151cff7de629e77d976f1c7d80f6937d752d6f7d6f894a7d6e9ad67d15484b7cff47577ccd8205
  | 7, 18 => 0x8ba78b6d8ba1dbf28b99d0bb8b933bf28b90331e8b6acf598b5058e28b34a47b8b3305c98b226ac38b07fee68abc62618aa94f158a7a9db889fb74e689dd480289c7447a89c21aea89c1bbc689bbbd268998ffc989148cd388a9727788a8d2a68898b694888b0dc688899d1c8856635b8820d241881a721687f2956287f2185f87d4a50f8778745f875a1cb3874a584a8738119c87276c6e872441bb86e3b0dd86d5be9386d3c06a869ca762865f7def864345b3861a8582860c2be6860858218602dca985b6fcdc8574e55285721f6a85437c808515b8cd84eb872d84dd20f184cdc56e84aaecad8495622f844f1631844692f584439cc983c148a483b377ea
  | 7, 19 => 0x91d7069f91cafb8a91cac90e91b3d82e91a4fefe915f3b55914b6f69913313659132cadd911fadd9910a122a90d96db890d490f590914d1990830544906c0573902116718fd91ed38fd08c178f7bf8f38f74626d8f58e8148f4ddcde8f295bc48f166a708ef1cae28ed3aa658ead3fb68e9c58c18e902fad8e6b87e68e6302838e5910f58e4b49138e46ca478e2a20bb8e29d7d78e15b8678de04ada8db72a9c8da5d4788d927a558d81b37d8d7aed198d7869e68d76345a8d6b11088d3bd3218d246b6d8d15c3858d0a84aa8ce25eba8cd8809b8cb905758ca1dd548c8ed1078c89107e8c839dfd8c39f18b8c2dc8698c120b358bfb7f838be58ad68bd6858c
  | 7, 20 => 0x993ef4b5991a12f198dcf24c98b9ce0b98b3b7a9989f5ef7989a6e7d9897bb25986e80b79836ef269822b92b97ef9c39976931c79768b5499752bd69974d8840974a5a39970f84cc96e7d77e96d72ef99677bd2a9663bef3965c958996517699964ecda79606734095e2991095cdd5a695c62ad995aba284959ee858957c0518955cb4e8955a7cc094e8795694bdf94f94ba1057949a118394872291944b4964941fa7229400e2b093da0a2093b95ce393a84ea1938d5b4793757c6c936a0d269366975a9350940a934f2dc4934b8bf09340ec709323bdfe92acd3a99289a99a9281b4d3927e36f2927b06c79274f2959270e190923924e792104e74920eea06
  | 7, 21 => 0xa0be116ea07c696ba072054ba06bbb55a06a0ba9a03a73baa028cb9ca0037b9c9fcd5d299fb4b22a9f7eb5b99f6457389ed42a8b9ed140a09ea6c2f29e99c5e79e9849ad9e7b41be9e6f30de9e6e1c509e5b2f2f9e5912e49e2dbe589e09f7d49df4f9a79dcf7e389dccd3d09d72802a9d4552859d3c54e89d185a189d14bd429cebfdea9ce503cd9cc2af719ca75a479c926e6c9c8ac0209c87a5cf9c6f54319c6b6d939c27b13a9c14133a9bea9eb89bd8bd039bc071759bbb16a49ba8ca2e9b52b2589b2dce579b0590289af3a5179af215bd9ae2e1f49a5e5fd59a56ee569a399e549a1dcd2a9a1c5bfe9a030f4099eeacab99884166995d02aa994ef3fd
  | 7, 22 => 0xa94b83e0a927f774a91edd7ea8bd2881a84a90f6a82101fba80e2bfaa7df1306a7c38a13a78974f5a77af1a5a778c454a7683111a747b3a1a7454648a7352dc1a73369e3a72b3a68a721479da715035ca7147ac5a70c7473a6f57586a69d391fa69080a9a65571c8a640a41ca5f87e3ba5f26df7a5f1ecc4a5d302cca5cc6a95a54b1580a51f9402a51841d6a4fbd245a4f18a74a48138d5a47ecfbfa4633b08a419fe25a4151595a3b74bbea3a12717a33be304a30a0e8da30914bca2b12677a2785d63a26f432ea24d3e86a24c4c38a22151bea21fe092a204a732a1e7ef97a1b636a0a1687ceda14856ffa13e3f1ca138fd27a0eca533a0cf4c71a0cbc47e
  | 7, 23 => 0xb1514e89b10bd7a2b0ec7e09b0e236f3b0c810ccb0b8d335b0afa203b0a168fab09a7092b061798eb03a3b95b02d9629b0041179afedb434afd59b76afb86f67af98b4e8af7ea0c3af7e5c2daf78aea8af2498e4af0aef8caedbeef0aea16477ae8e3c58ae8d1ae3ae8c1e47ae45eeb5ae448bcfae44786dae43e66cae40f7faae0e0b74ae08364cadfaec91adcd7a96adb0ef89ad81abe0ad818e10ad74bff1ad7136f2ad4fb26fad444677ad400959ad1760b6acf4fbe3acea1909acb391a9ac9ff135ac6d534eac4ef3ffac3bcc57ac0d8531ac08012babcc8859aafbbee0aab8de38aaa40444aa6a444daa6547cdaa18c738a9ffdafca9f47719a987160e
  | 7, 24 => 0xb763f319b763de43b72f4b60b72bfc32b6d67a1db6aacb56b675ad37b6468ad3b645a547b6355c70b6187b80b6108d99b5e1844eb5ca4c10b5902909b5784485b556e661b54a1540b541d441b533f09fb52fe6ddb52bb7ccb511409cb4f848e5b4d28f2cb4b63368b4ae3bd5b4a6978cb4881007b47bed3ab4728320b453e18fb4265a72b413d836b4122ae2b3d27f62b3c5e788b3c24a54b3ba206bb3aebd22b398c0aeb36c0fb2b3667e10b35f22cfb3568d6ab341a868b334208fb3129c5ab30ab7f0b2db4104b2a00218b29c2d66b28cc84eb28503beb22e5d43b202c251b1fdac51b1f7fbadb1e34f28b1d56b86b1a60c98b18017d5b176d427b16daea2
  | 7, 25 => 0xbe36b069be16890ebe04ba19bdfcbc5bbde508e2bd9d384abd569d44bd266794bcf03cf9bce537febce0ee17bcce74a3bccbccecbcc92f26bc7607b4bc4e049dbc2fc6b6bc1fcf15bbedd746bbecc5edbbdea910bbce6b82bbbb2494bbb4f983bbab8e3cbba6a554bb9c4542bb887e76bb629a3abb37a523bb35131dbb047345bade97aeba9c640eba606b29ba506113ba3a7919ba190c11b9cec865b9b16abcb9a8cac8b9839c69b97a58bbb9713336b954389eb94d0b18b8c028f6b8b4c543b8a2345fb88ec8b7b87a7005b86683b3b864fe22b85e0dceb853a286b8111ef0b8110090b804a938b80431b8b802dc33b7da53abb7be5aaeb7ae802ab791368d
  | 7, 26 => 0xc52a3a92c4f4a60cc4f3c18dc4f09b0fc4cf5180c4bb59cbc4b44e87c48380a3c47ed87dc46caf09c44213a5c4359a57c423096bc3f04a81c3e97801c3e22da4c3c143e6c3bdc268c39e49b8c395e637c35a978dc35a0575c3399bd9c2f6b8acc2d317e5c2c898d9c2c7b85cc29a41a0c244daf5c23b429cc232b877c20f561cc1fd94bec1d21335c1d0ef29c1a1f633c17e3825c157bd32c14db770c1438dfbc10c93d2c1009540c0df4715c0c3705dc0b58cbbc0aa5d7fc0845665c073f7a0c01666bdbfebd318bfea19b4bf8fc338bf8928b0bf7262babf71c2e9bf6dea7dbf1f539ebec4b84bbeb104f9be9f0fa5be937088be620e8cbe54e56bbe4929db
  | 7, 27 => 0xccc52a17ccbede5fccaf2f41ccacbfb1cc9e75e0cc2a050dcbc8b130cbc145bdcb8775b1cb76f68ecb71db68cb70244fcb699445cb5b9707cb5012d4cb488ab3cafa3d40cac05273ca7c096fca5242a8ca17292dca08f644ca011952c9f3d846c9d81675c9d473bdc9afe55ec9916261c966dd57c93615f1c92b194cc928cbe7c90f068bc90c165fc90a5e2ac900de10c8e2cba9c8c49fe9c87ee576c85246a6c82a4e78c7e93d08c7db80e1c7cf9c77c7b9162ac7b58e37c7a82444c775e74ec775477dc76ab8eac722d832c722c4afc71fc81ac6f22494c6e14c64c69e7be3c66c1ee5c62a8d91c5f87b2fc5d82793c5c5fd30c5b0e1c9c553eeacc530b0e2
  | 7, 28 => 0xd3a9581ed3a8e0f7d3953179d388e184d35d4250d3591e27d3571d07d338bdb8d32f5de1d32083d4d2fb640fd2f50777d2e347b4d2d954e0d2d200f6d2c7c583d2c53f02d2b6b026d2b65212d25fdb2ad23889ebd2310868d1f4f67fd1e84d7ad1ddd35fd18042d5d17225bbd0a665b9d01d5aded008a737d000bef7cff9707fcfd9929ccf933ecbcf8adf10cf7ca7eccf73c5f6cf215bcdcef7f5b3ced1b316ce8368cace4740e0ce450d2fce43ae61ce4058d3ce317d5ace2e5755ce0a5812ce027b8bcdfbffc3cdfb0190cdebb28ecddd351acdc18071cd9de1f5cd65b544cd58f545cd4803e3cd3fd826cd3ae17acd2585cccd197cd1ccce8c07cccd1d36
  | 7, 29 => 0xdb37e26adaf1b18fdad6deb1dad4760ddacbece6daa4db9adaa3ea24da53e6fcda5196cada1a3f7ed9a58b3ed966a9f0d95b6233d8f816a5d8f56457d8ec8c0ad8df48fdd8cd705ed8af5abbd8ac13ecd871e3f2d82c09d5d823951fd81a38fcd80f3bc1d801ed6ad7d9efbed79706b6d78d448dd7899138d7802c80d7539f65d73f0427d734ab98d714f781d6d828a2d69eb6ddd6827ea1d647910fd64732f5d6135f59d5f72ec6d5ce2eafd5b44c55d5b41e40d5a9ffeed59a8a9ad57be9eed573dae1d5477b7ed5443201d5220327d4f171c4d4d7f2d4d475a5e5d466f399d440f37ad4138bfad3fcff7dd3eac63ed3e55fd7d3d9ab78d3d3e2c2d3cbe778
  | 7, 30 => 0xe27b5cc0e278fb6ee2785dd5e27552aee2466b55e2435519e22f2387e1f14a83e1b9431ae1abb9bde178769ee162ef24e102d5cae0e1b77be0e0bbd7e0dc51f5e0cafb5ae0addcd6e0aa65d7e09835b3e08a5211e07f22d5e0528bf0e02e78d6e01d51f1e00571fedf88fa2fdf739b43df38302cdf138139df130c3cdeef2220dee4c313dedd0372dea768b3de9849e3de4dbcd2de3eec65de2e2f83ddf7daf6ddbfcb30ddadcb11dd82a33bdd580b4fdd4c907edd2a8101dd2587bbdd193586dd09945fdcae849bdc5c95d7dc56894adc496d0adc46d9ccdc447f56dc15be7adc054a56dc04b77edbda1018dbba7fffdba90328dba5c180db6dff49db3dab48
  | 7, 31 => 0xe9e08265e9b07041e9a43147e9840b59e94bd022e9191212e8e53c0fe8d96715e8ce7feee8bab8e2e8ab8ca6e8a7455ee89fb0f7e8764198e8756799e866f3e1e86005fbe7e58adae7db55e2e7c7a543e7bd6f55e7b0b62fe746d5bee73905e6e73402fbe71705cde6f6866ce6e4ee01e6cd35a2e6aded8ae6aaed47e6792921e673c6dde645ac2ee6341ff9e62acb36e59ac286e58ce943e54da510e5423ef7e5419b8be531cb14e50d3a86e50cd6afe50bc1f0e50845f1e4966ad9e48f5f95e44a5e60e42d1ab6e414a759e40d1f0ae3e26edde3b83e5ce3866ba8e3518b52e34dadace2d0f16ee2c0314fe2a82170e2a22ed1e29557f5e287ab1be283c095
  | 7, 32 => 0xf0be3d76f0ba83bff0a863e1f0a7d2fdf07d3df4f07522b8f05897d3efae69a2ef95be8def7db586ef57b8faef3f8a25ef2c4c96eefa0b00eeb213ebee874af1ee6efb64ee35efacee35adf1ee2ae944ee297679ee28865dedff4ae2edfe44b3eddbee4dedc90ab4eda96069ed3bdb6ded2d3eceed28112aed105b43ece2987aece046c1ecd30ed8ec9cf801ec99ef6dec65e546ec4ae460ec309f4aec1d97a3ec1a7a9bec15bfe8ec0546f3ebb44423ebb2e6e3eba52384eb9e1ad9eb9e1840eb6474eceb5983d4eb44c916eb00fb13eadc87a5ead47602eacca4d1eabefb5eeaa78c21ea74fab3ea5b94ecea4a0cf7ea44fc3cea181b8bea04d650e9f1eafa
  | 7, 33 => 0xf9008fb6f8ffd0fff8ec2452f8dbc959f821a1bdf7f54a0af7de38b0f7ce0057f7c43d1bf7aac0bdf7813a1af768559bf75b3d8ef709df5bf6da13f8f68f2ba7f66671a5f64a1ac2f635a2a4f62f3c0af62b4b74f61f6178f61cbe91f5ed84a4f5dbf51af5471d38f545a6acf541ce0bf535e655f52ebca3f4fbd527f4e61d0ef4d2a7daf4b303e2f488d54ef477dc2af46a7c83f42bd9dcf4211c37f41c0488f3a8a818f3a77070f396896af38d6f6cf37209e4f367d1f7f3031826f2d02965f24880d0f1fe0360f1e406f9f1e257c1f1d27860f1d1c3c1f1a7b5dbf165d328f15d8e07f136cbbdf1338859f12742a7f12036a8f1167821f100029ef0faafce
  | 7, 34 => 0xff0402b5ff0316fafef48d3ffe7e7e7afe770e46fe69f639fe5fe604fe578666fdf307a1fde62626fd90ee05fd8afa16fd676c26fd64db27fd03f230fccebbc2fcc6eb4efcbd4b15fcb869f8fcb0afc1fc90f639fc34fec9fc24ab7bfc1604f9fc02cecffc019be2fbc1bc8dfbbcb1d0fb98a968fb8694d5fb77b89bfb6b568bfb6ae941fb50f6a5fb2e4632fb2abd33fb26bad0fb157fd0fabd418afab0dfb1fa9e4b98fa9321d7fa8f4144fa504f7afa33b007fa2f0f11fa2bdd19fa11d0d1fa0187f4f9fa86f7f9f2d9eef9a363a4f997bd61f997820bf989d721f98630cef964d1c6f9592829f9502422f94176f9f93ac6c2f93a5051f932c89df91a8189
  | 7, 35 => 0xffff0634ffc21017ffbe385cff640b3dff486099ff0a3806
  | 8, 0 => 0x17237154169f5cd9168319a41599e57a15303b8814e281d514c25be713ec0a3313b478a2133606d9126f593f11f546a61183fcbc1106cdc710bcd6ce108a8de8108a262d106602d20f970d4b0f88aeee0eccb7400eb2ba8a0db6ae630db3a33c0d4c5b2b0cda57470cd4669f0cc8f8e50c56f7340c11c00d0c041eab0b15b6280af1fed60a5133e109efeca509d69a7109c8d28f0970372308cb2a350801277907a3890607852a5a075d3abb07540f0806e4120e06940e5505c078cc0544cdf604be9b5d0499b2c10426a54103edab4903e5727602f5fddb02c7e1c60253480f020fff7e01dd076b01c0cf2f019bcd0d0185e19d01737d88010c7f3d00f26ece
  | 8, 1 => 0x35895b04352ef438352b3a5934d1c21a34bd92e334bca48e33641e9c3357dd2733513a60327c9e7a3263f9b831c32ec3315f0dca30bf5dbd30b17a1b30a941482ff1212a2ff00c9c2f21b87a2f164a2a2f1583e82eb1aa0b2ea7d59d2d7c3bfb2d6782ad2cfda1512ceb381e2cc710002c8995d12bdf030a2aa950482900b4f728f2496d28a5bcb4273fec7026dddbc726b6092925956519257200952547379b2538d78524c639ab24c4815c248349f2241a19e723937e8522f2b39022b3913a21d460ea21b44742212bd532204508b51d42c60e1d3ebfa81ce606691c3bd1d81b9b06e31b96e861196939d2194d07b418ed5c08189246be17c02815179ba568
  | 8, 2 => 0x56c7b29455fdc57d55da71805516b86d53fc1e2653fb90b353ebb6ee538ed0be537f76e652d41b9452b2351451bfab7251bbbb7551a2f1b550c1bb7d509f8ca34f2308104f01e97c4eb1e7524def43ed4dcff4e94d2f3c8a4afa316849d837ae492e513d48be36e948a30f48482cc71147e5621746cd9c50455fb1d0452bb7f643cfd02243cc419642de0743417604ab411da5b740b9cff8409f8ab4408d44064038e3474026c4993ff1a89f3eca17bc3e7442283d9cd9ed3d88f5423d7b1e3a3d4e78a53d41059b3cc117773c5cd0913bcc4b8e3b6b92a33aefec363aef4c653a9cdd1a3889bf72386dc67538495668376a4f6936fa74a835db239335a83339
  | 8, 3 => 0x7584e273752fd4817500c0a674e1c74f73f742fa73e927a1739f2b3972f58c2c71e3fb2171cfa26f71a8d4f070227bd66f36b6b86ee55b736ea16f056e04382c6da913f96d97aec66d7b8cdc6d6ed5cb6cb455396c96dad26bf5ec266bf2d3266bd02c766afb3f026ad542766a2f9d676a0e5a806a04d46d686021f6685bd80f67e36ec2679b211f67360e8c6722ad0067108e52664a2e4d6608c41365c285b8655e0be16521bac36438425e63e020e462a0b64a62740fe862125aeb6131850560f5b64260965ffb608a602b605485336013f4555faaa4325ebd6c475e471a635c5f40f75c5597f65c4884d65b7badac5a910ab558652e3d57c4634856cdce4e
  | 8, 4 => 0x902d5b0c8faa1b9f8f0950aa8f0252678e3118c78d8425078d452c7b8d29a2818cea63e38cac4f718ca877188c5ba5cf8c53b6888c0b847c8b3625d88b3305c98afce0bc8969c355895dd9a188c8f86088c3fb85881c49d6878389bf86bb27768646d6de861b4d85861a5c8185db4289859d96c6857f37778513d73f84fccbd183d13bd9836cb1a683490ab082e694cb824f20f681a2fbbd816c4ed8813e6f72810644fc8077f719801c3ae380067e947f2d59fd7f1e4fa97dd7bdf57d57e2b57c3a52057b7c8fb07b4367897a98c0657a076bf279ff8fe979fc07f67985c09778e4f5a2773a3b4c76e1ad9c76b73a4776abcfae7673e45e76374ac775a33707
  | 8, 5 => 0xaabb0592aa70fe3daa6baa8ba9d2705ea9536d8da8aceb64a7de7870a77db8c7a7787976a5ef21d7a5dd0329a54e664ba4c9dd97a42a80b8a3ac4ce7a304b735a203df1fa1f4e361a184c90da156df12a06ff038a04f7c21a022680c9e626cf09e60f45a9deb9d439de491ff9ddb52d89d3b975e9cee05e09ca6bdbc9c6b500d9c4dfd449c26fc249bea8a5f9bce994c9bca85189b0e75849b0132a19a8d182a9a7af97c99d4553f9972845b991cda3d98fd6fd798c8770b97a2ad88979476b89790a9e097181da9966e67f096608734964fc4fc95feb81b956af0e494dbd1b49492ddb293494f8992bd4609917f8e9790dec3a29094369190761323903af60b
  | 8, 6 => 0xcdc54d36cb78c448cb694c08caf302b8cad7f953c9d81675c9ad816cc9ac6cdec92fe007c9123a57c90dcec6c8f91191c82a4e78c7fd48dcc77d5d96c73f73a1c66c1ee5c6579413c638f60bc5547d17c3753fb4c2d474bfc2157f87c1ad5ec7c169a7a0c026c9e4c02126d4c016ba9bbffc49ddbf75efa6bebd2cbbbeb3ccfabe620e8cbdbc8780bd95ab3dbd880469bd4946fdbd15572dbcc844cbbbcf9da7bb5f66ffba11faf3b9daa94fb9a45e1db981579cb8b93da7b800f691b7acf0edb6b375dab5c668b8b535655eb14a7c74b141b29ab0bd8805b0b06ff8afabcd08af8e44b8ae08364cadcd0e94adb8d1c0ad7136f2ad70b361ad1f9a1cacd99b96
  | 8, 7 => 0xebf3dd49ebeba476eb8687baeb7d2b56eb6b0ca8eb406b8feb0b7cedeace13c6ea5d0618e9e3dfc4e9b88a37e9877a69e9430aa7e8a202a5e892c0b4e78c552be76e1fb8e72b167be6527f1ce5685c65e50d18f3e3a3bb46e2ecd0b8e2a22ed1e27df1c3e183f5d5e173acfee1175dc0e010dfbadea4ce9ede49087ede2570bcde199192dc06615adb7c6105db747efcdb2c04c2dad70576dabcacbbdab6ff36da067d68d982c8fbd8286997d80e38fad70ad8e7d69e5019d5f72ec6d58f793dd4034cd6d35f5289d304bc80d2c7c583d271ba71d24ac501d1c37e0ed111535ad0bc3a17d03a22d3cf7791e2cf584eb3cf54f589ce16f6e3cdef7705cddc3d11
  | 8, 8 => 0xfffdfc59ffb3f673ff257e59ff123350ff0a3806fee73185fdf4a2a0fd76da79fcbe9363fb3c38d9fb1f7172fab21684f98cef47f8ec2452f87f3071f8037aa5f6c5c63ff6b22f67f6b00b97f63e7977f4da989ff46969daf452118af3c7c4c5f29f8f19f1dccc71f179c596f0ef3257f0715766f029aa86ef2e9b0feecba126ee9a4055ee18b783edd8922eece046c1ec663512ec4ae460ec01c0eb
  | 9, 0 => 0xf9554771f61649e1ee12c54deab44034c708d5a6c43bc065c0a94172bc1d1430ba47a138b749d50ab40748eeb158ad0fb03b1c5fa4234630a0e1879590600b518302b3d662a89ff75d017f514e31041e46d95771448b58423ef2c9303e51fe3b3ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000fffffefc0000fefc0000fffc0000fffc0000fe00fe00fe00fe00ffffffff00000000ffff0000ffff0000fefcfe00fefcfe008888888888888888
  | 0, 1 => 0xff00ff00ff0000003333333333333333ff00ff00ff00ff00a9a9a9a9a9a9a9a9ff00ff0000ff00fff0f0f0f0f0f0f0f0ccccccccccccccccaaaaaaaaaaaaaaaa
  | 0, 2 => 0xfcfc0303fcfc0303faf0faf0faf0faf0aa55aa55aa55aa55cc33cc33cc33cc335555555555555555fc00fc00fc00fc00aaa8aaa8aaa8aaa8ffff00000000ffff
  | 0, 3 => 0xffff00ffff0000ff00ff00ff00ff00ffaabbaabbaabbaabb00000000ffffffff8a888a888a888a880303030303030303ffffff00ffffff00fefcfefcfefcfefc
  | 0, 4 => 0x9999999999999999ff00ff0000000000fcfcfcfcfcfcfcfcf0f0f0f0f0f0ffff0103010301030103cccccccc33333333aaaaaaaa55555555fffff0f0f0f0ffff
  | 0, 5 => 0xff00ff00aa00aa00aa88aa88aa88aa88fffcfffcfffcfffcaaaaaaaaaaaa0000ffffff00ff00fffffc03fc03fc03fc03ff0000ffff0000ffff00ff00ff00ffff
  | 0, 6 => 0xaaaaaaaaaaaafffffefefefefefefefe8989898989898989cccc3333cccc3333aaaa5555aaaa5555fcfcfc00fcfcfc00ff00ff00ff55ff55fffffffffcfcfcfc
  | 0, 7 => 0xfcfcfcfc03030303aa00aa00aa00aa00fefe0000fefe0000a8a8a8a8a8a8a8a8f0f0f0fff0f0f0ffffffffffaa00aa00ffff000000000000ccccccccccccffff
  | 0, 8 => 0xaaaaaaaaaaaaaa00aaaaaaaa8888888855aa55aa55aa55aafffffffffe00fe00ffff00ffffff0000fffffffffcfc0000cccccccccccc000001ff01ff01ff01ff
  | 0, 9 => 0xff550000ff550000fffff0f0f0f0f0f0ffff8888ffff8888ffffffffffcc0000fffffcfcffff0000ffffffffaa88aa88aaaaaaaa000000000000000055555555
  | 0, 10 => 0xaaaa0000aaaa00000000ff000000ff00ff000000ff000000ffffeeeeeeeeeeeeffffffff88888888ff00ff00ff008800ffffffffff00ff00ff00ff00fc00fc00
  | 0, 11 => 0xeeeeeeeeeeeeeeeecccccccc888888883333333333332222ffffff00ffff0000ffff0000ff000000eecceecceecceeccffffffffffff0000ffffaaaaffffaaaa
  | 0, 12 => 0xaaaaaaaaaaaa8888fafafafaf0f0f0f0ff88ff88ff88ff88aaffaaffaaffaaffffaaffaaaaaaaaaafca8fca8fca8fca8ccccccccccccccffffffff00ff00ff00
  | 0, 13 => 0xffff000088880000ffffffffcccccccc00ff00ff00ff0000ffffffffee00ee0000ff00ff55ff55ffccddccddccddccddffffff88ffffff88f4f4f4f4f4f4f4f4
  | 0, 14 => 0x55550000ffffffccff00eeccaa00fcfcfcfcfcfc0000f0f0fcfcf0f0fcfcfaf8faf8faf8faf8fcfcfcfcf8f8f8f8aa00ff00aa00aa00ffffffffffff8888
  | 0, 15 => 0xaaaaaa88aaaaaa88faf0faf0f0f0f0f0ffffaaaaaaaaaaaa000000ff00ff00fffcfffcfffcfcfcfc00003333000033330000000055ff55ffffaaffaacc88cc88
  | 1, 0 => 0xcccc0000cccc0000000300ff000300fffffcff00fffcff00ffffffffcc00cc00ffffffff00ff00ff00ff00ff00000000ffffff0000ff00003333333333330000
  | 1, 1 => 0xcc88cc88cc88cc88ccff00ffccff00ffffccff00cccc0000ffffff00ffccff00000000000000ffffdddddddddddddddd4444444444444444ffffccccffffcccc
  | 1, 2 => 0xcfcccfcccfcccfcc00ff00ff00ff00cc55ff00ff55ff00fffcfcfcfcf0f0f0f00707070707070707ffff00ff00ff00ffff00ff00fffcfffcf0f0f8f8f0f0f8f8
  | 1, 3 => 0xffffffffffffaaaa010101010303030355ff55ff55ff55ff0055005500550055fffffcfcfcfcfcfcffffffffcccc0000fcfcf0f0fcfcf0f0ff00ff00aa000000
  | 1, 4 => 0x55555555555544440000000033ff33ffcccccc00cccccc0000330033003300330303030303030000f8f8f8f8f8f8f8f8fcfcfcf0fcfcfcf0fefefefefcfcfcfc
  | 1, 5 => 0xff88ff8800000000fffff0f0fcfcf0f0cccccccc000000000000fffc0000fffcffffffffcccc8888ff55ff00ff55ff00cc00cc00cc00cc00fffffafaf0f0f0f0
  | 1, 6 => 0xfffff8f8f8f8f8f8ff00ff00fe00fe00ff00ff00ee00aa0000ff00ff00aa00aaffaaffaaffaaffaa5555555555550000aaaaffaaaaaaffaaffcc0000ffcc0000
  | 1, 7 => 0x77007700770077aaaaaaaaaa88aa8800ff00ff00ee00eeffffffff00ff000000ff00ff00ffffff000000007777777722222222222222220f0f03030f0f0303
  | 1, 8 => 0xffffffffffccff00fcfcfcfcfcf0fcf0f0f0f0f0fcfcfcfcffffff00cccccc00aaaa8888aaaa88880000555500005555fcfcfcfffcfcfcff5500550055005500
  | 1, 9 => 0xff00ff00ff00fc00ffccffccffccffccddccddccddccddccff55ff55ff55ff555555550055555500fffffffffc00fc00ff00ff00ff00ff550000000003ff03ff
  | 1, 10 => 0xffffffff3333000033333333000000000000000000ff00ff003300ff003300ffff00ff00ff00aa00cccccccccccc8888030f030f030f030f000000ff000000ff
  | 1, 11 => 0x5555000055550000f0f0f0f5f0f0f0f5ffffffffcccccc00cccccccccccccc00ff00ff00cc00cc000101010101010101ffffffffaaaaaaaaf0fcf0fcf0fcf0fc
  | 1, 12 => 0xffccffccffcc00005577557755775577ffff0000cccc0000ff00ff00ff00cc000000030303030303ffffffaaffffffaaffaa0000ffaa0000ffff5555ffff0000
  | 1, 13 => 0xffffff00aaaaaa001111111111111111ff00ff00ee00ee000000000033333333ffffffffffffccccffffffff00008888ccffccffccffccff00cc00cc00cc00cc
  | 1, 14 => 0xfcf0fcf0fcf0fcf0fcfcf0fcfcfcf0fcffff0000ffff8888ffff00ffffff00ffff00aa00ff00aa00ccccccddccccccddff00ff00cc000000ddddddddcccccccc
  | 1, 15 => 0xfffffafafcfcf8f8ffffff00ff55ff00ff880000ff8800000f0f05050f0f050555445544554455440000777700007777fcfcfcfcf0fcf0fccc00cc00ffffffff
  | 2, 0 => 0xfffffcfcfffffcfcfcfc0000fcfc0000ffddff00ffddff00feaafeaafeaafeaacccccc88cccccc88ff00ff0033000000ffaaff00aaaa0000ff00ff00ff00ff33
  | 2, 1 => 0xcccc8888cccc8888cfcfcccccfcfccccffff888800000000fcfcf8f8fcfcf8f8ffffff00ff88ff000b0b0b0b0b0b0b0b00ff00ff00aa0000ffffffffff000000
  | 2, 2 => 0xf0fff0fff0fcf0fcccccffccccccffccf0f0fafaf0f0fafaf0f8f0f8f0f8f0f8f0fff0fff0f0f0f0f0f0f0fff0f0ffffaa00aa00ffffffff3333333333333300
  | 2, 3 => 0xfcfcfcfc00000000ffffff0000000000ffffffff555555555555555500000000f0f0f0f0f8f8f8f80f030f030f030f03555555445555554488888888ffffffff
  | 2, 4 => 0xfffffcfcf0f0f0f0ff88ff8888888888ccccccccffffffffffffffccffffffccffff0088ffff008800ff00ff00ff00aa030303000303030000aa00aa00aa00aa
  | 2, 5 => 0xcccccccccc00cc00fcff00fffcff00fffcfcfcfcfcfcf0f0ff00ff00ffccffccff88ff88aa88aa88aaabaaabaaabaaabcecececececececeff00fc00ff00fc00
  | 2, 6 => 0xaaaaaaaaaa00aa00ffffffffaaaa000088ff88ff88ff88ff333333333333ffffffccff88ffccff88fafafafafaf0faf0ff888888ff888888ffccff00aa88aa00
  | 2, 7 => 0xfafafafaf8f8f8f8ddddccccddddcccc88cc88cc88cc88ccff88ff88ff88888800ff000000ff00005454545454545454fffff0f0f8f8f0f0000000003333ffff
  | 2, 8 => 0xff00ff00330033ffffffffcc88cc88ff00ff0022002200ff00ff00ff88ff88ffff888888888888f0f0fefef0f0fefef0f0f0f0f0f0f0ffffffffff00880088
  | 2, 9 => 0xffff0003ffff0003fffff8f8f0f0f0f0ffffff88ff88ff88cccceecccccceeccffaaffaaffaa0000050f050f050f050faaffaaffaaaaaaaaffff0101ffff0101
  | 2, 10 => 0xaaaaaa00aaaaaa00ffffffff33003300aa88aa88ffffffff3333332233333322ffffff00ffffaa0000ffffff0000ffff3333333322222222ffffcccc00000000
  | 2, 11 => 0xaaaaaaaaaabbaabb8888ffff8888ffffaaaaaaaaaaaabbbbff00fe00ff00fe00ffffaaaa00000000000000ff0000fffffef0fef0fef0fef0f8fcf8fcf8fcf8fc
  | 2, 12 => 0x3322332233223322f0f0f0f0f0f0f5f50000000055775577fe00fe00aa00aa00000000000303ffffff44ff44ff44ff44aaaaaabbaaaaaabb0003000300030003
  | 2, 13 => 0xfc00fc00fc00fcaa88aa88aa8888885554555455545554ff00ff00ff55ffff555555555555fffffcf8fcf8fcf8fcf800fe00fe00fe00feff01ff01ff01ff01
  | 2, 14 => 0xff00ff88ff00ff885555555555445544f0f0f0f3f0f0f0f3ffffffff55550000ffffaaaaffff00003333222233332222ffaaffaa00000000fcfffcfffcfffcff
  | 2, 15 => 0xccccccccddddddddffccff0000000000fcfcfcfcfcfcffff0000ff000000ffff5555555555555500aaaaaa88aa88aa88ffffffff00aa00aaffccff00ffccff00
  | 3, 0 => 0xccccccccccccddddcccc00cccccc00ccffff0000aaaa0000ff00ff00ff11ff11ffff5555ffff55550f0f0f0f03030303ffffffffff88ff88ff00ff0088008800
  | 3, 1 => 0xffff3333ffff00003333000033330000ffffff88ff00ff0055ff55ff00000000ffccff00ffcc0000ffffffff0000aa00ff008800ff0088000000000003030303
  | 3, 2 => 0xfefefefef0f0f0f0aaaaaaaaaaaaaaffff00cc00ff00cc00000000005555fffffcfcfefefcfcfefe0000030300000303f0f0faf0f0f0faf00055005555555555
  | 3, 3 => 0xccccddddccccddddff88ff88ff880000cfcfcfcfccccccccf0f0fafaf0f0f0f0f0f0f0f0f0f0f3f3cccc0000ffffffff0000fefe0000fefe00aa00ff00aa00ff
  | 3, 4 => 0xffffffffeeeeeeeeffeeffeeeeeeeeee000055ff000055ff00000000ffffaaaaffffffffffaaffaaffffffffffffff00ffccffcccccccccc0000cccc0000cccc
  | 3, 5 => 0xffffcc00ffffcc00ffaaffaaeeaaeeaaffff0000ffff3333ff00ff00ffaaffaa0000aaaa0000aaaacccceeeecccceeee3300330000000000ffffffff0000ff00
  | 3, 6 => 0xffaaff00ffaaff00ffffa8a8ffffa8a800ff00cc00ff00ccffffffff55005500fffffffffffffcfcfffffffffefefefeffffeeeeffffeeeeffffaa00ffffaa00
  | 3, 7 => 0xff00ff00ffffffaaffffaaaaffffffffffeeffee0000ff0000000000ffffffffa8a8a8a8ffcceeccffcceecc88aa88aa88aa88aa3300330033003300
  | 3, 8 => 0xaa00aa0000000000ffffffaaffffff00ffccffccff00ff0000000000000000ffffff0055ffff005500000000aaaaaaaa3333333333003300ffffffffffccffcc
  | 3, 9 => 0xffffccccffff0000ffeeffeeffeeffeeee00ee00ee00ee0000000000ccccccccffff0000ffffff00ffffffffffffffaaffccccccffcccccccccccccc00cc00cc
  | 3, 10 => 0xeeeeeeeeccccccccffffffffffffcc00ffaaaaaaffaaaaaafffffcf0fffffcf0fffcfffcfcfcfcfcffff000055550000ccccffffccccccccffffcccccccccccc
  | 3, 11 => 0xccff0000ccff000000000000ffffccccfff8fff8fff8fff8ffaacc88ffaacc880000ffff00000000ffff4444ffff444400000000ffff000000ff00ff00cc00cc
  | 3, 12 => 0xffaaffaaff00ff00ff00ff33ff00ff33ffff5555000000005555555544444444fffffc00fffffc00ff00ffaaff00ffaaffffffccffffff00ff00ff00ffffff00
  | 3, 13 => 0xffffffffffffaa00fffffffffffcfffcffff000000ff0000ffccffccffccccccff00ffccff00ffccffffeeeeffffccccffffffff44444444eeeeaaaaeeeeaaaa
  | 3, 14 => 0xdddddddd00000000ffff0000ffffaaaaffffff00ffffcc00bbaabbaabbaabbaaaaffaaaaaaffaaaa0000000000003333eeee0000eeee0000fffffffff8f8f8f8
  | 3, 15 => 0xffccaa88ffccaa88ffffffccffccffcc5500550000000000000000000000555500ff00aa00ff00aafffcfffcff00ff00ccffccccccffcccc0000000000330033
  | 4, 0 => 0xffffffffeeaaeeaa0000003300000033ffccffccaa88aa88aaaaeeeeaaaaeeee0000aa000000aa00ff55ff5500000000020202020202020200000000ffaaffaa
  | 4, 1 => 0xccccccccffccffccffaaffaaffaaff00ff00ff0055005500ffaaff88ffaaff8800aa000000aa000000000000aaaa0000ffff00aaffff00aa0000ffff0000ff00
  | 4, 2 => 0xffff0000cccc0000ffcc0000ffccff00ff00ff33ff330000fcfc0000fcfcff00ffffff00ff00ffffffffffaaff00aaaaaaaaffaaffaabbbbbbbbaaaaaaaa
  | 4, 3 => 0x11111111ccffccffccccccccffffffccffffccccffffffff22222222eeeecccceeeecccc3333330033333300ffffffffaaaa8888ffaaffaaffaaaaaa
  | 4, 4 => 0xffff0033ffff0033eeaaeeaaeeaaeeaaffff2222ffff2222aaaaaaffaaaaaaffaaaa00aaaaaa00aaffffffffffcccccc00000000ffccffccffff00ccffff00cc
  | 4, 5 => 0xffffffff0000ccccffeeffaaffeeffaafffffefefffffefe00000000ffffff000300030003000300fefefcfcfefefcfcffff3300ffff3300ff55ff55ff00ff00
  | 4, 6 => 0xffccffcc00000000aaeeaaeeaaeeaaeeffffeeaaffffeeaa03030303000000000000005500000055ffffaaaaffff8888005500ff005500ffffff5500ffff5500
  | 4, 7 => 0xaaaaaaaabbbbbbbbffeeffccffeeffccffffffffaaaaaa0000000000fcfcfcfc0000aaaa000000000000888800008888aaaaaaaaffffaaaa0000111100001111
  | 4, 8 => 0xffaa0000ffaaffffffff00550055ffffeeeeffffaaaaffffffffeeeeaaaaff22ff22ff22ff22ffffffff00cc00cc0033333300333333ffffffffeecceecc
  | 4, 9 => 0xffffccccaaaa8888bbbbaaaabbbbaaaa0000555555555555ffffffffffffffccffffaa88ffffaa880000ffff0000aaaafffffffffaf0faf0eeeeeeeeaaaaaaaa
  | 4, 10 => 0xcccccccceeeeeeeeeeeeeeee00000000dddd0000dddd0000ffffffff0000aaaaff00ff55ff00ff55fffcfcfcfffcfcfc5500000055000000ffeeffeeffccffcc
  | 4, 11 => 0x33ff000033ff0088008800880088cceecceecceecceeff005500ff005500ffffffffffaaaaaa0303000003030000ffff0000ffffccccaaaaffffaaaaaaaa
  | 4, 12 => 0xffffee00ffffee00aaaaaaaa00aa00aa0000000000550055fffffffffcf0fcf0fefeaaaafefeaaaaffccffcceecceeccffa8ffa8ffa8ffa8fffffaf0fffffaf0
  | 4, 13 => 0xffffaaaacccc8888ccccccccffffccccffffaaaaffffaa00ffffffff003300335555444455554444ffffeeccffffeeccccccccffccccccffffffffff000000ff
  | 4, 14 => 0xff33ff00ff33ff0000000000eeeeeeeedd00dd00dd00dd00ffffffffeeeeccccffffffff00003333aaaabbbbaaaabbbbfffffffcfffffffc000033330000ffff
  | 4, 15 => 0xfffff8f8fffff8f8aaaaaaaaeeeeeeeeffaaeeaaffaaeeaaffeeffeeffaaffaa00003333333333335555555555005500ffffffaaffaaffaa3300000033000000
  | 5, 0 => 0xee00ee00ee00ee0033003333333333ffffffeeffffffeeffeeeeeeffeeeeee0000000088888888fffefffefffefffefefefefeaaaaaaaaaaff0000aaff0000
  | 5, 1 => 0xffffffffffffeeeeffaaffaaff88ff88fefafefafefafefa0011001100110011ffffffff00005555ff33ff33ff00ff000000eeee0000eeeeffff0000ffff5555
  | 5, 2 => 0x55555500555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc0601000400c0501000400c02004004
  | 5, 0, 0 => 0xc1f02809021410028090201e500c02028150394030080a0501d50080d060000714030080d06c1a500c19008180014030280905407500c0d05c090214030081602415500c020281404d403014120241150400f0280902140202c0a0200e500c020340903140b02809020075
  | 5, 0, 1 => 0x400d028090b1402028090541c50ac10028090214030082a02408500c29094090214030080a09c1e504028028090214020340a09c1c500c0209818001402010250001c50400d090090214030080d0002350340a0880801d402028090841e50801003409021403008180001e5
  | 5, 0, 2 => 0xc0d094090cd40202c0a02413500c0a0500801d402028220201e500c29028080394030341801800500c020c8090b940301404024085008310280908543000c020100050400d0280904d4020bc0a02421500c02028140b94030082d01000500c020600400140300801024085
  | 5, 0, 3 => 0x80d0fc090214030340a0cc0e50080d0282204d403008320f80050400d094090214030f4040243c500c290ec0902143a0080a0241550e40d028380dd4100340a0243750a40a024080714030140d0d800500c02034250d54030180402408500c0a0d00807940d028340201c5
  | 5, 0, 4 => 0x340a02433071403010250000750080d028210394030083202411500c0d0283404d40202c250240850340a0242101d4100340a0200e500c0d0600001d4420080402408500c02028090554100340a0e00850400d02841021403008250004050080d09409085402028140201c5
  | 5, 0, 5 => 0xc0a0244501d4030340a09c07500c0a024330794440080409400500c290280904d40310c0a0242e500c3d0102500140300825024155
  | 6, 0, 0 => 0xc090201a07807600c020b40402408600c0a0242c07807600c1900816024136144021402502408600c4e0080904c1e600c1913c0a02413600c02060040240860080d0282c0381c600c4e1340d024086130020980a0240860c04b0080d02408612802028090b81e60080d028490384860080d0280911c1c600c020bc0a024466
  | 6, 0, 1 => 0x80d028090dc1c600c0203c0a04c0e600c020945e0201e600c020340a0205d600c5c0080a0242e600c580bc0a02457600c0203c0a0242e600c1916c0a02413600c0d0285a000076164390342502000600c580340915c1a60082f028080381c600c160240801c56606455028080381c600c540080d02800614c021480a024086
  | 6, 0, 2 => 0xc020282c0381e600c0206012024086164390342510408600c050342502413600c020280911c1e60080d1a00904c1c600c020280919c1e60080d0580904c1c600c660240807807600c021940a02464600c0218c0a0f80e600c02094620243e600c020342402408600c020340a18408600c600080a17c00600c020bc0a024136
  | 6, 0, 3 => 0xc02028090dc1e6000030340a0d00850e8190081602408600c0d1c80902007600c0a024081c40761c06f0340a02408600c0d0f42502000600c0d094410200761b802028090206d61b00d0280902007600c020280904c6b600c190080a0242e600c020c40a02413600c02034251a808600c0203c2502408600c691540a024086
  | 6, 0, 4 => 0x1600d028570381c60080d028090b81c6144020980a02447600c021e00a0243e60e8190280902007600c020d8040243c600c020580904c1e6028080381e01c1c60e802034090201a600c0d0280915c77600c021d80a024086164390280904c1e600c0203c7502408600c02198080381e60080d1d0090201c600c1900873024086
  | 6, 0, 5 => 0x2100d028090200760080d0d8250001c620c020280904c82600c810080a02408600c020340a0208060080d1cc090201c60e8020982502408600c0d028091fc07600c0d1f80902007600c7d0080d09400600c02028080387c60c0030080402408600c021ec090201e600c0d028340207a60080d0940902079600c021a00904c1e6
  | 6, 0, 6 => 0x144022340a0240861c0390340a02408600c8c0080a02413600865028090b81c600c58028570381e600c02028090b81e600c0203c0a0e00860e40f028090208b600c0d0600602408600c0d0288a2240762200d0288704c1c600c02094090208660e8190080a0200e6128020980a0242e600885094090201c600c021d0090201e6
  | 6, 0, 7 => 0xc0d2500904c0760080d0240824c1c60e80a0240807807600c020d8250001e600c920080a0241361b8020340a02437600891094090201c600c021cc090201e600c0d2400902007600c020a00a0240860080d0948f0201c6128020bc0a0240860080d0940004c1c60080d1d4090201c600c020288e024136144260280904c076
  | 6, 0, 8 => 0xc02028092749c600c02028090549c600c9b008090201e6000030a40a024085144020980a04c0e60080a17c000781c600c0d0282e038076144020980a0242e6268020280904c1e6144020989902408600c022602502408600c880288704c1e600c02034970201a600c020342402437600c020280902096600c0202809254136
  | 6, 0, 9 => 0x80d028380201c61340d0280904c1c600c02028a5020a4600c020341809400600c0203409020a3614c0d0280904c07616439034a20240860080d284090201c600c0d2800902007600c020948f0201e616439034250200e600c020940004c1e600c021d4090201e60e802028090f89c627c390340a0242c600c02034090209e6
  | 6, 0, 10 => 0xc022bc0a0242e61b8ae0080d2b408600c020981602413600c02028090b89c600c580340a02433600c020281d0381e600c020240824c1e600ca80080d02413600c0d09409020ac62ac0d0280902007600c022a80a02413600c0a2a40829007600ca81600d0245760e802028080381e600c020340a024a760080d0280904ca66
  | 6, 0, 11 => 0xc050341202408600c02028090b0bb60080a02408078ba60080d094082e41c600c0d024082e007600cb70080d02408600c020102502413600c022d82502408600c5c00816024086268022d40a02408600c0209409020b46008b3028090b81c600c60008090201a600c0203425024b2600c0a024b10f807600c192c00a0242e6
  | 6, 0, 12 => 0xc020bc250241360080f028090b01c600c191542502413600cb3094090f807600c0d0280930cc2600c02034c102408600c0203425000c060080a024082fc1c600c02028380201e600c4d0280904c1e60e40a024080788b600c0d028092f807600c0202809020bd600c0d0f4250200e600c02284090201e62f00202809020826
  | 6, 0, 13 => 0xc19008250242e631c020980a02408600c02094082e41e600c020a00a0243760340a0240801c79600c0203c0a0200e6034250241301c1c600c020987302408600c0d31809020076034c50240801c1c6210020280904c1e600c19008730242e600c020980a0242e600c190081602408600c1900816024006144c40080a024086
  | 6, 0, 14 => 0x865028090f81c6008ce028a904c1c600c020340a3348960080d1cc090b81c600c020340a104b2600c023300a024cb600c020340004c1a63280d094090200760080d1a0090201c61b80d0285e02007600c023240a0240860080d09409020c860080d058090001c60e826028090200760080d0280908448610802094090201e6
  | 6, 0, 15 => 0x8260280904cd56000030080a0500850080d094130381c600c550280904cd060e8020bc250240860080a024083501c62680203c0a02408600c0234c0a3480860080d094090b81c60080d024083441c600c020288f020a4600c020c40a02408600cb002809020d0600c02028090b06d600c600080a02413600c0233c25024086
  | 6, 1, 0 => 0x8cc028093001c600c02058090001e63740d02809020076164390340a37008600c02034250208061440236c250240860e8020980a0200e600c02034090f0da600c0203c2502000600c020280904cbb636402028091181e600c250241307807600cd8024080780760080d2880904c1c635c020340a020d660080d02808038796
  | 6, 1, 1 => 0xce23840a0243e600c0d028dc0200761940a0240801c1c600c02028090b8d0600c021cc090b81e600c190080a16800600c0202809190bf60080f0280904c1c600c0d0ec0902007600ce00340a024df600c02034de02408600c021a0090201e600c02034240e0086128020bc0a0242e600c02034241040860e40d090090208b6
  | 6, 1, 2 => 0xc0d02809398076008090201a0781c600c022880904c1e600c02028091902e60080a0242c0781c600c020bc25178086164e50340a0200e600c02094130381e600c023900a0242c600c0d0940915cc260080a0244907848600c0203409020e3600c020b40d0d800600c02094090b81e600c0203c2510408614c4e0080d024086
  | 6, 1, 3 => 0xc4d03c0a02408600c0d028003b807600c023b4250240860080d02822020ec600c0236c0a0242e6164390340a024b2600c0d058080380763ace50340a2b40863a80d0280902007600c02028090f89c60080d0285a0001c600c0d0948a04c07600c02028e904ce8600c43094090201e600c0239c0a2a408600c020a025024086
  | 6, 1, 4 => 0xc0d028092c807600c4e0080d17c00600c022600a0200e600c020340a3c808600c0d0280902033600c0d0943e00007600c020280904c6d631c023c40a02408600c0234c0a0242c600c02034253c01360340a2b40801cec6144ef0080a02408600cce028a90b80761b0190080a02408600c020343b0200e600c191540a024476
  | 6, 1, 5 => 0x26802028090201e600c0d0c8090200760080d094410201c600cb3058090f80760340a024083e81c600c020285a0001e61643903424024086144020bc2502408600c023e4090201e60080d028093e013600c0d3dc0904c07600c023d8090201e63d40d028090201c600cf40080a0242e600c0a024082d007600ce23cc0a024576
  | 6, 1, 6 => 0xc020340a2c80e61643903c2502408600c024000a02408600cff0080d02408600c2f0280904c07600cae0080d0200e60340a0243701c1c600cfe0080a02413600c0d1543202408600c693f40a02408600c022a82502413600c0d024083f00760080d1c8090201c600c0d0241306807600c020340a024fb600c020340a0241d6
  | 6, 1, 7 => 0x80d028091fc1c600c0d0290302007600c023900a02413600c0d1980904c07600c020a00a0e008600c05034360240861600a024570781c600c020a00a1040860e428028090208b61340d028090201c60c0030080d0d800614c0d0280902007600c0202808038b4600c024080a0200e6144024040a02408600c0d09009020076
  | 6, 1, 8 => 0xc02098730242e600c020d80409400600c5c1542502408600c02094410201e6420020982502408600c0a02408078fa600c192c00a0200e641c0d418090201c600c024140a02413600c19028090b8076144880980a21c08600c02410250243e600c02034090b81a600c2d0480902007600c0f0940902007600c0209816024006
  | 6, 1, 9 => 0x34740240801c1c6144020982502000600c02034240200e63640d0940912407600c433380a02408600c020280902109600c5834c0a02457600c020bc0a04c0e600c191540a04c0e600cb30283e03807600c020102502408600c021c8090201e600c020bc0a0242e600c191540a0242e600c020bc99024086164390340a17c006
  | 6, 1, 10 => 0x1c10d0340a02408600c0203ca202408600c020bc2502408600c0d430090200760340a04c0e01c1c600c0203c250200e614d0b0080a0240860e82f0280902007600c020340904d0a60340a0242e01c1c600c4d028090201e6164390340a02080600c02034251900060080d0288a2241c600c02098250242e600c0234c0a024136
  | 6, 1, 11 => 0xc740240807807600c600082502413600c02035120240860080d028094441361643903c0a10408600c190a40a02408600c020340a02110600c0d0950f02007600c02034750242c600c020350e0201a600c0d0280820007600d07418090201e60080d0285e020ec6144db0280902007600c190080a0b80e600c02028091fc1e6
  | 6, 1, 12 => 0x1440236c0a0200e600c0a04c0e07807600c020980a16800600c020342533413600c0205809020d0600c02450090201e600c0d44c0902007600c0a0242e07807600c0f028410200760e8020bc0a0200e61444d0980a0240860080d0282e0381c6164390a00a02408600c02094090206b600c020c42502408600c020288a2241e6
  | 6, 1, 13 => 0xc05034250200060e40d028090b08b600c190080a024be600c020342545808600c020340409400600ced0280902007600c022500904c1e600c430340a0241360080a2a4082901c600c020c8090203e600c281540a02408600c5b02809020d060080d454090201c60343d094090201c600c280280902007616439094090201e6
  | 6, 1, 14 => 0xc02024084681e600c022142502413600c0d02857038c2600c020340a025196364020340a02421600c02035130200e600c020bc0a10408620c020940902082600c020282e0381e60340a0240846007600c02035170240860e80d0280904c07600c19154a1024086164390340a34808600c020340a0e02c61b80a2b408078076
  | 6, 1, 15 => 0xc020280902122600c020340902121600c9b0080d0241360080d028092f81c600c020940919120600c02094090f89c614c020280904c1e60c00d47c0902007600c43028080381e600c0d028d202007600c020a00a0200e600c02280090201e600cce028a50200761451e0080a0241364740d028094700760080d46c090201c6
  | 6, 2, 0 => 0x1442609409020076164e503c0a0240861b88c0080a2b408600d241540a294086008b3094090f81c62ac02028090201e6000030340a0243350340a0e00801c1c600c023b40a0200e60340a1040801c1c600c020347502413606402028090207961442f0280902007600d23028090201e600c02454090201e600c3d094090201e6
  | 6, 2, 1 => 0xc02028090206d6144020bc0a0200e60340a21c081e81c600c024ac0a02408600c02034250252a600c0203c0a37008616439028410201e600c920082502408600c02035290201a600c0d4a10602408600d270080d02413600c020940902040600c0d0948a020076144024980a024086268020340a4940862680203c0a104086
  | 6, 2, 2 => 0xc020340a0e0136364020bc0a0244660e40d0280904c8b6164390352d02408600c0d0940904407614402098a202408616439034090201a614402098250200e600c022a80a04c0e600d2c0280902007600c0a104080780760080d0280904cba600c0203425024fb600c02034250241d600c0d4540803807600c02028092f81e6
  | 6, 2, 3 => 0xc0f02808038076164390340a02134600d330280902007600825024130781c600c0d4b409020076008d8024080781c6008c5024080781c600c0d4c8090200760080d0280902021600c194c40a02408600c024c00a0240861b80d0292f02007600c26028090b807600c190580902007600c024b8250240861643903c0a0200e6
  | 6, 2, 4 => 0x4d8022600a0244960080d0ec090201c600c0244c0904c1e632802094090201e6034160240801c1c600c190080a024e661b8020285e0201e600c5c1540a0200e6420020980a0200e60080d028091184864d802028091241e600c0a21c080787a600c0203c0a024b26144020980a024be600c2f0280902007600c02028094d4136
  | 6, 2, 5 => 0x3640202809124b4600c310280902007600c020280904cbf600c0203425000da600c020980a0b80e600c0d0f4090201a60080d028dc0201c600c19008160200e63640d0284903807600c4e008080381e600cce0288f0200760080a0240807938600c0d028084d007610802034250241363640d028094dc0760082f02809124486
  | 6, 2, 6 => 0x37402028090201e614c0203c0a0240861b80d0284102007600c0203c240240860080d0948a04c1c626802028410201e600c020342525c086008310280912448600c020bc0a0200e6164e5028090201e60080d028093981c600c19008250f800600c02034252293a614d390080d02408600c1916c0a0200e600c0a024081ac076
  | 6, 2, 7 => 0x80d028092c81c600c020c40a0200e600c02028dc0201e62b802034090201c60080d0943e0001c600c600080a04c0e600c020102502000600cf40280904d3b600c600080a0242e600c020ec090201e600c05034250200e6008ce028a90b81c600c160240807807600c020340a0243760080d028003b81c60080d058080381c6
  | 6, 2, 8 => 0xc0d4fc0902007600c02028093981e600c02034254f813600c0d0181602408600c02058090f89c620c0a0240820807600c0d060090200760080d3dc0904c1c6268020bc0a02408600c02094084f41e60080a024082d01c600c880bc0a21c08600c022cc090f81a60092c0280904c1c600c024f00a02408600c02028080386b6
  | 6, 2, 9 => 0x80d024130681c6064b0028090201c600c0a0246448007600c0a0243e27007600c02058080381e60080d0c8090201c600c0203c0a17c00600c022cc0a02445600c020280904cd4600c020bc2502000600c020948a04c1e600c191542502000616439028080381e650002028090201e600c020340a02415600c020340904cd16
  | 6, 2, 10 => 0xcae008090201e600c020943e0001e600c0209409020bb60080d090090201c600c0d0290f0207a6144020980a37008600c02034253340860082f0280904c1c6064550280904c1c62cc0a0243e01c1c60082609409020d560080a2b408078ec600c5509409020d0600c02028003b81e600c0d5080902007600c0203541024086
  | 6, 2, 11 => 0x5180d028090200760082d048090201c600c025140a0200e60080f094090201c60080d029030201c600c020bc7202408600c023dc0904c1e600c650280904c07600c2902809020d0620c020280803882600944028090201c600c0203c0a02080600c02028092c81e600c023900a024676165430340a024086034250200001c1c6
  | 6, 2, 12 => 0xc0d028093ec076008b30283e0381c600c0d0280907407600c4d0bc0a02408600c020280952520600c02024130681e600d480342502408600c020c8090201e60e80d02809020076000100340a0240850080a0240851c1c600c020286403920600c020283e0389c600c020110602408606402028090b81c6008310280904c1c6
  | 6, 2, 13 => 0xc021980904c1e600c43028090206d600d4e1340d02408614c02028090201e600c0d0d8090f0076000030080d06000500c250200007807600d4d0080a02408600c02090090201e600c191540a0247f600c0d0294c020076144260280803807600c0252c0a0243e600c024ac0a0242e600c0d0240852807600c8c0080a0200e6
  | 6, 2, 14 => 0xc02034080394a600c020280904c7c60080d0950f0201c600c020340a3ec0e600c020340a0740e60080d028082001c600c02094090206d600c260580902007600ca8034090200760280904c1e01c1c63ad500340a21c0860080d430090201c600c02029030201e600d4f034250240860340a0240801ca6600c920080a0200e6
  | 6, 2, 15 => 0x1b80202809020b4600c0a024085481e60080d0292f020ec600c0203c0a348086000020340a02421500c0d0280904cfa600c02028090b85661b8020340a024b2636402094091241e600c040940902007600c020348a04c1a600c02034250215161280d0280902007616439034250242c600c0202841020bb600c0d0d83d0243c6
  | 6, 3, 0 => 0xe8190080a02413600c022a80a0200e60080d028095542e60080a04c0e0781c600c020343e0001a60340a024573081c600c020340a0215460080a0242e0781c600c0d094090b00760080d0292502138600899024080781c60080f028410201c600c0218c0a0242e600c020980a024e660e9530080a02408600c0236c0a024be6
  | 6, 3, 1 => 0xc02010250200e600c02098250f800600c020950f0201e600c02028082001e600c02560090201e600c3d0102502408600c020340a0e00860e80a0240801c56600c2f0940902007600828028090201c600c02098160200e600c022cc0a02415600ce21540a02557600ca80080d0200e6558020980a0200e600c02430090201e6
  | 6, 3, 2 => 0x80d028d20201c600c020bc250200e600c020b41202411600c19154250200e627d5b0340a024576008ce028a50201c600c55028090215a600c02028410206d600c0a02457078c2600c0d1d00904c07600c0d56409020076144020980a17c00600d070350602413611002010250240862100a0240807807600c0239025024086
  | 6, 3, 3 => 0x164390342502413600c0203c090201a6164390352d104086035150240801c1c600c02034250243760000300804094005164390340a1042c600c02028090201563380a2a40801c1c600c0234c2502408600c02570250240863ac390340a1040860080d02841020ec600c020bca202408600c19154a202408600c0d02000068076
  | 6, 3, 4 => 0xc0d3140902007600c0a024082ec0760e8020280904c1e60080d0948a0201c600c0d028410b007600c0204809021606034a20240801c1c600c020340a0255f60340a024085781c600c020340a0255d60980a0240801cd5600c0d09516020076034250200e01c1c6008aa0280904c1c600c0203d2d02408600c4e00865024086
  | 6, 3, 5 => 0x3c0a0240801c1c600c190093202408600c02028d20201e600c025902502408600c2d014120240860080d0940902163600c0203c0a02134647402028094701e600c022143602408600c025880a024c0600c020340a02561636402034091241a61b80d028ad04c07600c0d3600902007600c190082502411600c0d4b441020076
  | 6, 3, 6 => 0xc0d0f425024136164390340a0256b600c0d5a8090200760082602808038d560080d094090441c600c020940902169600c5502808038d0600c025a02502408600d15024080780760080a104080781c600c020342502167600c023900a10408600c020356602408600c600080a0200e60080d028090216560c00247c090201e6
  | 6, 3, 7 => 0xc02034250256d60080d4b4090201c61b8020bc0a17808616439028090206d600c0a3a4083a0076364190080a025376364020c40a02449600c020948a0201e61b80203c0a10408600c02028a904ca4600ca20240807807600c0a024085781e600c0202808038bb606402058090201c600c250200e07807600c025b00a024086
  | 6, 3, 8 => 0xe80d09409020076164390340a10413600c020a02402408600c0203c0a0256e600c020340a0e0376000030080a02445500c020340a1043760e40d028090dc8b6164391940a0240860080f028080381c61b843028090201e600933028090201c61b8020a00a02408600c0d028095ac076000030080d02827500c0234c0a104086
  | 6, 3, 9 => 0x3640a0244907807600ce20080a0242e600c020342502172600c024980a0243e600c025c40a0242e600c025c0090216f600c023380a05008600c02094090441e6008ce0288f0201c600c65028090200760140d094090201c60080d028084d01c600c0203c0a024136164e50340a0242c600c0a024081b407600c6000825020006
  | 6, 3, 10 => 0xc022600a0242c600c191543b02408600c020357502408600c024b4090201e600c023380a2a4fb600c023380a2a41d65d0020340a0251c600c02028090b01e600d730280915c1e600c0202814020a460340a024f8020076374191540a0240861280d028090b807600831028090201c60000202c0a02408500c0d0284104c076
  | 6, 3, 11 => 0xc601340a02408600c0d0288704c7a600c05094090201e60e8020980a02413600c02028084d01e61080203436024086164390340a0b00e600c0d0945e020076164390340a0244760080d0280904c79600c02028a9074a46164390340a02467600c190081802408600c02028080386d600c191540a3700860080d3140904c1c6
  | 6, 3, 12 => 0xc0d0282c03807614402098090201a600c4e0080d04c0e60080d0280904d3860e85c0080a02408600c0d0280911c07600d770280902007600d1e0080a0242e600c4e0080d0242e600c0d0280919c076328020342502413600c43028090213b600c023b40a17c00600c020340a02576600ce40280902007636402028490381e6
  | 6, 3, 13 => 0xc023600904c1e600cd3028090200760080a0243e2701c61b802028410201e600c4d1480a02408600c02034250e008600c2f028080380760e40d094090208b600c600080a0257a600c020348a0201a65e402028090208260080d4fc090201c6164390340a024376009780280904c1c600c9b0080d0200060080d060090201c6
  | 6, 3, 14 => 0xc0d1a00904c07600c19008090214a600c020343b02413631c025f80a02408600c0d0580904c07600c02028090b8bf60e8190080a02408600c3b0240807807600c020357d02408623002028090201c600c023900a0200e600c0a024080797c600c0d1980803807600c0d028090dc07600c020340a0257b6164e50340a024136
  | 6, 3, 15 => 0xc026100a02408600c883900a21c0860340a0240844407600c0234c0a0200e600c022600a02413600c024fc090201e660c0d0280937c1c6000030080a02415500c02034240242c600c02060090201e6008650280904c1c60080d024086081c6604026000a02408600c02034090441a600c191543202408600c02034255fc086
  | 6, 4, 0 => 0xc43028090212061b8020c40a02408600c191540a40c0860080d028090b9656164390340a04c0e600c05034250241160080d024085281c60080d028093ec1c60080d028090741c600c0203c250242c6164390340a0242e600c020340a0dc0e600c02098250241162200a21c080781c614c020bc0a02408614c191540a024086
  | 6, 4, 1 => 0xc020340a61c086008aa028090201c60e40d028380208b60400d028090208b600cae0080d0241360e40d028410208b600c05034090201a600c02095860201e600c0d028090b80760080d028ad04cec627d850340a024496128190080a024086144580980a024576034240240801c1c60080d0d8090f01c600825020000781c6
  | 6, 4, 2 => 0x1600d0280930c1c61b8020340a0880866280d0280902007600c60008a202408600c696240a02408600c60008250200e651802028090201e600c0d1cc0902007600c020280904cb460080d028084440e600cf4094090213b6364020bc250244960080d47c0902188600c940240807807600d830280937c1e60e80d05809020076
  | 6, 4, 3 => 0x80d0940912448600c020d8090f01e61451e0280902007600c192c00a02413600c0203432024136164390347502408600c020340a0b080600804094090201c600c0262c0a02408600c02028093ec1e600c02028090741e600c0d0d82500007600c020340902023600c020bc0a17c00600c050982502408600c191540a17c006
  | 6, 4, 4 => 0xc0d154750240860082f094090201c606455094090201c60340a0240863007600c0d0948f02007600c0d0940004c07600c0d1d40902007600c0d0a40a02408600c0d0d83d09400600c430340a0200e600c02034240241361340a024080781c614c0a024080780760080d094090b01c60340a17c0001c1c600c65028090b8076
  | 6, 4, 5 => 0xc0218c250243e600d270340902007600c023300a02464600c020a00a0242c6110020342502408612802028090201e600c0d0240824c07600c020b41202413600c0203c2502413600c580280930c1e600c021940a024c060e80d0280803807600d8d1340a02408600c0203d2d10408600c190095902408600c0203c0a1042c6
  | 6, 4, 6 => 0xc690080a0242e600c880340a0d008600c0d64409020076000020340a08808500c02094090b01e600c0a17c00078076164390340a0e0086164100340a02408600c02028090f990600c9b0080d0200e600c02094640001e600c02098180240862200d0290f0201c600c0a0242e01c5661451e0080a0200e600d8f0340a0218e6
  | 6, 4, 7 => 0xd246540a21c08600c02028090f8bf60080d0280912594600c0d028380200760e8020bc0a02413600c02028090543e60e8b3028090f80760a00a0240801c1c600cb3028092740760080d2640904c1c600c0d2840902007600c0d64c090200760080d020000681c63940d028090208b60340a0240801cba600c0d41809021926
  | 6, 4, 8 => 0x2100d0280904c0760080d360090201c600c0a024084d40761600d0940915c1c60080d4b4410201c600cb3028090b807600c880290f0201e6094090201e01c1c60080d028410b01c600c020bc0a34808600c020340a04c80600c020340a0259661440236c0a0241361540a024083401c600c0203c0a0256b600d270080d0200e6
  | 6, 4, 9 => 0xc020a00a02413600c0f028090b0076604022bc0a02408600c550ec09020d0600c0a024082fc07600c020351302413600c022640904c1e600c0203c0a10413600d272200d21c0860e40d028080388b600c02020000681e600d130240807807600c023b40a02446600c0d094082e40761643903c0a0242c600c02094090207c6
  | 6, 4, 10 => 0xc02010090201a61b802028ad04c1e600c0245c090201e600c580940915c1e600c024b4410201e600c02314090201e600c023b40a02413600c02028410b01e600c020280904d986008a2024080781c60e81900825024086008250200e0781c600c430280904c1e600978028090201c600c0d65c090200760080d5a8090201c6
  | 6, 4, 11 => 0xc020343b02408600c0203c0a0244760080a024081b41c6128020980a02408600c0d0580900007600c02034090b01a63642f0280912407600c0203c0a0246760080d02809460136128190080a0242e600c020340a0500863640d028091180760080d0280966813600c0244c080381e600c0d094090219960080d028095ac1c6
  | 6, 4, 12 => 0xc65028090f807600cce028a904c076604020980a02408600c025a8090201e600c0d1cc090b807600c020bc090201a600c19154090201a60080a0258c04c1e600865028090201c64b00a0240801c1c60c0020351f02413600c0d6700902007600c020bc0a0242c600c020359b02408600c0203c0a0b00e600c0d1a009020076
  | 6, 4, 13 => 0x34090201a01c1c600c0d2880904c07600c02028095ac1e600c0d028095781360340a0242c01c1c600c0203c0a02437600c0d094130380760340a0244901c486144020982502413600c0d094090b807600c0d0240834407600c0d4540904c0760080d0284104c1c600d242c00a2a4086144020bc0a024136034f70240801c1c6
  | 6, 4, 14 => 0xc026780a02408600c0f0280904c07600c5c2c00a02408600c02028090b882614c600080a02408600c020357d0e00860080d0945e0201c600ccc028093000760e802094090201e60bc0a0240801c1c600c190080a2942e600cf4028080393b6364020bc0a1240e61643903c0a02413600c020359d0201a60e80202809020d06
  | 6, 4, 15 => 0xc0202809020b4600c5c1540a02413600c020284104c1e6420020980a0241360080d028094dc48600c0d028090ccc260080d0280919c1c600c63028090f807600c020342567c08600cf70240807807600c020340a024b2600c02028a90b8a4616439028090b01e6
  | 7, 0, 0 => 0x364030080a024081adc030340a0200e01c7a700c020340a02408121da200c191540a024087364030083102809021c03008650340a02413700c026840d0280904dc0300825024081241e700c022cc0d02408069c03008b30340a0242c73640d0280902007071c0000c02034f7024136164030080d05809021c030080d0940919008700c0a0240807807681d3600c020340a0242c7
  | 7, 0, 1 => 0xc022cc0a02408291c020340a2280904c1c7000030080d0c8090219a300c022cc0a0243e700c0202808038b9079c0000c022cc160243e600c020340a0241332dc030080d36c2502408700c022cc2f02809021c03064b31540a02408700c0d0951f0240801dcd9009850340a02449700c190080a024080f9c0306402028090f800700c02028092b413079c030340a3a409020077
  | 7, 0, 2 => 0x3064550280904d803064020280904c1e7000032cc0a0243e01d803034250240806807700c0d028090209c01dceb0080d028090201c700c020340a02408695c032200d028870201e7364030080d02809119c03134020340a02413700c880080d02408069c030644d0340a02408700c880080d028090b1c030080d02809021a47000030080d0241306983a160020340a024087
  | 7, 0, 3 => 0x144020342602808039da800c0d0280902007700c880082f02809021c033380d0280904c077000030080d09009021803008ce2cc0a23c08700c190080d028091fdc511b80236c0a02408769c030080d0285f001c590080d028090b01c70080d02809020e8071c03009a60340a02408727c6e0080d02809021c9a0080d028090201e7000030082f0280904d803008b303466024087
  | 7, 0, 4 => 0x14403064020280904dcd90340a0240812407700c020340a02413159c03028090201e01dab7364020340a0200e071c030080d094080001e700c020985502808039c5100c880340a21c0870080d028090f800071c030340a6a80902007700d242c00d02809021c033d002034250240872cc0d0280902007071c0000c0d0940800007600c020340a0200e6a5c03028090201e01c567
  | 7, 0, 5 => 0x164030080f0280904dc0000c020b4120240860000d0280904c070718d900c580340a024577000030080f0940902185100c0a0240801c56700c02028090213d079c030080d028e90200e700c880080d19809021cd900c0a02408078077210190080d02809021c0300826028090202e71b8020342502408071d0800c02034250240871449a0080d02809021c0000c0203466024136
  | 7, 0, 6 => 0xdad0080d02809021c020340a024130781c700c020980a16809021c0000c190080a0242e6144030080d09408001c03009ac0340a02408700c020340a4f80904dc020280921c080781c70080d02809020df071cd900c020340a02413700ca81600203409021c03008630340a024137009850340a02408071c880340a0240801c1c700c020980a02408481c020340a024133001c7
  | 7, 0, 7 => 0xcef0080d02809021c036c0020340a0241373ac030080a02408079c030080d0940902192700003008b30283e0398030080d024080681c700c022c00d028090b9c03008e10340a02413700c020340a0200e271daf0080d028090201c700c02094090201e4edc030080d0280803880700c020bc0a02408001c030080a2280904c1e700c191540a02408001c03009ae0340a024087
  | 7, 0, 8 => 0xc020340a33409021db400c020340a02413700c0252c0d02809021c030080d028090b8a476cc030080d09409021c030080d0102502408700d240080d028090b9c0303416024080f80770c0030080d09408001c022cc0d028080381c7164030080a0242c079db200c0203425024087144020340a02413071c03008ce0340a04c0e7000d90080d094091258036c40d02809020077
  | 7, 0, 9 => 0xc026dc0d09409021c036d80203425024087364030080a0200e079c030080a02408079b570340a0240800007071c000080d028090b81c64d8030080d0280904dc030080d0d82502413700c582cc0d0280915dc000080d264090201c600c02028090f800079da200c020340a0241371b803008ed02809021c03008ce034730240873ac033940d02809021c032cc0a02408078077
  | 7, 0, 10 => 0xc88028090201e01dc030080d0940904c07700c020280904cc0079c030640d09409020077000030280904c1e01d8031340d028090201e716403008b3028090f9c880080d028080381c700c020980a0200e6e1c03388020340a025577000020340a04c0e0718030340a0240801cec700c022cc0d0280904dc000e8020bc0a0240861b8030082502408079c031800202809020137
  | 7, 0, 11 => 0xc026e80d02809021c030080d024081241a700c0202809021b9079c030080d09409020a4700c022cc0a0243e271c020340a17c0904c1c700c02034550940904dc03490020342502408769c03008ed02809021c030080d0bc2502408700c190345509409021c0000c020340a020806164030080d09408001c001440236c0a02408600c0202809020df079c0300985028090201e7
  | 7, 0, 12 => 0xc881600d0290f021dbb00c020342502408700c024040d02809021c030b40d0940902007700c022cc0a0200e079c03064023380a2a408700c022ccf302809021c590080d0280904c1c7144030080a02413079cd90e8020340a02408700c020e40d0940904dc002100d0280902007600c0233865028090b9c036c4020340a0200e7144031340d02809021c036bc02028090201e7
  | 7, 0, 13 => 0xc023397102809021c036f8020340a0240870e9b00080d02809021dbd00c020340a0240873ad500080d02809021c881600d028090201c7164030080d09441021c030340a0240801dbc700c0a024080001e01dc0000c02028090b81e600c020340a0200e3b1c0000c02264090201e6000030080f028410218031700203c0a02408700c0d028080f80e01dc6e3640d02809020077
  | 7, 0, 14 => 0xc0a0240807807071c0000c43028090201e600db12200d02887021c020340a024a904c1c700ce20645502809021c030080d02808039c170000300828028090219c000c0d0280902007700c190080d28809021c0322002028080381e70340a0240801c1c6fdc0306402034250200e700ce2008ce02809021c0000c02028130381e600c020340a02408569c0000c0d0280915cc26
  | 7, 0, 15 => 0xc0d0280902007341c030080a0246402120700c02028090203e271c510080d0280904d1c7164031340d02809021c591b8020340a0242c700003008ed028090218030080a17c0904c1e70e8022cc0d02809021c030082502408079207268020342602809021c031600d0280915c1c700c880342602887021c030340a0241301cc2700c190080a024084ddd46008b30340a024087
  | 7, 1, 0 => 0x8b3028090203e071c6e364020340a0200e70003a0080d0280904d8030080d02809021c4700dc30080d02809021c030345502809020d0700c020340a02408545c020340a0245704c1c700c020342609408001c5900c020280904c1e700c190080f02809021c02028090201e071c2700c020b40d09408039c020340a0250f0201c70006e0080a2b4080798030080a3a40904c1e7
  | 7, 1, 1 => 0x11d0080d02809471803009c90340a0200e700c020280972008079c0322058028090201e700c0d02809021c701dc03008651540a02408700c580080d0940904dc030080a024130789c700dc60080d02809021c03064026540a02408700c0d094090201e01dc030340a0240830c07700c027140d0280904dc0300865028090200770e8880080d02809021c51009a10340a024087
  | 7, 1, 2 => 0x14403034250240801dc03008391940a0240870340a0240801c1c731c030280902049078077000300080d47c0902183a00c190080a02408772c020340a02408071dca00c020340a02408700c02028080381e071cd9064020340a02449727c036140d02809021c033300d0280904c077700030080d02808039c59210020340a02408700c0d028091900801dc020340a0200e071bf7
  | 7, 1, 3 => 0xc02338b3028090b9c033d0020280902120700003035150240801d8000080d028410201c600c0d36c0a0240801dc030080d0280904dbf71b8030080d02408069c031f402028090201e7000510082f0280902189f00c020340a34808700c0d029cd0240801dc6e00c020340a0242c700c02028092a413079c0000cce028a902007600d1e008ce02809021c03138023380d024087
  | 7, 1, 4 => 0xc020340a024083edc030080d0280907408700c027380d0280904dc0000c0d2880902007600c020980a0243e001c3000c0d0940902007700003034250200e01d8030080a0250f0201e700051008260940902180000c022a80a0241361b8030082f02809021c6e00c191540a02408700c020340a0200e341cd900c020bc250240871446e0080d0280904dc0326c0203425024087
  | 7, 1, 5 => 0xc027480d0280904dc033d00d0280902007700c0d029d10240801dc03220580340a024c3700ce21600d0280915dc03740020342502408700c0203c0a0240822dc030080d288090201e700d070080d09408001c0373c02028090201e7000590e40f028090218030080d094080381e7000030080d0948a0218030080d09409020c2700c02034f309409021c030080a0245704c1e7
  | 7, 1, 6 => 0xc02338b309409021c03008260280904c1e700c027540d0280904dc6e0340a0240801c1c700dd40080d3dc09021c7000c020340a02408700c0d0945f0240801dda700c020bc0a0240870080a0240807807071c03388020340a02413700c020342502408369c030080d028640200e71440218c0d02809021c03009710340a02413700c4d0342602809021c03009d303425024087
  | 7, 1, 7 => 0xd5b0340a0240801dc030082f028090200e700c9b7400203409021c0306455028090200e700c02034db02808039c5900c0d094090200770080a024080781c765c0000c0f0280902007600c02028090201e761c030080a75c090201e700c1900825024080f9c5100c02034a2024087758030080d02809021c030080d09409020487144030080d09408039c030080a020490381e7
  | 7, 1, 8 => 0xc0030080d09408039c020340a024083b81c7000030080d094090458591b8020340a02413700c020340a024081b5c03009dc0340a02408700c020340a024083e9c0000c5c1540a024086000030080a1040807980317002028090201e70010800826028090219a3364020340a02449700c0d0280904c0776dc5900c0d1542502408700dda0080d0280904dc0202809020130781c7
  | 7, 1, 9 => 0x374190080d02809021c590e4ce0340a02408700c0d029160240801dc0d028090200e01c1c700cf40080d02808039c5900c023380a2a40870000300826028090b98030080d0280904d3b70000306402058090218003640d02809124076000031380202408079803009dd034a202408700ce2008f302809021c514d8020340a0240870080d028080398e071c03160021940a024087
  | 7, 1, 10 => 0xc02029df02408079c03740020340a0200071b8020340a0200e071d0800c020340a0200e700c023380d05809021c020340a228090201c700c020340a02413639c0000c020340a0242c600d500080d0280904dc0000d730340a02457626802034f102809021c5100c020340a024be7000030080d4c80902180203425024080f81c700c020340a0240832dc030080d02809021de7
  | 7, 1, 11 => 0xd5b0080d02808039c03064020340a3700871b8031600d0280915dc03008ce034730242e7000030082f02809021803784020340a02408700c190080a02408079c5900c02034250200e700d1e0080d0280904dc030340a17c08000077009e00340a02408071c0000c0203c0a0200e61b803028090201e01dc9f00c020340a0242c769c030080d02809119c03064020343b024087
  | 7, 1, 12 => 0xc023380d094090b9c03008e50340a02413700d240340a0240801dc0378c020342502408700c02028080381e4edc037880d0280902007700c0d0bc0a0240801dda30080d028090201c700c60008b302809021c000080d058090201c627c030082f02809021c020340a024080708b7164030080d28809021cd900c020342502413700c02034254180904dc030340a02413224077
  | 7, 1, 13 => 0x3180020280904d8030080d0280902194700c0d098250240801dc5300c020340a02413700c02028080398e079c030080a024080f8d0700de50080d0280904dc00364020340a1240e600c0202809020ee079c030080d02809021677000030140d094090218030080d0280904de4700c0d02809020a401dc030080f0285f0240871b8030080d4fc09021c00364020340a025376
  | 7, 1, 14 => 0x1b8030080a0200e079c03008b30342502413700c027980d02809021c6e00c8c0080a02408700c026dc0d02808039c030080a228090201e75e4030080a02408079c0300825024080f81e7364030097802809021c0000c02028090206b600c0a024080381e01dc03009260340a024087000030083102809021803380020340a02413769c030080d0280904dc580080a024080781c7
  | 7, 1, 15 => 0xc58008d302809021c030080d0bc0a0200e700c190345502808039c0016439028090201e600c0203455028090b9c030080d02813038077164030345502841021c530080d6000a02408700c190340a0200e01dc03008b00340a0200e700db00080d02809021c030080d028090b8077144190082602809021c03008b302809021b8700c02339e702809021c5900c0d02841020077
  | 7, 2, 0 => 0xc600080a02408001c037a8020340a02408700c0a024080792001dc03008390340a0242e700c020280919013079c0306402028e90240877a4030080d0280904dda200c020340a02408700c020340a0200e291da300c02028090201e700c880080d0940904dc0000c02058090201e60080d029e802408071c030080d1540a04c0e700d240080d02808039c030080a024080788b7
  | 7, 2, 1 => 0xc190080d0c809021cd900c021940a02408700d07034250240801dc030080d028090217271b8020340a2b40801dcd90080d02809020ec71b83a0080d02809021cd700c020340a0200e700c025e0b302809021c030080d098a202408700c022cc0d5a809021c035cc020342502408731c9a0080d02809021c03008390340a04c0e700c190080d25009021c030080d098250200e7
  | 7, 2, 2 => 0x144030080d028dc021c030080d09409020d5700c02338b3028090f9c037ac0d0280902007700cce0280902007159c0000c020353f02408600d242200d02887021c9f00c020340a02413700c580340a0241301dc0000c025e00a02413627c031600d0280915dc03064023380a024137000830080a0240820980000c020341802408600d530082f02809021da3009710340a024087
  | 7, 2, 3 => 0xc190080d02903021c00008b3028090f81c60080d094090201a071c020340a024082701c700c020342502413071c03180020342502408700c02029e802408079c030080d0280904c7a700c02028080381e481da3144020980a024087000880340a21c0807180000c0202809191206000030080a0243e271853064020340a02408700cf40080a02413079c03009ec03c0a024087
  | 7, 2, 4 => 0x328030080d09409021c59268020340a1040877b8030080d09409021cd900c020342517808700d070080d09408039c000080d094080001c670003008ce028a9021c03009ed028090201e7000030080a238090218001442602809020076008ce0340a02413071c030340a0245e02007700c022cc6502809021c030080d02813039b8700c4d0358902809021cd900c2f02809020077
  | 7, 2, 5 => 0xc02028090201e2d1c0300978028090201c70000324802028090219ef0e8020340a02408700c020340a024084e1c03160020340a04c0e736402028090201e071c03009e70340a02413700c1900816024080f9c0000c021940a024136700d90080d02809021c03160020340a0242e700c0d028080381e01dc030340a0240801cc273ac030080d028090b1c03034f302809020077
  | 7, 2, 6 => 0x68c6e0080d02809021da700c020340a17808700c020340a025f4021c030080d024080f81a700c0d0280902007121c5100c0d0280803807700c0d0280904c07681c030082547c090201e700cce2cc0a0240801dc030080a025f30201e71b8020340a0240822dc030080d02809021f270080d029f102408071c0000c0d250090200760000360c0d0280937d9f000c02034a2024087
  | 7, 2, 7 => 0x30080d028093ed80000c020340a0241d60009a0080a024080798030080d0283802408700c02034240240822dc036c4020340a43c08700c0d028090215701dc0000c88028870201e600c020340a7dc0904dc037d8020340a02408700c190080d0285f001c000e8020340a02408600df50080d02809021c030640a024080f8077164030080d028dc021c0300825024080796f7
  | 7, 2, 8 => 0xccc0340a0240801dc030080a7e4090201e720c030080d09409021c03008ce0280904cc0736403008d302809021c030080d02809021f8700c0d02808038d601dc0300825024080681e70005100826028080399b10080d028090201c700c02094090201e209c030080a024080789c7000030080d0240852986e160020340a2b4087364030082f02808039d8114c020340a024087
  | 7, 2, 9 => 0xdd00080d02808039c03009fa03425024087700030080d028092f9c590e40d028090202c700c026142f02809021c030340a024a502007700c020340a0200e309da200c020340a024477008b3028090201e071c0000c02034360243c600c022140d09409021c030080d3cc0a0200e7000030082502000079803008ce0340a0247f700c0209825024080f9c03008ce0280904c1e7
  | 7, 2, 10 => 0xc021940a02408071c030340a0241301c56714c020340a02408079c030340a17c0803807700c190082d09409021c03008650340a0242e7000020340a024082998020340a02408070ec700d8f0080d02808039c0d028090203e01c1c70004d0340a02408071851008260285f02408700d240080d028091fdc513640203425024087364020280902049079c0014c0d02809020076
  | 7, 2, 11 => 0xc0d028090202c01dc030080a02408079fb700c4e0080d0240804dc03008e70340a02408700c0d0280904c076adc03220020340a02467700c190080a0203e039c030080a7c4090201e70000300826058090218880080a024080781c700c020340a0200e121c03220023900a024087064020342502408071c000080a024130781c600c02338b302808039c030080d0297f024087
  | 7, 2, 12 => 0xce20080d02809021c020340a0248704c1c700c020340a024137f5c5169c020340a0240870004a0080d028090219c000c190080a02408700c020340a024087f1c190080a02408071bf7164030345502808039c5900c020340a024b2700c020342502413471c5114c020340a024087000031600d0280930d8d900c0d0280904c07700c027380d02809021c5900c0d02808038077
  | 7, 2, 13 => 0xc027380d0288f021c030080d0240806a017420d90080d02809021c03028090201e3a007700c020340a02408801d5600c020340a0200e70082d0342502408071c03009ff0340a02408700c026840d09409021c0303425024080f007700dfe1800202809021c030080d028091909c700cce0340a0242e01dc036c402028090201e70000300804094090218030340a0240801dc27
  | 7, 2, 14 => 0x364030080d028090b9c030340a0240801e03700cb30340a0241301dcd900c0203499024087009c90340a02408071c0300a020340a02413700c020280961808079c030080d0285f0001e700c02028090201e3b1c03028090203e078077000031340a0240807980202809020000781c7000030080d094090b180000c0d0285f0000760080d028080f80e071ceb00c020340a024137
  | 7, 2, 15 => 0xc600080a02408039c03064023300a024137144030080d0285f001c03160020340a10408700c020340a02408819c0300a050340a024087164030080d09009021c6e00c020342502413700c0d028098100801dc033380d09409020077144020980a0240815dcd900c020340a04c0e7000030082f0940902180000c191542502408600c190082502408079dc00080d028090201c7
  | 7, 3, 0 => 0x80d0280904c1c121c0306402029cd02408700c02034160240801dc030080a0248704c1e700c0d028090204601de07210020340a0240870080d02809020d0071c0021002028090201e600c026140d0280904dc032200d0280904c07700c020280912457079c5100c190082502408700c020342502408159c03008ce0340a0b80e700db10080d0280930dc5914c020340a024087
  | 7, 3, 1 => 0x80d02809020c3071c037f8020340a02408700c0218c0d09409021c03008ce2c00a2a408700c0d028090208901dc036bc020340a02413700c0d094120240801dc5900c0203c2502408700c020b42502408079c035cc0d0280902007700c020340a024b1021c030080d028090dc08700c024c40d02809021c00034250240801c1c600c0d0980a0200e01dc03064023380a294087
  | 7, 3, 2 => 0xc020340a02408641c03008ce028a9020a4700e090080d02809021c030340a0240801e08700c022cc0d02813039c03490023380a2a4087000030080d5640902180300828028090208b700c023380a02408209c03008b30340a0242e700c02028080f80e079c03008b30349902408700c020340a0200e76dc6e36402028090201e7164390340a0240804dc0203425024080781c7
  | 7, 3, 3 => 0xc0d0280902007355c030340a0240004c07700c020360d0280904dc0000c0203499024136000023380a2a408071803009785f80a02408700c028300d02809021c510080d094090201c7700030080a02408079c036c0020342502408700c02028090201e82dc030080d02809021e470080d028090201c829c03009c9028090201e7000030080d020000698023300d0280904c1c7
  | 7, 3, 4 => 0xc02028090201e341c030080d02a0f02408700c0d0280904c07071c6e008b30340a2b40874d8030080d09409021c0300a0e0340a0242c700c02338260280904dc03008653f40a02408700c020343b02408341c03220020340a04c0e7688030080d09409021c5900c020340a17c00700c02714b302809021c03220020340a0242e769c030080d02809021c030340a0248f020077
  | 7, 3, 5 => 0xc025c02502408079c0000c0202809020bb600c0216c0d02808039c03008ce03c0a02408700003094090201e01d80000c020340a1042c600002034a2024080718030080d03c0a0242c700d730080d02808039c000082602809020d560c0020342502408071c020340a026110201c700002034250200e0718030080d02a100200e700c020340a024082fdc0000c5502809020d06
  | 7, 3, 6 => 0xc190080d3dc09021c030080d02808039d9700e130340a0240801dc03008ce6540a02408700c020280919000079e1200c020340a0240870080d0945f02408071c020340a02413071c27164030080d02808201c5100c0202809020d0700c023380d028092f9c001b8020340a2b413600c0202809020c3079c530080d0980a024087000031600d0940915d803170023380a024087
  | 7, 3, 7 => 0xc580080d05809021c030080d264090201c700c881600d0280904dc030340a024086e007700d240099502809021cd9008ce0340a0244977bc030080d02809021c590080d094090201c7144030082502408079c02028090201e071cc70000203c0a024080718030080d02808038d5700c0d0940902007851c03008b30342523c087700510082602809021c03008cc0280904c1e7
  | 7, 3, 8 => 0xc020340a0240885dc030086502809020bf700003008250200e0798030080d0d82502000700c02034a009409021cd900c020340a10408700c020340a02408859c5900c0203c0a10408700c190080d02408069c030340a0244904c0770080a024080793b071c030080d028130381c700c600080d02808039c03064020340a0242c700c028540d02809021c030080d028090b81c7
  | 7, 3, 9 => 0x864030080d02809021c03008b3028090f807700db10080d0285f001c8300c0d0280902007700c020340a0200e545c03064020bc0a02408700c021940d028090f9c03008ce0340a2a413700003008a20240807989f00c020340a02408700c020b40d09409045c0300a1803c0a0240870c0030082502408079c03028090201e2080770092c0340a02408071c031f4020340a024137
  | 7, 3, 10 => 0xc020945f02408079c6e00c023900a024087000030080d028095ad8030080d028090207a7210030340a0240801de1c00c020340a0240870080d02a1b02408071c030080d0940800007700c020340a02408869c03008ed0285f024087000030080a3a4083a18030080d0280904c82700c02034260285f001c5900c020a00a02408700c190080a02408291c030980a024080f8077
  | 7, 3, 11 => 0xc02094e902408079c030080a878090201e700c025e00a02408351c020340a17c080001c700e1d0080d02809021c6e00c020340a02467700dcf0080d0280904dc032200d02809020c2700c020345509408001c030082d034090201a71b802028090201e071c030640203466024087144d90340a0240801dc0349c880080d02408700c020340a02408351c026dc0d028090201c7
  | 7, 3, 12 => 0xc022cc0d02841021c0000c02028090206d600c020340a02408885c000e8020342502408600c020e40d09408001c020340a0241301c1c700c020342502408581c0388002028090201e700c0d02809020b901dc030080d028090221f70080d0940902057071c5900c02094090201e7688030080d02841021c190340a0240801c1c7008b00340a02408071c020340a024132241c7
  | 7, 3, 13 => 0x3034f70240801d803138022cc0d02408720c030080d02808039c03009ce0340a0242e7000590e40d028090b18030080d0280989008700c02028080381e209c020340a02413071d9700c020b42609409021c020340a024082901c700c023300d02809301c030340a0241347007700c020280902223079c02034550280904c1c7888030080d02809021d240080d028090201c7
  | 7, 3, 14 => 0xe270080d02809021c00128020340a0242e600c0209412024080f9c02028090200e0781c700c0d02a260240801dc031940d0280902007700e250080d02809021c036840d02809020077164030080d028d2021c0000c020340a10413600c5c0080d0280904dc0300826028080f80e7000d90080a024490798030b4050342502408700c020340f0280904dc030080d028090b08b7
  | 7, 3, 15 => 0x64020340a0200e071c03009b7028090201e700003034090201a01d8511b80203425024087164020340a10408071c0000c0d028090b007668c030082f02809021c0000c4e0080d02413600c0202a1b02408079c51364020340a0200e700c02035950280904dc030080d09409021bf700c027242602809021c038a4020340a02408700c028a00d0280904dc03028092b408078077
  | 7, 4, 0 => 0xc020940902057079c03009ce03425024087000030bc0a0240801d8030640a0240807807700c020343641809021c03008ce028090201e700c022c00a02408079c0354c020340a02408700c020280904c89079c030080d8a82502408700c02034090201a079c3a00c020340a02413700c023380a02408301c031340d0280902007700c020340a0242c079c030080a17c080001e7
  | 7, 4, 1 => 0xce20080d09409021c03134390340a02408700c02028090201e291c03160022cc0a0243e7144030080d028090b1c030080d0240806a2b700c021540a02413079c02028090201e4801c700d240080a02408079c0d02809020070708b714403009b702809021c6e00c0d0280904c07700c020340a04d1c039cd90080d02808038d6700c020280904c1e01dc031340d1540a024087
  | 7, 4, 2 => 0xc028b80d02809021c038b40203425024087210020340a0240801dc0000c020340a02467600c023380d02809399c03008390280904c1e700c580080d09408001c03009a10340a0200e700c020982502408079c03009d50342502408700003008e40280902180000c0d19809020076144030640a0240801dcd900c02034160240870080d028090201c8b1c5100c02034090201a7
  | 7, 4, 3 => 0xc020340a04c0e639c031a4020340a02408700db00080d05809021c0d028090201e01c1c700c020340a024088c5c0000c020340a0b00e600c02330260280904dc0318c0d028090200774206e0080d02809021c5900c0f02809020077000030080d0280911d80300a2e5e00a02408700c4e0080d02408001c038c0020340a02413741c020342502408071e2f00c0d02809020077
  | 7, 4, 4 => 0x144023382602809021c0000c020bc0a0200e6164030080d3dc09021c0000c191540a0200e600c190080a0200e079c03064023cc0a02408700c0d0280904c0e01dda2164390340a0240871646e0080d09409021c030080d0240806a347164030080a10408079c030080d02809022337160020340a02413071c038c8020340a0240870c0030080d02408069c03034250240801ddb7
  | 7, 4, 5 => 0xc02028098d808079c9f00c0234c0a024087000030080d028090dd8eb00c020340a02408700e350080d02809021c0310c02028090201e700c022cc0d05809021c030080d17c090201a71b8030080d02813039c0000c0234c0a0240861440d0280902007071c033380d0280803807700db00340a0240801dc590e4b30340a0240871b8030080d028090b9cd90080d02809124487
  | 7, 4, 6 => 0xc020340a024c0225c5900c02034090201a700c020340a0200e59dc00164390340a02413600c0d0d8250240801dc020340a0245e0201c700c020bc0a17c09021c03064550285f02408700c020340a024088e1c030080d0940904cdf7688030340a0240801dcd90082f028090201c7000030080d1980803980300a370340a024137144030640202808039c030080d02808038567
  | 7, 4, 7 => 0x80d028080381e071c020340a024083081c7000030080d1a00904d85900c020bc0a02408700d070082502408079c030080d02809021b5700c0218c0d02808039c032200203416024087474030340a0241301dc5900c0203c0a0200e700c0203c0a024080b1da300c020340a024137000030080d0580904d8000340a0200e01c1c600c020340a0241322dc5900c020352d024087
  | 7, 4, 8 => 0xdb00080d02808039c03008b302808039b870340a17c0902007071c03160020280904c1e700c580340a02457079c03008e10340a0200e71b8023940d028ad021c03064ce2c00a02408700c0d028094bc0801dc031a4021940a02408700c19008cc02809021c03221730340a02408700c581340d02809021c03008ce028090209c70e8190080d02809021c030080d0299f024087
  | 7, 4, 9 => 0x164390340a02408001c020340a0240855c1c769c030080d09409021c590340a0240801c1c714403028090201e01dda71b8020340a2b4087000031800209409021803034250240804c07706402028090203e071c03034360f4250240870080d028098e408071c020340a02408070487144020340a0200e071c5900c020340a02134720c030080a02413079c02338b3028090201c7
  | 7, 4, 10 => 0x8cc0340a02408071c030340a0240801e3a700c020340902057069c9a364020340a02408700c020280917808079cd900c880340a21c0874d8030080d02808039c030080d0d8250200e7364020bc0a02408125c020340a02408071a47210580080d02809021da200c020340a0200e700d830340a0241301dc03008ce028a90200771c0031340d02809021c5100c580340a024577
  | 7, 4, 11 => 0xc19008ce028090b9c030080d0280904cd671646e0080d02841021c030080d2880902007700c02028090201e309c030082f0280902057700c4d0340a024083e9c0000c580340a15c0e6000030080d028090b98030080d0280803972700c02034250200e01dcd900c022cc0a0243e70080d0280929408071c0000c0a0200e07807670003008db02809021c030340a0240801e3b7
  | 7, 4, 12 => 0x758840080d02809021c0203425024080723c7164390340a02441021c03008b00980a02408700c020940919008079c030080d154a2024087364020340a02408355c030080d098090201a700c022cce1028090f9c020340a17c080381c700dd00080a02408079c030080d154250200e700c021e00d02809021cd900c020342502000727d5b0080d02809021c0d028092a40801c1c7
  | 7, 4, 13 => 0x164020340a0200e071c020340a024080b01c7144030080a0200e079e400e8020340a02408700c020340a0263f021c0000c020347302408600c020e40d09408039c020340a0240812448700c028f80d02809021c0000c02250090201e68f4030080d02809021c510080d0980a02413700c0a17c090201e01dc036c0022cc0a0243e70003a0080d05809021851008260280921c087
  | 7, 4, 14 => 0xc020340a3a40904dc000e80d02809020076268022cc0d02809021c030080a0240855c1e7000030080d0d8250018030080d02809124df716403028090201e01dc03220b30340a21c08700c020980a02408291c026b00d028090201c7364020340a02413071c030080d0286a02408700c02098550280904dc03028e90240807807700c020e40d28809021c030080a02408078487
  | 7, 4, 15 => 0x32200d0288704d89f00c020342502408700c023300a02408079ceb00c020340a02467700c58034250240801dc0000c02214250240860080d094090203c071c030080d0940902188700c020340a02408905c030080a0200e3581e73ac03008e402809021c023380d028090b81c700c19008ce09409021c030080d0951f02413700dc50340a0240801dc030340a02441020077
  | 7, 5, 0 => 0xcf40082502408079c030080d028e9020a47000020340a17c0007180000c021940a0242e6364020340a0244901dc030080d0280904c9c700c020280929408079c530080d02809020ba7910030080d02809021c00268020340a02413600c0203c0a0240804dc0300a430340a024087908030080a02408079c02028090201e3a01c700c022cc0d09408001cd900c0203472024087
  | 7, 5, 1 => 0x1446e0340a0240801dc030080d02809022477008b30340a02413071c0000c0203425000136000030080d1d4090218030340a0240801dbf700c020285f0200e079c030080d094090207a700c88008b3028090f9e4600c020340a02408700c0a024a90201e01dc0300863028090203e70000326c0203409021803914020340a02408700c020342502413069c0014c02028090201e6
  | 7, 5, 2 => 0xdce0340a0240801dc030080d02809470df70003a0080d028080398d900c020280904c1e70080d0280815c0e071e4900c0203416024087164030080a0200e079c030080d029f40200e700c02028090202c079c023380d094090201c700c7d0080d02809001c030340a9200902007700c58008ce028a9021cd900c4d0340a02408700c02028e90200e079c0341c02034090201a7
  | 7, 5, 3 => 0xc580080d28809021c035c40d0280902007700c023380a0242e079c030640202809020d5700c580080d09408039c03009e70342502408700c020340a2a408291c030080a02408079c270080d0280902046071c880080d0280904c1c72ac580080d02809021c0000c02034090209361b8d90082f02809021c030080d0940904d3a736402028090201e209c030080d4a025024087
  | 7, 5, 4 => 0x30080a17c000798036c4020340a024137268020340a02408071c031600d0980a024577268020340a024084e1c0312c020342502408700c880340a21c08071c036c4580340a02457700c26028090201e01dc020340a024082241c70080d0941202408071c030080d028090224a7210d90080d02809021c0313802034090200e700ce20340a0240801dc0300825024080f01e7
  | 7, 5, 5 => 0xc022cc0a02413079c030340a0240801dcc700dcb0080d02809021c030080d02809021d8700c0d028090211c01dc0300a0e0340a0240871b8020340a02408121c000080d02809020ba61446e0080d02808039cbc00c02028090201e70080d028080381c3b1c0360c0d02809020c2700c023380a02408341c03134b30340a0240871643a0080d02809021c030080d02808039bf7
  | 7, 5, 6 => 0x1646e0345502809021c030080a020570381e700c0d028090f81301dc0000c4d0340a0241360003a008b3028090f9803009ce0340a0200e7000390340a0240822d803008ce094090201e70080d0280923c08071c020340a0240004c1c700003008b3028092758591b80d0280902007700c020342502000071c031600203c0a02408700c191540a02408341c580340a0240815c1c7
  | 7, 5, 7 => 0xc880080d028091fdc030640202809021b8700c020280902046079c03388020340a0200e700d500340a0240801dc03220020280904c1e700c025c40d02808039c84008b30340a02408727c030080d02841021c0306402034250241371b8d90080d02809119c03008ce0280919008700c023300a02408271c0392c020340a024087000030080d028380218030080d0280904cec7
  | 7, 5, 8 => 0xd1e0340a0240801dc030340a024b1020077000030080a024084d5803034250240801dab700c020280902089079c0300825048090201e700003008b3028090b9803008ce36c0a02408700d730080a02408079c0000825024080781c600c020980a0200e079c6e00c020341602408700c027540d02808039cd9160020340a02449700c022cc0d094090f9c03034250240801c567
  | 7, 5, 9 => 0xc020340a02408935c00108020342502408600c580280902057079c6e364020340a02413700c02028090201e765c591b8020340a0200e700003009130240807980000c0203425020b9600c020b40d0940904dc8300c190080a02408700c0d028080380776dc030080d028084700e7930030080d02809021cd900c0d09409020077268030080a02408079c00210020340a024136
  | 7, 5, 10 => 0x80d0280904c1c6fdcd900c023380a2a4087474020340a02408121ceb1b8020340a2b408700c020340a93808039c03009c90340a02413700c4d0340a02408071c038c0020340a024087144d90640202809021c5300c0d0280902007700c020340a0200e4edc030080a0248f0201e700cf4008ce02809021c590e40d028090200e700c020280900013079c03009ce2cc0a0243e7
  | 7, 5, 11 => 0xe80d028090203e01dc03028090201e01cd0700cb3034250240801dc030340a0240827407700c020340a04cdf039c030080a024130781c7164030080d094090b1c03388022cc0a0243e7000030080f028090b19c000c020340a02413700c023302602809021c03540020340a0200e700c886c00d02809021ceb00c0203425024087000030080a024082fd9a700c0d02809020077
  | 7, 5, 12 => 0xc02034d802408079c032200d0940902007700c020342502413301c03064021940a024087000d90080d02809119803008e50340a0200e700003034250241301d84a00c020340a02408700c020340a02413341cd900c02034a20240875e4030080d02809021c510082602809020077364030080d09408039c530086f0340a024087009780340a02408071c03478020340a0200e7
  | 7, 5, 13 => 0x318002028080399a300c020340a02408700c02034940240801dc030340a02013038077000030080d0580900180000cf4028090213b6000d90082f028091258020340a024082e41c700c020340a0240822dc51008260280902013700c885400d02887021c03008ce2cc0a2a4087604030080d02809021c030340a024080b807700c020342502413079c030280919008078077
  | 7, 5, 14 => 0x144030080d0940904dc000092c028090201c60080d0280904c1c731c030080a0244904c1e700c02339b702809021c030340a1680902007700c020340a024132c9cd900c0203c0a02408700c0d028090212001dc03008ce0980a0242e7900030080d02809021d1d00c0d0280902007727c590e40d02809021c030080d0280919013769c030080d02808039c03150020340a024087
  | 7, 5, 15 => 0xc0d028090200785dc03180020285f02408700c0d0280902007859c0338802028090203e700c02034db0280904dc03008b3034a202408700c193380a0240801dc030080d02809000c0700e4f0080d02809021c000080d3dc090201c600c023380d02408069c03008b3034250200e70000300865028090f980000c023380a2a413600c023380d028090b1c0000c02034730242e6
  | 7, 6, 0 => 0xc0030080d0940904dc0000c020342504c0e6000020340a024491218020340a02408071de700c029400d02809021c0000c0202809020d461b803008b3028090f9c0000c02034250242e6000030080d0240834580300978028090201e700c023382f02809021c03064ce1540a02408727c030340a0240801dc020340a898090201c70080d02809021a0071c021940d028090201c7
  | 7, 6, 1 => 0xc0d02809020071e9c6e0080d02809020d5700c0294c0d02809021c530080d02809020077144d90080a02408079c030080a190080381e700c023382609409021da200c0203c0a02408700002034090201a071803490191540a024087000030080d2880904d80360c0d0280902007700c029480d09409021c033d00a02408078077000020340a0242c0718030080d0280904e517
  | 7, 6, 2 => 0xc020280952408079ceb00c020340a104087000020bc0a0240807180006455028090201c6604030086502809021c190080a024080781c70c00341c0203409021c530080d1540a02408700cf40080d0280904dc03008b303c0a02408700c020340a9540904dc5100c025e00a02408700c023380d19809021e5400c020340a024087134020340a02408071c03034250240801c1c7
  | 7, 6, 3 => 0x80d094090201c709c0000c0203c0a02413600c020280904d1c079c031615b0340a024577164030080d4b441021c53008390340a024087164030080a024082edc03064020340a0244771b8020340a02413071d0800c020340a02413700003008cc0280930185900c020340a1042c73380d0280902007071c030340a9580902007700c0d02808039b801dc030080a024082e41e7
  | 7, 6, 4 => 0x300863028090f98031600d0280803807700de70340a0240801dcd9008b30340a02449700003008f70240807986e364020340a178087000031940a0240801d803008ce0340a2a42e7144580082602809021c032200203c0a02408700c02028090201e1b5c0356c020340a024137144190080a02408071c03064023380a0200e7164030080d0940904dc03160020340a024c37
  | 7, 6, 5 => 0x870030080d02808039c030080d0280803a1a700c0d028099600801dc033d002028080381e700ce23840d02809021c03220580342502408700c020280904c1e4edc590080f028090201c70080d02a5702408071c030080a898090201e700c02028090201e681c0300865028090201e70080d02809021ab071c03009a1028090201e700c4d4340d02809021c9f00c020340a0200e7
  | 7, 6, 6 => 0xc02034090201a969c5100c021940a02408700c02034a202408071c020340a024130381c7008e10340a02408071e590080d028090201c700c020340a17c0001dcd9220020340a02449700c0d094090204901dc03160020349402408700003008090201a0798510080d02809020ec700c02034250200e071c0000c02028090b01e600c020340a0200e1e9c030080d02809020b47
  | 7, 6, 7 => 0xc0202a5d02408079c030080d0280902080700c026dc0d0280904dc030080d9700a02413700cce028090201e01dc030080f0280902000700c0d02808038b901de5b00c020340a024087008ce0340a0200e071c0000c020340a16800600c02034550285f001c031f402034250240876c0020340a02408071dc000a370340a02408700c4d0080a02408079c030340a024ad04c077
  | 7, 6, 8 => 0x164030080d028095adc0398002034160240870000300866024080798030640d0280904c07700c0279c0d02808039d360080d028090201c70080d0d82502408071c03008b00340a024137688020340a02408071c6e0080a0240807882700c020340a0240897dc03160ce0340a02457700c020e40d0285f001c030080d028090209c700c02028090201e979c6e00c020280904c1e7
  | 7, 6, 9 => 0x580340a024570718031600d028090207a70080d0940902007071c030080d0280904ca4714c580080d02809021c030080a02408079ab700e250080d02808039c00028090201e01c1c600d240080d0280904dc032200d028870207a7474020340a02413071c030080d0bc0a02413700c19034550280904dc032cc0d028090f807700c020bc0a02487021c0392c020340a0242e7
  | 7, 6, 10 => 0x3ac590e40d02809021c020342502408071d97164020340a024083b1c0000c02028090207c600c580080d02903021c030080a0249d04c1e700c020366309409021c0203455094090201c700c0203c0a02441021c5900c02028090206d700c029882f02809021c030080d0982502413700c029840d09409021c03009ce3380a2a408700e290080d02808039c0300863028090201e7
  | 7, 6, 11 => 0x1c0530080d02809021c030082d0341202408700c023380a0200e079c0000c0d02809020fa600db00080a02408079c02034250240804c1c700c020340f09409021c030080d028090dc8b700c020340a02408995e6400c02034f702408700c020bc0a0245e021c5900c021940a0240870006c0080d028090218030080a024130381e700c020340a024087edc03008e1028090201e7
  | 7, 6, 12 => 0xc020d82502408079da200c020340a370087688030080a02408079ceb00c0d0280902007700c02028080381e291c030080d6542502408700c02194af02809021c03064020340a04c0e700db10080d02809021c5100c020340a02447760c020340a02413071c030340a2280904c07700c190080d028090b9c5900c020340a1041371b8020340a02413471c031700203425024087
  | 7, 6, 13 => 0x1640303455028090b1c030082f028090204874d8030089802809021c030080d028f0024137474030080a02413079c3a00c02034250240870003a06402028090218000080a0200e0781c600c022cc0a02408079c5900c0d028090b007700c0d02809020e801dc03009ec0340a02408700c022cc0d0283e039c030340a0200e01c56700c025e02602809021d3600c02028090201e7
  | 7, 6, 14 => 0xc021542502408079c6e064020340a2b40871b803034250240801dc3a008ce0340a02408700c191540a0240855dc030080a024089981e7000031600a024570798d900c0d0280803807700c020340a024083b1c03008250240807807700c880340a0241337dc030340a0243e00007700c580080d0285f001c030340a0200e01dab700c020280904c1e481c03064027140a024087
  | 7, 6, 15 => 0xc0d0280904c1e01dc03008250240804c1e716403008e402809021c0300839094090201e7128030080d028090b9c030340a0241330007700e670080d02809021cd900c0202809020b4700d070080d0940904dc03008ce0340a024fb700c023380d02809075c030080d1402502408700c580080d43009021c0000c020340a0247f60080a17c090201e071c030080a024082093b7
  | 7, 7, 0 => 0x1446e0640202809021c0360c020280904c1e700c028dc0d028090b9df60080d028090201c700c020350409409021c030080d0280904e6b700c020340a0241d291c039a8020340a024087164030080d0280919dc03064550280929408700c190080a024086fdc030080d02a6902408716402028090201e071e6800c020340a024087144194780202809021c0000d0703506024086
  | 7, 7, 1 => 0x1646e0080f02809021c0000c0d1d009020076144022cc2602809021c580080d094090201c7144030340a0241301dc03008650980a024087164030080d0282c039e6c00c020340a024087688510082602809021c030080d0602502408700c580080d0950f021c020340a024410201c7164030080d0280911dceb00c020340a0200e700daf0340a0240801dc030083102809020487
  | 7, 7, 2 => 0xc020349902408079c030080d03c0a104087000030340a04c0e01d8030080d0280902270700051008260280904d803008b3028e902408700e6f0080d02809021c5900c0234c0a024087000030340a0242e01d8d900c020bc0a0241370080d02a6e02408071c039b4020340a02408700c025880d0280904dc032cc0d02808038077000030080d0288a2258510c00203425024087
  | 7, 7, 3 => 0x590e40d094090218030080d3cc0a02413700cce0980a0240801dc030080d0280837c0e700c026140d02808039c4a008ce0340a02408700c880340a0200e01dc030080d028133000e7164030080d028090ddc03008b30349402408700c020340a0242e079c031600d0280915cc27364530080d02809021c51220020980a02408700c58034f30280915ddc000c020340a024087
  | 7, 7, 4 => 0x144030080d26409021da21b8020340a0240870080a0240815c1e071c027380d028090201c700c020a00d02809021da300c020342502408700dd00080d0280904de7300c020340a02408700c02034250240822dda2478020340a0240873ac032200d02887021c030080d028099c80870c0030080d04809021c039c4020342502408700c020340a04c0e079c030080d0280904cc27
  | 7, 7, 5 => 0x340a0240801c1c709ce20080d028090201c700c190080a0243e04dc001b80d028ad02007600c020340a02413121c5100c020340a04c0e700c02338b30280904dc030080a024410201e71b8030080f02809021c030080d02809020d07000030080d2500904d8000e802028090201e600c0d0285f0241301dc5100c020340a0242e71b9360080d02809021c030080d0280915d1c7
  | 7, 7, 6 => 0x80d028090201c801c030080d3dc0902007716403034550280904de7400c020340a024087144020980a02408001c03028090203e01c5675d0030080d0280904dc8300c02094090201e7164300080d09409021c027540d028090201c700c190080d28409021c030080d5c02502408700c020342502408301c5900c0d0280904c07700c580082502408079c6e00c020340a024be7
  | 7, 7, 7 => 0x1446e0080a02408079c030080d02a75024137000030080d28009021803008b30340a40c087364030080d0285f001c030080a0240820920700c023382602808039c030080d094090222b700d730080d028090b1c030080d02809020b2700c020343602408069c030080d0280919000700c020340a04c0e359c53008b30340a02408700c190080d02841021c0000c020340a0b80e6
  | 7, 7, 8 => 0x80d028090213b071c031a44d0340a0240873643a0082f02809021c020340a02408072767000030080d454090218020340a0243e04c1c7000030343d094090218030340a024a904c07700c0d028090200791dc030080d0240806807700daf1600d02809021c030080f028090200e700c0202a4802408079c0014c020340a02413600c580080d028d2021c030340a0200e01c1c7
  | 7, 7, 9 => 0xc0d0280943c0801dc0300839034090201a70080d028090218e071c5900c020340a04c0e70080d028080381c709c030340a0240820807700c020340a02611021c0300a770340a0200e7164030080d028090b9c030082f0280902007700d240080d028a5021c0000c02028a9020a4669cd90080d02809125c030080d154090201a700c027380a02408079c033380d028a9020077
  | 7, 7, 10 => 0x80d0950602408071c030340a0240801e4a700c020985509409021c030082f0280902013700c191540a0240804dc032cc0a024080f807700c02034660240801dc0300a430340a0200e700dcf0340a0240801dc03009d5028090201e7144020342609409021c03008aa0340a02413700ce20080a02408079c020340a0241337c1c700c020340a0200e9e1c030080d0240804c1a7
  | 7, 7, 11 => 0xc020340a024139e9c03160020340a02557700c020280904c1e3a1c03034260280904c07700c022340d02809021c030080d028410208b700c02034253a409021c3a06402028090203e700c0d028090213701dc00164390340a10408600c60008ce02809021c0306402028090209d700c881600d02808039cd90080d094090201c700c022cc0d0285f001c039e4600080a024087
  | 7, 7, 12 => 0xc02028090f813079c530080d028090201c700c020340a0241376dc9f00c0203c0a024087000030080d028092f98031f4020340a0200e700c020340a3340904dc030340a75c090200771646e0080a02408079c023940d028090201c700c02028090201e731c030080d028090227b7000030080f028090218030340a0204903807700c020340a0e00822dc03028090201e01ddb7
  | 7, 7, 13 => 0xc029f40d02809021c03008ce0342502413700cf40340a02408341c030080d028410201e700c190080a024080b9c0000c022cc250243e600c020340a0200e209c591b8e50340a02408700c029f00d02809021c030080d094090209c7000030340a1040801d9a70080d028090201c700c5c0340a0240801dcd9009e70340a0240870340a0240804c07071c030340f02809020077
  | 7, 7, 14 => 0xc190080d05809021c020340a0267e0201c736403008ed02809021cc700c020340a02408727cd90080d02809125c03064020285a024087164030080d1d409021c030080d0291602408700c190080a02408481c030080a0241337c1e7008b30342502408071c020340a83c090201c700c0d6540a0240801de44268020340a02408700c02028090218e079c0316002034f7024087
  | 7, 7, 15 => 0x80d1540a0200e071c0316002034090201a70000203425024130718030080d0980a04c0e700c580080d028090b1c039fc02034a2024087364030082502408079c5100c020340a10408700c020950602408079c020340a0200e01c1c700c0203426028090b9c000080d314090201c60e8030340a0240801dc030084f0340a02413700c020342626409021cc700c025e00a024087
  | 7, 8, 0 => 0x3a0082602809021803160020bc0a024087268030080d0280904dc030080a026800201e700c0216c0d0280904dc03008e5028090201e70080d028090202e071c0382402028090201e70080d028080381c765c03160024cc0a02408700c02034250480904dc030082d03436024087220020342502408071c039e4020340a024087000020340a024081e58035cc020340a024137
  | 7, 8, 1 => 0xc020340a02408291cd900c020340a348087000ca0080d0940902180302809020130780770080d0280902120071c03490020340a02408714c030080a02408079d1d0080d028090201c700c5c0080d02808039c030080d0285f0001c700c027880d02809021c030080d06016024087001360080d028091258020340a020130381c7000030340a21c081e98030080d03c0a0200e7
  | 7, 8, 2 => 0x144d90082f02809021c030640202808039b8700c0d45409020076adc030080d0280904cd570000313802034080398030340a024083b8077000020340a024084e1803160020346602408700c020359502808039c0373c580340a02408700c02a080d09409021c036c4020342502408700c020340a02413765c030080da042502408769c030080a02408079c020340a168090201c7
  | 7, 8, 3 => 0xc02028080381e01dc590e40d028090208b71b80d028090200776dc030080d09409020ec700c0d094090203e01dc6e0080d028ad020ec700c600080d0280904dc3a00c020340a0200e700e850080d02809021c9f0080d028090201c71600d0280902007071c0300a840340a0240870080d028090201ca0dc03008b3094090201e7000025e00a02408071819008ce028090201c7
  | 7, 8, 4 => 0xc880082502408079c020340a024081e81c700c021540a0200e079c03388020340a40c08700c028600d02809021c6e00cae0080d02408700003008250241307986e00c0d0280803807700003008d8024080799830080d028090201c7164030080d02838021c03138020345f02408700c19009e702809021c030340a2280902007700c020c40d02809021c030080d02809022867
  | 7, 8, 5 => 0xe880080d02809021da300c0d028090200770080d028090201c885c0000c0d05809020076700030080d028090b9c030080a0240807a877474030080a02408079c030340a0240801c8b700c020280804c0e079c032200d6540a21c08700c020e40a0200e079c510080d0280902048700c0d0280902057309c020340a0200e6e01c700e370340a0240801dc030080a024080b81e7
  | 7, 8, 6 => 0x160020340a0200e071c510080d02808038d6700c0d0280902007a25e0700c020340a024087000021940a02408071803310020340a0240870e8020340a0240801dc030080d0280904db8700c027380d0285f001c030080d0280902077700c020340a024088b1c0303455028090208b700c020340a024082e9c0000c020343b024086128023380d028090b9c030080a168090201e7
  | 7, 8, 7 => 0xc020340a02408a31c030080d028090226b700c580080d0280904dc030080a024130788270340a0240801da0071c8300c0a02408078077364030080d3dc09021c0350c020340a024087a2c030080d02809021c0000c022600a02408627c030080a02408079c030340a0240830007700c58028090201e01dc6e364020342502408700c02a280d02808039c5100826028090200e7
  | 7, 8, 8 => 0xc02028090201e1e9c0300826028090f813700c022cc0d0280955dc0300a8e0340a024087000030080d028093999c000c02034250240873ac030080f02809021c8300c020340a0241377006e0080d028ad021c030080da34f702408700c19008b3028090f9c020342502408071bf70c0030080d0d809021c0360c02028090201e700c023380a02408159c03009c903425024087
  | 7, 8, 9 => 0xc023386302809021e8f00c020340a0240870080d02808038b9071c030080d028080388b7950030340a0240801dcd900c02034090201a700c020980a024084edcd900c020340a0242c7000030080d0948a04d800164390340a0200e600c190080d09408001c5900c0203c0a0242c700c025e00d0280904dc0300825024080781c700c020340a024133edc0300a370340a0200e7
  | 7, 8, 10 => 0xc020342502408341c030080d028090f89c700c0218c2f02809021cd900c191540a02408700c5c0080a024080f9c031600d028080398e700c020340a02408a41c030080d028083598e7000030080d028003b9851364020340a02413768c030080d02808039c023380a024080781c700c029880d02809021c0000c02034160200e6210030080d0280904dc030080a0200e6e01e7
  | 7, 8, 11 => 0x20c030080a0200e079c0000c020340a024b2600c020b40d09408001c0d02809020071581c700c020340a020c0039c0316002028080381e7164020340a0200e359c0000c02034250f800600c022cc0d3dc09021c4200c0203425024087164390340a17c09021c030340a02408358077064020340a02413071c030083601025024087000020340a2b4083b180000c023380a2a42e6
  | 7, 8, 12 => 0x340a0240801dab071c0000c0202809020b46688030080d028090b1c51034260280902007700c022a80a0240804dc030080d02809020c27
  | 8, 0, 0 => 0x144030080d0285f024088000030080d02808038d6700c023380d028090203e80005900c0d1540a024087164030080d028090201e8000030080d028090215770005900c0d028090200770000306402028090203e700c020340a17c090201e8000030080d028090204870005100c020340a0200e700c190080d0980a02408800003008ce2cc0a02408700c580080d028090201c80000000c0203494024086000030340a17c09020077
  | 8, 0, 1 => 0x36403220020340a024088000d900c020340a0241371b8030080d028090200780005900c020340a0200e7000030080d028090202c700c022cce10340a02408800c580080d02809020498000030080d0285f0200e736403008b30340a024088000020340a024080f81c71b8030080d02809020468000030340a024a90200770000014c020340a0240861645100c020340a02408800c020340a0240804d1c800003008cc0340a024087
  | 8, 0, 2 => 0xc190080d02809020d0800003008b30340a02413700c020340a02408038078000030080a024080f81e70000000c020340a17c006144030080d02809020578000030080a02408078e8700003034260280902007700ce2160020340a0240881b8030080d02809020138164030080d0285f024088000030080d094090203c700003008ce0340a0242e7000030080d02809021c2700c020340a0240815c1e81b8030080d1540a024088
  | 8, 0, 3 => 0xdb10080d0285f02408800c022cc0d028090200080009a00c020340a024087000030080d09412024087000035cc020340a024087000000080d094090201c6000030080d0980a0200e7000030080d0280902046700003220020340a024137164030080d028092a408800c020e40d028090200e8000030080d0280815c0e700003008ce0342502408700c88008b30340a02408800c0203455028090200e8364030080d02809020008
  | 8, 0, 4 => 0xc020340a024080001c800c020342602809020578000030080d02809021b8700c022cc0d0280902049800c580080d028090200e87005100c020340a0240880000000c02094090201e600c880080d028090201c8000030080d0280904c1c700003180020340a024087000030080d02809020d57000030080d0280900013700c022cc0d028090201c8000031600d0280902057700c02034260285f0240881b803160020340a024088
  | 8, 0, 5 => 0x30080d02809020b97000190080d028090201c700051364020340a02408700d24064020340a0240880008400c020340a02408727c03160020340a02408800003009780340a02408700c19008ce0340a0240880000300826028090203e700ce2008b30340a0240880008300c020340a02408700c022cd710340a024088000030080a0240807882700c880080d02809020498000030080d0280912413700c02738b30340a024088
  | 8, 0, 6 => 0xc020340a024080f807800003134020340a02408700c88540020340a0240880000000c02034090201a61b803008b30340a0240880000000c020340a0242c6364030080d028090200e800c0233a370340a024088000030080a024ad0201e7000030080d02a2602408700003008650340a02408700003009a10340a02408769cd900c020340a0240880000000c02034f7024086000030080d0280904d1c71b8d900c020340a024088
  | 8, 0, 7 => 0x3008630340a0240870005900c0203c0a02408714403008ce0340a024088000030080d02809021ab7000000340a0240801c1c600c022cc0d028090200e80000000c02034660240860005100c190080a024087000030080d0280902056700c023380d028090201e81b803220020340a0240880006e00c020340a024137000033380d028090200770000000c020bc0a0240860000000c191540a0240860000306402028090201e7
  | 8, 0, 8 => 0x30080d0940902007716403008ce0340a0240880000000c0a024080780760011d00c020340a024137000000080d028080381c600c023380d0285f0240880013600c020340a024087000030080d0d825024087001a200c020340a024087000510080d028090201c700003008ce0340a0200e7000036c0020340a024087000030080d0280904c0e727cd900c020340a024088000020340a024080781c700c020340a0240804cdf8
  | 8, 0, 9 => 0xc02028080381e6144030080d0280921c08800c880080d028090207a80000360c020340a02413700c020340a024870201e800c190080d02809294088000590080d028090201c70005100c02028090201e7000030080d0940902013700003008390342502408700c020340a024080381c8000020340a17c090201c7000030080d1542502408700c580080d028090203e800c190080d028090215780000000c580340a024576
  | 8, 0, 10 => 0x30080d02a48024087364030080d028090203e8000511b8020340a024087000030080d02809021bf700c020340a024ad020078000030080a024a90201e700003160020342502408700003009c50340a024087000000e8020340a024086000020340a0240815c1c70005900c02028090201e700c023380d0980a024088000030080a3a4090201e7000030080a17c090201e700c023380d02809020578000020340a024a90201c7
  | 8, 0, 11 => 0x591b8020340a024087000030340a0240801ddb73ac03220020340a02408800c022cc0d028090203e800c190080d0280902013869c6e00c020340a02408870003008ce0340a0240880000300826028090201e700003009d50340a02408700c580080d0280943c08800003388020340a0240871b803008e50340a02408800db00080d028090203e836403009850340a024088000030080a0240815c1e700003009ce0340a024087
  | 8, 0, 12 => 0x144030080d0280902007800c020340a0240804cc08001a700c020340a0240870000000c600080a024086000030340a0240804c0770005300c020340a02408700c19160020340a02408800c020340a02408078078000d900c0203425024087164030080d028090202c8000030080d0950602408700c580080d028092b4088000030080d0280904cdf700c880080d028090203e8000030080d028090f813700c02034260280921c088
  | 8, 0, 13 => 0x30080d028090212070011d00c020340a02408700c020340a17c09020078000030080d0280804c0e700003008390340a0200e7000030080d028090202e7000030080a024640201e7000032200203425024087000030080d1540a0200e70000000c0203425024136000030080d02808038077144030080d028090201380003a0080d028090203e700003008b303425024087000030080d028090209d700c020340a0240804c1e8
  | 8, 0, 14 => 0x30080d094090201c700c020340a024a9020078000030080d028090207a700d24008ce0340a0240880000360c020340a024087000033d002028090201e7164030080d0280902013800c580080d028090201e800c02338b00340a0240880009f00c020340a024087000031600d028090200770000000c025e00a02408600c020e40d0285f02408800003064023380a024087000030080d0285a02408700c02034550285f024088
  | 8, 0, 15 => 0xc880080d6540a02408868803064020340a024088000030080d0940902049700c580080d0285f02408800c0203426028090200783ac6e00c020340a024088000030340a0240801da0700c022cc0d028092b408800003160020340a0200e700003009e70340a0240870000000c021940a02408636403064020340a024088000023380d028090201c7000030080d02808039b8714403160020340a02408800c023380d02809020a48
  | 8, 1, 0 => 0xd900c0d02809020077000030340a0240801dab700c580080d028092a4088000000080a024080781c668cd900c020340a02408800003008b30340a0243e7000030340a0240801c56700c19220020340a02408800003064020340a02413700003008ce028090201e700c02034260280902013816403160020340a024088000030080d02808038b971b8030080d028090203e800c19008b30340a024088000030080d028092b4137
  | 8, 1, 1 => 0x6e00c020342502408700c022cc0d028090201e8000d900c020340a0200e7000030080d028090f8007000032cc0d0280902007700c580080d0980a02408800c190080d028090201c80005900c020340a0242c700db1160020340a024088000eb00c020340a02408768c03008b30340a024088144d900c020340a024088000030080d0288a02413700c190080d02809020008000020340a024870201c7364030080d028090201e8
  | 8, 1, 2 => 0xc020349902408614403220020340a02408800003008b30340a0200e70005100c020340a02413700c190080d02809020498164d900c020340a024088000036bc020340a02408700c880080d028090201e8364030080d0285f02408814403008b30340a024088000030080d0280904c1e7000030080a024870201e7000032200d02809020077000030080d0280904cc076885100c020340a0240880000000c0d0280904c076
  | 8, 1, 3 => 0x1b8020340a2b408600c880080d0285f024088000030080d0285f024137144030080d0280902000816403008b30340a024088000030340a0240801c1c700ce2064020340a0240886885900c020340a02408800003008ce0980a02408700003220020340a0200e7364030080d028092a408800c022cc0d0285f02408800c020340a024080001e80000000c020340a04c0e6000030340a024080000770000000c020340a0242e6
  | 8, 1, 4 => 0xc020340a17c090201c8164030080d0280902000800003008ce0340a2a408700c19478020340a02408800c022cc0d02809020578000031f4020340a024087000030080d028092a4137000030340a02408124077000030080d028080381c700003220580340a02408700c022cc0d028092a408816403220020340a0240880005900c020340a024137000020340a02408071c2700c022cc0d028090209c8364030080d02809020578
  | 8, 1, 5 => 0x164030080d028091040880000203455028090201c7000030080d028081240e700db1220020340a024088000030080d0980a024137000030080d02809021377000020340a0240801c1c700c023380d0280902013800c020e4ce0340a02408800003008b3028090203e70000373c020340a02408700c022cc0d0980a024088000030080d0280915c13700c023380d1540a02408800c023380d028090200781b803064020340a024088
  | 8, 1, 6 => 0xc0203426028090200080003a00c020340a02408700c020340a0240815c1c800c027380d0285f0240880000000c4e0080d02408600c020340a024080793b8000030080d6540a0240870000000c020340a10408600003170020340a024087000020340a0240804c1c7000030080d03c0a02408700c5856c020340a02408800c190080d028090200e8000020340a02408071d97000030080d029d702408700c880080d0980a024088
  | 8, 1, 7 => 0x6e00c020340a0200e700c020340a024080381e8000030080d0288a024087000030080d094090203e7000030340a02408038077000580080d028090201c7000030080d028080398e7000030080d02809020ee71446e00c020340a024088000030080a0240804c1e70000300839028090201e700c58008ce0340a0240881b8030080d028090201e80000300855028090201e70006e00c0d02809020077000030080a02408078077
  | 8, 1, 8 => 0x36403008ce0340a024088000030080d029e8024087164030080d028090200e80008300c02028090201e769c030080d0285f024088000030080d02809020c070000316002028090201e700c020340a024080792081646e00c020340a024088001a300c020340a0240870000000c02034160240861b8030080d0285f024088000030080d028090208b700c880080d02809020c38144030080d028090200e800000164390340a024086
  | 8, 1, 9 => 0x30080d028090209c700000268020340a02408600c190080d028090203e827c5900c020340a0240881b8030080d02809020ec80000000c880340a21c08600c02338b30340a024088000030080d0951f024087000030080d028e9024087000d90080d028090201c700003008261540a02408700c580080d02809020c2800c580080d3cc0a024088000510080d0980a024087364030080d0bc0a0240881b8030080d02809020578
  | 8, 1, 10 => 0x36c4020340a02408700c020340a0240804c0787006e00c020340a024088364030080d0280921c088000880080d028090201c7000000080d0280904c1c6000d900c02028090201e700d24220020340a024088000d90080d02809020497000022cc0d028090201c700c0203426028090200e800c88008ce0340a0240880000000c020342502000600003008ce0340a0241370000000c022cc0a0243e6000030080d094090201a7
  | 8, 1, 11 => 0x30080d028091245770000322002028090201e700c022cc0d0280921c0880000306402034250240870000000c020280904c1e6000030080d02809020ec7000030340a024080f80770000000c4d0340a02408600c020e40d02809020138364030080d02809178088000020340a024080001c700c020340a02408078e8800003008b3028090201e700c023380d028090201c800c020345502809020138000030080d058090203e7
  | 8, 1, 12 => 0xc580080d02809020138000030080a024080781c73ac5900c020340a024088001c000c020340a024087000020340a02408071bf700003009c90340a02408700c02738ce0340a024088000030080a024080001e7000030080d028080f80e70006e364020340a0240871b8030080d36c0a024088000030082d0342502408700c023380d02809020498000030080d0280921c13700000210020340a024086364030080d02809020488
  | 8, 1, 13 => 0xc02034250200e6000030080d36c0a024087000030080d029cd02408700c190080d028092b40880000000c023380a2a40860005100c0203425024087000020340a02408071cc7000030080a024081241e700003008cc0340a024137000030080d02809190087000030080d094090201e7000030080d02809020c370000000c0d0940902007600c020340a024870201c8000030080d02809020d07164030080d028090203e8
  | 8, 1, 14 => 0xc023380d028090202e8000020340a024080381c700000364020340a024496364030080d02809020138000030080a024080793b7364030080d1540a0240880005900c02034250240870000000c0203c0a024086364030080d028090200780006e0080d028090201c70010800c020340a024087000030080d0945f024087000033d0020340a0240870000000c02034a20240860003000c02034250240871b803008ce0340a024088
  | 8, 1, 15 => 0x30640d1540a02408700c190080d028090201e800c022cc0d0280923c08800c022cc0d0280902013800c020e4b30340a024088000030080d0280904c077000030080d09409020577000030640d02809020077000030080d0280904c897000030080d0285f02000700c022cc0d1540a0240880006e00c02028090201e700003009b70340a024087000030080d02a1b02408700c022cc0d02809020078000030340a024ad020077
  | 8, 2, 0 => 0xc020340a0240801c1c800c02034550280902000800003064020340a0200e700c020340a024080000780005900c020340a104087164030080d03c0a02408836403160020340a024088000030080a024080381e700c880080d0280902013814403064020340a02408800003008390340a024137000030080d09825024087000030080d02809020a47000030080d1540a02413700003490020340a024087000030080d0bc0a024087
  | 8, 2, 1 => 0x144020980a024086000d900c020bc0a02408700c190080d028092a408800c020340a024081240780005100c0d0280902007700c88160020340a02408800003160020340a02413768c5100c020340a024088000030340a024080780770000341c020342502408700c020340a0240804c1c816403064020340a02408800c58008b30340a02408800c190080d0285f024088000030080a0240807920700c020e40d02809020008
  | 8, 2, 2 => 0x164030080d028090208b800003740020340a02408700c580080d02809020008000030080d028080381e7000030080d02809020c27000030080d3cc0a0240870000000c0d02808038076
  | 9, 0, 0 => 0x30080d094090218030080d028090203e700c020340a02408039c6e00c020340a02408700c020340a02408125c030080d028090201c700c020340a02408001c03220020340a024087000030080d0280904d803008b30340a024087364030080d02809021c03160020340a02408700c020340a0240804dc03008390340a02408700c020345502809021c030080d02809020077
  | 9, 0, 1 => 0x30080d0280921c087000030080a024080798000080d028090201c600c023380d02809021c030080d0980a02408700c020340a0240815dc030080d028092a4087164030080d02809021c030080d0285f024087000030080d0280803985100c020340a02408700c020340a02408079c0000c0d0280902007600c190080d02809021c030080d028092b4087
  | 10, 0, 0 => 0xc020340a024086
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 84
  | 9 => 74
  | 10 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffff80003fffffc0001e1c00000ff00007ff000003c3feb5e000f800ffffff800000003fc0001ffff0000ffffad78703e003fc014be1c00000
  | 0, 1 => 0xf0ffad7f800000001b4a41e3f6cf3f0ffad7f803f003fd01cbffc744c1f0ffad007fc0fff3393e18180e3f0ff92d6f87024c33fd25cfe1f848c2
  | 0, 2 => 0xff090178700300ff3b7e5e180ebf0f049217801d2cf7c24a11e03f90f300b68c0781edcf7c3dab1e000f000ff4973f87012303fc00000000ffff
  | 0, 3 => 0xff0052ff8000ffc3c014a01ff03ffff4973f87fd23cc000001ffffffffff0953f870020000024041e3f0c03ffffad7fffff003ffffffe1c0fbfc
  | 0, 4 => 0xff245afff1c90c7c3feb400000000fff6fef8703cff33393e18180ffff000000078fc100ffe4b5a1e3f6cf3ff49738781edcf7ff93e18180ffff
  | 0, 5 => 0xf0ffad780012003fd25cfe1c04800fffffffff03fff3fd25cfe1f80000ffffad7f803ffffc3dab1e03ff003f00052ff8000fffc3feb5fe00ffff
  | 0, 6 => 0xff4973f87e3ffffffffffe1f8fbfeff0052fff1c1007fdb4a5e1c06cf3ffb68c787e2dcf7ffdab1e1c0f000f0ffad7f81ffcf7ffffffe1c0f3fc
  | 0, 7 => 0xfff6fe878fc300fc12485e0004800ff0000787e00003fd01cbe1c040c0cce4fae06038fffffffffe0004800ff0000000000003fe4b5be1c0ffff
  | 0, 8 => 0xff4973f87e12003fd25cfe1c000000fb6de87fe2d30bffffffe000f800ff0052ffffc0003ffffffe1c00000ff92d6f870000003c014a1fff07ff
  | 0, 9 => 0xf000007f81c0003ff93e18180e3f0ff0052ffffc0003ffffffffc00000fff6feffffc0003ffffffe1c04800ff49738000000000000001e07b73d
  | 0, 10 => 0xff0000787e0000003feb40000fc00f000007f8000003ff6fdfe1f8dbcefffffff87000003c3feb5fe000000ffffffff803f003c3feb5e000f000
  | 0, 11 => 0xffdbf7f87e36f3bfe4b5be1c00000006d29078fd230bfffeb5ffff0000ff00007f8000003ff6fdfe1c0db0cffffffffffc0003fd25cfffff48c2
  | 0, 12 => 0xff4973f87e00003ffb7ef8180e3f0fffffffff03f003fd25cfe1ff4bfffffffff87e1230bffdbfbe1c0f0c0ff92d6f87024ffffffeb5fe00fc00
  | 0, 13 => 0xff0000787000003ffffffe1c0930c0f0052807fc0003ffffffe000d8000f005287ffedffffe4b5be1c7933dffffffffffff00333dbf18180f3fc
  | 0, 14 => 0xb68c00003fffffffeb5e1c04800fff6fef8700000333dbfb8180f3fcffedfbf8703afc3ffdbfbe1c0e3f0f0ffad780012003ffffffffff0000
  | 0, 15 => 0xff4973f87e12003f3b7e58180e3f0ff4973f87e1230800014a01ff03fffff6fef8703cff001b4a400006cf300000007ffedfffffffffe1c09000
  | 1, 0 => 0xff000078700000000014a003f03ffffffad7ff03f003ffffffe0009000ffffff807fc0ffc3c014a00000000ffffad007fc000001b4a41e3f0000
  | 1, 1 => 0xff92d6f87024003fc014be1ff03ffffffad787000003fffeb5ffc0fc0000000000003fffffedb7bffc7b73d009284000024c33fe4b5bffff930c
  | 1, 2 => 0xff9bd7fff027c303c014a01ff030c0f005287ffc0fffffdbfb8180e3f0001b05078fc703ffc014a01ff03fff0ffad7ff03fff33393eb8180e3f0
  | 1, 3 => 0xffffffffffd23080000001e3f0c030fb6de87ffedffc0000000007033dfff6fef8703cff3ffffffe1c00000ffe4f8787038fc3c3feb5e0000000
  | 1, 4 => 0xb68c0781e4c300000001fff6fffff9284787024000000000003f00f3000901078fc0003ff93ebe1c0e3f0fff6fc78703cfc3ffffffe1c0f3fc
  | 1, 5 => 0xffffff800000003ff93e1e1c0e3f0ff92d680000000003fffe0000fffcfffffff87000003c3feb5fe07fc00f09284780024003ffb7ef8180e3f0
  | 1, 6 => 0xffe4faf87038fc3c3feb5e000f800f0ffad7800120003c014a01f800c2fffffffffe3f30802da301e070000fffffff87e3f30bfc0001ffc00000
  | 1, 7 => 0xfc0ffffd25cfe1c048000f0052807e00f3bfffffe01ff00000f0052807fffffc0000001e3fffff004921000e12308cc24047e7f0c03
  | 1, 8 => 0xfffffffff03f003ffdbfbe180f3f0cce4f878703cff3fffeb5e1c09000ff0052f87e0000002da300000b73dfff6fef8703cffc02da301e00b400
  | 1, 9 => 0xf0ffad7f803c003ffffffffc0ff0cffb6defff02dc33c3feb5fe07ff3d00b68c0781ed003ffffffe000f000f0ffad7f803fcf40000001fff0fff
  | 1, 10 => 0xffffff878fc000001b4a400000000000000007fc0ffc00014a003f03fff0ffad7f8012003fe4b5be1c00000030903879fc303c00014a000003ff
  | 1, 11 => 0x781c00033393e18180e3fdfffffff87024003fe4b5be1c09000f0ffad7800240000000001e070401fffffff87e1230b3f93eb81c0e3fc
  | 1, 12 => 0xfffffffff00000002da301e3fb7ffff0000787000003c3feb5fe009000000901078fc300ffffffffffffcc2ff00007ffe00003feda31ffff0000
  | 1, 13 => 0xffffad787e120000090201e072431f0ffad7800360000000001e3f6cf3ffffffffffe4c33fffffe00000000ff92d6f87fe4ffc3c014a01c0030c
  | 1, 14 => 0xfcf6fc78603cfc3ff93ebe1c0e3fcff00007fffc0003fc014bffff03fff049217f8012003fe4b5be1c0933df0ffad780000003fedb7be1c0930c
  | 1, 15 => 0xffedfbf87038fc3fffeb5fe07fc00ff00007ff000000cc48107e7f140d00b68c07802dc3003feb40000fffffff6fee07038ff3c24a11ffffffff
  | 2, 0 => 0xfff6fefffffcff3fc0001e1c00000ffffad7ff1ff003ffffffe1f8f8c2ff92d6f87024003c3feb41e000000ffffad787e00003c3feb5fe00fcf3
  | 2, 1 => 0xff0052f87000003fe4b5bffff930cff0052800000003ff93ebe1c0e3f0ffffad7ff03f000cc240e7e7f0c030f0052807e00003fffffffe000000
  | 2, 2 => 0xcfe4fae07038ff3ffffffe1c0ff0cccedfbe0603afcb3f93eb81c0e3f0cfe4fae06038fc33393eb8180fffff049217fffffffc01b4a41e3f6c00
  | 2, 3 => 0xfff6fe800000003fffeb400000000ffffff8781edcf402da3000000000cce4f8787038fc0c06c147e3f1c0300b68c0781edc33fc014bffffffff
  | 2, 4 => 0xfff6fee06038fc3ffffffe1c00000ff92d6fffffffffffffffffffff0cff0052ffffc00003c014a01ff00c2000901078fc30003c014a01f800c2
  | 2, 5 => 0xff92d6f80024003fc014be1ff03fffff6fef87038fc3c3feb5ffc0ff0cfffffff87012003fd25cfe1ff48c3ff9bd7f87e26c3bc3dab1fe00f000
  | 2, 6 => 0xff4973f80012003ffffffe1f80000ff0052f87fc0ffc01b4a41e3ffffffffffffff03f003ffb7efe180ebf0ff0052fff000003fffeb5e1c04800
  | 2, 7 => 0xffedfbf87038fc3fe4b5bffc7930cff0052f87000c33ffffffffc000000f0000007fc000002da300000b33cffe4f8787038fc00000001e3fffff
  | 2, 8 => 0xf0052800fc03cfffffffe1c09000f0ffad000012003c3feb5ffc0fc00ff0052f8700000333ffff8180fbfecce4f8606038ffffffffe01c00000
  | 2, 9 => 0xff00007fffc000fff93eb8180e3f0fffffffff03f003ff6fdfe1c0db0cfffffffffe000000c481a1e7f140fff4973f87e1230bfc0001ffff0401
  | 2, 10 => 0xff4921787e12003fffffe1e006c00ff4973ffffffffc01b4a41e3f6cc2ffffad7fffd20003ffffe0000ffff006d29000e1230bfe4b5a00000000
  | 2, 11 => 0xff4973f87fd23cfffffffe1c0ffffff4973f87e1b3cfc3feb5fe00f800ff497380000000000014a0000fffffcfffd78603efc3ff93ebe1c0e3fc
  | 2, 12 => 0x6d29078e1b30b3393e18180f7fd000000078fedfffc3feb5e0004800000000078ffffffc3feb5fe00ff0cff4973f87e123cc000000003f0003
  | 2, 13 => 0xf0052807000ff3fd25cfe1c0000000b68c07802dcf3c3feb5fe07ffff00b68c0781fffffffdbfbe1c0f3f00f0052807e00ffbc3feb5fe07fc01
  | 2, 14 => 0xf0ffffff803f00002da301e00b70ccce4f8606038fcffffffe1e070000ff4973ffffc00000124841e3f48c2ffffff800000003ffdbfbe1fff3ff
  | 2, 15 => 0xff92d6fff1edcf7fffeb400000000fff6fef8703fffc03feb40000ffff00b68c0781ed003fd25cfe1c04800ffffff807e0030bfffeb5ffc0fc00
  | 3, 0 => 0xff92d6f8702dcf7fc014be1c0030cff0000787e00003c3feb5fe07fc31ffb68c7fffedcf4cc6c1e1e3f0c03fffffffff03f003c3feb5e0000000
  | 3, 1 => 0xff6d297fffc00000000001e3f0000ffffffff803f0003edb7a00000000ffffad7ff000003fffffe00004800f000007f80000000000001e3f0c03
  | 3, 2 => 0xffffffe06038fc3fd25cfe1f84bfff092847f80240000000001e07fffffffffff8703eff800240400000c03ccedf960603afc00000001e07b73d
  | 3, 3 => 0xffb6def8702dcf7ffffffffc00000ff9bd7f87024c3333b7ef8180e3f0cce4f860603bfcffc0001ffffffff00ffff80003eff83c014a01f803ff
  | 3, 4 => 0xfffffff87e36f3bffffffe1f8dbce00b6de80002dffc000001ffff48c2fffffffffe3f30bfffffffffffc00fffffff87024c30024b5a0000930c
  | 3, 5 => 0xff92847fffe4003ffffffe1f8d8c2ff00007fffdb3cfc3feb5fff8fcc200497380001230bff6fdfe1c0dbce006d29000000003fffffe0000fc00
  | 3, 6 => 0xffffad7ffe3f003fd01cbffff40c00f0052807fc0c33fffffe1e00b400fffffffffffcff3ffffffe1f8fbfeffdbf7fffff6f3bfd2485ffff4800
  | 3, 7 => 0x7f803f003ffffffffff48c2fffffffffe3ff3803feb400000000fffffff87010303ff6fdfffc0db0cff0052f87e0030801b4a41e006c00
  | 3, 8 => 0xf04921000000003fffffffffffc00ffffffff803f000000000000003ffff00007fffc0cf4000001e1f848c2006d2907801b003ffffffffc0ff0c
  | 3, 9 => 0xff92d6ffffc0003fffffffff8ffcef0dba5780036000000001e1c0930cff00007fffff003fffffffffffcc2ff92d6fff024c33fe4b5a01c0030c
  | 3, 10 => 0xffdbf7f87024c33ffffffffff9000ff4973fffe1230bffdbf1fffff3f0fffffff8703cff3fc00001e070000fffffff87024c33fe4b5be1c0930c
  | 3, 11 => 0xff0000787fc0000000001ffff930cfffffffff03ffc3fe4b5bfff8900000ffff800000003fe4a11ffff930c0000007fffc00003c014a01c0030c
  | 3, 12 => 0xffffffff803f003c3feb5fe00fcf3ffb68c00000000002da300000930cfff6ac7ffffc003c3fffffe00fcc2ffffffffffff003c3feb5fffffc00
  | 3, 13 => 0xffffffffffd2003ffffffffc0fffcff0000007fc0003ffffffffc0930cf0ffffff803fc33ff6fdfffff930cffffff800024c33fd25cfe1f848c2
  | 3, 14 => 0xffb6de800000003fc0001ffff48c2ffffad7fffe4003fdb5effff86cc2ff4973f87fd230800000000006cf3ff0000787e00003ffffffe1c0e3f0
  | 3, 15 => 0xff4973fff012003ffffffffc0ff0c00b68c0000000000000000000b73d0f0052807fc030bfffffffe00fc00ff92d6f87fe4c30000000003f00f3
  | 4, 0 => 0xfffffff87e36308000000000000f3fffffff87012003ff6fdfe1f8dbce004921000012003c3feb400000000000901000e02008000001fff8fcc2
  | 4, 1 => 0xff92d6fff03fc33fffffffff8fc00f0ffad07802d003fffffffff8fc000f0000007e00000000001e1f80000ff0052ffffc030803fffe0000fc00
  | 4, 2 => 0xffff800024c3003fffe0000ff0cf0ffad7f8fff3cc03dbfa0000f3fcf0ffffff803f003fffffffff8fc00ff4973fffe3f30bfdb5efe1f848c2
  | 4, 3 => 0x781c90c7fe4b5be1c0930cffffffffffe4c33fffffe003848c2ff92d6f87e24c3001b4a41e3f6c00fffffff87e00003fffffffff848c2
  | 4, 4 => 0xff00007fffc03cfff6fdfe1f8d8c2ff49217fffd230bfd25cfe1f84bffff0052f87e0030bffffffffc0930c0000007ff03fc33fc014bffff030c
  | 4, 5 => 0xffffff800024c33fffffffff8fcc2fffffffffffeff8000001fffffc00000901078003003ffdbfbe1f8f3fcff6d297fffdb003c3feb5fe00fc00
  | 4, 6 => 0xffffff800000003fd25cfe1f84bceffdbf7fffff630800240400000000000000000000cf7fd25cfffff00000000528001c0ffffeda31ffffb400
  | 4, 7 => 0xff4973ffffdb3cffffffffff8ff0cfffffff87e12000000001e1c0f3fc00497380000000000014a00000000ff4973ffffd230800902000002431
  | 4, 8 => 0xffff80003f30bfffffe0007033dffdbf7ffffd230bffffffe1f848c2f0ffad7f8e3f30bfffffe01c0030c006d29000fdb3cfffffffe1c0db0c
  | 4, 9 => 0xff92d6f87e00003fd25cfffff48c200b68c0781edcf7ffffffffffff0cff4973ffffd200003fffe000048c2fffffff8603afc3ff6fdfe1f848c2
  | 4, 10 => 0xff92d6f87e36f3bff6fde00000000ff00007ff1c0003fffffe000048c2f0ffad7f803fcf7ffdbfbffc0f3fc000000078000003ffffffffc0ff0c
  | 4, 11 => 0x6d7b80001bffc3c014a01c00000ff92d6f87e24f3bc2da31fe00b400fffffffffe123080000001e3f0000ff00007fffe4c33ffffffe1f848c2
  | 4, 12 => 0xffdba57ffff6003fd25ce01f800c20000000001c0cf7ffffffe180f3f0ff4973f87e1230bffffffe1c0db0cfffffffff03f303ffb7e5ffffebf0
  | 4, 13 => 0xff4973f87000003fe4b5bffff930cff4973ffffd2003fffffe003f00f30092840781e4c33ff6fdfffffdb0cff92d6f87024ffffffffe000003ff
  | 4, 14 => 0xf0ffad7f8fff000000001e1f8dbcef0b68c7f802d003ffffffe1f8930cffffff80001b3cffdb5efe1f86cf3ffffffffffffff001b4a40000ffff
  | 4, 15 => 0xffe4fafffff8fc3fd25cfe1f8dbceffdbf7fffe3630bfffffffff8fcc2006d29078fdb3cc02da301e00b400fffffffffe3f3080000001e000000
  | 5, 0 => 0xf0052807e00f380000001e3f6cf3fffffffffffff3bff6fdffff8dbce000000787000003fffffffff8fffefffffff87e1230bfc0001e1ff0000
  | 5, 1 => 0xfffffffffff6f3bffffffffc0fc00fffffff87e3efc800000000070031ffffff80002dcf7c3feb5fe00fc0000dbf7800036f3bfc0001ffffb73d
  | 5, 2 => 0x2da300007b73d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ff800001aaffbe001efdbf954fef8007ff6fe553c3e001ee10f800ffffff840901aafffe001fffff954fef8007bf6fe55000000000000000
  | 0, 1 => 0xf0ff007f843f00155bce6babe6cf3f0ff007f843f001111cc0908c44c1f0ff000472c15533383e1898ae3f0aa90c6515064c315520c6a2b848c2
  | 0, 2 => 0xeef701f372fd55f73a3e1ab9aebf05a48ce28d5d2cf69640e744ae90f3aab7ce5751edcf783c001cc00f00054483028a612303ffe00010240000
  | 0, 3 => 0xfff8ffff8d3eaac3c03fe01ef03ff554839a8af923cc000001efdbf954100800088402000443c0632340c03ffff007fffff553fbe3f9efdbfbfc
  | 0, 4 => 0x27080601890c7c3fc0010000400eef0fe7372fcff33383e1898ae3f001070184090100eaa4318aa9a6a58554831d358ec65bffe3e199aee3f0
  | 0, 5 => 0xf0ff002c8413001412000a2104800fefffe7ff6ffff15520c6a2b848c2ffff007f8d3f00387c007cc24f003f0f8ffff843eaafc3fc01fe10fc00
  | 0, 6 => 0x554831a8ae1230bffe3ffeffbfbfe000700040101006aa5ce7454195a7554fce28ae139a7bbc001cdcbf154f0ff007fd4ff453ffffffddeff7ff
  | 0, 7 => 0xeef0fe088402aa1412000a2104800fff8007bfefe5511100c0808840c0cce0ffe262b8feffffffeb2344eabfff800040900002aa43194541930c
  | 0, 8 => 0x554831a8ae123095520c600200082a5b731d72a2d30bfffffffe34feabfff8fffffffefffffffffddeff7ffaa90c6515064c303c1ffe11ef07ff
  | 0, 9 => 0xfaf8007fd5fe453ffe3e199aee3f0fff8007ffffe553ffffffff75ffaffff8fe7ffffeff3fffffeb2344eab5548318008002080000014d43b114
  | 0, 10 => 0x55480028ae12100001c0000000400f0f8007f843e003ffe3dff7fddbceffffff840901aafc3fc01fe10fc00ffffffff8d3faafc3fc01dc00f400
  | 0, 11 => 0xffd8f7f9fe76f3aaa431800000208556f39aeaf9b3cffffc01fffffd54fff8007f8d3e003eb6319e751db0cfffffffffffffffffe0c7fffff9d6
  | 0, 12 => 0x554831a8ae1230b77a3e789aae3f2f0ff007f843f0017d23fea3ff4bfff5ff31acae1330b93c0c1cc88f0c0aa90c6515064c33fffc01fe34fc00
  | 0, 13 => 0xfff800040900003ffffff556597af0f00ff807bc0ffffffffff634deab0f00ffd37becffeaa43394547933dffff007fffff553bbc3f9cdcbf3fc
  | 0, 14 => 0x7ce0000018a7ebfc01f751dd04eef0fe7372fcff33383f9898ae3f8dce8f86ae6bafc3bbc3f9898ae3f8504f00288413003ffffffffffffff
  | 0, 15 => 0x55480028ae1210373a3e1898ae3f0fff831acaf123080003fe01cb03ffeff0fff37bfcffc001ce6000004a30000005372ec553d7fcc754209482
  | 1, 0 => 0xaa90005150644100403fe002402abfeff007ff6ff553ffffff542496abffffff847bc1ffc3c03fe002402abffff00047bc155155bce6babe6cf3
  | 1, 1 => 0xa09000510024002be43ff45ef93fffaff00555065413fffc01ff75fd04000000000000002aadf395d47b73daa90c6515064c33ffe319fffffb5c
  | 1, 2 => 0xba9fc65dd467c303c03fe01ef03ffafb0ffd77becfffbbc3f9898ae3f8331f079d9d4703fffe3fe11ef03fff0ff007ff6ff5533383e1898ae3f0
  | 1, 3 => 0xffffffffffffffc001c0032140c01afb7ffd77bedffc2803380147033dfff8fe777bfcff3ffffff556597afeef0f87372fcfd3c3fc00b2104c00
  | 1, 4 => 0xaab7ce5751edcf4000000abdb6954aa90005150644101400e600ae00f3110f018c8d0300f3383e1898ae3f0eef0f87372fcfd3ffe3ffcdebf3fe
  | 1, 5 => 0xf0ff00040001003ffe3e1ddeff3f4aa90c6000000820001ff8000006a8ffffffd55965ebfebfc01ff57fd14a09000510024003ffe3e799aee3f2
  | 1, 6 => 0xfff8f8666bb8fc3c3fc01fe10fc00f0ff007d84370003c03fe00ac02ebf5ff31ffae3f30aaadf395d47b73d554f31a8ae1330bebe001ff51f904
  | 1, 7 => 0xf00ff807bc0ffd5520c6a23048820f00ff807b40fbffffffe11ef07ff0f00ff807bc0ffc000001efdbf954554831a8ae12308cc7c0676751c07
  | 1, 8 => 0xffffffffdd7febfbbc3f9cd8af3f8cce0f87372fcfd3fffc015565950455480028ae12100001f3800000629eef0fff372fcffe82dc015c00b400
  | 1, 9 => 0xf0ff007f843f003ebff19ff51ff0caab7c657506dc33ebff39ff57ff3daab7005751ed453ffffffdc24f6abf0ff007f843f00000000023db0954
  | 1, 10 => 0xffffffaeaf9bbed55bce6102404a30000000072c05501403fe00ae02fbf0ff007f843f002aa43194541930c130f078c9d4303c0003fe000002ab
  | 1, 11 => 0xaab0005751ec4533383f9898ae3f9ffffffd55965ebeaa43194541930cf0ff00550025000001c0010040401ffffffacaf13baf3b83f989cbe3fc
  | 1, 12 => 0xfaffc67fd47fc32bedfff5defb7fffff800555964413c3fc01fe10fc0000070188840300ffffcc7fffffdd6f5f8007fae3e103ffff39ffffff7d
  | 1, 13 => 0xffff002caf13100009c2018062431f0ff007d8437000000000aa9a6850ffffffffffffffffffffe102406abaf90ffd17be4ffc2803180141030c
  | 1, 14 => 0xecf0f87362bcfc3bbc3f9cdcbf3fcfff8007ffffe553ffe3fffffffbfff0f8007f843e002aa43394541932df0ff00550025002aadf395545972d
  | 1, 15 => 0xfff8f9f77bfcfdbfffc01ff77fd14f0f8007f843e000cc7c1876751c0daab7c657506dc30001ffe000006abeef0fe6272f8ff2824001efdbf954
  | 2, 0 => 0xfff8fe7ffffeff3bbc001cdcbf154faff007fd5ff453d7e0c7eeb8f8c2aa9000515064413c3fc00ba106c00f5ff002cae13103c3fc01fe10fc00
  | 2, 1 => 0xaa9000515064412ee631977759b0cfff800040900003bbc3e1cdcbf3f4ffff007f8d3f000443c0632340c030f00ff802b00baffffffffe34feab
  | 2, 2 => 0xcfe0ffe27bf8ffeaa5f194541970ccce0f9e262b8fcb3383e1898ae3f0cfe0ffe26bb8fef3383ff898ae3fb5048007bf6fe55155bce6babe6cf3
  | 2, 3 => 0xeef0fe000000aa3fffc0010240400ffffffd759edefeaadf3810040629cce0f86262b8fc0c47c0676341c03aab7c65751edc70000001efdbf954
  | 2, 4 => 0xfff8fe666bb8fe3c3fc0010000400aa90c67bf6fed73ffff19ffffff5cfff8007ffffe5503c03fe01ef03ff110f000c8d030001400c600a800c2
  | 2, 5 => 0xaa90c6510024823bfc3ffcdeff3ffeef0fe7372fcff3c3fc01ff51fd04f0ff002c84130015520c6a2bc48c3bb98c7d9dc66c3bc3e001fe10f800
  | 2, 6 => 0x554831a88c1220bfffffeb2bc4eeb0f00ff807bc0ffd55bce6babe6cf3faff007fd47f41377a3e7abbaebf2f0f8007f843e003ebfc00b2104c00
  | 2, 7 => 0xdde8f9e26ab8fcaaac3195d47b31c0a00c6005040c33c3fc01fe10fc000f0000007bc0552aac3394d43b33cfff8f8666bb8fc0000000aa9a6850
  | 2, 8 => 0xf00ff802b80befffffff542496abf0ff002c8413003c3fc01fe10fc00fff8000409000033383ff898ae3facce0f86262b8fc3fffffe102406ab
  | 2, 9 => 0xfff801fffffe55fffe3e199aee3f0ffff007f8d3f002aa43194541930cf5ff31ffae3f3088c5c1e5465140f5f48ffa8af12baffffc01fffffd55
  | 2, 10 => 0x55480028ae12103fffffeba346eab5048007bf6fe55155bcc6babe6cd2ffff007fffff5503c1ffe002406ab556f39acaf1338fffe31810240208
  | 2, 11 => 0x554831a8ae92348001ffe000006ab554831a8ae1230bc3e001fe10f800fff8318409002080003fe000002abfcf8f87be6befc33b83f989cbe3fc
  | 2, 12 => 0x556f31aeae1b30b3383e1898ae3f00000005372ec553c3e000a2104800000000088402003ebff19ff51ff0c554839a8ae1238c04000600240003
  | 2, 13 => 0xe00fe0072c0ff1412000a2104800aab7ce5750edcf3c3fc01ff53fd14aab7ce5751edcf7b3c3e1cd8af3f00f00ff807ac0ffbc3fc01fe14fc01
  | 2, 14 => 0xf0ff007f843f002aadf395d45b72dcce0f9e262b8fcfffffff5d67b7bffff831fffffe75955a0c6babe68d2f5ff3184080120bbfc3ffcdeff3ff
  | 2, 15 => 0xaa90c65350ecc73ebfc0010000400eef0fe7372fcff0001c0000000400aab7ce5751edcf5552000a2304800ffffff842b01bafebfc01ff51fd04
  | 3, 0 => 0xaa90c6515064c32aa43194541930cfff8002caf12103c3fc01fe12fc10ffffce7fffffdf4cc7c1e32340c0bffffffff8d3faafc3fc0010000400
  | 3, 1 => 0xffff39ffffff7dd55a000babe6850ffff007f8d3f002bedffe102406abfaff007fd47f413fffffe102406abf0f8007f843e00000000022100800
  | 3, 2 => 0xfff8ffe26ab8fe95520c6a2b848c2f0f8007f843e0000000014d43b114eef0fff372fcff8001c0600000403cce0f86262b8fc02803394d47b33d
  | 3, 3 => 0xaa97ce515065cb7c3fc01fe10fc00bb9fc7d55965c3f3383e7898ae3f2cce0f86262b8fc2aa4001efdbf9540000ff800000aa81403fe00a802eb
  | 3, 4 => 0xfffffffdff77fbfffffdff7f9dfce0007ff800001aac000001efdbf954ffffffffaf3fbaffffffffffffffffaffc6555065c3000031800000208
  | 3, 5 => 0xfff8007ffffe553d7fcc7f6b8dcc2fff8007ffffe553c3fc01fe98fc4000003180000020aaa43df4541938e506f00040001003fffffe102406ab
  | 3, 6 => 0xf5ff007fae3f103ffe0c1fffff9d40f00c6007bc0d73ffffff5c24b6abffffffffffffffffffffffffffffffff8f7fffffef7bffe001fffff954
  | 3, 7 => 0x7b843e003fffcc7fffffdd6ffffffffff7ffbc001c0000000400ffffffa42b11bafebe319ff51fb0c050031802a0030941bc00ba106c00
  | 3, 8 => 0x504800000000003fffcc7fffffdd6faffc67f843f82000000000000000fff8ce7ffffedf4000000a2984840556f39ae8d1b28fffffffff75ffaf
  | 3, 9 => 0xfff8c67ffffed73ffffdffff9ffcef0d80079843600000000145419104fff8007ffffe553fffffffffffffffaf8c67fd47ec32aa43180141030c
  | 3, 10 => 0xffd8f7d15864e3bfffffffffffffff5f831ffae3e30bffe3e1fffffbf4fefffe7772fdff3ffe0015d67b114aa97ffd15065ebfffe3195565930c
  | 3, 11 => 0xaf9000517be4550000001efdbf954fcfff87fe6bffc3d7e001feb8f8400007ff800001aafffe319fffffb5c0000007bf6fe5503c03fe016503af
  | 3, 12 => 0xf5ff31ff8c3f20bc3fce7fe10fca3ffffce0409018a6aadf395545972dfff8007ffffe553c3fcc7fe10fc82ffffc67fffffd73c3fc01ffdbfd54
  | 3, 13 => 0xffffffffffffffffffffffffffffffff800047bc0553ebff19ff51ff0cf0ffc67f843f823ffe3dffffffbdeffffffd55965ebfff60c7e7f9d9c6
  | 3, 14 => 0xaab7ce0401018a7ffe001fffff954ffff007fffff55155bcc6bab86cc25f4831a8ffd275800000000000000ffd80079fe76513ffffff99aee7fb
  | 3, 15 => 0xfaf8007fd47e413ffff19ff75ff0ca0b700040001000000000000000000f0031807bc075bfbfff9fe10fea8af90c6517be4d70000000008a0050
  | 4, 0 => 0xfffffffdaf37bac0000e6000000a3faffc62c84138215523dea2b84aca000000000000003ebff3810040629110801888c02008000001ee98f840
  | 4, 1 => 0xaa90c67bd47ec33d7fcc7feb8fcc2f0ff0057002d003d7fc01feb8fc40050000002a00100000000a2984840fff831fffffe758001ffe000006ab
  | 4, 2 => 0x7ff800001aac001f1800000608f0ff007fa6bf1400003f8000002a8f0ffffff843faaffffffffebcfeeb554831fbae3e30955bce6b2bc4ce3
  | 4, 3 => 0x20088042be43ff456593afffffc67fffffd73fffffeb2bc4eebffd8c679fe76d3155bc00babe6c50ffffffacaf13bafd7fcc7feb8fcc2
  | 4, 4 => 0xfff839fffffe7dfd760c7e6b8d8c2fff831fffffe7595523fea2b84aeb554831a8ae1230bffffffff75ffaf0000007bd47e413ffe319fffffb5c
  | 4, 5 => 0xffffff840901aaffffcc7fff9fdc6fff8fffffffeff8000001efdbf954100f000c8403003ffe3f9effbfbfcffff007fffff553ebff39fe14fe29
  | 4, 6 => 0xfaffc60400018217d23dea3f94bcefff831fffffe758443c06102404030000ce0000008a7ffe0c7fffff9d60a00ff8051c0efffffc01fffffd54
  | 4, 7 => 0x554831aaae9a34bffff19fff9ff4cffffffacaf13bac000001cdcbf15400003180000020800000000000000554831fbfefe758001c2000000421
  | 4, 8 => 0x73180000120bfffffe116707bffff8f7fffffef7bfffffff7fddfeff5ff31ffae3f30bfffffe116507af050739802b813cffffffff775dfaf
  | 4, 9 => 0xfff8c62caf1292155a0c6babe68d20007ce5350edcf7fffffffffffffffff8007ffffe550001ffe000006abffffffeeefbbfefff63dea2b84aca
  | 4, 10 => 0xaa90c679f676d33ff63de0020028aaab0005751ec453fffffe102406abf0ffce7f843f8a7fbe3f9ffdbfbfca0b00057002c003ffffdfff71ff8e
  | 4, 11 => 0x7ff800001aac00000000000000af90f7d17a64f3bc3fc01fe10fc00ffffffffaf3fbac44200032340800fff8007ffffe551553ffea2b84eeb
  | 4, 12 => 0xfff8007ffffe5515520c600a800c20000000050c0453ffffffddaef7fbfff831fbfefe75bebff19f751df0cf4ff307fa63f303ffe3e1fffffbf4
  | 4, 13 => 0xfff831d5596461aaa4319efdbfb5cfff831fffffe75bfffffe10ae06fbaab0c65751ecc73ffe319fffffb5caa90ffd15064ebffffffe102406ab
  | 4, 14 => 0xf5ff007fafbf140000001e7d9d944a0b70057002d003fffffff7fddfefffffff840901aad553ce6a2b84ce3fffffe7fffffff0001ce6000004a3
  | 4, 15 => 0xfff8f87ffffefd15520c7e7f9d9c6f5f831ffae3e30bffffdffeb8feca000739aaa69b3ceaadf395c04b629ffff31ffaf3f30941a000ba106800
  | 5, 0 => 0xf00f7807a40f381400e6aabe68f3fffff7fffffff7bffe3dffff9fbce000000000000003fffffffffbfffefff8ffa8ae12ba97d2000a3ff4954
  | 5, 1 => 0xfffffffffffffffd7fcc7fe30fc82fdf8f9fbeebefc800002000060031ffffff840901aafd7fce7fe34fca30000f7800000a2bffe001fffff954
  | 5, 2 => 0x281f380147073d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 58 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 58 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 657 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 657 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 657 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 657 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 46
  | 6 => 1832
  | 7 => 4027
  | 8 => 855
  | 9 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x2c7cb5fc
  | 5, 0 => 0xfa210620f9ebae8cf34af22de3a5a6d0dd1a5b1cdc77e864d4ab8b88b5a82bdca7fed1d9a75ab01ba3c80a80a22682d79f36a4059b475a3f94a703039361f8bb932ed4188acc4db57f361cb877cb72c47548e7965d264b134d0bc2944cd75e004ba9d3944817f0da4610eef444ce561744ae73603a2aa260377d550c364ed47632dec1333082975d26d0fe2624de9966205263b21ede97f31496684e0f74a7060776ce3006f786ca046743000361b21d019448dd00d60fa1
  | 6, 0 => 0x905670508e2f4e208d91d1c08d7f62e08c0717608b6f5e508a2c07208816f3c08770ba608705ddb0863ad99084f6f8d0820eea607bf110f074eee0d072d28c50728c52107198c0706e4120e06a71773067eff1d0671681006700c8d064b4e8c061e8463060d28c705fcea2e05a01b61050f60c605056997046c7f000469a42c0468a34704675516043279d80427c7d704202239041b54f603ddfe9703d201c103c5a40d0383827b036a7428035a2eed0318b0a802f9ec8602da2e7002c1952c02757e0802307ac10210f4fd0207ae470206798801b0438801920f54015246ef015216f80138061f01200451010c7f3d00c20686006200a0003e89ff0039e59d
  | 6, 1 => 0x125e98b91242351f1214f0d9120ba63111ef7e1e11e1815f11dc8fac11bc82c911692337110c222e10d8f79d10c1f73d10695eca1067322d105d6031104f7c8f0fd8e60c0fb606520fb28dd10fb1791d0f39231c0efed3e30eef3c8f0ed8fa6a0eccb7400ec839780ebf9d9a0e9fc0db0e64ef480e4fac7f0df3cad20ddc47860dcebac60dcd0d9e0d8c883d0d8687440d5b5e4d0d587b960d0aaccc0cf7765c0cbac20e0caedf080c499e5b0be0f2d00ba6b83f0b760dc10b2883040b1f79cc0abf8f100ab22b650a7f7b200a731d3d0a5b14250a40b3cd09f2a6d509be2b3a096f4223095fc0140955cb830950fac8093f3b14091cc9eb09185426090fb107
  | 6, 2 => 0x19f10c2019d81c9619b9c86819b4ad2d197e5ef6196ca7cb192ae4a319151d4818fec89d18d6b6df18cb3b7418b8434a18b71c4c18a0caf7188b5b2c1872e423185ae160182be3b6182bc5e6182ac5251823fdfb181ff323181d4a6e17fdce0a17f8d4a717beb1e117ace86d1765f31f173a3525171ddbd716b7bd0716634814161ad6371615b49115e189411581d07315803e5e155c002a1530f884152927cf14e281d514db51ae14cf076a14c27d32149c27ce144cdc701432438d14230f881414f10313d34fad13aae7181376ecc5136b6d82135e495e132e94b012efed5b12e9657212e2b22b12aa21501282a36b1274662d126dd761126dc1e91267a23b
  | 6, 3 => 0x22e4e37422d1690922c34837226fc5be22624b22224f4a54220e16192208619121fd2f8721dba12a2154256020d3d93220cf152820c2b356208e7b6c20732b70206779e9201712191fec0c171fde28751fa3997b1f8b04051f8af2101f68c48d1f32b6a61f149ae31eec24cd1ee09f6b1ed94ad01e9895701e75518f1e70a4d11e47c0841e1d26ff1df000af1dde58651d4cc50c1d4a39ee1d3a11f01d2f3b941d2de7211d1920ae1d0156131cfb07fc1ce606691cd9d9451ca4a20d1c89f04f1c660f9a1c39368d1c33d0561c0910e21bdc203c1bb9f6c01ba8fd461b249d431aae494f1a97ec0a1a86a3771a3d01241a3cf1781a28d8991a0b4a2f19f7a8a2
  | 6, 4 => 0x2d6b9e3f2cc825b22cc186a12ca7cc942bf466b42bedc5d12bdf030a2bbf52f42bb568872b77b51c2b5107eb2b4fd7bb2b487e4b2afc2a3f2aef28452ae868082ac4e6222abf02332ab7fe012a8f3ee72a88ec0e2a6757072a28ce372a02f34b29d13faf29cea7ef29aa13ca296b0ff8295f47c1294cfc6729014643289064f228500c7a284a6fc1283df9832792a3eb278f6fd426f6dc2e26e8ac1c26deee9c26d9581026cfb50a26bc1e9326a32c96266854a52639657f2608ac4425fa3fed25e1dcf925dc9c2625c07d1b25715e5224df4e5224d0f92423fe629223d3aeb8239e784a2388d39f2387b4f0236605b5234c6c35231c54f722fdda5c22f43aa0
  | 6, 5 => 0x35c1415f355ce18134d4440f34bd92e334b8061f34ab512834aa187833d318e633d1ac9033b8d61b3399b397338dc01b33844a3e33677d1833641e9c33466f8433347131332ff082332b9e2033291d4c3306b2b432fc7e7c329081f8326332c9325db4793248f8a032124cbd3211bc943204226431f9b7d3319bf51e3172c34631715ec330bf5dbd30bbb4ab30b17a1b30ab230430860901304df45530157a2e2ff75b7e2fdad49c2fb352442f9ad2e52f902dfe2f64aebb2f293e442f164a2a2f1607bd2eee73662ecd41412eb288b42eb1aa0b2eaac7592e80e4e22e72fc752e41961b2e401e0d2e3ae22b2e2aa1462db3ce962d941c562d77d34b2d770d50
  | 6, 6 => 0x3e8d9f053e83a7693e7297a13e558e533e44ae2a3dfde0eb3dbad3cf3d938abd3d7b1e3a3d6089e83d4af0b13d24aae33d1f051e3cf74d003cecf5b13ce774a63ce2c1c13cc117773cbe7a303cac4a073c97b1a23c880b353c6b9a2c3c07c4dd3bcc4b8e3bb8d1233bb630353b7389753b6a01233aaaf6cd3a9b4d9f3a567e423a231f3039d7878039b07472396c6d24394e816a3939733d393630d939319e07392ae458392a0c88390b642838f34c6838d9e54038a6759d3890584938898d953832c5ba382bf0e7381aa4aa3812885b3783dca7374621de371275ec36e0087d36ca30323660cb9f364134b4362737353624ea0a3605cedd35e23bea35dcd1bc
  | 6, 7 => 0x4701570d46e759f546e624f846e4750c469e4fb4467a6960466e9d31466a8462464ff95645f6a4a945b5001845995f7f4593a461457b4206456b3530455db45044fd79df44cc0c3844bfbd3744b2fa0c447ec061446c903844290d3c43e4d1b543d5d2db43cfd02243a66a4d4396c3e0438fc4a2438312ac432e4410431979e142d1e4b3428924fd42792c7f4263215c42535d77424c52e1424b102242371c4f4226a3c44219c13d41b7338b41ad273241826078417ecd76414292af4133d0414131d7db4126cadd40f1a388408984f0405e842b404b222140395a2b3fe0ca3d3fca53903fb9c1a73f31b4423f1714483f082ffe3ef14cd93ec522fb3ea9be10
  | 6, 8 => 0x50e4481950b372c750a9048350826927506e384d4fdc29ce4fb95d624fb7725c4fa35e794f6f88a34f018ba84eeade894eccc47a4e93dd8a4e8ca6b34e875dd94e7dedf44e5a38bd4e3b60b84ddec60e4d5dfd504d52617f4d4c66a74d45a5be4d35b9f34ce8f0c84ccdeaf24ca0960f4c9746884c8244f54c695bfb4c55f1934c24da174c0545e54c01b7b94bc7bb254b294c914b0b17e04b04b2ce4ac5524f4ab9d1564aad35884a8b106d4a8a63504a01e9b94982b4e74971ec70496169f749355c6f492e513d48e58c7a48c0c23848a68ee0484290cf481a5e6748185cbb480c1a0a4802432547b8326c47a395ba4789a6fd47795869475143a2471e576f
  | 6, 9 => 0x5b90a5405b66fef15b5195e05af4b7775adbc1e55adaca6b5ac502fb5abd52d55a75721d5a50a5335a3e5d875a38fb435a1567d959ffad0a595c4bc158cf671758a982b858149a6657ee351557acd9a657ac2d1657990f045797b04b576bc91f575c6a00574e865e571b125f565d1eb9564852af56395d2f562a24d6560eacc25605ee6055fba6e955f7893655e3f0b255df544f55d4076255b3566d55a88e455597fd7355816693557e24d65550a16a554eb64e5506d59c54b8be0154af0e26549d984f549a1ffc543e87d7543154da53fd526253ed5d7f537539685306af2e52b97b0852352cbc51c8cde051956ba651917fdd514d96cf5123fa6950f0c46c
  | 6, 10 => 0x649c4427649bde3d6466010e6449b4b66441f5376424ceda64182a7d6404bab363e8e7d063e86851637116486307a40663045fa462facecc62e093cb62d767d962ba083162b9837862a8a21262a6e14962a0bad1628562b1626a65386254f8936253cadc622cc07a61ed9e3761d813c061a85c25612de3fe60facd9160d5834a60c92d5c60b1213160a1bfe56084c1bd60548533604c7510601f874e60181efa5fdcc7dc5f645f245f5955355ef98a875ed1f9635e73a47b5e2da96a5dff2b7d5defbbb95ded4f685dbcea0d5d97b4845d900afd5d85644c5d6aa6845d4b10455d38dd815cf2a95d5ccb1d0d5c1eece45c10f0005bf0e2135bce51b95bbeb98d
  | 6, 11 => 0x6dc803d66d89a1566d3a40ea6d2cee786d1dcb976cb379da6cb14bab6c8a31a26c4382276bdcb9406bd74e576ba986f06b33735a6b07e4386af8c9c46adc05ab6ad1083d6aba7bd46aac26a66a6c47ed6a6ae0956a2f9d676a1cc2606a1755846a0d4c9969f873bd69ad4ed069a5243069904ec96951f911694e741d690b3c5768e9547f68dc8f8b68bf2d4268678a396863bdda6831d17a68211f4c67ea1ea167d5896267ae2a0667a5e18c6778f39867734ea9674946da6725abf76724a55566cb0edd66ad06a56677849f66482372662662dd65ef2f8e65c7f1e165c109616583984265722156656c7857653d59ad653c62156521bac36500bdf764d792ef
  | 6, 12 => 0x766edade760a6ea875a15fbf755c77a17543dd8d752dd1d8751529d8750011e974fe9fea74fc1d8874f1647674ee39e674eb51bb74e30ca874dbc5cf74d3b125745e9c2c74297a2b7414c7797408aa8a73d7e3bc73c2328573a0b8e6738ab116736c3eab7359bb7073241c627320cbb77309227572ef2da372ee69d672abecfd729c6145725082fc724d3c61723c6875722046f471a8d4f0718e0c1f713996b671174ea471123f2070ea38eb70dec194706b0ecd70429d56703f381d702b4505701d6163701232276ffe0dc56ff14a9a6f284fd76f0e0c216efec4146ef7d2ed6ef5db166eb306d46e6855f96e5459166e4d8bd16e45fc9c6e0cc3ed6dce3ec5
  | 6, 13 => 0x7d6ad6447d61f5f77d1e9e037d11a17a7d02247e7cbc3cff7c73d1eb7c6b304c7c6ac4a47c47415e7c4432497c3fcd317c3a6b237c2d37417c2cfebf7c1087777bff38517bfa394c7bf069e37be7cc207bc1023b7bb3936c7bab86f97b96b1b37b92a4c37b83d50c7b7bab0d7b5657767b3832d67b344ca37b0798077af934217acc2fde7ac203ee7a98c0657a6f5a907a5fb4237a5d67a27a392a017a2269da7a041f3a79f1b8c179bc3e8279adecf57924ea7a7904e94478cca6727889a8af7883f64c785f81727845fd2378381981781d535777efbb2077e2547877d657117760832577555de377366acc7720ead2771b6144770e613d76d3e689768ad168
  | 6, 14 => 0x859c1a6f8582936f8549eb1a85456475851da51f84fccbd184d9857284c1146084a1e0788467a5b08459466c84575b048447b6dd8443793783f160168373aa1f8369657a8352eaf4833bb76a8305193682dde2c282c9c1c1829b528e8272df24826338b78257aec48236b26f8231c222821e84ce81d0bc9981b7de05819a974181452ea581363222811ccf1a81191fb9810be0fc80fc807c80eff74780e976c380c541ef8078c4a5806b5bd780565904803b48788031bc2b80292f137ffe4cb27ff33fb47fcf870c7fcd935b7f87f6277f5b88137f5676647f5540ab7f447c717ef826717ec0eded7e5dc07f7e4ad06b7e0df33c7e006f647de26d157dcaccc7
  | 6, 15 => 0x8e298ea38df9995c8dccc3e38dc925058d93fe9d8d8f1b4a8d71ad8a8d6e81e48d637cef8d4ef1fd8d19fd948cba81518caad31a8ca844928c810a2e8c6666178c6344518c3af9ff8c0b847c8bd254678bbec7068b566f888b5336da8b3305c98afce0bc8ad3dad28ac9971e8abef05a8aa985258a8a06af8a67a43c8a62581e8a5384ba8a1f12f389dc7b6089d4887a895de46189191e2e88e8713588bcbace889a38858890fc8e88263da487faf36c87dc307087d1b6a287992804877c630a8779fbe0875d8dfa8759faf88755237887460dd7872441bb8720545c8700d75586fb92ae86e9270086865812867e37ce8635fa948618928c860824c785c249c0
  | 6, 16 => 0x969a8ba79668f00c9665f1a5961e315a959f366b9599601b95929fde958d765f9579562a957792109570d31495521fb2951e85f99510a25794f1f4c294e374be94ba105794b1cd8f948022a494595dde94240aa393f7343d93e7194e93d7b58d93d69c0293bb99a093a84ea193637b89935c253e934b8bf0932e59ee9310d24792b7002092a96043927e36f29276553d9272abe19208fdc891fea74591e2937d9194019a917110c9915f3b55911c672c9108c8fd90ff59ef90ed502e909892169095b37490474b1a902d5b0c8fb206cc8fa213ed8fa1088c8f804a298f2f69968f13b88e8ee036b18edb6feb8ecdc8208ebe45798eb68a768e953daa8e45aeb1
  | 6, 17 => 0x9ff632859feeb2fd9fd364a59fcbdfc19fc06c7b9fa6bf909f9a4c519f1bab389f1a8c4c9f071d109eb63d339e7a1f269e6e1c509e626cf09e5b2f2f9e3c3eec9e2dbe589dda28589dccd3d09dc78afc9d9609859d6f6ec19d09e98d9ce633969cd67f769cd35f659cb359a19c2da7469be869a39bbf1e349bab49ab9b6995939b67b3eb9b4865e59b05ece89abbeb5b9aa7a0449a5d14e69a3bfb3399f3d8ea99b83829997bc63b995be1e19956921499462a9d992b1cb8992332969905416698e4b8dd98a83f59989e508f98789178985d4d5a984036d39813614e97fc08d997b1db7497ae15a097a78488978ce894975fa409972692e3970a04a096e7d77e
  | 6, 18 => 0xa94c4967a94c43caa8ec809ea8da9847a8a1335da82ef85ea801fc3aa7e64a35a7db2499a7c5efe0a732349da6ff52c9a67af317a6695dc4a6661967a63fc380a63adfd7a6312a79a5e0727ba563ffd6a51f9402a4ffd495a4f0e312a4d13f63a49ade76a48ac5c8a480ec0aa46b4488a4633b08a44f9082a41b0d70a40c4f3fa409ce84a3fadab8a3ebee37a3dff278a3cbd937a3c629e0a3ad53cda3934aa5a33aecd4a2b12677a2834ff4a2663598a25bbf7da24d3e86a204a732a1df63dfa1da4676a19bec66a1693c21a148bf36a126b72aa11c608ba0d7918aa0bf761da0b20023a08c73c0a06ff038a067d746a05e96c0a04d6004a02eab3ca027d582
  | 6, 19 => 0xb202c251b1eb9ffcb1d0120cb1c88f45b17861d4b1736285b16decf8b133e544b114bc38b10b1c7cb0e0cb63b0da6afdb085b193b07309b9b0041179affe35d3afef75c9afb86f67afa3f1f3af9e4e05af988e23af7ea0c3af719ec9af4f737baf29ded1af16d433aeeaa0d7aed34512aecbdfe5aec08856ae6d575aae6945c9ae2a37feade9db15adcd0e94ad850e2fad78166fad73aa6ead40f3b4ad291660acd99b96acc03c9bacb91bbeaca13925ac9e630aac420587ac269518ac251fbdac0d8531abea406eabe96a0fab5b0998ab0b647aaa939139aa8b22c8aa6e5e96aa529c60aa3a896aa9d0f086a99b84afa97a21bea9799908a96993e6a95e4fef
  | 6, 20 => 0xba1eea4cba1b4878ba170c41ba04a7adb9f4c667b9ef37f4b998ab29b94df37ab91e58dbb91a75eeb90b5128b8e44ff7b8d91b38b8a6c327b8a2345fb899acdcb87aec77b8638784b8476105b839177ab821e9fab81d72ecb80c6a8bb7e923a8b7d0f58eb7c9b9bab7b000e9b69c1830b68cfe42b679c064b634fc34b613578db5da9890b5c975b0b586b6b6b55d9d60b55657ffb541d441b4fd3cf9b4f821d3b4ecba6eb47f3681b465525eb4458a1bb42f8698b3f9d7eab3d88913b3aa4332b3439892b334208fb3096a54b3035b66b2f6302eb2e7db00b2d977bab2d68814b2a46c3db2a00218b28f9e0fb28ea75cb26125f1b2579eacb242d147b2046103
  | 6, 21 => 0xc2d474bfc2a4d4e0c29835bbc2403145c23ff0edc2226ee0c21f5fcbc1e51bd3c1a4b469c19169fdc1454da2c1397415c125c4ecc120879ac0fb79e1c0dc9fccc0aebd6ec09d3170c0670c18c04356e1c021bcacc00523f0bffc49ddbfd15f45bfb5eb9abf8eb4d8bf72402fbf625b31bf5ffba6bf3210a7bf2942c9bf1d7003bed58030becea6cbbebd2cbbbe279c77bdbc8780bdb79406bdaad0dbbd6bb6a7bd2750a1bd18c169bd15572dbd119d12bcdf6492bcc96a90bcc5394dbc9355e2bc4b96fdbbf7cea5bbefbe15bbdc6d40bbd87068bb95a876bb7f85dbbb7e7796bb432797bb0e3f4ebae42bb9badcfc4ebaca0736ba64b26eba5bfb4eba39c9ae
  | 6, 22 => 0xcb6188cccb5b9707cb1fda0bcae7837bcad7f953caae937ecaa2962fca8c04abca7bf45cca6d8e88ca58b31cca535851c9fdb88ac9ac6cdec99d694bc98c2e7ec980e2ffc96d19adc94c0265c92c25b1c91cfb0ec8d463bac8ab83c0c885b61fc863e2efc84efd61c83a010cc82daa8fc80fd327c775c4c3c7505519c72e6136c70ef804c6eafdadc6dc1b3dc6cae049c6c07afec68a10d0c5ff8364c5fed3c6c5f19fc2c59aea73c53dd8d8c5322978c52aebb7c52a50afc51fa9f3c4fdbe25c4acc54ec49c9058c48b5772c4564ee3c423096bc422b908c3f1cfb2c3d0e2b5c3c1d1d9c3bd291ec3a5fa49c3807151c37a9e01c37652fec34e9aafc33f10b9
  | 6, 23 => 0xd6f19b6ed6d3ce01d6bd70bcd65a4e6ed651864dd64e5d4bd634f077d5b44c55d5ace93ed595164ad50d5fc7d4f74eaed4bbd28ed48a99f5d485a8c7d46a1ad7d452b2a1d3b8f2a0d39223e2d37e4266d3741d2ed3550352d33eb147d302d690d2dd41b9d2bb43e1d22b0b99d2013d1ed1cedd2bd1bc92d8d1a22e2ad1793065d1634dc1d13bbe09d08d24e5d061f1fed0484447d03d85a0d02306abcf994254cf96cccacf6fc594cf11f92bcea1ffb3ce931fa6ce5b3cdfce513842ce364cb6ce2e0008ce1502d0cdefbaf5cdef7705cdcf0f51cdcc4d3acd830333cd2f9a87cce3cd8cccd445decc874cd0cc836b37cc39c357cc056d50cbbf5922cba0cdf3
  | 6, 24 => 0xe04a7d4ee037bd33e029beaee006af77dffb8320dfd9be02df5762d9df235f0edf18c196dedd4ef3deb80e2ddea4ce9ede821b92de819216de6e76e4de3480bcde262b8ede199192ddf588daddce5438dd889314dd82b20add8220e8dd672d7bdd580b4fdce83808dcab40e7dca52eaedc8a4533dc6779cfdc496d0adc447f56dc0073a8dbe22f99dbcf3ea8dba5c180db9c75fadb4c0096db2c04c2db249749dafa1c1ddae84df3dae60b48dad6deb1dacee17fda531c37da3e1973d9f1b229d9d01711d954c046d92fd26ed9290488d8ec8c0ad86ff027d83bcf6bd833d92cd82ff641d80a08ebd7f56e8fd7e9d952d74f52ecd74f4fabd70ad8e7d708d53c
  | 6, 25 => 0xe9231bd4e9153832e898e598e86c968ae86b5e54e80a176fe7efa9bce79fac02e795b689e74469afe7156822e711460ae6f1cdbae6f065a2e6be09f8e67794a1e65dcb42e6527f1ce62bd135e62b5752e60f6a84e6033f56e5f53474e5a9227ae59d98cee59a4bdce59798c5e57667b4e57399b5e55a38fee50d3a86e4d6fbb7e4cca1b0e4c7ec6ae4ba3d9fe48c4408e460b090e458c67ce4258699e3fad28ee3e26edde3311f07e323f28de2baff88e2a22ed1e29f2cbbe297eefae2739698e24836b6e23c9b54e2316428e227d30de223f9dbe2146329e209939be19f00dde18d0093e18ca5e7e15b8b8ee1239367e11d910ae1051231e0a203c4e091910f
  | 6, 26 => 0xf38f4ae2f3756ca3f36b4bd9f30e11fef3002e5cf2d91a43f2cb481bf2ae6013f28ea5a7f23f7728f22b538ff221ca1bf1575841f1165b61f1005e4cf0e113eaf07c2966f06aacb8f01d4806f006c4c7efbe2d73ef908082ef4f2434ef0537bbee6b0543ee5491cceda11d62ed36436aed29d796ed27e1eeed271c69ed2150faecff7842ecf02b1bec9cf801ec56c1caec4582deec3d6977ec27a291ec269e66ec14b570ec106df6ebfaf504ebca6198ebc05797ebb2e6e3eb9e1ad9eb989056eb865a11eb4cd050eb2a0786eb00858ceaf2c5f3ea72c6d3ea5ecf06ea28da72ea277e6fea1052b0ea05bfe9ea04d650e9f70f13e9d6083ae9626b84e95b28be
  | 6, 27 => 0xfb6ed06dfb6a75cafb668b75fb615739fb07f0e7fadc1e7cface935afaca5bb6faa8ef86fa9e4b98fa861961fa8549eefa8356a9fa5eff76f9c70b72f9b4162ef997bd61f97145d3f92fd154f8b9399af8af1b5df85db49af84d177af83d1e68f81890e2f809d1b5f7f6a2eff7f431f4f7aac0bdf79d8584f6fd7937f6d11c85f65e2a99f5ece40cf5ebddaff5dedc51f5dd3d9ff5d2d55df59cce2af59588a4f594aadaf57f1f75f56b4b53f55cc843f54ec991f546269ff536cb10f52aa0fdf524d58ef4fecc89f4da1764f4bf338df4bea8a3f4b8d90af4998b8ef498f1d1f48139b0f473c11ef46fda19f4603afcf440d144f4275f23f425f4c8f3ea2c49
  | 6, 28 => 0xfff8ae24fff239c3ffd7a706ffc9d27bffbc4892ffb73292ffb16e60ff59880dfeec4facfea4e05efe9162b6fe7e8b05fe3eb506fe2e6696fe1affcffe1444fcfdf9659afdf5c3c6fdf4a2a0fddfd530fdbd97bafda7e52afd76da79fd71f5a8fd3b5006fd382704fd286ec8fd03f230fcdef42afc89b454fc813e75fc7745b2fc6b3af2fc695bc2fc1db866fc064bfbfbfc9a60fbc3b6e6fbb8e150fb7a22b0
  | 7, 0 => 0x4e6013d04d6d9f9049fe5830499b2c1047e8d1504715e16046f34830467551604487e9a043d33b904375bdb04297839041cbc3103f28e3f03edab4903e863b503ddb4b703d42f3f03b92f8603ad58cf03a7a7ad03a3b396037feef903773b5d034547c702f5fddb02d9ded002a36d9d02828f6e027dd2a40263fddc024c1d8d02436c3d023de7c80229a82902210919021dfac8021a803501fbc14a01e7700301bf50c301b60d1501b3c5c5019520ef018c6943016dcd98015f4010014657c001417d7101271ba701189fc60118105d00fda5aa00fb7f9100d64fc300d639f000af5a5c00a8eff1008576e5004aa5ad003a955e00242408001c45a1001528ba
  | 7, 1 => 0x90ca4c6090b4afe090b2c3008fdf28908f2644d08e7c17a08cb9ce108c07176089d45b60895d51908934d01088ec9d5087d456408788030086df8bb08359101082d6e13082b9e3d07f8a01807c8d1c207a0920907983db607957a08077a6c370758d0260750f5920749dc2007493bb1073f35800735b008073325e0070b8f3806e4120e06e0c14b06da0c8306d133fa06c6272f06afa0d906a947f106a8a87706a471e50694c23506858b010674bcee065b88aa06487f4b06482034063c79fb0630021d0626d8910613f48205e0f05005d2cb9505b8ad5a05b2eac505ab6a77055450540544cdf60540afd105406a460532d237052fb64a050f8f1904e70ca9
  | 7, 2 => 0xd1f677b0cdf0e9d0cd48c5c0cbb9b490cac17b70c9f1b370c95bf850c952ada0c9328990c7f8aac0c79ed370c7515ce0c6d533b0c684c340c5be1980c56f7340c51a1250c4eb6810c4d96010c3025590c2d1daa0c20d2270c1ebdea0c11c00d0c10da480bfacb4f0bfab2b30bb25d320bab8a350ba8a9e60b99db650b7770420b760dc10b66943c0b4595710b2284d00b0d46330b0822910afaed940accc2510acc9fe20a61674a0a3643350a2d480b0a2c4ac90a1153a30a110a380a10e94909d41c9d09ca2bd409ca1cde09c8d28f09bde8e109baeccb09acb38409980d660993718c098a34cd098923e809691cef09533796094b711c093426e009280bb2
  | 7, 3 => 0x104dd56b10494ce710391595101e59b5101cf310101b3e7b0fdf613e0fc3a9b80fa349150fa21c940f9f8c4e0f7df0cb0f7d0cdf0f747f2a0f71bf2d0f52f7e70f44efe30f4449ac0f3c26be0f39231c0f2e5edc0f27162b0f232de10eed89e40ee2931f0edabba70ed4b88e0eac46d20e8f750c0e7b5b730e73d9ef0e6bfd880e68bc0a0e61175a0e5f28150e5c11b30e56b56b0e5684bd0e4dee2b0e4719060e4468b30e41de8b0e3e77060e1170b10e0866650dfad3030dfa82c30ded4da40dde4b6f0dcca99c0dc2251c0db9ad4e0db766cd0db6ae630daeef0b0d8687440d7874cc0d6a41550d52fdb80d4c96070d48f5a40d42f2870d4180e80d310150
  | 7, 4 => 0x15522f701548cb7615303b88151f94c71515e26114f8f9e214d57a2914c1c47914b7c4bd14a5000914a0bc12149a4ea1148e2ca0148b147214701acc146907d9145be6f11454aa95141a49b21419704e1405c61e13fda56313f1bd2713ec0a3313e81e5613c54b9e13bea92f13b4922613ac2e7a13aae7181383ce791357233a13525f60133bd65513219a3712e4a74a12dd98a112b621211288b046128628ed123727b51231c29f1227f09d11cdb068119a2057117bf793116cda6711514c7711418fe4113fcc38113c00b6112cc2a0110fc78210f945ef10f31c5810c9a57610c7913810b39c4c10ad2744109959ad10873aff107fb85f106e2b611056c74b
  | 7, 5 => 0x194a9f68192f3fd618f5929718f4e10a18f4153718da7e6718b26e22188635af187627b3186b8f5c1867f91c1866712a184e84e31843d43e1842d97d183e4131182077a4181b6ec81804d3f117d900ce17bd685317a485a0179512581783d36c17803e9d1765f31f1747ce40172babbb171e0abb16e93f8616e53d6716c7550716c4ecbb16b5a5a316a0d74d169092ca16856066168319a41682538b167ebc1d167eb5d11674e95d166d2f2b166975831656f99b1635ced616202697161ad833161abb3c1609134215fe579715f6076a15d61f6415d111ca15c5698315b7d54b159b56a6159b4cde159301331585b988156f272215653d681560131215554fd0
  | 7, 6 => 0x1d2535041d134ea11d0839f91cfe81b51cfddd5e1ce99b8f1cd264771cc648b21ca64f5b1c54452b1c35b3981c3444581c166f5f1c0377111bf541bb1bf4b44a1bd07d241bb7adc21ba9074c1ba8fd461b9b06e31b96e8611b8240731b7ed3771b77905d1b67bfdb1b5aa7ce1b23c71b1b0cee2b1b01564c1af7fe711af7262a1af0de741aeeab4a1ad088991ac4e12f1ac1d9641ab708871aa7bb791aa2be9c1aa0a2381a9a638c1a812e9f1a7ee44a1a7cb64b1a63bf4d1a2448241a0fd8341a08755d1a0397ba19f944a419f656af19f3679d19dee4d419d6e25419b9c86819728323196c97d4196bb609196926bf1968ee0f19689e57195e483819570811
  | 7, 7 => 0x21883b572181ace621701c6821658ddb214d3e852132c46a212bd5322129344021125065210940e420fb4f1320d3d93220c55f8720b6d82820a99be120a37ff720a238c7208cb3242070a08e206d00e3205f91de2056771b2051b98a204cfb9c20448ff3203a58102039d1b2202503f9201867f22016bee31ff8840e1fea4f221fcef5c61fce16b31fb2e6a61f9a60091f90ec081f865e5b1f6445561f5033921f2f304f1f2b4afe1eceb30c1ecad99b1ec8714f1eb85a291ea6c9741e9a33da1e85d81f1e8569621e82e74f1e6e6ef41e6c77dd1e4df89f1e1b2e8b1e0c97d61df5c4f81df4fadf1df400891db48e521daf8ff81daa88951d7987dd1d53a59a
  | 7, 8 => 0x25720095255cb14a253f8be52525ce5d250869ae24fce11724f858f224f7543824f266bc24e5436124cde72424c9c37e24c4815c24bc32c924a4de90248db16a24879a1a24877c362485e17f2484e125245dbecd2457de7a24579327242c635c242a74e024295ab6241a19e72405f5cc23efb98523e95a4623e4b78223e2c13923dff6a623bd856b23a558352399309c237b121b2371f15e2363757d232fdfb7232ccd7d2305e8be2304dae022f4630822f2275b22f2103122eebb1f22e36ade22afc1f52293a2922289259322804cc5227db6c122696ae82267088322432f9a222a6a2d221bd38f21f5914321da66e821da3c2021cdfa6821c06e8b218b094a
  | 7, 9 => 0x297cc0d4296764912959a0af293af7802935e7462929ecdb290c4662290449ee28f2496d28f04e5128e07b2128d62a6228d0b9a828cc0ea028c3c87b28b7dffc28acf73c289b7f93289b6973289ae8a128992b9b2898a3ce289037b82889e91d287632fc2866bf56285eafc82841347c283f1c4d282e9b58281e7a94281da14c27d9266427d27a5a27c9fb3927c003a927bf8f0327bab72927a98b8027a100942794709c27898d6426ff04af26ec686426d54f2426d06c1026c8b5c626b6092926a6ede5267759e52663c3e126230e0926144d3626099ed52608ac4426038dce25f197ff25c7bf3b25c57f8825c5372925a2fee7259918d02597e269257d279f
  | 7, 10 => 0x2d727c8c2d6ecb4f2d4d2e3b2d1928f62d0b08af2d0065ab2cfda1512cf695192cf45da32ceb381e2ce182462cdf28f32cddb00c2cca49c02cc710002cbfb75d2cb128462cab5d472ca863242ca651be2ca5acfa2c9ae42c2c7c6fca2c7c11932c6fea422c64bf532c5e54df2c53bad92c35d6762c148a7e2c13df762bf8c3742be357312bb7e6892b93415e2b6d142c2b6ae73c2b696f492b67fde22b641f9a2b411ce62b08aee72aff1c0f2afe093c2afbe5a92ae9f80c2ae3339f2ada82fe2ad101ba2ac5b9242aafe6892aa950482a9ff2af2a71ab6e2a6a8d172a5f79ad2a3e98622a20277c2a18d0022a16837429e3d32f29cfc53e29c5ba632990012d
  | 7, 11 => 0x31c5019c31c427d731b64a8331b52cbf31b0b551318ad8e1316e3c87315708a13146060b312d716f31226240311656bb30dac11430c97941309c69a130988f17307c5741306461c73062345c3044b9103034e8e0302a880b301e1273301a4e322ff39f242ff0c8502ff00c9c2fedd83d2fd90f922fc216982fb4080e2fa75c792fa0d4092f9ebac62f8d3fa52f775b232f5c210d2f4cd03b2f33f4072f27ccae2f2664432f23f8c02f14219e2eff80e52ef590472ef501342ee11b4d2ed0e4012eb1b5e12ea07b222e7ade792e6a5c422e43c3c12e2765982e23cb902e20d3d72e1f778a2e1add622e11824d2dcf06922db3ce962d958b512d9502332d7eac95
  | 7, 12 => 0x35b6ff9a359c73c8359964b335937adb358f846f35895b04358231293572de9c3564cd08355ab1d03545db6c353ffe893535d36d352ef43835265444350e8d4335017f8434fea1b034d1c21a34c7ce2534c730bd34c3851934b3dda7348ee9a334866aeb34824e4b3457b9423456a4b43434cfff341d22bf3417365833f8bf9833f5467333f263a933e1110033cc835133c1281c33c0d8fd33bcc06d33b8069c33addc96338dc01b337098c0336938d9335987b83355b65833513a603344a17a333fecef331102a83310bcf43309ff4533036e7132e17c9532d4864e32c4a66332c2068732a1551e327951d13276ea7c3247800a323ebd333217679231ceea53
  | 7, 13 => 0x39ecf7dc39bb217a39ae918a3977cb6c39737e133964ff5d39636bd73950403a3946c717393a51e639111793390d0b5438e8965b38df448338de45a838c5032e38c12eb938a48b9f3899aedb3893beba387cf5323873d422386f850c38610513385db809382a570f382685c938168c59380acf4537f723b837eb4e1037b2cada37ad3d8f378e0f84377ae475376a4f69376265bc375cfd24375c7b2a375c328c37460a90371fff31371be021370a73e83709d18b36f914db36f8386a36eafb0336d40a5d36b53a7536936f6836817d7636607174365b88e63648c2b73622fc1e3622b46f360f1ba735db239335d7765e35ccf2f835c4726635c3171d35bdc147
  | 7, 14 => 0x3d4e78a53d4da06d3d4d45463d4d12c53d4499333d43831d3d35d18c3d21d1683d1bf2473d051bed3cfa499c3cf888fe3cf4fcd73ced2cc43ceaa2313cea94bb3cdd86b93cb7623b3ca51e343ca233863c7eb0e93c7bdb083c771e663c6b132e3c6977bf3c6537713c5fea2a3c5cd0913c3c2a323c05e1c63bfbc27a3bbb8b303bb3e5603ba453603b9777a23b6671ed3b62a3043b4344503b22fa393b1fa0fa3b0bddbf3b02a7df3af510bc3aefec363aefc9ab3aef4c653ae45aa93ad5b8b23ad32d5a3ac456db3ac40a993ac39a043abbc6bb3aa265f23a9deb413a9480853a8916763a7a6f103a724be13a46f6ad3a3663393a1efbbf3a1a85c339f21f03
  | 7, 15 => 0x4070448f40677ecd406589964052142b40423fab4038e347401cc43c401ab5ae40063302400269673ff9ac7e3fe1dd833fc6f07c3fc308d13faa646c3f9fabee3f9cafd83f9217ce3f8b2cfe3f6203463f3b4be43f36e8fe3f25e83c3f12e7d53efbbcfe3efae0763ef2c9303ef1fe203eecfcd43ee078eb3eadf8b13e9bf4f73e9af0b63e94301c3e5d1fd33e51fe3b3e4848ff3e41d5433e4191e33e40e1993e4085f23e3948983e354ada3e2a98cc3e22f7d83e224e9b3e19f81b3e098a5f3ded95d93de6cc3b3dccbcab3dc8296e3dc733513da79b853da22b0c3d9d8ddb3d9ce9473d927cff3d92073c3d82fb2c3d79913d3d71fd593d6b71c53d52d62c
  | 7, 16 => 0x4553c50145516817453f38bf45362406452aa6e045256a4c4520d30e451733524516de6e450d58f644f53a8844e281d044d5ebfc44b0b53e448eeb01448b5842447f5f9c44797907446609b64458557d444f3613442d00d1442c5ec6442b0710441fad5c441d36e543ff470e43f41d3943e12dec43bbce6943b78a8843a4a4f943a00a7f436fcda1436f07e9436627984361ad3d434d002343327a6c432efcf843174d544313a39c42fd434042f9159c42f8136942cb687442c2d49842b870d042881f144258c7cf42588bbb4246a26b41b05d5f4183d824417604ab4173da3e41203b484109dfad4109df9d40fdf0b840e6327b40bd4a3540b04b7940a1669c
  | 7, 17 => 0x49cc1a8349c2701849c137dd49aef55f498aeb90495d70bd494f193049476e95490997204907f49548d4dd8348a98b8848a0c9da488b4d57488041ea4879a973485e935b4859eb6048240f18481091ad47fe246a47fb91ba47fb78a847ef597b47e5621747c2ddf347b5fc024798a982479808d747730c86474faf68473a9da3473a6d9247124188470b4f574702e8f446f8474e46f78d6b46f5e80846da15bd46d9577146cfadf846b17d4546b099304698d2b6465ec409465e587f462698db4625d32f46219ef2462101e546125cf3460ee11d4605170145de9edc45d63c98459706d3458efd94458c5946457b42064566e49145661be64561370c4559b20f
  | 7, 18 => 0x4def43ed4dae62e54d85c5b14d8180284d7df7ce4d7c1ea04d6517fc4d6207e44d5e5d8c4d5a0a504d5415874d4c66a74d20604a4d1a63024d194e6b4d10dd8a4d0e53624d08351d4ced57874cd683a94cc64fb14cba213e4ca53e9f4ca3de694c87034d4c76a3c74c41bd1d4c36b62c4c33baa14c2e2dab4c2052274c1de4d44bc1ea254bb7c0614bb6a0f34b9c124d4b8379624b6d7f204b5a26174b5537cb4b50da444b2460544b24356e4afcfe734afc9a304ad05e494acc8af24abeb5da4abb17904aaeca474a97a0934a8e7ba94a51eb444a4cd7ba4a4cbebc4a31c2ca4a28b3734a23df284a07ce474a04c69849fffdd949f1948249f0e48f49d837ae
  | 7, 19 => 0x5247c3ba524746bc52368d015226ff28522087b8521c2316520b52db52084b2c51e4dc2f51e1ba9751d54e5151cea8ce51c3d1ac519b593a51750ba6515d39d75144eb74512fe88d51004d2d50fece0850fcb6f250f4e59f50e8a9c950d632f750d5816650d022c950b056b450af841c50a7d0d1508bf3155036a9805013ea855011dd4950039fe04fc4320d4fc205f54fbcef414fb750c94f961a4d4f87c6df4f26c42a4f25ad804f2308104f1368704f06e9054ef8dc934eef0c404ed052bc4ec6057e4e84270f4e83672f4e8225634e68e09d4e5aaf8b4e5542564e42b01a4e3b44e64e31041e4e2926384e1ca4aa4e10be834e089b954e086fc84df6d121
  | 7, 20 => 0x56ba74a256ac910056abf8c1569e151f567a3c0b5679d04356498a45563a36375638135155fdc57d55f8209255f262bd55eaa36555e7a0d655e3586255d9162255ca84545593c3105582580355784b9c5529dc49551ac63855165213550d954955073dee550243ad54e3718854acc0f0549d984f548fcd22548e179a548cc5b55478803b5466d4b054373f355431b23f542a9fec540efd8e53f6932f53ed427d53e05ed253cd5dd953c5b5bb53c56eb953c41a2b53c3f8a453baf4a6539944a453857156537f76e65359b3fb534c3a7b5344c02b53272c7c530dd69552fe543752c3536952b8d9aa5291c6375271f78f526f455b525ccee852504350524b30b6
  | 7, 21 => 0x5a0964c25a06035559e37c0159d8d2e559d88ff459cb464e59cb15b459bf3e13599d925d599d706c599d2367598f6cca597be60c59716586595f3581595870de5949efae590f36fe58fc5c9c58f9f4ac58ec85ee58e3a88858e0007b58cad65358c7437a58c2ef5958bd1c3158ac94e158a7c81058a40ae158a0143c588c1fad58871ddb5874c9ef582571e6581c231d5814ae2d580cf40058039e4a57db40a857d412c657cdbfac57c41e7d57b9a525579bcc90579b647d578e7901578a7e975789f01b578258d05769d3f65735f67a572879ea571af9ba57106ce856f73cc156f51c3656f3bf4256f3747f56ed834756e55a4156d3c25556cabbf056bfc924
  | 7, 22 => 0x5d94e3875d93c7dc5d8fa1b45d8cf9d55d7c35235d500d225d47b4da5d45a2725d2de73a5d1815015d05a0265d017f515d00d2a15cf0c0825cc5a5c95cb8336e5c8704475c7c04cf5c7bdf605c6aa0065c60339a5c48fb4d5c4617e25c2d3ee15c2c90b25bfa05395bf745775be7e2d45be23d125be1456b5bd8f5bf5bcd8fcd5bb7f0d95ba17ea25b996a2d5b96d7675b791fcb5b7034a45b6624905b5840ee5b4c7f215b26af105b10def85b0dbc325b0a164f5af33ad65aef23a75adf0cc55aca5d735ab8a9c85a910ab55a85dc805a858d065a827f265a757c235a715b805a5b59785a55be6c5a4eb54a5a3cffa55a2e99a55a2cc3f45a2b544f5a24f22f
  | 7, 23 => 0x60fd5a8260dda77760dd91ac60d6c19560c4413760acc2c7609ba3ab608f820d6088d7de605f5b23605c2bfe60548533603fd012602bde886013f4556006ceba5ffed7895fdec53c5fd527f15fcd3a315fc8c0095faaa4325f83829a5f6c6cfc5f6459b65f4c913f5f3d82fd5f3975ba5f2b25065f165cf25f13a1b05f0fe0325f0b51575f04a3105ef85f995ef7b5895ee0352e5ecff8945ebfc50c5ebaaa545eb355125eb338c75eafa1875eab03e75e8bce515e85061a5e7b8a525e7afffb5e6d15f35e4e7aea5e3a0bf15e38bf355e2bef145e055b835e053f7f5dfd04b75dfc82eb5dd4c4bc5db7a25f5db46fad5da5e68a5da0cdef5d9f04085d958aae
  | 7, 24 => 0x65be5a3265b9e4e565b4cf4a659ce0e7658fd57365819eda657bce9e6564da55655c4e5a655258d6651a057864f2b46064b7656c649f79ed6493563e64545b1d6449b4b664499c76643c9fe5643bb9a06438425e6429262163fe5a4f63de931563b72ebb63a5592a639a5bfb63965c286376351f636c11e063536bbb6347ee95633cbe4b6336422f63303bd6632c8d19632a33a46326e6f96306cec262fec6b962f642ee62d59e4e62bc2e5c62adb27b62a89ff762a0b64a6284973f62670b9e625be2816241b5f7623567bb622d0e0962125aeb61f63be061d9161e61c7627361bfce0461a59074618f83aa6184e8be6178d6cc615159d7611b224a610788a5
  | 7, 25 => 0x68e6746468e1164068e057d568c40f0e68c3f13e68bee2ec68badc8d68a4a5e568a3fc9b689eda76688c5c72688509b6686279fb686021f66845c133684402eb6821e50d6821124f68109689680e2c446802b2e768025c1d67f8c41b67e36ec267d1992867d0bec567c3a34567bb7b7267a5dec4679b211f6773c1ad67712c07676ae4a96768cb396767de4a67598af76739e711672c096467254cae6722ad0067068df5670425a96702c65b66e46e6666cfd18f66c18c79669265f6667d23046678e4496673126166704cbc666782f6664bccff664a2e4d66484c30662e0f426608c4136602e2d765f7ea3565f6238265f1537665e8cdc865d5f46765cf15c6
  | 7, 26 => 0x6c873f416c6f25de6c6b07056c3ef1636c3019736c24c4ee6c2278c76c1cce2b6c0ecbaf6bfb747e6bd0be576bc7b2ce6bc738476bb6c94b6bb337446bb114466ba70ca76b9ca6a46b78b4ba6b5b14ca6b58ddda6b408f3a6b3af8516b0b5d396b02ee206b024b4d6afd64966aea83286ad963c86accd4e26ac996826ac5e7666ac1261e6ab557686aaaf4d46aa9d6126a698cb76a5e2e496a5db3226a38ec4f6a2f9d676a231f4f6a2102706a161b426a08220869fccf4469f45ddb69dafde769cae70769c67d5369bc6b2669b46fdc69a77bb76991695b69904ec96986998d697c5b60697828dc69759750696e78c469431b196923f25568f9245d68e6a22a
  | 7, 27 => 0x6ff0d9016fef05cc6fd553446fd521d36fd3bb1e6fd024f66fc727d96fc2e55f6fb2fb396fa45a446f9d96116f99d1ea6f976d6a6f9628c06f93c2616f8f93f16f74ddbb6f4576b16f43ea976f2968226f1f7e7a6eeddd6b6eec8df16ee8d5556ee55b736ecf3bf56e9f61156e97e31f6e9604b16e9007ec6e83e6036e7696f56e7408676e73d1506e69c7466e65169f6e62b4746e6252416e5c8f106e5a34d56e42516e6e25ed676e0c2cba6df9a8166df1abd96dc3ae5e6dbdca856da913f96da3d86c6da035b16d955f766d8340c86d72199c6d1f9e616cfd7fe56cfd717f6cfba4ef6cee2f236cdf4af96cd1684b6cd163926cca26066cb455396c96dad2
  | 7, 28 => 0x73e7dc1673e4978d73d5181073d2f70573ce7ba173c4e75773a76150739f2b39739d6ef273964a897370e283736c3eab736b23c9734d3476732b86d673286417731d845a7310265e72fdebc972c7a5f272ba3b1172ab5f4f729b2e0772672779725b08b2723fb1a1722f62307216aeb771fe46de71f2bb8171ece1b871ebea7c71da6b0e71d6d22a71cfa26f71c5b78b71c45d7b71b8b9ee71a8d4f0718e49e47178456271686d2e7152b6dd7124adf071080d8770f3945670e3dc6970db175f70cf873f70cbec1270be612170ac39d170a7f4367090f4657084376f707fa669707653cd707543f17060cb4f7032d0ab700f7e03700eb7ac6ffedde16ff14a9a
  | 7, 29 => 0x785ddb12785978f07856ad97784d1d88782718a1780e15a17806e96477f91bf477e5c57477c708b577af7d4477a8faba77a5ef7f77863a78776bf48377500965774bfb8677496a09773d6e78771e700577012f0a76fe0e0e76dd36b976d0c1e376bbf7e376abcfae76a6eed2769d94c2768d3e1e76883f0f767b2076766a83c47655fd2f762971fb761777c47603a2dd75f7d78c75f2c49875f001ec75d26a9f75d1e25675c5b47475c01453759c7fcf7582c112757cf464757b653c7579e848755f4484753c1a0574fde93274fb6bb774e27ce574cc570674c6a80d7480d24774730a65746f8f6a74653a0474381a627404923d73fef91273fbe2cc73f841ac
  | 7, 30 => 0x7cb75d5e7ca79f477c9f7e7c7c9655797c3f68397c3b9ef67c2e85b57c1ebfe47c03addc7bddeb747bd6da417baf134d7bac4d1a7bab75987b9edc3f7b8055d47b7c8fb07b77e79b7b6ea85d7b5f89e47b3657e27b2c7ce27b2874407b2108ee7b103aa87ab727927aade3e47aac77f87aa7c1fd7aa4be5f7a6bf5b27a5716df7a32e6c47a1b180479fc07f679f15f8f79ef6f1079d5350479c6ea4079c3821679bc3e82799ec6d37999a7987998894b798544d4797b37ee7976ef16797257b3796925c9795d7669793f01e378f708f978e3fc5478de9bf378db4aa878d8d13c789de8b6789571ab7887bc037883f64c7881ab047879d861786b20207860e639
  | 7, 31 => 0x8032d812803070bd80231ba08019ed81800ad06f7ff465db7fe457a97fda735e7fd996ed7f89bf0c7f8565e67f6c93bd7f68fc7a7f56da637f4a638f7f34c9357f31c35f7f2d59fd7f2ae24b7f21f4997f1a8fd67f08859f7ef0eecf7eef988d7eed37017ede64a67ed849657eb5102b7eb20dc27e9e811e7e9642097e941fd07e770c937e6e11447e5eb0787e4c27237e296a9b7e1ef2e07e0700227e04ecbd7ddb18c17dd8b2167dcfc2677dc84efb7dc1594a7db8f8e07db6304d7db284b47daf3cfa7da992dd7da6eaa77d908acf7d87c3987d6ef37c7d4a419d7d4847ff7d347ede7d1bcfb67d1623d57d0d29257d09f2bf7cff8b517cf70da37ccfd06b
  | 7, 32 => 0x854e52608549cd208521cc8f851f0fbe851e37728510a58d84f3169584c8f40284b1beab84a52c19844b56f784366cf78428a1a9841e33b9841b710b841531ea841371a883facee083f73f8a83e1371583b647ca83a9d0ad83a20274837a3bb88369a809835733328352eaf48346864d833e3f82833c7e94832af2c683180d77830322458302b3d682f7f5b382f711c782b6236a82b0af5c829d4c55828b485b826d7433826922d0823c15fd8236f38f823070a88200dc4781f9a18281eec10081dc083d819ab9cc816d22cc8157242d813e6f728130b34b812d517a80e3c6c680d427ae80ceed0080c5473880b8c97c808efa9b807f8a09805199b48050a21c
  | 7, 33 => 0x891c29458901afb588e7509e88e2177388ddb23a88d6051288d4431e88c8180d88c3bb4f88b6d63c887021cd886840238867af22885bec338838fbc38833f5518826a0348808037987db306f87d8506687ca6cc4878389bf87693cd5875780d28737a3098737715887303edc8724adb5870f8c9a870c485c86fe9bf686f9555e86d960d486d1922f86bda16086b551a786a3fbbf869bf27c868a74a68687ba56867a60ba8669e687865c07b0864f9c18864a59eb86453eb98641203786355d73862f3cd3861a5c8185fefde185f93cb085f0e40385dd836685d89da185cf5b4385ca9cb485c3ded685c3ca7585b1d8b385a3bc0f85940efa858ef5c1857f3777
  | 7, 34 => 0x8d145d498cea63e38ce6acb38cd297818ccad26d8cbb13f68cb5433f8c8d50fe8c86d0e28c3afb688c2f1b5c8c2a30e88c13567c8bf682a68bf16b828be4c3628bdc7e198bd99a928bd60d088bc200e88bb9cc5e8bb2b8e58bac2b128ba664528b832ba38b6d2c9d8b6a2f168b566f888b55b5f88b3d77738b3b80918b33bd8c8b2f2b7f8b2d69678b1b39fd8b16173c8b04dcb88aff1af28afb4c068af2be0a8addff2e8acf97eb8aa3ab568a88182a8a7d11458a65f2788a1656d28a111c378a02d8f689f3be1789dea0d689d0fe8389cccd3289bf6807898c341e89785c7f897072d2895dfe56895d1ba7895789e7894e9e1a8944bb8889403b9989284873
  | 7, 35 => 0x9132c803912fa40491248d7d90ff59ef90f6af8390dca57990d177e590cd29dd90b665a890aa020d9098b99490943691908d554b9078869d907751c89073a66190600b5190565615903b5a43902ab44c901c386b9007e3a18ff6a4168ff0a8ab8fe30f5b8fccc2048fc3b0598fb464b68fa4fb548f909c258f6eb9328f69047f8f43dea28f2fde7e8f2f8aec8f088a868ee6b5b58ed6728c8ecc8e8d8ec451bd8eb32b4a8eaa626e8e7da6948e7492bd8e6df7408e6adda78e6187898e5ff6d78e3d634f8e37e49a8e3270a98e2a00f88e1d627c8e0f90388df269888dd098838db9dec48db99b488dabfb228d9ceb668d9225708d8425078d71accc8d19ead5
  | 7, 36 => 0x94f20c5594efa0aa94eb139f94e374be94d6643a94c484a0949410e39493f2d89492ddb2947cc7b29475b1e394726a869466b5f3941f7fc4941f45fe940b257293e120c093df37d293d56e6b93c41c0193b965b793a98caf93a54b62939c8143938411c19380534b935f4f1a93593a8c934ff48a934eabff93384e8a9327034d931f01e7931bfd999307f6f892fb6e8992f74da592e53e3792ddd806926dc3e99268e81992646ea3923d794b923b94a0923619c092352ad9922628d292194670920b519791f26bdb91f0135a91ecb7d991ea244691dab36f91d39d7891b813ea91b629f491b5b1629195095291869cbe91813c3f916040ff915985fb9134859e
  | 7, 37 => 0x98c6cc9598b790f998a20661987891789851bf22984429e7983d2b069839f57d9811f11d9811ba8397fd6b5a97fc608297d861f897d1cea797bda31597b8aff497b2375997a7d92797a5bdff97a3ebd597991d0997956ff497941ecf9791bdef9785ee349781008d977abe1e977147d6976c89139738228a972d529c9724c77e9709d55196fce5c696d0132196a90ab6968194de967edfc8964c72dd96444fef96305e10962b571295feb81b95ef3b0295eb691595d6492b95cc8b0495c7433b95c3b19895b517fb956b6c6c955ec4449556175c9555a6129553881e95522fc3954d6df6954c91e4954c1bfa954a07bc95259173951f6917951eb3b894f28c91
  | 7, 38 => 0x9cdc8e519cd5fbe69caed7489ca6bdbc9c8624179c72f38f9c6d66999c4f9bc39c44bee19c3461a49c2888319c13384c9c0945a09c0635639c0123139beaddf79bd8f2ff9bd4a9df9bab3d6d9ba98c629b6995939b65def89b5bb1f19b543ad39b53791e9b3429579b1d4b609b0e75849b0132a19af256799af1f8a09ae8c2cb9ae77c9a9ad9e68b9ab8455a9aa9e49c9a9d4eb79a9a44729a8bf7aa9a759f419a6ee7c19a67f3379a66c7f69a4707359a43ff869a36237b9a2a447c9a1c8ce899fc75d999e5a3ac99bb987e99b8363499b2b20c998e521e9972845b996e8882996bf053995be1e199542108994fc5ae9944d26b991be7ad990e95b298f5fe4c
  | 7, 39 => 0xa0ca5129a0b0d0eba0a63845a0a58af5a093d74aa0855b69a07a6a93a05bb1f0a04acc1ea04743e6a03392daa027b6b4a022680ca0195ee59fd92c0e9fc674529fbed9729fa3366c9f8844ec9f7bf9f09f67cab99f56ae149f444fe89f43c7da9f31eb719f2debc79f0ee7459f0c24059edb144d9e99574a9e8fb9389e80f06c9e68ddc59e672afb9e626cf09e60f45a9e54cbe69e4ff7719e469a269e33d4ec9e08b2919e0214fd9dfb72369dfb40999df02fc19ded70949debb0569deb9d439de491ff9db8c0519dabcbb79daa7bcd9d7b8c369d7ab9039d78660b9d76ab5a9d4e037f9d3f16bb9d3df8079d246afc9d0f1b609cee05e09ce83a339ce4fca0
  | 7, 40 => 0xa48acf09a46f45c9a4626ff5a4484375a43fb11da4234630a4232d48a4191befa3f6f2dea3f3bc78a3de66afa3d9c2d9a3d38329a3c7f93da3bd8ff3a39dd200a35de210a35b4c3ba351f16ca34a1e4ca333f748a32d150fa320cff4a317fe4ba30f43b0a304b735a2fae475a2f4105ba2f38e3ea2f3526ca2a0d34ba28a69a4a2822014a2758783a27497a3a26fa34ca26b8c33a25d3cd5a241a4fda228926ea21667e8a214873fa1f4e361a1e53f60a1c22db6a1bcf586a1b60c82a18ed7a9a180d633a17d8c32a1677523a15def42a15ce8ffa14a8c27a13bd84ba11d5534a116a24ca1146739a101dc92a0f9ab16a0f982e0a0e18795a0de5c31a0cfbfc5
  | 7, 41 => 0xa862bd1da84135a5a82d86afa8255610a81ce379a8006fd3a7de7870a7db6d6fa7d06981a7cd0718a7ca4bdba7ba6418a79c234da78ae05ba7778458a7764cf0a7752a14a76cd643a76b4f4da76199bca75d1072a747d47ca73ab329a7070867a6ff52c9a6e55fc2a6dd7615a6a6d81aa6768364a672bf8ba66aaf8fa65cb2a4a64f1ab6a63eab4ba6375980a628d244a623cef8a5fd1685a5ef34eaa5ef21d7a5c927e6a5b52466a5ae4bb6a59d7b87a59a240ca596fabaa57de989a57dc04fa56907d9a54714f0a53f8738a50bcd0ba4f94880a4da518da4d4300ea4c294cea4b7b929a4add89ba4a77a7da4a77657a4a56ad6a49cff32a49c6728a4900469
  | 7, 42 => 0xac9f17cbac9defa9ac9ce1c1ac91ea69ac8550d0ac737897ac6a27a0ac64da7bac584a90ac4bb155ac3db7aeac207a85ac203c81ac08d977ac03927dabf9e0bdabd61055abbee1c4abbb8f22ab94a992ab8b1150ab8739f5ab7f37beab65e7feab49c28aab387fadab377bdcab141e4aaaf7e2b6aaf36980aacb7f58aab955c8aa939139aa844201aa820f7faa6baa8baa4f8b80aa452991aa03f764aa020b17aa0163e3a9fd964ba9d49067a9bb4e09a9b65153a9b19c58a99fc019a9925c3da988d27da9744f92a9536d8da94ed732a946f7e0a929b3f7a917ebcda8fa0dbca8ea807ea8d0e661a8c61426a8a83ea4a89c906ba894d850a8909481a86f31f2
  | 7, 43 => 0xb0c54efab0c4a235b0bd8805b0a65fc3b09f473ab08e7f29b08687b5b085131bb067750fb05b9922b05a3c8bb044ba39b0443e12b03e1077b03b1c5fb0264eefb00c731fafdef203afd5efccafcbe12cafc692dbafb5dacfafa392a4af957413af8ad50eaf81c9c5af3e8548af2bc6ccaf20b614af2022c0aeba08ffaeb1faadaea94c66aea402e0ae972db8ae7b7888ae7a07f8ae603738ae534647ae4d2233ae49084eadf95653adf473f8addc392fadd89541adbb5be8adb1d04aad7986faad642a73ad6167e4ad5c62cbad5a8c37ad4fc582ad4c86a9ad21d1fcad1aed5fad13ee5aad09eef0ad02f475acebc603ace4ab47accfe86cacaaff11aca5b365
  | 7, 44 => 0xb5151766b4fddd0cb4c08736b4826f84b47aa5bdb4660b32b4603763b4576ebcb4502453b44f35e9b448d8a7b426fbacb41f3c63b4074905b40748eeb403b48eb3fa7eaeb3e3cae7b3d88913b37c0bf9b36d7a65b3686ebfb35a2bf3b34d471eb33dffa7b33c0441b2ed23ebb2e14a9ab2d6c33fb299699db2902c5ab28f99edb27ab3a1b275c1e6b274a0a9b23f27e3b2069b61b205e260b1e9f931b1b80fbab19c21f6b193fd03b18e64c6b177d426b165918ab158ad0fb14a7c74b1498684b146c193b13fcd78b13f7f39b12e1caeb12db808b1200722b11cca9ab118dd33b104e717b104e2a9b0f208b0b0e55733b0e12fb9b0da6afdb0d33885b0c74a2e
  | 7, 45 => 0xb8b97ddfb8b56134b8997bc3b8750d6ab8565946b853ae0cb82ebfcdb7e923a8b7e69520b7da88b1b7d97460b7d88107b7d57de9b7d4d1fdb7d3b0e4b7c51bbdb7c03409b7a54ad1b79ae05fb76d77dcb749d50ab7401fceb73f38ddb6fdd1c8b6fd1794b6eca848b6e2d1dcb6e02c80b6de244bb6d4d8aeb6cf96beb6c4937ab6be395cb6bcea04b6b24b4fb6b0f2bcb6af85aab6a9ab77b6a0caf9b6967739b6837379b66db2f5b66bfad9b63e8ff7b62871f1b622fb0eb61a2cefb619a837b6169f46b5df9bc7b5d9cc9cb5d90d32b5c668b8b5ba85f3b5aa49adb5a0a8acb59cf503b58c339ab58b1f69b581834bb57ac8adb558942eb554a760b5500b3d
  | 7, 46 => 0xbd16353ebd0264adbcf98975bcd904bbbcd65278bcbc62cebcaf6157bc92439cbc8cd216bc878051bc4a5b57bc3aad6cbc1d1430bc08914dbbe6e79bbba3fbb2bb9f5d81bb7c85dabb7b7f1abb6bf353bb5f66ffbb53be6abb49c479bb151e4fbb067030bafff6cfbae6efd6bad603c7bad421dfba6ddb7aba4dfb32ba47a138ba2cb096ba22d1c7ba1aaad3ba0bd188b9fd91acb9f8020cb9f6f76eb9e25545b9dd9279b9cd3fe6b9ca7d3ab9baf3f4b9a82248b99fd817b98369edb970d61fb96cd53bb96a9a87b96455b7b95c1f28b95bf854b954afd2b93a9098b9357910b924d9c5b9238bb6b91f90c3b8fa157bb8db78a7b8d3c4d2b8d0f88bb8c03314
  | 7, 47 => 0xc10593c9c0c7c07cc0ad9bb0c0a94172c0a7fd53c0a411c7c09fd083c08bbe84c062bd7dc05ce08dc04efcebc04240e3c0324461c00f909ec005c2cebffc49ddbfeb3779bfdda1e4bfd73578bfcd2c5fbfccba17bfb0bb14bfad2d85bf9a2232bf851e63bf779406bf653cc4bf625b31bf4a4801bf1361a9bf11ad0dbf09b205befb92b4bef99761bee9f73abedb42d2becb0aa5bec8c63dbeb3ccfabea58f36be76a2b3be652655be63db57be4f2cdbbe42d1bbbe3c4fb4be390894be326f14be29aebcbe018efebdfad6fbbdcd0c10bdc4d661bdbc8780bdb59ca2bdb4a5cbbd8cffe8bd63b217bd5c6ceabd4f063abd3e2478bd2dda18bd1d9d66bd189bfa
  | 7, 48 => 0xc58fd823c53b428bc532c1fdc5322978c52e1fb3c524134fc50fba8ac4f17c22c4e571b1c4e3b321c4db0f03c4cb891dc4a93b1dc4828b8bc4775350c45d83d5c45b15b3c43bc065c421d5b9c4085248c3d46081c3bd1bebc3b875f4c3b244e4c3aa5cb7c3827a75c3767a44c361f8e1c35cbd48c34583f3c3291744c3101f35c2f3dd45c2c4be0cc2bf3383c2ba46e7c2a705d7c2a56e5cc29ccb98c298bdd1c285d157c2843e95c26e9b1ec264e371c260275fc24e1988c23da4f7c22b236ac2023a04c1f7f2dcc1de320cc1ce592cc1b1df49c171ea6ac16eae9ec160a78dc158b17ac14d8895c1489010c12f7080c124aa0ac11a504dc11499b9c10adb92
  | 7, 49 => 0xcac188fccabe2c2bcaabf5cccaa8f2f0ca8e7a80ca7f4c12ca54dc08ca2b492bca286de4c9f8ee7ac9d34933c9c45eccc9ac6cdec9a2c349c976101fc96fe6b4c928a34fc9285529c90b667ac90933c3c8c9026fc8c8ea72c8c1c799c8b4fbe8c88c5676c88bdcdec8833829c87d6749c87c4895c840f805c8314ce3c825829cc81b12f1c814d004c8144c74c8122111c8084020c7c57366c7b1441dc79e44c6c75da8f3c74a271bc742e426c73f73a1c72a1e6ec7235496c7147b79c708d5a6c707c833c6fe3e7cc6faa50bc6d9a3e1c6ca0f67c686c8f2c673f56fc66f499fc654fc98c64c00a3c60ecdbfc5c629a6c5b84604c5aeb032c5a7e8ddc590c57c
  | 7, 50 => 0xcf249d9aceea398ccee27a34ced83503ceb64581ceae34f8cea355f7ce9d354ace924676ce846d20ce6b659dce5aae32ce4d754fce4ad0efce44a282cdef7705cdd100f8cdc8ba32cdba5a30cdb6c95bcda89e8dcd6d5593cd4aee20cd43454dcd359d45cd18a10acd177afecd0bb4e3cd083060ccf8af74ccf52781cce6e03eccbf29a0ccbc92c1cc930831cc86101fcc7a28d9cc6e980bcc67d89bcc5e9a47cc5a0563cc54468ccc4e89a5cc42fc48cc32a41fcc0866cecc06253ecbf80a39cbf50b6acbf282e6cbde152dcb9fc35fcb9f0c58cb914436cb69ce5ecb675f7fcb619c20cb50d9e6cb4f5e73cb349801cb14d575cb11b533cafebd09cacfaa16
  | 7, 51 => 0xd313bffed30a59ccd2e4209ed2e2b363d2d4b27bd2a899a4d28da698d2829fc5d2824f4dd281ea23d2818fffd271ba71d24ac501d24558f5d240e528d23c8d64d22df939d227a095d22379dcd215ff26d2098388d1ed9201d1e29601d1d6f8bfd1d4b423d1cce4d6d1c7e360d1bac628d1b1b30ed1a7ae52d18ac21ad17fd6a4d1793065d17926fdd16ca0bed13b6713d130e37ad12654edd11415f4d10ff778d10eeb0ed10d190dd0f46623d0eed897d0e47907d0d31777d0b92cb0d0b2fbe9d0a01b0cd07fa50ed06fa9abd06ac56ad062548ed0232a15d00843b7cfffa44ecfed907acfd785f5cf9d6ffdcf8d9593cf6ae6fbcf584eb3cf5420d8cf53a652
  | 7, 52 => 0xd7b7ad4dd7ad4458d7a0e62ad793416cd7806269d75e8d0fd7567f3bd74112a8d72eec8dd71e836ad719f753d71460e3d70123abd6f560b4d6f1bbdfd6e2b88bd6b0802ad687bc3ad66ef9a4d65e32c6d65829b5d6579d0bd631ba0ed61a1439d5fe0fffd5eb2864d5d51448d5cf0959d5b5741cd5b3a5bcd5a576d8d5a17583d57f7a4cd558a97bd5512cccd53d1000d5340983d52da7d2d52c7513d4f0f799d4e7b833d4dfb9a3d4d9d53dd4af0c43d4aee5e5d45b27ced432eed7d420b052d41890d1d40a27d4d40806fed3f88ffed3f580b8d3ef151ad3ee05e4d3c82579d3c51035d3a57e94d39eec29d394c8cad39223e2d36d52f2d35f5289d3280718
  | 7, 53 => 0xdb7b73b7db79602cdb6041fadb5796e8db4ac3addb02e79fdae88803dae3d806dad3c4a1dabcacbbdaa45531da868036da803c01da753f05da6a175ada61dd2cda5c102cda53f26ada50817dda4f6143da077b40da067d68d9fa4268d9f339e1d9e0ee8ed9c6cb2fd9c3afa4d98f9349d984ba31d982c8fbd96eaeead95402cdd94804e8d93d87e6d9137c0cd8f77560d8f349e5d8efac19d8ed43cdd8d69c0bd8d63aa6d8cd963cd8cbd40dd8bf10e2d8b7b395d8b666fdd8a57436d88137bcd83e9696d8316a54d8286997d825c4b2d8114742d80e38fad80bf947d80abb2ad808765ed7f5b952d7e7ef97d7e5e446d7db0a89d7d7b214d7c12904d7bd1fcc
  | 7, 54 => 0xdfa83d6ddfa4a646df99d6a4df73846edf6ad04adf541160df4022ffdf382235df0bc77bdef54073ded39494decab7badeafeb57de8bffb2de8a8201de81e920de786353de5587e5de50ece8de498400de49630fde49087ede41b497de351d26de3480bcde262b8ede165839de11150addff65f2ddb228ecdd89a623dd5c2e0fdd29ad5edd27ac9bdd1a26dadd076004dced4dafdcc5e0e2dcc2d6ebdcbca498dcb6f972dca985b1dc962540dc8e32f7dc79da45dc530cc6dc468c75dc411175dc2af9bedc197d18dc14de50dc0b8b92dc0788b6dc06615adbff3966dbebff0fdbea5838dbb7db00dbb4332bdba5bc52dba270bddba0175fdb94eee6db7c6105
  | 7, 55 => 0xe37cbfd9e3764d97e37129c5e3412cc1e33cf692e32ad7e4e3247725e31ed1ebe3106e12e30df211e302b2e0e2f59de5e2dcb27ae2d32023e2d1c9bae2ba2073e2b7708de2b50a36e2a3a791e28a04cae26d9beee25821fce24bf872e244b55ee243723be23a18e3e221226ae215d365e1fa81cde1f88232e1f74cd8e1e47322e1df1b87e1cb28dee198f737e197c5cbe19503d1e18aa857e179326ce1785573e173acfee16bb0c1e1560784e14d27b3e1469ddee1431b74e1410c7ae12ddecce0fb3eb5e0e4ad7be0d36f7fe0a773f2e0861705e0750ed4e057fc0ce0500651e04d6edde010dfbae002af1fdffb16f0dfec8c63dfbd870fdfb96348dfb60fc2
  | 7, 56 => 0xe75814d2e75621b1e73ba6c9e731742de72c0a9ce72b167be7253829e71abdcee6eba6c8e6e489dbe6d3c175e6c57e21e6b6f618e694d16fe69211a6e680779ce67c845ee64e9498e645392be634e7cde6343ff9e631a32ce6318b73e626c786e625a1b7e5fd94e7e5f37bbee5de7765e5b41e25e5aec729e5ad3492e5a85258e59a4bdce5752c6ce5728106e56fc06ae542f83be52648e8e51e4760e50d18f3e4dcedede4d6fbb7e4c24696e4be9cf9e4b843a0e4aea01ae4a9c7bfe4a63fcce48c4408e4844c2be482d612e47b2b3be46bd641e458c67ce42f31a7e425a3ade41a242ee3e513b5e3b93d05e3b79e65e3af3956e398d376e38f2d78e38d9811
  | 7, 57 => 0xeb406b8feb222eefeb124f7feb0226c4eae6ea5dead8cca8ead54e4eeab44034eaac3b0bea8b3a97ea8706daea6a2fdcea6043fdea5d0618ea5236fdea51b237ea50b532ea41b05aea3d9d77ea3633c6ea159ccce9eb6b25e9dfdbbde9d791d3e9cda674e9c3c2e1e9a59219e9a4ea40e9a04d5ee967877be964c3aee963f38ee95e1494e9430aa7e93d90ece93b0ce9e935373ae9060583e8e13f4fe8d36004e8cf8ba4e8c7fbc5e8adb9a5e8a202a5e881f5cbe8634e53e8538ae5e847af82e8396428e8384e7ee82d86d0e818f90fe807bb1ee7e40de4e7deeac6e7bc1e00e79d5b38e7965932e78ddb80e778fdfae76c92fde7642472e761dc12e75a9efa
  | 7, 58 => 0xef3e65bdef37a9a1ef335fc1ef2e9b0fef26b162ef19bf5feee8ad45eec3a4a3eea663e9eea09446ee985603ee91d2c2ee894606ee500b86ee343295ee33f0d4ee12c54dee0b492fee091011ee04b134edfd30f9edf34286edb632ceedb3dddeedaac90eed90cca1ed8d83bded7b3b92ed53f630ed27dc13ed26731fed148f40ed0525e3ecfead04ecf958ccecf6989eecc68363ecc5cb2aecaefd5dec87d0bfec83f7cfec61014eec5ed828ec4ffe10ec489e51ec38359dec20b13cec0e5b5dec0e5227ec01c0ebec01a134ebe8a748eba9e596eb9304d6eb8c4128eb84c763eb72283ceb706397eb6bdc33eb676dd0eb5c844eeb538ed2eb4ba032eb4b89a9
  | 7, 59 => 0xf378519af3733036f36d6c95f36d449cf346e419f32a4c71f303c3f4f2fcb59ff2df2f8ef2d2b8d4f2ccc65bf2c6f385f2abe031f28ea5a7f280ddebf24e026ef241a4f8f22dc195f21bf636f21939acf205c88bf1fc65ebf1d10e6ff1ce1097f195bf85f187f824f1784439f164bb2af15a13e5f156304df153a027f1411580f1249f18f11de759f1195156f1153c05f0f73096f0ef3257f0e80b01f0e4d49bf0ddb18af0da0cf3f0d81ed1f0d31038f0c49457f0b8a51af0a4ef4bf0923f3af08f38a7f0857a5ff07c2966f047ce9cf0296f4df025679cf019cc81f0197ddbf015890beff20803efdd8b4eefa783c3efa703a7ef8388d6ef6517d6ef4c051d
  | 7, 60 => 0xf7153a95f708134df6fb34a4f6f4507cf6f0fbb0f6e510b7f6e37eaff6c5c63ff6b5bc52f69beb92f68e4a3df67ab570f660409df65e2a99f654bea4f65218f3f6519ce5f642186cf638d750f61649e1f60f6f16f60e6587f60c94a5f5ece40cf5ea2a77f5e05daef5dd3d9ff5c420aef5956cdaf57ec026f57b5f99f563e839f55b511cf54a0a26f5373f08f517e2e5f50dc04cf4fa9005f4fa1d32f4ee35ecf4e6b36bf4d0f0ecf4bf338df4b893baf4b2c32cf4abfe94f4a423e9f4a1f9dcf49f418ef49e69cff49876baf49509bef48e01d5f47dafc5f4782ca3f469dc77f46969daf4589332f45333b1f42435d0f4081177f3ea8deaf3e6b4a2f3a1f4fe
  | 7, 61 => 0xfb7bd62efb62f4eefb5cedf7fb3e6e67fb2be108fb1b61d4fafec3affafd96fafad792e2fad3ffe0facd902cfa5d4e62fa554296fa546e3bfa25ad8bfa24d06bf9f779d9f9f4960ff9cd2037f9ca1920f9b38880f983372af98072dbf97a29b6f9554771f9552142f9208f7cf91f3fb8f91c22e6f90dde8cf9091736f9072933f8f50a85f8df4c75f8d7630ff8b07366f8963dd8f8806e93f874971ff85feedbf85b0967f8561392f84f7ee7f84408b9f82e5cddf82ca004f82530ccf81aa65df81a945cf81733abf8037aa5f7fb14a0f7e10fe2f7d3daa6f7c1bbc5f7a84e94f7949bb9f78bf69ff788e2e1f7717167f7568747f75095bbf7428814f721c153
  | 7, 62 => 0xfffc633cffe6a257ffe565dbffc4e429ffb3f673ff9ff7b5ff86098aff6b706aff635442ff4da10aff4a5af6ff46578cff3d1588ff366950ff1875cdff123350fef2921bfee73185feddf582fedd3cb7fed07470fea4321afe846103fe82066dfe559d87fe24198cfdf3875ffdeaed64fde87715fde41d6bfdd8b0defdb3f8dffdb34b4efd9d02e8fd8bbf97fd6ada13fd3ce5b2fd3013c1fd1304b1fcbec070fcbe9363fc8aea43fc7614e9fc71364efc615586fc2978a8fc1493defbfba3a5fbfa800afbe92245fbe1b6edfbdaf3cdfbce720afba57992fba0428cfb9c1d90fb8de854fb898e25fb88fb78
  | 8, 0 => 0x161ad833159b56a6155b070714f312d4147be17a147387c8144456111439cce4141f8fdd140ddc32131d3b5412fd05a512d88d1712c7ac7e12b5374512a036a6128177ed126ac74e11c9fc5911afac1a117fcfcb116093e1111d5c611101c9f510eee49c10dfc44d10af5719101b3e7b0f52f7e70f1c517e0ed133ec0ecd7e060e62c7b30e532e160de1f81f0d359d660d2e3d660cc838990c9500f20b8daa5b0b8bbf6b0b203b970aeb16150ae68dfb0a9f6c030a4a1809093db680092808eb0907828d08719fb807f0d02407e641970790ca2a06d33f740626d89105a02dba0451cc9a0346c6ec0327c5450193adbd0132a60a011dc737009cec3f002f4827
  | 8, 1 => 0x240356ad23fc0e4423bebf212358f6eb226d9e5f2238b79e220a9a9b2205790021f40ce021da3c2021a9023c214b27412136416c20bd10b42085ba6f202503f91feab86f1fbe639e1f505e561eb180c41e21c84f1dbf2e791da3c2791da0f8bb1d43fbd41d0c61251c91f0b51c8d2d2f1c7f660e1c1160c61c02e4e51b54b30e1b36540e1ae554351ad3e37a1ac1d9641a52295d1a51558f1a4426601a3039c41a01f53119edd2a919e4b47719b15e6819959b0d19728323196926bf194eea6e1917953718b98c20186b8f5c180f157b18097fbf1804d3f11803566017c2485d1773f9151742223f174164871703b38d16c885cc169ad4dc167ebc1d167506e1
  | 8, 2 => 0x3c05e1c63b9517d93b8c25f93aa5adab3a97ffb83a4a87f9392a1219387f886f3860df7e385db809380b1a5e37fc88ca37a1d1e4375c328c36aa1577368f6cac36209e1535e8537e33e83ed833c0c90033ac494933833edf33740dd13354954532db8bcc32c96d1e3265f79931b30d7c3116eaad30a6803d3092a0e2307f0a6530797d6f3069bd2d300d39e92ee5f83b2dbb214e2d2b64b72cf45da32c9d909e2c33b3742b7a0cc62b5379482b384c952a9cb8fe2a5066c52a339e2929ac83962990644b292c0d9728ca1025280d857f27d93e0027c93ad127a4a97827928aca26c74c062639e61125e008592563fe19250869ae24f1d90e24ba3ed6244d7067
  | 8, 3 => 0x4ca3de694c8d80f44c50a0f34be20cd84bba97004b8b4c2a4b550f714b0d46544a93910d4a258bc54a1cb69d4a0c99e049e5240849dfd61949c137dd4937a4af490e14d747aec13b479295b9477294e64749554c470ecdb246e757da46d9577146ce9687465f78f845c57163458b61604541e84844aae8624488eff644333198440fed9243fdcee443ee7c4343cb072843a4cbbe438a0115436b49e5434d7441424b4c7341cd32dd41a234a6414c6349412582f040f62fdf409e34a4400015073fd89f2f3fd242ec3fc0243e3f9ad3953f643da43f521ef63f1911403e22f7d83e0da1cd3e0800243da3a9703da141243d9f9c853d0bb5b13ce7d84a3c79d302
  | 8, 4 => 0x5dfdbd4f5db7a25f5c6c86d75c0fa18f5bf8a09c5bcd8fcd5b8a9b545b1760205ab5abb15a5fb9955a4482815a24f22f59bf3e1359428c4e58bcfd2358871ddb56cff38d56a65876567ab1f4567057c4564fc878564cc3ef563d6c9d563a36375619d07f560409b255e7a0d655b00d5b555e780a5514da2a54bb11625400b90d53e9ff7853e3298153d9433553ad13b6533d435d532569085310cae852c6dafb526f455b52377d0751f0701b51529dc45123e0195111b38450d632f750ba5f8b50a840dd506e3a1a505960925046c4425036a9804fed6a864f85907a4f4e6d214f1c75a54ef5be6c4ed13bb34d8180284d476b1d4d2e4be94cfebf194cae6cf6
  | 8, 5 => 0x70e422b070821968706ffaba705b213270519bba700149d46fef2b266f321f156f1f7e7a6ef5db166ebd78496e3ca8b56d42739e6d16df326ce0bd3b6cd46e566c8cdfa26bee9c076be3cd786b5b14ca6b3d020a6af4746f6a866f276a75398c6a314b076a20792e69da45856999900369904ec96986998d690b8184690b0d3968f8c50e6874221a67a3692b679e3ab86716b473664b1a336640f86d655be55d64ede01564d6e24c64bb1a68644d152063ff7f4763e033f763ce023662a89ff7621b7fc5620d6f8d619f6a45611f665760c081b760bf4dc96091d258604bbc7e603fd01260364b426001d5a75f6ce3e65eec2d245e6214035e4f53365e4e7aea
  | 8, 6 => 0x85a3bc0f85823cea8547b55084d0ab2d841693fa84135e958402ce3784013fe783b31a7d838f9fac836a9b7e8319913682fc963682f7f5b38260f229824ebd7681d2870381477311813745fe8130b34b8129707a8128f3f38124f5e780d29a39805efbd87fbb0c1d7f82a65d7ed5e67c7e2a903d7dcefbd27db0481d7c40e7c27c1b05047bdc910e7b84bff87ac3e1087ac297f57ab727867a7938dc7a5bb7ea7a5ac6337a51c304795af53878d7caf178ba6f2e78a93579779b444e76cf8eee7663a7c676518918764401fc75b7bbb0751d0c7d749f06a7749a204b745985b3742c1b037414985b740279ad73793d247278be20724ff73c71801e44712a2db9
  | 8, 7 => 0x97b3be8397941ecf977c745d96f519d9967edfc8960bbbd995f9626495cb9afe95b97c5095a70165959b5dd2958aec4595546bd09542aab194ea215094acc952948431fc9452b81d94213f909406f9df93080b4c9301e1e192e1305c92a93537928a05769244de8392427637923c767591ffdd0791869cbe91505196913e368f909701198f9730f68f95124e8f87e3d58f6f46a38f66a91b8ef8c9ee8ed4acb68ea1b5b78e5c135a8dbf9f568d4f66ca8cb80d3c8c90870c8c27a7848b9a7c8c8b659dc48b1d15ca8ac1d3288a3f96dd89785c7f8911bc2488f2ca4188a3b6dc8899f1fd87a84624877f470c87263362868acfaf867440dc85cf5b4385b3ccb1
  | 8, 8 => 0xaa7319c3aa2f3f5da99d0106a96bd003a92e1f67a91c00b9a906a98fa8fdcabba8fc3611a8f48ae1a8dc75baa888922ba7697e48a7420870a70cc526a6ea9da8a6bea662a64e8b36a648124ca643b4c5a61c3eeda5c5513da57263d1a558841ea549f6c7a52b97c7a4c92733a4a77657a451de4ea3dc3944a3d3d878a3bebdf8a26835d3a185d949a12b7e51a0bdc985a08ce91fa07a6a93a05927dda039bc459f9b20929f36c9de9ee8568d9df24a1a9dd97e959d717a869cf9c3bc9c31e4e49c0a3ca09c08a19f9bed4a379ba44aeb9b4c7f429b237b579a80d3c499f9d8c3999e3acc99661cd898e639c898a7fe43989ed4679839f57d97de4ccf97b7adba
  | 8, 9 => 0xbfeb7902bfd6d0e9bfb0bb14bfa320febf942fc8be769f18be2c3e52bdb79b24bd541193bd4e9e51bc64b401bc41653bbb67486ebb553d6fbab4727aba7a062eba53eca2ba2b822db9fc0058b9c192a0b99fd817b940c30cb93140c9b9046fc8b8db3bf4b806c79fb7f96484b7794bf6b750509fb6e02c80b5611d4db536f93db51da5ecb41a71fab3ef6d88b3c7f7b0b399a266b35ff266b275c1e6b25ec8e9b1f1f8aeb19f34c8b1838f47b158ad0fb116ee2fb0316723aff87daeafe37ca7af7aafbbaf359018af1d0a4eae6ff2a8ae5dd3faadf473f8ada97aa9ad48081dacab5189ac584a90aba98afbab8e1314ab858806ab7128a0ab2b8525aaea7c7e
  | 8, 10 => 0xd3f99519d3f12e28d3ba0645d358ca24d2b37aa2d277431ed23eabb7d175aa0ed118e234d0c3bd27d0ab1f49cff609b7cee4c42bceca0d03ceb7c1d8ce904c00cdef810bcdc8ba32cd9702facd79adfbcd52d7cdcccd458fcb884e68cb5da1a9cb41d630cacb121ccab0ad57ca965058ca94fea2ca93785dca8c625dca5896e9ca1e5d15c98e47ffc972257ac88323f1c87c4895c7b1441dc7abb727c76b3ee8c753aa54c74aa3c2c6dc9e7ac6457565c613a061c5ca4838c5af49adc58557c3c5825014c5742e9cc52d073fc4cca2acc492f2f4c3e57ed0c3827a75c33bcbb0c3101f35c242cba7c18ac36bc182a07dc0edcc81c09467eac08ae272c088584a
  | 8, 11 => 0xe68136c5e5856fa9e5563db7e4ee680be45de151e4386609e3cc9162e3412cc1e337d007e286305de2182b15e1f09bdde1edd638e1df1b87e1c02f6ee0b0bd65e07b3ab3e042b81de03fa7b4dffd34dddfcb65f5dfb8f64bdf5c7d15df0b1436deae0fc1de9c7c68de7c5035ddf5fcc6ddce86eeddb2f137ddae2572dd44ebefdcf66048dc851221dc5b1b28dbff73e2dbe0235adb4ac3addae1e332da70651bda5e734eda1ba67fda025fd3d9e2caf7d99ad6ebd992242bd963f390d916e5cfd7cf11d9d7c3a15ed7c1c93cd7a6873cd7a32b09d753c3f4d71460e3d6d37c15d6a4388cd676da41d6494dafd6363344d544585fd4b4a79ed45050ead428db12
  | 8, 12 => 0xf8437cc5f8350b36f7fa7a3ef7e5a0b6f7af6be0f7a272fef78cfa2ef779aaaaf71c65bbf6a010b9f5b49804f4ed8e48f4c886ecf4b6683ef4643038f3caa704f36e4cfcf303e5cdf303c3f4f29bf981f28c5bebf2894adcf26d989ff24622c7f2084b3af1de1c4af1af9c79f198da04f071128befb5a3deeee8ad45eee28738eeb98278ee9b0dd6edacebaced71f1d3ed6973f8ed36436aed070007ed03ec8bece124ddeccf062fecc677f9ec9f0221ec58a0dbebe13684ebc5bbfbeb5bd121eb5881baeb500845eb1c83beeac36ef1eaac3b0beaa4dc92ea36d74ae9f6ba3be9a376e3e95ac8b5e8f3ed30e8a9e5dbe778fdfae7125d9fe6c3db03e6a45857
  | 8, 13 => 0xff89d50dff652815ff33d146fed07470feceb7ccfe87aae0fe5a0e72fe09dc14fdf7bd66fddc089cfd1304b1fc4e4806fc453af5fbd97b37fbcfa734fbadfa39fba0a51cfb8cf931fb25dc2ffabb6945f9f4960ff9d0f0ddf8efc2ed
  | 9, 0 => 0xfe971ab2f92dd199e5f2c308d43a869fc68acfd0c02871de9437159c8ff96af68f8b65ae77cbd18269904ec944efaef63d084ce7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1926400c6020000016434804008c90003180800000181220100000000042060000104038804000000000004000000000a103ec9800b1828020000000000017b24202c42a00f650c0590d401ec9900b192803d931016315007b28202c82a00f10c9500854010000000000008000000000000fb24002c40a008000000000007000002a9004060032494104c07b28402c84a00f608105880401ec8800b0828020016414018c040000128209018000000000006eca000b20280200000000000080000000000000000000040100
  | 1 => 0x10a20e000000040041c0000000208828000201812301000000001c20e0000006028804002c82c86980800000010c106001b22000460200000060388040040a2a401808010c0590d301001920101c6020020416200c040000000000048000000012103003008a98a6020006915100c0400000800710080188454c530100000001002060050544434c04000000007081800411000a301000000000c20c0063515200c0400ca21a01180800000000000100000000000160000144324804008680c071808000020480201
  | 2 => 0x3128600c602000000041041c000000001083800d53500a3010031080a00602000000012441800c6a0207180800004500a20100202a020a6020042514324c04000001c09100801814350c301000828688060200414c9410c0400a428086980800993500630100004030146020000000038418000d12a20180800000000e10c0000c050246020032402018c04006c92803180800c95008530100082200246020046484008c04000000009083801951000a30100102a010a602004550d100c0400ca21a031808000000085106
  | 3 => 0xb2400806020000140314818006ca1007180801845050d30100300868146020060508200c04004c88007180800000500e20100310868046020032544434c040000000268830009525002301003004280c602000009410480400c420209180800c932012301002326080c6020026416434c0400c021a091808010005901301000344a988602000000a04880400a4288869808018d41504301000000021820e0000000410418004a900201808008521002301000040301c6020026454048c04000019240100800000000610c
  | 4 => 0x34a221a6020036402038c0400c022a6498080000324842010030a649906020043548404c0400c01aa42980800000080620100182600146020000100038804008a992401808000000006107003088681460200068d5100c040000000010830011925041301003108681c6020000000314418000d29286180800d942006301001b28a014602000000010440c0060980091808000a0381230100000420244020043148434c0400a2a8886980801884340630100000a010a402000000000003000c221a091808000000006103
  | 5 => 0x232629886020043406028c04000d22a40180800840588530100192010246020046440008c040000000030848010942006301001b242804602000004004880400c2a1a0318080000050062010010264900602004340a038c040086a1803180801054100e301001b24a8806020043406048c04008c900051808010d4300a30100000000000140041544434c0400000000108600000000c010600212840046020063505038c0400c010a071808000603812301000aa2a0046020000000030418008681c09180801854350c301
  | 6 => 0x3108a9806020026440048c04004299242180801193040a301001b24080c6020052544434c04004c98809180800d95210d301000348a98860200650c9018c0400000000508600115400c0301001880b18a6020045508200c04008c98209180800d92040e301000000020020c0020480018c040000000090830011532484301003088681c6020060145324c04008aa1a40180801804548530100192010146020063501400c04006a9922018080195420c830100000200144020043144434c0400a0a908698080000254c0206
  | 7 => 0x344001c602000080e048c04008c992031808001a5010d301003108080460200324c8008c04004090007180801455210d301001b28a0046020063509038c0400c421a09180800d94200a301003288081460200464d4018c04008099280180801894350c30100034a421a6020051140434c04008202c829808008450085301002326a8806020010016104c040064a90869808000000081107000000b192402000000204880400000a805100800d92048030100000a221a4020006940214c0400000a8091008001a0500e301
  | 8 => 0x320b21a6020062141434c04000301407180800c0058c130100232628146020060085028c0400c021a03180800c90180e3010021264a106020060149434c0400c028a869808010d0281230100310a2a1a6020046484038c04006c8040518080109521053010000020880402000080a038c040080a00031808011952101301003008681c60200464c5048c0400c010a0918080184454c9301001326a014602006110d008c0400c4202031808010c5010d30100232a2192602002550d100c04006c80409180801944340a301
  | 9 => 0x3126a8806020036500300c040000000070848014d5210130100210a010a6020040500038c0400a0a8086980800d9420c83010022a841906020036481048c04000028a861008004132440301001aaa010a6020043402018c040086a8042980801950080a301001326a004602000000012441c0084a9080980800852100e30100308a099260200000c4048804006a9a84298080115450023010022a648806020043402038c0400000a80710080184454c130100232400046020041504028c040086a18011808018845441301
  | 10 => 0x1aa6a004602006550c028c04004c88001180800411000e3010032a620146020042508038c0400000a801100801843548130100102400246020000080048804006298809180800150500a301001000b10260200464c9048c04004c98801180800d925002301003028680460200464c1300c0400c6a2a2018080085510c93010022a8a0146020000000028424000d29080980800004300a201001320b202602006250c008c0400a4a9086980801152048030100202a021260200624c1028c0400caa104018080195400c0301
  | 11 => 0x1b2a420260200264d4048c04008c98a0118080085210123010021a010246020032406028c04008c90805180800814348030100312629886020036440028c04006481407180800c9018123010030a6480c6020046540214c040060a8062980801455010d30100004050246020063509420c04000d22a42180800d91001230100192070246020046440038c04006c90a071808019421402301000320b10a60200464c4028c04006ca1001180800c9521013010018a620146020046540424c0400c4a1a05180800c95010d301
  | 12 => 0x2326200460200314c4008c0400c498a05180801845250d30100232648046020046480038c04008ca888698080195200403010012a648806020036485048c04008c99264180800c85110d30100292a021a602000000000842400c422a60980800d945006301003026480460200624c1300c0400c420207180800d9214843010010a869086020040500028c0400c6a2a42180800551500a3010030264990602004550d210c040060980031808010d0080a3010020a82004602003550d100c04008402c84980800c8058c9301
  | 13 => 0x640244020000100018804000021001100800004200a20100000a021240200000c90188040000182051008000041406201000008a9904020000000100404000002c809008000052101201000006499040200000d54108040000202801008000030002201000008680c40200000140288040000280869008000045484201000000101c4020000095100804000010a421008000041504201000004a00c4020000141430804000028a84100800003540a2010000042004402003240a048c04008c880051808009950085301
  | 14 => 0x8499240200001153108040000202051008000020406201000006082440200000d4018804000002c2090080000304c020100000860044020000149430804000022807100800003200a201000008400c4020000105038804000012a6210080000454c5201000004081c4020000000018404000022a4010080000050122010000084a10402000010104880400000140710080000520c5201000008699040200000d5420804000021a86100800005210d201000008681c40200000d404880400000aa80100800000080a201
  | 15 => 0x4a98040200000c9410804000021064100800005050d201000004201c402000014031480400002120510080000450022010000042014402000014131080400001aa20100800003540220100000868044020000109038804000022a429008000031406201000000021820200000400088040000128011008000035002201000000018820200000c53108040000212091008000045481201000004000c4020000000400404000018a071008000020040201000008a8144020000115300804000022a201008000015402201
  | 16 => 0x4001440200000c5028804000010a05100800003240a201000000b20a4020000080038804000019207100800002500e201000008a99240200000810288040000282841008000035441201000004080440200001483048040000290829008000031412201000004282440200000004104040000190031008000020412201000006480440200000c0018804000010a0110080000434c1201000002080440200000162048040000200051008000032485201000000b10040200000550288040000128091008000042406201
  | 17 => 0x608044020000114018804000010a84100800003250820100000868804020000141324804000028a86900800004341220100000a498a4020000095008804000021a62900800000540a20100000828144020000000200404000021a40900800000000210100000a4a1a402000010d3248040000208011008000032441201000000001c2020000016424804000028a6410080000324122010000082824402000010d4048040000000208808000041501201000000010820200000c40088040000200601008000050484201
  | 18 => 0x80004402000014d424804000028a64900800000001210100000a019240200000852048040000182031008000042402201000000b18240200000c00288040000208051008000035484201000004280c40200000c1038804000018009100800004200e20100000a020a4020000085038804000021a829008000040402201000002081c40200001150088040000202031008000032002201000008600c40200000d5214804000002c42900800004040e201000002a98040200000d4028804000008203100800004340a201
  | 19 => 0x64a004020000000214404000022a2090080000524c12010000064880402000010d2108040000192629008000043441201000006490240200000d5204804000012a20900800004350920100000809924020000109414804000019260900800001548020100000a09904020000041028804000029a809008000010412201000004aa0840200001094048040000210401008000041402201000008a982402000010d2008040000188051008000035500201000004000440200000c500880400001aa401008000050504201
  | 20 => 0x32040400000006088080000000c010100000002102020000000434404000000040880800000010910100000002022020000000324404000018a6090080000000c5101000008690a402000014d414804000020a6490080000450c9201000000020a202000009540080400000000508080000058c5201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x50050081302c12008000381101005000100140f0380d0300b0280902007004060140400c0200001
  | 5, 1 => 0x301402c000380205c160300004c150380b
  | 6, 0 => 0x940c0901808c1b03c020081908821058200380e06c0207c1e03c160741c0080f06c1a030190600e
  | 6, 1 => 0xd4010c434038020cc020c8310c00200802058240bc2e0b82d0b00f0ac2a060290a0270980e06401
  | 6, 2 => 0x80b0640e118450a44406443108411000e0fc190f8020083d0f03b090230080e0e8390e0190dc36
  | 6, 3 => 0x13c021380f1343f0084c0c04003819058180641912c0c0604a090490644811c010a402058160040c
  | 6, 4 => 0x3829158300643b06c3d154240c0540581b14c29008520380e00802038160080e0a4020642914450
  | 6, 5 => 0x641c030610c018178020f40c1805f05831178161745c16c5a164161040c160011380e0041615c02
  | 6, 6 => 0x8160586d0a46c0f46b038160ac301a869058680380119c160645d03866194640043f18c620900f
  | 6, 7 => 0xc0300ec190040f1dc760c03a0080e1d47403c73008721c47005823030191bc6e058020580f03c1b
  | 6, 8 => 0x20881200191fc161f8190640f0ec5e1f47c0900f1ec0206c240a43603c300ac2306c191e8191e478
  | 6, 9 => 0x22c8a030890088821c010c0162185d0580e19c180388508c160c423210020382320c0206c6713802
  | 6, 10 => 0xc471008700083024c010580e03892038010ac1c114912408f1b40c0f88e03c8d05801038021748c
  | 6, 11 => 0x21045250880c497114020583f0040e03c4e258020c016100950044b09c020f8662501b03c2b00894
  | 6, 12 => 0x28402030020045e28082058240089f1c018058182789d138162700126c1905830038672689906498
  | 6, 13 => 0x2cab2a867058192a48b224631b8a8058020040f29c880f44e298a50c04e29030038190a4a328801
  | 6, 14 => 0x8ab03cb3058020a4302c8b1060012c0292bc162b8940043f2b41908c190a49103c18114022b002
  | 6, 15 => 0x641c00802008bb058162e8b90080e0583603c022e031008b72d84e064300044b2d47303018004b4
  | 6, 16 => 0x25416058020383002c5d200233040e114c02fc162f8bd0600f0a40e2a04e058bc0640e0600e00819
  | 6, 17 => 0x6c020642900819004cb0580c3283a030c93200e31c1b3180f02cc5310020583f008230c0c3208c2
  | 6, 18 => 0x8cd10c4d000823200190ac020080233c16058bd038190382933830058cd01416038cc2601600401
  | 6, 19 => 0x8160580f008da0380e064911042b09c02364d835c3c0081935840354012880f058d434c02114d2
  | 6, 20 => 0x640e03c192340208c4f03838100193742b0ecdc100020ac5d0a40b19c160c0db19c1b0581800816
  | 6, 21 => 0x3c02390e3388e10081606401380020c0020381600824070321383b030df0a4163540206c2b090de
  | 6, 22 => 0x3b80e0f8300c42305804064ed060ec250eb10038200ea008e93a00139c1b17819058b1060e6064e5
  | 6, 23 => 0xfc1606cab2e4f608cf53d00400402008180605d058180e8f33c8d90c09803cf109402090f03bc19
  | 6, 24 => 0x30021781b060de19c3006c180043b060190ecfb3e8f90082403c013e05d0900e008290903d3dc02
  | 6, 25 => 0x65014003e0c0483fc0e0c0190c019064160580f0a4fe038a2058fd0ec240101606c0e0a4fc05827
  | 6, 26 => 0x590b2210a4240e058194203041c020080233d060385d4141f008452100f410a2064ce40d020380f
  | 6, 27 => 0x5841440160601624402008292910f0080f43802008000583f174160a40143404228020f00143024
  | 6, 28 => 0x601645d16064400380206c0f008910651503d140ec16039130643017512090022440244402038cd
  | 6, 29 => 0x1741601016008fe09d1e22c161b80e474912081b0381c13d1c0080e2011b468160f8161a51905918
  | 6, 30 => 0x87e004230fcfa4952448c16060160300f0e00f039220600c038310052100402480300a47e47c0e
  | 6, 31 => 0x1200b0383b008810112e138164b40e06c914b12b0080f0f00206c3a005094a83b4a528059270ed26
  | 6, 32 => 0x2e0910081b4d030008184cd320c4820380e0ed31218023b5300580e0381b058014bc1603c1906001
  | 6, 33 => 0x4e42b058e20053824d370100c0a402064191140e38c940c00206c8f0f500009364d40e0042b06002
  | 6, 34 => 0xc02921001008021000202c015001b4fd3e4f4610093c03c0e058194ec18064184e88a2089806402
  | 6, 35 => 0x8c022a402518180f466514024344e05881510451154305818008020082906c3f008300c1420ad41
  | 6, 36 => 0x2b0290600a52c162ac34008020087e00819058160080200901529383340f201495214703c0203019
  | 6, 37 => 0x541110ac3e008180382717c3603c0c0385d0383b53c0f0394e0c402064670c00e5340f0394c06039
  | 6, 38 => 0x59575588206c0f03c510d00e3003d06155551530594a0640203c0c548a20640f091510f80152c01
  | 6, 39 => 0xac7e0ad5e138020580f574160c00c00841058ea0fc16130020088e0e15c038020c55b5695903958
  | 6, 40 => 0x2e00b33c04064a85a1675996559163060315880f06ccf0c4cf06c9803d0803c91059610056057c02
  | 6, 41 => 0xc02b3356f03d6e2441b5b45d208185b01b0646d1756b0656a0582403c0e058190096919c0e03824
  | 6, 42 => 0x3c8055c0e35c025cc0f03c45554165c87719c020657103c5d038240080e009700380f0640f06c18
  | 6, 43 => 0x3f80f33c190381812c82008020900f09c02005760087b5d429570022d80203c4e5d00e008160082b
  | 6, 44 => 0x80403016038164140f07c3106c0e008235e42b174020100106578464020c094138160d97708c30
  | 6, 45 => 0x5fc160097e5bd7d058290a43f5f00f2916c058e306c02004160600203c02008005ec0f0597a0083d
  | 6, 46 => 0xfc1b3001b009845658308c166080e3bc190083b3b8180596d0fc3f605800589505863334160044e
  | 6, 47 => 0xfc2b06d87100300601911419114020042430002200162603b0598600819009850391d3d49906424
  | 6, 48 => 0xd80f00816180185f00203c16400820592e00801004180fc5d0ac5e008fc0583f0098908cab15588
  | 6, 49 => 0x581b0090b0082400829004190acb65c8190740e0901c0f5060398a0083d06002009040fc3b1e03f
  | 6, 50 => 0xb00f0080e0380c0a58f0584e638163d4020580106c162082403d8d0582b6303f064182442b0398b
  | 6, 51 => 0x4141f0c40203c1b2502300991464c20080e640012746c0598003c1b008800700e0c02f008020a404
  | 6, 52 => 0x2ac3f0041b4842906c04008190583f0a43e0a5940091f64c0e008cb0ac30064026440f0581864819
  | 6, 53 => 0x80e0c019064010a429038cd008022500f0080f0381b004180088a03831058190e8246544e11ca4
  | 6, 54 => 0x3824001856603e03c0217cd50082965c02010284741806c0e008941740209196058b1058006480e
  | 6, 55 => 0x600b064240040c57d9b0643d1140f6680f00891058020ec18008242503103819059990640f038cd
  | 6, 56 => 0x40f3340e688020c1a111da0290270ac296040209c3067c30064196799d06c0103c801fd9c03c19
  | 6, 57 => 0x2c44e064020ac800089d
  | 7, 0 => 0x40e6b4166b0400388e00802039a90c00e6adaa039a96a40c039a80a40269da619c290a5a5691a3
  | 7, 1 => 0x64196d80e0804503c0c065b56d1b36c80f031b10300c0300f6c1af0380f2d0160580f011ae03002
  | 7, 2 => 0x39c0039bf039aa0306103dbe065bd335a92880f0640e031bc6a5bb6e85506c16039b96e0196dc0e
  | 7, 3 => 0x38dc471818059c47140e710e6005c4010162605570c240300e065c220c30039c1700020a40c33402
  | 7, 4 => 0x3891064040c00e6a0047203b1a80c208806b4827143001016058cd05816058240042471c0e03c0f
  | 7, 5 => 0x6c0c741b1031cd38db406416739cf739cd01083059b76c43670c0e6d1cc6cc0e33dcb031ca03dc9
  | 7, 6 => 0x300405829745d2038162502708c0e2883003c020300e0580f744187240e20827008587100c72cb4
  | 7, 7 => 0x6c0c725ad155d60080e2080c1a81806402009d50381c6bc246b4cd008160080c7501674c0403824
  | 7, 8 => 0x33daf33c02030197683a0100c76418090312380e0380c0081b011b1760272440e011c052002059d7
  | 7, 9 => 0x3c31011e1780020385d009df0c5ab718e30f804009de0640e010362d8160383b0380c7740e771db
  | 7, 10 => 0x700f794380380e15455790190381678c277880c2a0450600e0643f11419564040300e011b828820
  | 7, 11 => 0x26087030916c5d87a083059c20300f2500c79c167241e7980c061bf039c503c0e0e81c0301903830
  | 7, 12 => 0x3c0c20ce37adde0f416031eb010020900e6a5ea009ab06c0c0e0167a40c038e6038e60101633548
  | 7, 13 => 0x6cc0e43da40100f7bc2473491065ee0584530de306c202600e3980c25002115ed6e5ec714300ac20
  | 7, 14 => 0x3980c0080f03c0e0c40e0e8197cc180e8a80381672404009c3209f203c3b7c40403c047c0190c416
  | 7, 15 => 0x7e0167001b06df769c042601a0300e038040380c7b5e97d82700416030917d42b20deb039ab011f4
  | 7, 16 => 0x72c230300e7a9cb72dc9031fb060197e80c03c040582b038240380f03c1b09016335f90380c2440e
  | 7, 17 => 0x3a00031ff6b0451740e0100e2500c065ca03dcd6b1fe059fd0d8160040e76c16139fc0d85d0080e
  | 7, 18 => 0x811c0008027a8020381903dc703a03010020100e7d40f70c0c702020900e06c020081803e01175af
  | 7, 19 => 0x81c20065cb00830818272d0e70900e0384e0920503c0e0d802011e57e4290c1de03c45059ce031cb
  | 7, 20 => 0x383b008450300e0640f155d224423009ac0a5f88320b828910900f0644e0ea090100e0381900a08
  | 7, 21 => 0x6bc0e7840f83c3b0380e4940e039e10ec24011dd05801064246c48200a0e1001603804834026c466
  | 7, 22 => 0x250cd06db00380c0100c06c31012115580f0300e071d803c240580e0a40f8400f0381603804090e6
  | 7, 23 => 0x735a90fe15009e11540c0301803e140100413802010190643b0300e058010c1cb0380c84e12009f0
  | 7, 24 => 0x3816865d60900e19cb66f40e0ece303031861c985c5d0fda40b402858190300c06c30010046e00e
  | 7, 25 => 0x300e070296d404701ea0640c0a40f43dc400a1d1761c1e10f1385d114910621b869f50a40e6b40c
  | 7, 26 => 0x77c580c49805a0d0900c038041562000a1f0c03f0583a008160a4020121e208191a80203c0c0380e
  | 7, 27 => 0xfc190a5ea43c836e8160a5c40300e2080403c02888196b0040700c88525838166a41b0081803019
  | 7, 28 => 0x75a0c059e70103f0d820058e68980c6ea25890022280e0380c00824065c40081819824065de88c0f
  | 7, 29 => 0x8ac67808042a01906c028062a008028a5ad6c4310583b0580e012287140e815b6260167fc0489cc3
  | 7, 30 => 0x9c40e0e61740403c190300e0381c038306b86a8b0047000c865d1010040e80e00816009f10080e
  | 7, 31 => 0x1740e0644003a3006c3800a2f0040f0322e7a0197100e038020c4e606404061b4840246cc0e0c22d
  | 7, 32 => 0x58230fc0f039b10100e0380e030558c80f005fa0c42906402058180580203a31090160640e398e7
  | 7, 33 => 0x8dc19064010380e6a8780c045010166ea360fcb6870cf7b63527234030a80121c8cc0e0090f7cdc1
  | 7, 34 => 0x7000e038040300f7d82915404062110e80c0f8720600e038197d6380a5a9031d1008363842481424
  | 7, 35 => 0x8e8020380e0580c1aa000300e03c160582400a390a5de058cf0080e1385e0640c1600c010167a804
  | 7, 36 => 0x3d5976029010021140e1780e008247240e03a3d6923c030406b00e830190381907238038298ec0e
  | 7, 37 => 0x80402039de0123f03804031de031c4038180303b139aa0381600802761aa7145e0384e0c2278f9b7
  | 7, 38 => 0x90c040580e0124213a4138dea0380e0385d058020380c0100269c206d1c200896179bd1aa406d1a9
  | 7, 39 => 0x33c16069cd031ea0ea4000494070190380c385af0100e038b46c6440c40c710190fc028d0247bc78
  | 7, 40 => 0x8400e06233851cb009ff0380e0101903820038040100c09e430900406c027780e010e60100485845
  | 7, 41 => 0x6d1b36d1b300404058e10100c1a8026adf80580409c0403a19031ad0c4295644e059ad0381943c36
  | 7, 42 => 0x909ab0380203004924e6008020581b0300e6a64503002734186d03b92247919df0c0167ae450580e
  | 7, 43 => 0x6c0c9283a03802030040642439c0c8280e799ad7d419010168d00c03dc4909d70380403004250b4
  | 7, 44 => 0x80238c45764186d1b306c55565b60323e0d8cf92c551740103c02701cb011f40ec0403c04395da
  | 7, 45 => 0x300f065ac7840e0fe1a0300e0661b03e02030246ea1e0fc01209d38e24d0100e0124c7bc1910004
  | 7, 46 => 0x11c40380f0324f05824011f533483788040100c9380c06e170c43603c0e39c940380e0580e7a419
  | 7, 47 => 0x4964721c940325085c3603c0e6ac0c030166ac1903dc0058040380e26004154040384e8340c6b819
  | 7, 48 => 0xa4160380272404179bf6b040725c9071cd05a4d0380c07094058169041c058020580e9440e7386a
  | 7, 49 => 0x9e548e0190380294d0f7c80c0380e0ec0e03de703a40038230d9f9011e1949a80ee3f761e00040e
  | 7, 50 => 0x261b47240c7300e7909806c986f2550a5ab20dac0301c84080008161742b064cf0380f0584003016
  | 7, 51 => 0x65f789c1903c020c10f03836064290c4020082b761cb289af03c19011ae0384e011d30081603024
  | 7, 52 => 0x38040300e335350903a0381903a580380c038230e8310ea57066120900c95816065a32080f2080e
  | 7, 53 => 0x6d40480240968020900c334300302043c5d0a65905a4b251b60641b03dcb101d4030020900e03e59
  | 7, 54 => 0x8661e03818058400fe046d9bf0100f0642403a5c0925b0080c70c0218404008028f80c0643005819
  | 7, 55 => 0x976367843d0581603c0c09024009b37340e0380e0b40f8f9cd0102b0780e69c0c009c7059d603c3a
  | 7, 56 => 0x38c01011fa00a28039e109c02038910fe5f8ccb603a58060020380e03e5e03c0e7f1a90660119c24
  | 7, 57 => 0x5819734241000e06429091a4064040c00c038240c03e038190664124467101c4558247ec2403055
  | 7, 58 => 0x3dd40080c6b80e6c40c08c820380f6e9ad0644e0385d23a4c03802011af6b40e030307d41801024
  | 7, 59 => 0x941a70312a9800c0902703c0c031c40fc302080c0106a0a43020c040080c730b478019394040100e
  | 7, 60 => 0x87c40860027240203c248700f7540e0580e43c1606c0e2080e058c32440405a2f0640e09019744e5
  | 7, 61 => 0x2080e8280e00818174160640103e61174668a1ab1e0190601b03c0f03c1884c0e038167b80e86036
  | 7, 62 => 0xc00e9880e05802030190100e030020900403c190100e03c0205a0e824181c816924400380f1a9ce
  | 7, 63 => 0x6c304a819692536aa6405818009d30083105a6300816058186cc29260040edc503c160e05d93c02
  | 7, 64 => 0x1995688c1906ccd2080203c020302903804710a86a80c03c166b4e57780f009c8064022080271665
  | 7, 65 => 0x59ad0903f0c4041740e0c25f0ac04030240080e8a8047b80e0c0380081603c0e071e1031d877001
  | 7, 66 => 0x6d03f758046b65b008190388e039d6860e67580e201c00386101239261ec008cd0389103024011ed
  | 7, 67 => 0x9c0f03c020100c1a8160381803e660e0b4714189940e058190640e039b40381b058160fdb1039e1
  | 7, 68 => 0x43c190580f0082b7580f334166b4020080f009cd0080e011e308827009ce009a90f81991c1906416
  | 7, 69 => 0x72c8e038270120b060048a66819ccf99c0f06401039fd69c780600c6b404030190583a1540403836
  | 7, 70 => 0x38020080f0642472858009e0058167380206c1c334a8008190b416009b66d0296ce5f0d85505802
  | 7, 71 => 0x19c160640e064040380e19e0e745cc7a8246a00f0903f7bdd17440c0900e9a4180080c0106778c45
  | 7, 72 => 0x380c004360a4303841619c1c03804334201380e03c04030279a819038550301943c0c065ac031de
  | 7, 73 => 0x38040300e7443e00818070240309103c0c0300f010e30100c20ccd03cb400816039c98a0296ac16
  | 7, 74 => 0x58297740e7840e399f36ac160308218402059ab5200e0300e06c247e0947d05d09c91058249ac82
  | 7, 75 => 0x700e9b00e038020640e6aa5572416038910380f7b220011aa33daa1600e1380c039a50ec24011bb
  | 7, 76 => 0x300e09c0e03df584dd80a43a038987cc0c030200c40272416011c003883031ad0100109dde0d845
  | 7, 77 => 0x3898864047781b9a1aa83c040c00e9380f059e103c0c038316d24b6cc0f87019558161541678c18
  | 7, 78 => 0x6a01c03804039c0030e6011df860242500e03ce60640e05a670380e9b40233498245f582c45335ad
  | 7, 79 => 0xe80c0666e1a86a0300c010198540f06404711cd0303b010781545d0c001030240383a0c40e2500e
  | 7, 80 => 0x380e9040e03802116180909803de073c0e009db039d66b0020fdd517419090301a8010ec1a0100c
  | 7, 81 => 0x138020a61d032289bc3f09c0e0641643ce36e80c05824039c47a63687e53031c90640e9843f03c5d
  | 7, 82 => 0x5816701cd0e00203dc00081903db378a50008196b2171a9f5031ad03c0c98a0e0c1f50583d01016
  | 7, 83 => 0xc0040add803c0e038459c40e0381903c169c0662440c7241b0581803e4a0300205819070160e830
  | 7, 84 => 0x325d0381606c3b0f80103c04030a80ac5e009b98ba6c0d9ac03e720600e039dc05a4f1380c0120a
  | 7, 85 => 0xc4e3008027cc3176a58012280380e7d094038041743603c0406440005ab8e00f7e5ad6ac02011d6
  | 7, 86 => 0x261a991c0c0e818038160d8940385d0589406430038828a80e03cb66d0166ce460385583416061d3
  | 7, 87 => 0x59b37b40403c0e0381a005ad0084e08002154042443b21c02799c96ac16008040109103e2d9080e
  | 7, 88 => 0x300e261c526029139b020c240626e7086a0640470016934830385568e237980e004027600c01202
  | 7, 89 => 0xc00e0126b7cc0c065b30061c030190380e8a802070167340e03a510e2409200f0640c0785500a02
  | 7, 90 => 0x900162600c9886706da82440c69c296a002710020381920c020380e039c30080c0380e819a6008c3
  | 7, 91 => 0x10168040f0fc190700e0100e7dc820080203daa030040900f07094059df039d605a3e0300e0103a
  | 7, 92 => 0x10240080403c0c0c00f762606c43e071b6758189d2590127243c0206673009c99a01b768049a40c
  | 7, 93 => 0x100e038020100c6bc310321b0041b07a321740e13a2384656064169d5c50100c038316a00200a6c
  | 7, 94 => 0x301603c8003804738160fa48209ad85c196f0b49bdc4030040fc0e2440e008029d9d60380c03818
  | 7, 95 => 0x6add10108775402009f4065b46cc0e0e80e941b60e1aa06402008049e00f398409480e9de4a0c40e
  | 7, 96 => 0x380e090020040f0667903c2b98c240380e039ab03a0b0080e6c64d6ac0e0a416039e60c1ee03816
  | 7, 97 => 0x31ec3980e0382403e7601018030e31004506ce315651090240380c6b42406c0c0081906c1600804
  | 7, 98 => 0x5200e260180301b8380406c3f0e2327441674e500380413a750580c964720300f9e9b46cc24011cd
  | 7, 99 => 0x33dab0c40f0fe2878483038029f055038290100495c0e070e30ec0e038028884e03898011aa9ec24
  | 7, 100 => 0xa0333c3b0302903dc903c16030160380e03dde2d82982c191383007001005ea7427d0c08275a49
  | 7, 101 => 0x640e0d81906c0e6a80e0300c8d804008160380e9100c0fc190100c734180a5d838c040302086002
  | 7, 102 => 0x91b40d8021a830010e60e81e20dcb7701c13a340ac1906c248882983416058550901903a7e06416
  | 7, 103 => 0x327099c3b714046b84e031d8786010324a038580300e0040e03dde7567f008987264703c0c03804
  | 7, 104 => 0x948450c00e0080e0381b0324974604058827c1f513824398c306df50623205804398182603a1a882
  | 7, 105 => 0x580e0086a715f4101a4008190080c0fc0c01016010020380f8e8160382da000e1a80e0f40e99c24
  | 7, 106 => 0x326c70067008290d83a72c0e734240640e030190f80ca0680138160580c06c0f7d4027240c0100e
  | 7, 107 => 0x4160adfb0100c0080c05830012283341901091784190300c060160301983c0c011a7138190f436
  | 7, 108 => 0xa401004048d83e0083b7580c03a59a09aa038016b01c031c0038197c80e008020380f7003e6ac19
  | 7, 109 => 0x17431832840080e252519300f06482004820580e0f804031b249683011cd038246a01675c190303b
  | 7, 110 => 0x784830c4167ac020380f030192d2760900f9b80f0380e05a8528882038048b41906424030240d816
  | 7, 111 => 0x64046f8040580406c167aa000ac042580211404731f22621c03c040ad0f784300580e030196ae1d
  | 7, 112 => 0x38168d2031a8200083b1740411445080940821803845038160380c039de0300e031de0584582e64
  | 7, 113 => 0x101d09580e0381c0300c03e449f5a80080f74440031ba03c0e0640f0647806424038160900e0100c
  | 7, 114 => 0xa180c398191749881e18398020580c4a9de03c0e0080f20c1671004175ea859eb00a230300e0643f
  | 7, 115 => 0x6add003804010020ee0f0300f0300c0081b0c64a7180106016065be101e003a0009004239a903820
  | 7, 116 => 0x582473c302443b43c3b824020395917431070040381996dad6e827804166f00c0041698c0e0300c
  | 7, 117 => 0x7800e9383a0640e039bd26016064042500100894155aa1168205a49011d1811e41a8e6059a80c024
  | 7, 118 => 0x661a03e46760e30100e71036059c0701ce7300420a65039e57b404a1c0c7d5d60c1f56ac1b76840
  | 7, 119 => 0x8e2580580c8c80e0380c039cb0386a9180e174026e2540a4020100e0323f009f42503f7180e06dc0
  | 7, 120 => 0x7581900819038e30600c06c0c0380e039f42500f0a4190fc026c40e0d8046b9ac7d43a771ac03004
  | 7, 121 => 0x85def1a8cd0643b20e882601b2580e9540e38c0405a537346a058020ec240382d20c0f065c0039ed
  | 7, 122 => 0x3c3a0c6236b0911a80e9d80e0300f155e70085d004167242b060230d80c8f40203c167c0040640f
  | 7, 123 => 0x9000e38dcc0580c004046a00e0380f038e32440e43dd17441b81c400c00c4a81b0a40e0305e05816
  | 7, 124 => 0x250040fc0e058826f9ee039db7100e065b482d35030040301903e6a008191980403c0e01200091f3
  | 7, 125 => 0xe208160580c08096064040640f3981c744820e80406402399ce8640203c0f74a89
  | 8, 0 => 0x3a8173a2b03004a040e8380f0380ca328b7bc16a2c19a040e7ae2b03804a040e0640c0128a0300e
  | 8, 1 => 0x300e9f8029700c738028965c031ce01002a3a3200a888c20e0100e9fa8ca2e259f80c0128d0668a
  | 8, 2 => 0x322ba400ea225c03804a3c0e092300100e8c004a3a5c0328e8c8046d82405a2588e8d032328ac0c
  | 8, 3 => 0xa3deb0100c6da5c0380e7380e79819a4281a280e6d9eb7ae8c0640c88e8f83a9103816a0681a0402
  | 8, 4 => 0xa0e8c8ca90a068d03a2b0080488c048c28e8c27e798166d8040668a8c1efa380ea480403a258ae81
  | 8, 5 => 0x10240380e03804a2a8ea0c0e0380ea400c8940473a0e0328a7380488e910580fa468f0640e03a0e
  | 8, 6 => 0x8c1ef0328ba325ca3c0ca480e0127e8ae81a400c8ae307bc0c8c1ef0100ea49ce039cea4a238ae2b
  | 8, 7 => 0x3a307380ca38048ae5ca46910380e8968d03a5ca327e011b60080e73a5c03a810300e8ae5c73804
  | 8, 8 => 0x300ea422b03a8ba05b60100c03281a380c030020100e03a23031eb8c2258c00fa440e0328801281
  | 8, 9 => 0x580e79a8fa2c04a2e8d0900e0580c012909700c03a8f8c8047ac0e0100e03824012239fa5c0900c
  | 8, 10 => 0x8c00e059ce9fa8d09288a22258c2307ac0f011ce03e8da340fa040403c0f0328b03019092320300c
  | 8, 11 => 0x7380203c0c032307bdb601024066929722b0125c0665c0300ea0db66da5c0300283a880900c03281
  | 8, 12 => 0x80e05a30a440c0380c0927ea3de60900ca28048c1ef039eb0669279a0e798160322ba040c9700c
  | 8, 13 => 0x300403a8103a30031ef8adeba0e5ca0c0e03a92008040100e03a2ba45e60327ea280c0100e9720e
  | 8, 14 => 0xa280ea380c6da8c03a9103deb895cea0692a2e2b7ae8173804039ce7adce03e83a30240380e03281
  | 8, 15 => 0xa4004a380c0380e03e307be2503288a300e8c2237980e88e92010048adcea2c0e73a8d8ac0c01232
  | 8, 16 => 0xa3db683804a440c0128ba40160080f0125c011e609223a200e8c1b6a3c0e030049f804a340ea3692
  | 8, 17 => 0x91cea22320080c8c2328c1ef05a7e032920380c0928d0380c8ac0489688008047980e0100c9700c
  | 8, 18 => 0x580e03291a0c0e03a8aa2c0e972810900c03824031b683a307bc0e8c80ca48040100e8ac0e79a83
  | 8, 19 => 0x1002011cea062b9f80400816a3c0c03e888c0040080ea0c0e039cea45ef79a8da2a83a2004a400e
  | 8, 20 => 0xa2a81972250100ea0c0c6da0e8380c9f824039cea3802a2e81032320325c0128c9728e6d80e03004
  | 8, 21 => 0xa200c00a3001290032810300ea368888e8a03a888c00c0380f739eb8380ca341903a8b031e6a2a8e
  | 8, 22 => 0xa402409281970048ae8c09019a300c8c9b6a0c04a0c24a0691a32810328f8ae5ca2e2ba3deb039b6
  | 8, 23 => 0xa300f012250900e0380479a8ea39ce0900e032250662503232a328e03dcea300e09002799ce059ce
  | 8, 24 => 0x300e8ca8f8ac240328f8c1ef03a830900c88def01223a4a5c03290a422ba48040100f03a23a3a23
  | 8, 25 => 0x8ac020380e73a9103a0ea28040100f8c1ef059eb012920380ea2816039cea0e2ba3c0e9700e03a90
  | 8, 26 => 0x2918c80e7380c03004058048380e9700f0100f038240080ca280e0127e
  | 9, 0 => 0x24090240902409024090240902409024
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_57 roots_57 5 s ws hint
  | 1 => checkCutEntry dom_59 roots_59 9 s ws hint
  | 2 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 3 => checkCutEntry dom_61 roots_61 7 s ws hint
  | 4 => checkCutEntry dom_23 roots_23 5 s ws hint
  | 5 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 6 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 7 => checkCutEntry dom_47 roots_47 7 s ws hint
  | 8 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 9 => checkCutEntry dom_43 roots_43 6 s ws hint
  | 10 => checkCutEntry dom_51 roots_51 5 s ws hint
  | 11 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 12 => checkCutEntry dom_27 roots_27 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 88 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 88 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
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
private theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1277 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 1264 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1277 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 z6_256) (range_split z6_272 (range_split z6_288 z6_304))))) (range_split (range_split (range_split (range_split z6_320 z6_336) (range_split z6_352 (range_split z6_368 z6_384))) (range_split (range_split z6_400 z6_416) (range_split z6_432 (range_split z6_448 z6_464)))) (range_split (range_split (range_split z6_480 z6_496) (range_split z6_512 (range_split z6_528 z6_544))) (range_split (range_split z6_560 z6_576) (range_split z6_592 (range_split z6_608 z6_624)))))) (range_split (range_split (range_split (range_split (range_split z6_640 z6_656) (range_split z6_672 (range_split z6_688 z6_704))) (range_split (range_split z6_720 z6_736) (range_split z6_752 (range_split z6_768 z6_784)))) (range_split (range_split (range_split z6_800 z6_816) (range_split z6_832 (range_split z6_848 z6_864))) (range_split (range_split z6_880 z6_896) (range_split z6_912 (range_split z6_928 z6_944))))) (range_split (range_split (range_split (range_split z6_960 z6_976) (range_split z6_992 (range_split z6_1008 z6_1024))) (range_split (range_split z6_1040 z6_1056) (range_split z6_1072 (range_split z6_1088 z6_1104)))) (range_split (range_split (range_split z6_1120 z6_1136) (range_split z6_1152 (range_split z6_1168 z6_1184))) (range_split (range_split z6_1200 z6_1216) (range_split z6_1232 (range_split z6_1248 z6_1264)))))))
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
private theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2000 : ∀ i, 2000 ≤ i → i < 2016 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2016 : ∀ i, 2016 ≤ i → i < 2032 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2032 : ∀ i, 2032 ≤ i → i < 2048 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2048 : ∀ i, 2048 ≤ i → i < 2064 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2048 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2064 : ∀ i, 2064 ≤ i → i < 2080 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2064 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2080 : ∀ i, 2080 ≤ i → i < 2096 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2080 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2096 : ∀ i, 2096 ≤ i → i < 2112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2096 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2112 : ∀ i, 2112 ≤ i → i < 2128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2128 : ∀ i, 2128 ≤ i → i < 2144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2144 : ∀ i, 2144 ≤ i → i < 2160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2160 : ∀ i, 2160 ≤ i → i < 2176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2176 : ∀ i, 2176 ≤ i → i < 2192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2192 : ∀ i, 2192 ≤ i → i < 2208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2208 : ∀ i, 2208 ≤ i → i < 2224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2224 : ∀ i, 2224 ≤ i → i < 2240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2240 : ∀ i, 2240 ≤ i → i < 2246 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 2240 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2246 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 (range_split z7_384 z7_400)))) (range_split (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464)) (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544)))))) (range_split (range_split (range_split (range_split (range_split z7_560 z7_576) (range_split z7_592 z7_608)) (range_split (range_split z7_624 z7_640) (range_split z7_656 z7_672))) (range_split (range_split (range_split z7_688 z7_704) (range_split z7_720 z7_736)) (range_split (range_split z7_752 z7_768) (range_split z7_784 (range_split z7_800 z7_816))))) (range_split (range_split (range_split (range_split z7_832 z7_848) (range_split z7_864 z7_880)) (range_split (range_split z7_896 z7_912) (range_split z7_928 (range_split z7_944 z7_960)))) (range_split (range_split (range_split z7_976 z7_992) (range_split z7_1008 z7_1024)) (range_split (range_split z7_1040 z7_1056) (range_split z7_1072 (range_split z7_1088 z7_1104))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1120 z7_1136) (range_split z7_1152 z7_1168)) (range_split (range_split z7_1184 z7_1200) (range_split z7_1216 z7_1232))) (range_split (range_split (range_split z7_1248 z7_1264) (range_split z7_1280 z7_1296)) (range_split (range_split z7_1312 z7_1328) (range_split z7_1344 (range_split z7_1360 z7_1376))))) (range_split (range_split (range_split (range_split z7_1392 z7_1408) (range_split z7_1424 z7_1440)) (range_split (range_split z7_1456 z7_1472) (range_split z7_1488 (range_split z7_1504 z7_1520)))) (range_split (range_split (range_split z7_1536 z7_1552) (range_split z7_1568 z7_1584)) (range_split (range_split z7_1600 z7_1616) (range_split z7_1632 (range_split z7_1648 z7_1664)))))) (range_split (range_split (range_split (range_split (range_split z7_1680 z7_1696) (range_split z7_1712 z7_1728)) (range_split (range_split z7_1744 z7_1760) (range_split z7_1776 (range_split z7_1792 z7_1808)))) (range_split (range_split (range_split z7_1824 z7_1840) (range_split z7_1856 z7_1872)) (range_split (range_split z7_1888 z7_1904) (range_split z7_1920 (range_split z7_1936 z7_1952))))) (range_split (range_split (range_split (range_split z7_1968 z7_1984) (range_split z7_2000 z7_2016)) (range_split (range_split z7_2032 z7_2048) (range_split z7_2064 (range_split z7_2080 z7_2096)))) (range_split (range_split (range_split z7_2112 z7_2128) (range_split z7_2144 z7_2160)) (range_split (range_split z7_2176 z7_2192) (range_split z7_2208 (range_split z7_2224 z7_2240))))))))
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
private theorem z8_320 : ∀ i, 320 ≤ i → i < 336 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 352 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_352 : ∀ i, 352 ≤ i → i < 368 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_368 : ∀ i, 368 ≤ i → i < 384 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_384 : ∀ i, 384 ≤ i → i < 400 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_400 : ∀ i, 400 ≤ i → i < 416 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_416 : ∀ i, 416 ≤ i → i < 432 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_432 : ∀ i, 432 ≤ i → i < 448 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_448 : ∀ i, 448 ≤ i → i < 464 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_464 : ∀ i, 464 ≤ i → i < 480 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_480 : ∀ i, 480 ≤ i → i < 496 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_496 : ∀ i, 496 ≤ i → i < 512 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_512 : ∀ i, 512 ≤ i → i < 528 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_528 : ∀ i, 528 ≤ i → i < 544 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_544 : ∀ i, 544 ≤ i → i < 551 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 544 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 551 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 (range_split z8_240 z8_256))))) (range_split (range_split (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320)) (range_split (range_split z8_336 z8_352) (range_split z8_368 (range_split z8_384 z8_400)))) (range_split (range_split (range_split z8_416 z8_432) (range_split z8_448 z8_464)) (range_split (range_split z8_480 z8_496) (range_split z8_512 (range_split z8_528 z8_544))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 31 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 15 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 31 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (8608350825342042112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [8, 3]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 5]⟩, ⟨.or, [12, 9]⟩, ⟨.and, [0, 1]⟩, ⟨.not, [14]⟩, ⟨.and, [13, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129220__k11_aux

theorem PEqualNP.Outside.V_meta_129220__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608350825342042112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608350825342042112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129220__k11_aux.upper, PEqualNP.Outside.V_meta_129220__k11_aux.lower⟩
