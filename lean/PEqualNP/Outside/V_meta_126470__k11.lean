import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126470__k11_aux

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

def dom_21 : Nat := 0x330033
def goal_21 : Nat := 0x5f5fa0a05f5fa0a05f5fa0a05f5fa0a05f5fa0a05f5fa0a05f5fa0a05f5fa0a0
def roots_21 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xff5fa0a0ff5fa0a0ff5fa0a0ff5fa0a0ff5fa0a0ff5fa0a0ff5fa0a0ff5fa0a0
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0x3333c0c0ffff00003333c0c0ffff00003333c0c0ffff00003333c0c0ffff0000
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xf0fff000ffff0000f0fff000ffff0000f0fff000ffff0000f0fff000ffff0000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x1313e0e05f5fa0a01313e0e05f5fa0a01313e0e05f5fa0a01313e0e05f5fa0a0
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xf05ff0a0ff5fa0a0f05ff0a0ff5fa0a0f05ff0a0ff5fa0a0f05ff0a0ff5fa0a0
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xf033f0c0ffff0000f033f0c0ffff0000f033f0c0ffff0000f033f0c0ffff0000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xf013f0e0ff5fa0a0f013f0e0ff5fa0a0f013f0e0ff5fa0a0f013f0e0ff5fa0a0
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_21
def pairsG : List (Nat × Nat) := [(0, 16), (1, 5), (1, 17), (4, 5), (4, 20), (21, 5), (21, 17), (21, 20)]
def r1sG : List Nat := [0, 1, 1, 4, 4, 21, 21, 21]
def r2sG : List Nat := [16, 5, 17, 5, 20, 5, 17, 20]
def mpG : Nat := 0xff
def pool6G : List Nat := [23180291870736]
def xsM : List Nat := roots_21.map (· &&& dom_21)
def goalM : Nat := goal_21 &&& dom_21
def NN : Nat → Nat
  | 2 => 3
  | 3 => 5
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x808b6b606b511457507b2cdb
  | 3, 0 => 0xda66e057c52c894e808b6b602bb78a3811d50d73
  | 4, 0 => 0xda66e057
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x220022c000c11001180008000033cc000130013
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0xb268882
  | 3, 0, 0 => 0x6e3b9182c8d666c3
  | 4, 0, 0 => 0x6e3
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 22 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe6f819e01fe01f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6eba912a2ad5d5
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 8 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 8 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_21 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_21 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_21 == dom_21) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_21 goalM u ys) : RunD dom_21 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_21 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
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
  scr dom_21 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_21 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_21 roots_21 goal_21 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_21 goal_21 := by
    have h0 : isConstB dom_21 goal_21 = false := by decide +kernel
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

end S_21

theorem low_21 : Lower dom_21 roots_21 goal_21 5 := S_21.noCircuit

theorem low_29 : Lower dom_29 roots_29 goal_29 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x33003300, 21, 29)] (by decide +kernel) (by decide +kernel) low_21

namespace S_54
def pairsG : List (Nat × Nat) := [(0, 16), (2, 18), (4, 20), (6, 22), (6, 38), (50, 18), (54, 22), (32, 48), (34, 38), (36, 38), (36, 52), (54, 38), (50, 48), (54, 52)]
def r1sG : List Nat := [0, 2, 4, 6, 6, 50, 54, 32, 34, 36, 36, 54, 50, 54]
def r2sG : List Nat := [16, 18, 20, 22, 38, 18, 22, 48, 38, 38, 52, 38, 48, 52]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [59606463156240]
def xsM : List Nat := roots_54.map (· &&& dom_54)
def goalM : Nat := goal_54 &&& dom_54
def NN : Nat → Nat
  | 2 => 1
  | 3 => 8
  | 4 => 8
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xaff022d6
  | 3, 0 => 0xed820b8cd47b9742cc263fc6a89b59eb96eec9b15dedd72852b47db60a31d992
  | 4, 0 => 0xfd778312f5222b96d19745bb86e9c2f87bb069865dedd72830dc39480ee9ea8c
  | 5, 0 => 0x86e9c2f8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x22002200aa00ab40014001400142800280000000044004400000000aa00aa0000000110010001100102a8000002a800044004000000000
  | 0, 1 => 0x22002200220022000000005500558000800000000154014001540140280028002800280005500000055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x14b3a143149364831673164315433123
  | 4, 0, 0 => 0x3a1d431d9436d84316d4315d4016433164416dc4
  | 5, 0, 0 => 0x316d4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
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
  | 0, 0 => 0x1a7ee5cb903960ff83878e183860
  | 0, 1 => 0xe5e801fa103e7c468c79f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd3bef5cbc40b10fe40b7ad3bcb10
  | 0, 1 => 0x2de806f2c43fff428cb10
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 14 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 14 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 14 then wireAt i else 0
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

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_54 == dom_54) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_54 goalM u ys) : RunD dom_54 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_54 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 8 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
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

namespace S_60
def pairsG : List (Nat × Nat) := [(0, 16), (4, 20), (8, 24), (12, 28), (12, 44), (56, 24), (32, 48), (36, 44), (36, 52), (40, 44), (56, 48), (56, 60)]
def r1sG : List Nat := [0, 4, 8, 12, 12, 56, 32, 36, 36, 40, 56, 56]
def r2sG : List Nat := [16, 20, 24, 28, 44, 24, 48, 44, 52, 44, 48, 60]
def mpG : Nat := 0xfff
def pool6G : List Nat := [61814109900816]
def xsM : List Nat := roots_60.map (· &&& dom_60)
def goalM : Nat := goal_60 &&& dom_60
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb62537f2
  | 4, 0 => 0x729331ec
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x11111111000000008800880088008804444000044440002200220000000001010101010101010
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8984
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 61 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe0e3cc20e2019a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfd0abcd6fa90b9a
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_60 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_60 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_60 == dom_60) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_60 goalM u ys) : RunD dom_60 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_60 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_60 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_60 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_60 roots_60 goal_60 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_60 goal_60 := by
    have h0 : isConstB dom_60 goal_60 = false := by decide +kernel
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

end S_60

theorem low_60 : Lower dom_60 roots_60 goal_60 5 := S_60.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(0, 16), (1, 5), (1, 17), (2, 18), (3, 7), (3, 19), (4, 5), (4, 20), (21, 5), (6, 7), (6, 22), (6, 38), (23, 7), (21, 17), (50, 18), (23, 19), (51, 19), (21, 20), (23, 22), (54, 22), (32, 48), (33, 37), (33, 49), (34, 38), (35, 39), (36, 37), (36, 38), (36, 52), (53, 37), (54, 38), (55, 39), (50, 48), (51, 49), (53, 49), (53, 52), (54, 52)]
def r1sG : List Nat := [0, 1, 1, 2, 3, 3, 4, 4, 21, 6, 6, 6, 23, 21, 50, 23, 51, 21, 23, 54, 32, 33, 33, 34, 35, 36, 36, 36, 53, 54, 55, 50, 51, 53, 53, 54]
def r2sG : List Nat := [16, 5, 17, 18, 7, 19, 5, 20, 5, 7, 22, 38, 7, 17, 18, 19, 19, 20, 22, 22, 48, 37, 49, 38, 39, 37, 38, 52, 37, 38, 39, 48, 49, 49, 52, 52]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [60710286528528]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 4
  | 5 => 10
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf9b6b0d5e26ead0464e46874189083d4
  | 5, 0 => 0xef3b6342bfb70f65a0dd3c66899538957c469fea7c2c6c456b233b57616d54f317cb1ca50c0af405
  | 6, 0 => 0xfebc5b5abef1a8369661eed3236d2b7b2352f7d61249c6e80893e084
  | 7, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000fff000000ff0000f000f000f000f0af00af00af00afff00f000ff00f0f0000000f00000cc00cc00000000aa00aa00aa00aa
  | 0, 1 => 0xff00ff00000000cc00cc00cc00cc0000ff000000ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x10784614746514432104
  | 5, 0, 0 => 0x651075a32905a90785a69475061074051084651085652105365105a65945
  | 6, 0, 0 => 0x65104a365906a6590760a690750a59085a659086a652906
  | 7, 0, 0 => 0xa65905
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 28
  | 7 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x181f1403fff00ff100e7e0ebfc07d1f7f13fffe0fffc0e700eb1009e189400075167b136
  | 0, 1 => 0xffff940009e18dde3800ff00eff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x38051e02df885fe4adc7fae1fd23d371f37ffffffffffc080e048006580080035361b376
  | 0, 1 => 0xffff008000658dde38077a01b52
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 36 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 36 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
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
  | 4 => 12
  | 5 => 28
  | 6 => 19
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfebc5b5afac0742efaa64089ee86e78ee40be7cad2c53fb4d2ab0c0fc5f72e2bc5dcfa864060f46f1ff4374c1fda03a7
  | 5, 0 => 0xfa14fe08ef0fd540e7878000c8582b79b6423f83a5e2e6eba269f2bc95ad731f93e7046c93ccd0c78f1cbef18f028b4c8a0f6f677d362f9e7b894f9779ebcb4579d197a06d1db9bc6d03861767ae5bde5ccb8dd259158492553afb24538e1b1d486ce99b46c0099440e79bb3111a234f
  | 6, 0 => 0xfc6186b5fab4a6aeef93752cede69525d8f9f269ba2e0454a5e2e6eba3f876e6963660d167d0cec244608fe23ed527902932dee32659db28165cbfdc11927a610ed4e76f0322b61c003c1023
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x10021440400061010002840400c0101000000030006201c002880614c020100018400000a100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x310254343210
  | 5, 0 => 0x66a55a5910105568787656666655
  | 6, 0 => 0xaaaa55aaa55a5555a5a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_21 roots_21 5 s ws hint
  | 1 => checkCutEntry dom_54 roots_54 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 7 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 0 = true)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 8 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 8 := S_55.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(0, 16), (1, 5), (1, 17), (4, 5), (4, 20), (21, 5), (8, 24), (9, 13), (9, 25), (12, 13), (12, 28), (12, 44), (21, 17), (21, 20), (21, 29), (56, 24), (57, 25), (32, 48), (33, 37), (33, 49), (36, 37), (36, 44), (36, 52), (53, 37), (40, 44), (41, 45), (56, 48), (53, 49), (57, 49), (53, 52), (53, 61), (56, 60), (57, 61)]
def r1sG : List Nat := [0, 1, 1, 4, 4, 21, 8, 9, 9, 12, 12, 12, 21, 21, 21, 56, 57, 32, 33, 33, 36, 36, 36, 53, 40, 41, 56, 53, 57, 53, 53, 56, 57]
def r2sG : List Nat := [16, 5, 17, 5, 20, 5, 24, 13, 25, 13, 28, 44, 17, 20, 29, 24, 25, 48, 37, 49, 37, 44, 52, 37, 44, 45, 48, 49, 49, 52, 61, 60, 61]
def mpG : Nat := 0x1ffffffff
def pool6G : List Nat := [58502639783952]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 16
  | 5 => 162
  | 6 => 201
  | 7 => 23
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf7a2b905e98767a4d301c76dc678a686c151aae8c0d9adb9bf332f918b3773c36df679695b1806fb3daa88bb363cd5942c0e82662bfa6c362b826f07208eb275
  | 5, 0 => 0x4e61a3284e101cfd49cb2fda498c4e7b484be1bd47ddb5b6477d02e945d684c145816c3d44afdd2a43a3fdeb426b12b74228ddd941ca2d2141aa547b3fb6bc293f7de1bf3bd4d7b53b35c29d3aa9af3e3a78a8ef396f392d38a1b82a389820033759eaba3635b3ce3513348230f13b0130c5db7e2eaa78e82e4bc8302d75a4bc2b755ee6288919a6279d668725a9ce3524469cbc23678f5e2312171622db7bff20a9b4a01d47768d1a4cf683147a7c801435a1ab13910c48123c07f611eba91d1175b3f60e59f5190d64d7280d3817c80b6b2db80a105bd409844875083c7b0507ddca4d076b4eac064b4e44064ac4e103762add02bd698b0180eac0003b8c98
  | 5, 1 => 0xcd37041acd167fabcc9a126ccba47410ca9ba123c4369389c2cce36ec240d00fc09a51e7bfab2cc0bfa9b076bdb61824b832bab1b76e9528b68c3c89b5254638b2b1d796b2867704b225c437b1799ea2af589e78af14b6a9acd19f27ab7def33a7267bc1a6694127a4dc2004a4353d8fa048092f9fc9821d9d3508ff9d115e1f99533a368c30b75c8a3d1f0a896a89b386462e9782bd0fd67f81ee867e4549697dab303e7d1db9a07c0995e176a6b995752d4e937517cdda74b91d22718022f1709091936f439555654f866163b4cb7f61c1332d60746da45d9b48db598dd23b5971662d576d064b5758fe5555f190995507004654a84f8e530d56d652aea61e
  | 5, 2 => 0xffaad520fdc24390fa86b4bbf90c0a31f87ff6d2f72d1440f71871dff6d978aaf68c5e80f4e5e058f499ce99f15e3fc4f10d4d06ef45a989eec8a4dfee69f427ed65d124ec30d88be7084fcade9107b9de4a2ef1dd65a284dc4bbda8dc421de3db720a32d56c6246d3af844cd254eeccd1bc72e2d10cb2d1d0ae0219d000edf0cfc23d03ce5a6fc8
  | 6, 0 => 0x5e540abd5b9ff6d7595dcf5f5842d63c546d31604dab238b4c65983e4c06e7864b29f2c94abf1a164a9ddf6a499f19ae494068f64637378e449839e4444174144405c44743bf601d43bc545e438ca30643008fa742e5c3df429af5ec41b065994149bbcb413f45b740bda86c3fb6bc293bfb07063b0295e3390efd9138481177383c175337bbfe1834d6177a34871b09335d151e332976b2327c7d0432624a783159427d2ed2432c2c9b71eb2af4f3c325a9ce35256e45e72329fa6321bc99d521232dd11c751f171b53de3b195f74301886e889163e719b121598db101b59110f85a7b30d14f46208f8b39005304ddc04c36f2001fcf0900182928b00006513
  | 6, 1 => 0xabd57362a9550c6ba6e0c42ea6821376a66dc3a1a5e25b97a53a4606a5176a28a4dc2004a34919459ed5c8239ad404d698c15e149816f00697d0469897443339957dc1d393f13410938a298193871545928b072690b5a53b8e9d0f008b84ec7a8b7f2d768b14505d8a3d1f0a89de6e5281d6f8c07f346c797dffc10e7d1812c87d0dd7437c198fe07bdf91897ad1c2707aa3c0637a809ad77a3913617a1ea62279bff56a78da1caf788d0285787827fa76e6845d744bcd4e704f405f70235e056f6675296ed843656e66862c6e0a7dd26cb46a0c6b3e973e6b153e3d6921a5eb68bba3c76877815a66c80b7566096fec64c593d561c1332d5f3e9b105ee01e1c
  | 6, 2 => 0xf66afed4f64c7153f62dadc8f4e5e058f4a6a8c5f3ab496ff34c98b7f2f4b397f2500e80f24fe464f22bfdbbf21735f1f204cb47f0f73589f09884d1ebdda1e5e7ad1545e72101e6e7146636e702f0b4e68852d7e5b56f84e5537acfe5295c25e4c76770e3c1d732e335c3d3e2484714e1c2782ee054aec2dff51e1cdf94332ede4e9ff4db720a32d857ce59d7f91da1d6b15031d614e71ed5fe33e3d5cb093bd46e68f6d3d4dffdd210ff83cd133ccaccee59c2cb6cbea2c72d62cfc6f4cbfec50133acbdb61824bd4d74f1b80761e7b79a6cebb70e598cb67a6c83b61bbbcbb4e69fc1b447dafcb061d295af7648c1aeea3562ae1a988cad8e852dac092051
  | 6, 3 => 0xff343c92ff18b6cdfe6b3c8cfd3c3506fc3f9204f908b37af71871dff6b9c127f68c5e80
  | 7, 0 => 0xe3c1d732e335c3d3e054aec2dda09adccc9e836fc50133acc2be4c71b9bca21da323d1d6938a2981788d0285782e51cd76e6845d6921a5eb6888f6dc672a002a66c80b75653667d8390efd9136487f0130ead9672f8f29321944d73e
  | 8, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000cccc00033003300300000008888888888888888303030303030303cc80cc8080808083300330033003300c0c0c0c0c0c0c0c0000333300003333
  | 0, 1 => 0xccccc0c0ccccc0c30300000303000000c0cc0c00c0cc0c2020202020202020cccccccc000000030300303303003034444444444444447300330020002000
  | 0, 2 => 0x8888000088880003030303020202020c0c0c0c0c4c4c4c733333332020202000cc00cc00cc00ce1212121212121218888444488884444013001313131313
  | 0, 3 => 0xcc80cc80cc80cc832323232323232328c8c8c8c8c8c8c8c000000033333333c080c080c080c080000000033333030cccc8888cccc888b300330000000000
  | 0, 4 => 0xccccccccc0c000033333333303020204c4c4c4c4c4c4c4f322000033220000888c888c888c888c303030313131313888888888c8c8c8f300330333003303
  | 0, 5 => 0xc4c0c4c0c4c0c4f300333333003333ccccccccc0c0c0c2222202022222020000000000c0ccccf030303030300000c0c4c0c4c0c4c0c7030303030302020
  | 0, 6 => 0xccc0cc00c0c00003333303000000000000044440000444622222222020202000000c0c00000c0f322332233223322cc00c000cc00c002323222223232222
  | 0, 7 => 0x404040404040405010101010101010cc0ccc0ccc0ccc0f3003300330333034444404044444040303030302020202cccccccccccc0003333000030300000
  | 0, 8 => 0x88808880888088830303333303033330000c0c00000c0c111111111010101000cc00c000cc00c22222323222223230c080c080c080c08303333303033333
  | 0, 9 => 0xcc00cc00cc44cc47333333300000303080808080808080a222333322223333000088880000888b333333300110011000000004c4c4c4d110111011101110
  | 0, 10 => 0xcccc0c0ccccc0c0c303000003030000cccccccc0000888b300332233003322cc00cc00cc00cccf333333300030003cccccccc000000cf030300030303000
  | 0, 11 => 0xcccc8080cccc8083330000033300000cccccccc8888888b333333322220000c8c8c0c0c8c8c0c3232000032320000c0c0c080c0c0c082020222220202222
  | 0, 12 => 0xc0c0c0f333000022220000c8c88888c8c88888000003300000033000c000c000c000c000000000003333cccccc88cccccc8b330333033303330
  | 0, 13 => 0xccccccccc8c8c8cb333333033333330cccccccc0000cccf333330033333300cccccccc0c0c0c0f3333232333332320000000044444445111000011110000
  | 0, 14 => 0x3322330033223300ccccccccccccc0c0011001100110011c0c08080c0c08083330330033303300ccc8ccc8ccc8cccb333333333332222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x161c112416080914100460040e080904100428040c0428040e1808c40e0c10441e187054160828d40e206044160850540e1808940e2028440e18284406080804
  | 5, 0, 0 => 0x161d0010aa5039f040545873c309a800e0c1014161c09d26a08089007141050800e28b043020050e0860438a2cc87046d458236140287040429a53208c012ea503822c31458704542a940e042935
  | 5, 0, 1 => 0xe0808556a2c3825431478230382a8b1e087055161c1290aa9c3820225458704a02aa70e0828454c1c1010aa1c1180295459948080a990404b9c5161c10146a2c3820a89458704050a940e046135
  | 5, 0, 2 => 0x281d90202ab43822c15458762044a8b0ec428454e1c3010aa2c38202c147821c14e28b0e082af5163c10e18a1d718021545822c1402ad0e0950550e08c0158a2c1014a0143820294e28b0e242135
  | 5, 0, 3 => 0x161c10176a2c3820ae95cb804042aae300428050edc1010aa501010a015b02021402b60e0808c516080976aa2c101680143823078628b04382b3516080ac00a1c101587143823004ea8b0e0809d5
  | 5, 0, 4 => 0x4e1c08526a2c7820b01538f04382a8704604845161c10908a2c3823a3145870431fa9404046005161c13e08a1de980215458778042a8b023098051608f0c00a1c11e18714582027402870404e9c5
  | 5, 0, 5 => 0x161c12508a08c01180145820230028b0e742135161d88158a2c1018e014599045c228b05182c55161c10188a2c7b11c15458702161a8b0e080c25161c10582a2c109080143821210e28b0e08d895
  | 5, 0, 6 => 0x6c1c10112a503820a115b070414228704046495161c13408a1c3011c15458704b0228b040664b5161c0be26b283820215538704042a8b1e087095161c11612a1c1010b2541011800e28b0e080c85
  | 5, 0, 7 => 0x166409726a2c3cf0215438304042ace0e080855281c4010aa5038218114581124c028b0a109805161c60426a00388023103823074228b0e08e8454e0808500a2c382601153870404628b0e08ecd5
  | 5, 0, 8 => 0x161c0a526b541010a0143830404628704600be5281c40118a2ea010a0145870405f2877a602845161e9810ab483820215688704042a8b047420050e08e8438a2d8810a0145870540628b0ec408c5
  | 5, 0, 9 => 0x161c0ac26a08c01120141180a10028b0406c005160808900a1c118181145820a10028b0e0860451ed810e0aa2c78e0a4d4a0704582a8b1e0872c516080be00a1c1017c714587051c228bae082d65
  | 5, 0, 10 => 0x58705642ab60e080ac5
  | 6, 0, 0 => 0x161c1051211858f0ec40856002c3820295458704044be616080850115858f0e087056161c101121185873e0808c6161c15a021585877a080856161c1050935858704042c5616643810a4d858702146136002cc82025d45d70e080856
  | 6, 0, 1 => 0xe08c010a319c8b0e082846161c085260180140e0808555b743820215858770080856161c08e0a4d8587bc080856002c38202d1400b0e080ac5ba2c1010a01ae8b0e0808c6002c7821c156e0b0e080856161c15b0215800b0e08b055
  | 6, 0, 2 => 0x16643b20405858704042e2617843820215858f0e080896163c3820a1185b204042806002c381184d400b0e08f0c5161f00202258587640808c6161f0020a11800b0e0809d5177c38202158c8704600856166438202159c8b0e080896
  | 6, 0, 3 => 0x161c11e0a1185870414b846161c1019815858705940856161c1010b9185df0e0808c616641010a018c87040429c65a2c382022585990e0808c65a2c3820a118582021460060e08085187180140e0808c5161c1010b8d800b02149805
  | 6, 0, 4 => 0x2c382031d458702144936161c101a01585870404e84616080cc0a01858704042e960e08c010a018587040428060e08c011c15858704042e86161c1011c15858704042e76161f3020215800b0e084845161c085084d858704780896
  | 6, 0, 5 => 0x161c1010ad58382021401c617b01010a018587040460061608085012d80023004280517b038202318582023828060e0808e0a718007046008c5002c1010a014587040470c6002c3820231758b0e082846161c105095985ea0e080856
  | 6, 0, 6 => 0xe08c010a1187b60e080856161c1010a118a0b0e0808c6160a3010a01858f0e042936163c38202b18002021401c5da2c382021585877a082846002c10118014007040461c5282c3820215858705180856175c3820a11858704742846
  | 6, 0, 7 => 0xe02c382021585870214b936160808508018382021421c64e1c1011c15b78b0e080856161c1011811838230042896009c382021545870404d856da2c1010a01858704042be65a2c38202d185ee0e080856ba2c3820225ae8b0e082846
  | 6, 0, 8 => 0x163c3820215800b0e08e845161d90236158587e40808561664382022585990e082846160808512018382021449c6161f8820215858704146046161c1010b01800b0e044935002c385084d458764080896161d9020a1185873c042936
  | 6, 0, 9 => 0x5a2c3820231800b0e080be5163c1010a018787040429c6163c382023185e004042806163c1011c15ae8b0e08b056161f00202319cad0e080856161c1012c159c8b04042806161f002031d9c8b0e0808c6161c1015415878704600856
  | 6, 0, 10 => 0x161c101120185870414200617b03820225858704044e8617b03820a11800704600895161c1011c25800704602845161c10e0a11800b0e080895002c3820a11438230780856161c1010acd8587047808565a2c1010a01838230042976
  | 6, 0, 11 => 0x161d2020215b58b0e080856001c1050871400b0e086045161c1010bd185823c0428060e08f010a71800b0e08d855161c101e615858704042d664e2c382021585990e080976161c11e023185820214b8060e080852e7185875c080856
  | 6, 0, 12 => 0x5ae04042806161c1013a1585873e080856161fb020215858704042bf6ea2c3820215800b04044805001c1011271400b04142005
  | 7, 0, 0 => 0x722c3820215858704042896161c1010a11800b04042805001c1010a71400b0e0808c5161c1010a0185ec0e080856001c1180215458704047056002c382021545990e080856161c1010a31800b0e042935161d9020215ae8b0e080856
  | 7, 0, 1 => 0xb0e080895002c3820a11458704780856161c1010a5d968b0e080856163c38202158587c0080856
  | 8, 0, 0 => 0xb0e080855
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe40f81065c060002f51ae34d970f81c7ffc0f81065c063f00d1e0fc70037e0fdf
  | 0, 1 => 0xfe78ff1c1a201c08328e31c3068807020ffffc0001ae39c79d0ae51cb397018000
  | 0, 2 => 0xbc40b8101a3c1c080d1e0fcf3fffff020347f381fbb60bc186f3e6fcf2007e0fdf
  | 0, 3 => 0xffc0fff05ebf5fefbff1fe3ce00007fff34403f1000001f8e3fd1be34d97018000
  | 0, 4 => 0xfffff8107ffffc0832eff1fbffc81f020bd47b8d3e5c3e3f7ef51ae3cf970f8fc7
  | 0, 5 => 0xcbbfc0efe5dfe3f7ffffffc7178817020000007ef9a3c1c080d1e4fc7268f07020
  | 0, 6 => 0xffc0f8107f3c6000002e41cb37a8d7020018700e3ffe37ff9b28031c01fe8df1a6
  | 0, 7 => 0x42814020801c038632e1f1f8f97018fc74238470c65c3e061bffffe041fc81f020
  | 0, 8 => 0xbd40b8d01aff9fffc00e01c3085728e183478381c5ee3dc79f2e1b038d977f8fdf
  | 0, 9 => 0xcb80c7ecffffe071e241a030d7bff7fff010600c37fffe006400001fbe85708e58
  | 0, 10 => 0xffc7f8f3e50060003ffff030d970d8fc6cb80c7efffffe001fffff003e68807e20
  | 0, 11 => 0xfe40f8107f207c083ffffe34dfffff020bc78bf1c5e205c080d100fc406a8c71a6
  | 0, 12 => 0xe3ff207c082f51ae34c007e001f00070003800003f7fff1bffcdfff1fff8
  | 0, 13 => 0xffffffdf7ffc7ffe3ffff1fbfff81ffe0ffffc0e3ffbf7fef800001cb284008000
  | 0, 14 => 0x7fe07ff83fffffc7000720019344038107fe07ff83fffbfffdfffff1a6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe25faaaf0c813002b53aa75c1c0b9145e1da255570c873f03c7e8dd7403b40aaa
  | 0, 1 => 0xfffffffff810190403f7f37df429442aaffff04007810190414ac558a3c3204a80
  | 0, 2 => 0xac04a88278fd12aabc7e9ddf7fffe4aaa1e6f181fd1a5b0baeb252b2083c4bb555
  | 0, 3 => 0xe1dae7f57eff5fefabd3fa7de0001f7ffe1da275500007dffffdbfefffc3200800
  | 0, 4 => 0xffff36087fff9bae97ad77aabd809d544af4fa9d78702ed556b53ba7dfc321cfc0
  | 0, 5 => 0x1e25d8aaf0ed73fabfffcdd755a9d53ae0000c9f7f8fd1b043cfecdd77e3f46eba
  | 0, 6 => 0xf1b036087fff82000024010015a9c42aa0000000076ef77fbb86439f815e9fd3ef
  | 0, 7 => 0x2014020a8580b043be57bf8bc321dfc552b156288702c4413fffffaabfc4a6410
  | 0, 8 => 0xa14aa1d578fd1bae807681554a5622c101e6f181fd6a754eb8301322881fbf9bef
  | 0, 9 => 0xe190f7e8ffff82000301222095bbd5bae014a01557fff8a04400036aaaa160ac50
  | 0, 10 => 0xfe25faaa8702e4517fffc1555c3b5cfeae190e7f57fff86017fffc1055e3606e90
  | 0, 11 => 0xff6ffbfff81079543fffeb75dffff5904fdfebfdf7e125d453c7e8dd75429442aa
  | 0, 12 => 0xc8a2ff12d4413f5baef7c0094002a0e050802800000aabffffffffe3f5effa
  | 0, 13 => 0xffffbfdf7fffffffffffc1555ff6bffd5ffffcca2ffffffffc000148a2a442a451
  | 0, 14 => 0x76ca77f13fffffffe24422011f16a335d78d87bf43f7fbfffdffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 33 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 33 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 119 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 119 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 119 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 119 then wireAt i else 0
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
  | 3 => 2
  | 4 => 33
  | 5 => 248
  | 6 => 227
  | 7 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x79ae6a441f985e55
  | 4, 0 => 0xf6b671a1e9cc2017e5506f2bd8ec8957c4183bddbfab2cc0b8f1d6f1ae0a63c9adfb103bad83130ca5b611daa34c9de298c850eb8be2dd2a87cdea4b7d65c8917c315ebd7a1deae077d3dcac76672e5c6a8142386779ace86657cf976418869e5c0955f845e2241c3769e6c025b9ca3b1df3560016ac3545116715320d3817c802e36c24
  | 5, 0 => 0x429af5ec41b06599418acb413db61a223d06ba2c3b1ae6b83a63ed5039c82b4a369a52be34b483ca34871b093426683c336cb65a3350e73c334cdacf3274ca6e324fbdff3160beec3159427d30ead967306431562fba40c42f349eed2ed2432c2d8e20c52cb3608b2c0f1c732a8726532a4db8d826872093260e1191247a7b2d23b0322721f98d9721bc99d5216d7a382094ee7c1dfaa2761ddc5a801d5047211b53de3b1a09808214fccb1811defc60110118ca1085fa5a1012b0eb0fbb749a0f2f613b0cfb0a770ab5ce1e0a972e0008b46d51086dd0f505ec9d8c04a4d01c046e9c00044f0daf03723be3031b255302a298390182928b011831a000a9f5ae
  | 5, 1 => 0x8021b3617d5789437d091a197c27949e7a809ad77a03289878da1caf788d0285782e51cd7746b32976e6845d73388c67715a0d7b70fddbb0704d8eb86fc17b596f6675296e0ccd026bc2b6c56b90983e6b58fd94693b10e068530c136847da01672a002a66ad73996621603a659d34596598ae6b659696a4653667d8651e997563f6b63163226460618636ce5ffc3f905fdfb8a65c7b8dd15a129a4058c2c6fd57b30433578af45b57395e09571c48d556f275c655e3204d5592dfe15558c17b55570cee54ccae1c53c9512150b2909e4b7847cf49d65841482fda1947dc062d4712da574637378e46350c66448e8e3e44512c724441741443383f5243039db1
  | 5, 2 => 0xc3f79baac36b884bc2f3be63c26e32b6c1e21f57bfc88ee4bea92526be9deb95bcaa5343bbfaae96b6c4b8eab51e3ac2b51b53eeb50b2ceeb4cb9e62b47f198fb3128a63b2a785d3b27516d7b169e113b10107abb0ddcdb4af7648c1aeea3562adfb103bad83130cab484320a50cae9ea4869feda2e021c5a20e6371a1c4871fa09d158b9dc50fa79db7f1b39d3e4f439c9593999c09803a9af85d429a99ac8a9a69739a989f83869817d42c97e650a6963fd27e9379d5ed915bcf228f7e2f4b8e9e20458dac6c488c05ee208b9a53a78b84ec7a89de6e5289955ae789160a6188f189aa87a1c295860aa6c38485b13a845371fc83f4b854825e5f1e824e3a2c
  | 5, 3 => 0xffdad9cbfd544cf5fd0db40cfc2fbbadfb4aedf2fad2f0c3f9d220c4f8e140f5f8552d96f6b9c127f62dadc8f5e965fdf4e84be9f4bc1a41f34b4dfff2f4b397f09bc323ef298d01ef18e3f6ee9d79a2ed710b64ec24d236eaae4ba0eaa4916cea23eccee9fdb248e907cd78e87d6ea6e8004a91e7a12859e61dbf77e5b56f84e5295c25e49cdcc2e3e339b9e3d67993e3c1d732e34e8640e335c3d3e31b2b79e0fd5f72d86beb13d8099b5cd7dfd7b4d5b2602ed4063ec3d32a780fd2b01556d2931018d1f9d47ed0d20906d045f5a7cfa23d38cdcd228eccbb0b7bcc2ef81c
  | 6, 0 => 0x473ecbde4703bd394637ada745ab9a48456c2c5044460e5c44099ede43e2c35c437d8b7f433ec29142871327412fc6e540a3b3863b898f423b801f05399ca66b393df5b337f62843367fbd9436487f013537f89934e41ba7345536ba343d686b3426683c33054d3b32de71b932b10830327939dc31a0703c3182c18430ead9672f8f29322ec86fcd2e2278742d3836de2d299f7e2c7bfa4c2c3cc1332962e93a2839a410270d52a326460bbe243b9df4241d2fd82100ebab1e0a243f1bde04401b386f901acbddc71a81b71a1944d73e145db8a3124c7d470fc4edaa0ef334200b8b0e640afefb0505cb228a0599323203b5e5e9023e0b87018aaa500112603d
  | 6, 1 => 0x9de7d92b99574d2198cb39c29852f4fe92bc0a0791ef97289132a113913005408ef3375c8e72be008e58c91a8cff9f0a8c7e9ded8af957958a6e74fa87cc0abb87a1c295857113ac856ec4e7848fb5f9817645f381357f027f6599de7c27949e7b80e0d17b411bd77a55d19b782e51cd77e3282076ade485761bee36747577fd7445d9ac709e1da76c6881536a7c8f2e6a00ee9669393e0e6888f6dc67f91058674d25b6672a002a6711cf2a6685bbcb653667d8648c8d735c2c0a3659e07bb958eee86356955d3e56506d5d559928b054eedf1654a275ab524699ac523d81b051b16e514e47719d4e2ffb6d4e2f9c214d74c1dd4a751f1f49d06f9e48cb8ba9
  | 6, 2 => 0xdea8d90cdda09adcdb02d8fadab5d8dfda226944d95c5ad2d8d4ca31d8b6a7a5d757b0f3d72e4c09d6cd5221d5faf238d5b63666d5a5aaa8d4547410d3b21256d3798aa9d1df93b0d1191397d0da2292ce921bc1ccb48c12cc9e836fcc7a8dbbcc3269eecc003137c7d0788ec7ac3e4dc7a5af52c629fa66c5ba9f02c57e2f84c4b1e4c3c2be4c71c2a4578bc1ca31ebc13e1e8cc0e48d2fbcaa5343bbb03a6fb9bca21db750cc4db6ac893fb4d3ee5bb479dde1b3a11441b2b79cd3b0b46aecaf2a4383ab5134f3a9fd5440a7305970a4d17b18a44567b9a36e1e3da323d1d6a2f356d8a05639b79ff788ff9fbd8aa89fbcd9fb9f9677639f50eb269eafbb8f
  | 6, 3 => 0xfffcab18fdf10938fcca172efbdcfa7dfb7e49c5fb534a36fb439ac1fa367c55f1c21f5ef0bb3d21ef50b761ee94612fee3f4a8eee343dd0ee1b43fded448ad2ec65f564eb0c2bfdeaf3f0adeaadceb4ea79f822e8865fd0e822043fe708ad03e6a9fc4be6804f56e66f4d47e5b63f85e5622edbe4f948cde256c2c4e2065f60e02f146adff5a6efdf966d64
  | 7, 0 => 0xe8865fd0d3b21256c7ac3e4dc57e2f84c2a4578bb479dde18cff9f0a433ec29126460bbe1acbddc7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa10241100809000e20240028808000e102000284000004102121008090006202400188000002100000184000000002000184080002102000000060404200000000010440200000104000040102003104040040100400288003840200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x20
  | 4, 0 => 0x1044319ce3394423084218805108622084210c42
  | 4, 1 => 0x8
  | 5, 0 => 0x9388d8ad4b4a6074bc6e688a762ca24908a12529
  | 5, 1 => 0x124c7a0a642492c21c844cc8760e69114073c847
  | 5, 2 => 0x116671119360a621384e6b58424c555a66224d33
  | 5, 3 => 0x15064a0894608871254b4a48418987639b361d87
  | 5, 4 => 0x4d1a71b42270d34250561cc47a104c3888964c42
  | 5, 5 => 0x7352e6c8a73aa623b8ad4d24e235cd39ced988a9
  | 5, 6 => 0x9b0425952a5aa89531691284b6cca9209cd3b1cd
  | 5, 7 => 0x3cc4939c4e6a9692a6e2639ad2ba69
  | 6, 0 => 0x3a68c6918c39ce7624e76330c630f8734e961ce9
  | 6, 1 => 0x489cd625475b0ea59193388e9530e7628e95ace7
  | 6, 2 => 0x39d27624f44b1cd61d2c4d187231896a4e73b187
  | 6, 3 => 0x3a9676330739f073a58411d8c61d243b0ec99d87
  | 6, 4 => 0x39d8a5a4ec63189630ec39d8c734e964ce73b182
  | 6, 5 => 0x3a66938a873919439c893b189631873ba8c3912c
  | 6, 6 => 0x99ce713129631274a52949ce799f093a4ec61cec
  | 6, 7 => 0x312c
  | 7, 0 => 0xe73b18c3b0ec
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_21 roots_21 5 s ws hint
  | 1 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 2 => checkCutEntry dom_29 roots_29 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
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
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 162 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 160 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 162 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160))))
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
private theorem z6_192 : ∀ i, 192 ≤ i → i < 201 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 192 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 201 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 23 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 23 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 9 := by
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

theorem low_61 : Lower dom_61 roots_61 goal_61 9 := S_61.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(0, 16), (2, 18), (4, 20), (6, 22), (6, 38), (8, 24), (10, 26), (12, 28), (12, 44), (14, 30), (14, 46), (50, 18), (54, 22), (56, 24), (58, 26), (32, 48), (34, 38), (36, 38), (36, 44), (36, 52), (54, 38), (40, 44), (42, 46), (50, 48), (56, 48), (54, 52), (54, 62), (56, 60), (58, 62)]
def r1sG : List Nat := [0, 2, 4, 6, 6, 8, 10, 12, 12, 14, 14, 50, 54, 56, 58, 32, 34, 36, 36, 36, 54, 40, 42, 50, 56, 54, 54, 56, 58]
def r2sG : List Nat := [16, 18, 20, 22, 38, 24, 26, 28, 44, 30, 46, 18, 22, 24, 26, 48, 38, 38, 44, 52, 38, 44, 46, 48, 48, 52, 62, 60, 62]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [46412393615398]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 3 => 2
  | 4 => 76
  | 5 => 526
  | 6 => 384
  | 7 => 30
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf7a4aa4070df8703
  | 4, 0 => 0xdead96cbdb3788d2dada2b58da3007e6d43138b5d1d0306bd067e3ffc3152246c268de12c1afc727bd08497bbc00cd51bbe80a2db34b52d2af390976ad4cc181ad303cc397b8f878977487459505897691964ef39150e6ec8da731998af716cf791c9c7b7335898e72ca505f71ae081f6e7d85ae6787608364e509c461e2da9a619f4e955df15e545dd5c30e5d5c44785b822feb5a72367c54992d9150cfd8db4fddb0ec4bcb679040ab5365407922803f9e5da83e2f7ca43dcdbd9c3cf22ce23cc85aa839f0ed3c3973a03934dec9752db0e75d2cb0e5502a1896f02873e6392432f7bd22eb7ed7215fc337187722a3156d7e52146c54d60fc43a42040f92ca
  | 4, 1 => 0xfeddc5e8fbc7d744f8732b5cf542a8ebf3f3b3b9e6ec4cfce547489be507487ee4ef5169e22c189ae18bb865df8c23e0
  | 5, 0 => 0x22f8e061226651e7223c2a7a221290ae212ffa8e1fdcef291f9519fc1f475cd01dd343ee1d792d731c858b8d1c5f24321ba5707e1b7e081a19eb159e19d4c67b19b1e7fd1985909018044fc917f23f0017b655ee176294b5170f6f1a142c87fd14040d3713b4ace2137f82541210bf44120a538111951cb11188456a10bb5e4f10ac37220f9dda5a0f3b87380ef75dc40e910dd50e7170810e703b730daa56720d8767bb0d4243070d40047f0d397a5d0c66e6780bd6997d0bcaca830aca90a709f26c9d091b452107ff8c3a06ce0ec50651ea1404834add03c03f7a038ba2ac037d894602e4069401dabec601b1090d015cdef500f57b3f00f1557d00ec874e
  | 5, 1 => 0x3dd6c8953d8dad733d7ccaef3d64e4133d2b0f413bd8e5cb3b8c9aa93b845ada3b0dd7453a66f07139dc59d039a9b8e53864d23737e0ff3437dcbfbb37ba990d37484a4336d703ab36381318359d0d1e34ec9e0834cc3c7134b4ff1634a677f6338071d9324edf1b3235ff1d323528e831e73dfb31c95a6231c37369300ad86e2fb6f4782fa0ef942ed685642e83b61b2e345f442e1b71dc2da21aef2cebe3572c2707b22c23c3b82b8020de2b4b67b32b3f0d572b14ec332a3ca20f2a1beedf29d1acde29572dd8287e40612856b96c2851e8f42755477b26d50a9d262eed19255adc7524e6281524d84d812446d086243e00f724004004238383e323752fe2
  | 5, 2 => 0x5b4bc1515b3c985d5af7273a5aea7fe15ac981f05a38622259568a5459271bd358156647580c806d57acab97575cd0be571dee3f566aace55520dbb954c37c5b5456f3c75364a29c524e008c5172f333514bd80350683d5d5007a29d4efb8ecc4e968eae4e6702504df6a0a24dc3d2e24d9beab24d2012184cfad8264c27f7374be03c904bcab7114b2850394abed99b4a70dfc04a60f3d049b12f2749ab30d149a6e91149788fe6496996ff48b25dcc489c8e6a4874ea644848cd31483da96c47d983514780e057472b3b7946c2f73a463a0c264606be11444fa683444b92d341b1e7964198316340e74bdf3f6e8c283f6de0e93eb9a5c63e446bd63e0a2ce2
  | 5, 3 => 0x76fe375276d1424576cd0bb976bc23f3768cda94767031ce7602b2ea75f683a575d95ccb75a8616c74184d477269c5ff71dddd5971ce493f717a8e5a7160d82770cc923d70885186702a342a6f3687ad6e98222a6d9783716d5f90896d535b936cc118566ca55b826bbb27fb6b3104a86ace96a36ac9c2566ac8e4b76ac6474c6a1eef1869dbe3cd69392cdd68b992cf687b038067cea8fa665ca817663afbab6600b9dc65bfd4386592ded56532724564efb2ba64ecd3c363a873c562c5624062ae35f6620039d9619f4e9561920126614413c8613e3fed6125490b611079bd60d5fbae5fb335c95ed52a125df997295dc8ac705d9e4f2a5d3a2cd05be37f31
  | 5, 4 => 0x92cd30ff927423bb9255111d9236474291849fe6909ea272908336428ffd34248fbe66258f1084628f0fc5ab8e273e0b8dd2e3aa8dc23ded8d840bc28d76706f8c90ae348c1114268b94f4558b4530448b25ef3d8a20a1e38a0a217389b5e12f892cbbfb88fb9ec38889f39c87de0d0b876958ab87374a0b87117d99867d92c7860715e785d3f3cd84dd6e9a83dcb1b183a003f583706a1583639513821f8da281acb45a816550ad805f8fd9802e5d237f8b7b1d7f5ae5a77f1d07dc7ef5e5897e8fa0dc7e6759967e66f92b7e2103477d690e7a7b57183c7a9d6da47a940d237a46a6707a3986847a27641179929fb078db20387849da8177ae751e7716e0c7
  | 5, 5 => 0xb2d798c9b26930b2b2501953b24750a9b2043094b0476fefafb5a60faf390976aed0d5b3ae4c185bada36958ad0d6286acfd18f9ace1ede3acb856a2ac6df98dabecc795ab7918deaa773f2caa5cb3e7a9d16a99a9939dfba92b7524a8ce15c6a80dcbf9a7a8ebf4a76f3c07a71b7acea47e3339a41b61f9a3610788a242fabca1f1117fa061051aa0520d43a050f84aa01a1a5b9dd492579d5e8f229cf260769cd978ea9c53669c9c32a18f9bf3b6af9bbfe7989b905b839a6e621e99d5860399c4c6fa997696ea98823993987a5e0a980acfef97ecfc1797382fac970e20b196f2d20595bd7503951a2cb294ada314944c8af893792593936edaf692cee96f
  | 5, 6 => 0xd2377178d1d3ad1dd18087e3d134ddfed012fd68d00fd7f9cf92e45dcf61b1a7cf4a785bce5bb87ccdde3c43cdd84168cca21faecbbebbf1cbbc5d73cb67a69bcb3cc365cadbdbb0cad7a524cac6bd5eca7a232bca68b2c1ca146c17ca011d10c938923dc7f308bdc7eddfbdc7ea1b9dc7b5a2dbc5ceb85ec50593d4c47778b0c42a0750c3ec4e25c3abbc83c37c78a7c23807b3c0b61079c01107eec00db739bfa8b71bbf4752b5bea9c8f6be7fbce9bdd5c74abd4cb286bccf93f1bcc42c3abc706b01bb0d353cbb00ca28ba65a208ba459516b99d9b9cb976ac6ab88e7d9fb71e9590b6da245db6d142b8b5e7d332b44d0a3ab448b408b3933495b3173693
  | 5, 7 => 0xf96939e6f8b0b727f8732b5cf7eb2a83f7dfe872f61812bdf52e7913f50221a6f4e7cfe2f49abda9f491f4fff3d4bd21f3746347f22f7448f18e07f4f135cd83f0fcf9e1f074a97deffdea40ef7eb60cef5806dceed560d5edc03418ec84f775ec3911c5ec28c838ebd0cd86eb18ba1ceaa59e17e959691fe92639b5e8c09d8be85f7382e8572463e7ce4c60e7033ddae5d4ffcde4ca7d69e4a80ae3e4537499e3ee55c3e20e9909e09bde8be02bd928e01bad91dfc3b5f8df72e074df3088a8de757f0edd06382edc720c55dc432d15db5e50ceda29c5d9d9cff411d99a115dd96a3587d7a5a397d794fc18d7057bd6d60b7d9ed4c4cac4d488f61fd44c2001
  | 5, 8 => 0xffe1bfb8ff328e7bfebb0f57fe8898dcfe65c5e8fd233c93fc5da3f2fc53ce76fb261439fa747518fa297dfcf9f6bf98f995a4fef9915147
  | 6, 0 => 0x2e345f442deafb612d8b32a72a07af1529fd525229e206dc29186e5427dd5e9b26448e612633abdd256d7e82247086752423b25f23e0f2e0226651e72078518b205b18571f475cd01e20ac6f1dd343ee1b2d707e1a9e1ee91a38d81419b565d91943b97d18c456a217ed39a717b655ee177835fd176753791678ba2915437603133a5a3912a1467011f623a911c9cc3c11b6feb8107b046c106662df0fda308c0fcbd32f0f9f7bc20f0569e00de22c090d3c54130bd1c6850b5e997d0b281df30b1203990a2a95fb08f072ce0812d2b407715fa306c62254064671b605ae739b05271e180516052004ef2b3004e11b6402587f5e02274ca801faf53b00ec874e
  | 6, 1 => 0x5a44758559fb86ad58e11518582b078f581a250b5520dbb952d2492152c5a8c2512dd5fe512910814efda9b34eddb08a4eaee8914e0866dc4d54d3a94ce1e6e64c93db9b4c8498174bd84eaf4b4bde274aa6d13a4a759e844a70dfc04a5d770a4a14bcb4497959324968b5bc48e9f6c24853ddc14822e58747fdffd5464ecf0e4563143143894f7742a4d7b04236b40841add2ab41782dc640d4c2e93f2ed2b23f087e6b3ee011903ea55e613c2f2c4e3be4ac673b0dd7453af0c4b739dc59d03926cec83917851538eb2da8389af75a36fc7e4e36c831cd3484217c3430462c33f5626833922515337d79df3369aa4f3330c95131c95a623011d43a2e6c0b08
  | 6, 2 => 0x8c8082e88c26b56e8c218fa68b32a04a8b03fdee8ac78e468a42ac838a2be4648a016f8986e7a1838634cdb685fd3e0485d4c82285d3f3cd8580329484dfda7984de9fd18165d6f180a3dd05802e5d237deca0477dd10da07d2307bf7d1800dc7b62296b7b57183c7b4d420b7b35d1fe7a3986847800731177c6a69976a859d5761d2a1975d049fd74685c7d73aa5780725c789071dddd5971d784a16f04b53c6db4f8616d4e52e86b6d2e206a90c1b568fa4e3568cf341767f6157267ee39f267ae6a496787a0be67852a3066a0421165eb53236505540265007d2a6304fc6862a5bcad619201265e5d17965e0f38715d0ee82a5cb7dc245afa38845a555809
  | 6, 3 => 0xae1cb33dadf05bd0ad39bea2ace0a7a0ac1fffb2ac1b3a35abd82ef8abd77041abab4b52ab745361aa6ecab7a9ad1fc7a962e3a7a92b7524a85c9eeba7e4669ba7d17460a6ce19d9a5170262a503cea2a4e5cfaca4310341a403bdbda3a24136a292d48aa2130047a1bc92ada16944b8a067ae8b9f91547c9ef53df79ec973069ec082bf9eb9aac29e8d53559e7b792b9dd492579d54de909c0957f79c0899409b89bde99aa3662799ffdb2c99ac4388988dc7ea985a3fee984e124b983a311f98029d5f979de8129622efcb95bc810195b3f9e795a2cace9560467f944c8af89409aec993dd575c93787a549373b4d791ff336590f8d48d8f166cc68cf1dec0
  | 6, 4 => 0xdacb947ada3f6721da29c5d9d9d1d6f1d92b8a6bd90338b4d86d9421d7c1ea25d54d5e5cd4191629d2f8d1add0c273b1d0aa4ca2d02eba3ccfaf19ffcf61b1a7cf19019dceecaa30cea83d2cce9ea68ecb5264adcb100c80ca5f3207ca0de3f7ca011d10c9c4c38fc85d54a0c79a7315c68117e6c6330426c62e3ea9c61350c2c5ea55e1c5cda1a8c528ed43c492eaf1c3c15dcbc3b07b47c355d57dc2a3927fc17fe893bcc42c3abc860c49bb7a2253ba459516b9f5ec8eb9d7929eb90b1695b8fa4c25b88e7d9fb81aee53b6cffbabb6cb362eb65c94dfb548d958b4b4a6adb413402cb378d4a3b28a5633b26930b2b2043094b1e1d748afb786ceaf93ea70
  | 6, 5 => 0xffa04375ff679edaff632e55fe83d35ffd4f6edffd38dddbfc7971e2fbc51578f939b6ebf9219bcdf825fb64f70f6671f67be79df66b0519f65de482f64e657ff649acbcf5fbaaeaf5f6e56df5584717f4d5c5ecf45ca6aef424b3c6f3cd266cf33de235f18e07f4f124f1daf115197ff0e624fbf0e41255effe501aeff19a92ef7eb60cec84f775ebf79582ebe9d19bead57825e96adfeae8572463e84d7c5fe7de3c41e7b2adfce797c824e72a8d09e718df22e707fc9ee640298ae5223ad3e48dcfade3fe4f6be18ea52de12916b5e0d1f76be02c2911e01bad91df8881bcdde55a01ddb90294dd789f2ddc5800a5dc4a21ccdbd60819db726faadb1c1704
  | 7, 0 => 0xfd6d7d12f9219bcdef945754e96adfeae8572463d98acbffd1229a47c872f5e8b9f5ec8eb88e7d9fb0c2758fa92b7524a4e5cfaca21300479e7b792b9c08994085d3f3cd7d2307bf5f32b75e4a8681084a759e8443894f773ee011902957f7c71c67ee0b1a3d9d911a38d8140c99170a02274ca801faf53b
  | 8, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x888888888888888954015400000000028282828282800004444444400000000aaaa0000aaaa000155115510000000028002828280028280000555500005555
  | 0, 1 => 0xa0a00a0aa0a00a0b4141414101010100282828282828282d555555500000000aa88aa88aa88aa895554000000015556a802a802a802a805050505050505050
  | 0, 2 => 0xa0a0a0aa0a0a0a154015401400000002820282028202821111111155555555aa00aa00880088014141414000000002a88aa88aaaaaaaa8011001155555555
  | 0, 3 => 0xaaaaaa88aaaa000155515550000000028202820282028200515051505150515aa88aa88a080a08155100000000000028202820000000005511551155115511
  | 0, 4 => 0xaa00aa00aaaaaaab111044451110444682828202828000050505050504050400a2a0a2aaaaaaaab4145414541454146a82aa82aa82aa82d544554000000000
  | 0, 5 => 0xaaa8aaa8a0a0a0a154014000000000022222020000000000505050500000000aa00aa00a000a0011111111101010102a802aaaaa802aaa8000555555550000
  | 0, 6 => 0x80808080808080814141414155555556aaaa8282aaaa82850500000505000000a080a080000000141454145555555542828282aaaaaaaa8505505005055050
  | 0, 7 => 0x8888000088895555555541414142828282028282820444444441111111182828282828282835511410000000002828282802828282d454545400000000
  | 0, 8 => 0xaa00aa00aa0000011111111111100000888888888888888810101010101010188888888880088014141414145454546a8028002a8000004444555544445555
  | 0, 9 => 0xaa00aa00aa00ab5401540014001400000000022222222550055005550555000000000aaaaaaab11111111555555548888808088888085555000000000000
  | 0, 10 => 0xaaaaa0a0000000015555111000000002a2a2a2a28282828550050005500500000aa00aa00000001551155115555555622222222a2a2a2a5544554455005500
  | 0, 11 => 0xaaaaa0a15555555555540002a802a802a802aaad040504050005000aa88aa88aa88aa014141414141410102aaaaaaaa22222225454545454545454
  | 0, 12 => 0xa0a0a0a0a000a0000000000000015554008800880088008c444000044440000aa00aa00aaaaaa0141414141414140000088008802a802ac444444404040404
  | 0, 13 => 0xaaaa000000000001555555555556aaa2aaa2aaa2aaa0000050500000505aaaaaaaaaa88aa880044004400000002aaaaaaaa82800001111111100000000
  | 0, 14 => 0xaa00a000aa00a14141414141554156aaaaa80000000005050505000005050aaaaa8a80000000141414141414155548888888880808085555555500005555
  | 0, 15 => 0xaaaa0000a0a00001555555541414141682828282aaaa828050505050404040400002222000022235555414141414140282828282aa82aa8055005500440044
  | 1, 0 => 0xa0a0a0a0a000a015555111155551112aa200002aa20000545454544444444480808080000000000000000044444446a802a802aa22aa25555505055550000
  | 1, 1 => 0xaaa0aaa000000000011001100000000222222222aaaa2225544554055445540aaaaaaaa0022002200000001555400022222020222220205504550455045504
  | 1, 2 => 0x88888888000088894141414151515152a88aa88800000004444404044440000aaaaaaaa808080815511410155114102a802a82aa802a828505555505055555
  | 1, 3 => 0xa0aaaaaaaab41415555414155540002828000028285544554455405540aaaaaa88aaaaaa89540155115401551002a802a802800280000000055445544
  | 1, 4 => 0x888888888a8a8a8a0000000014141416222222222222aaad500550055115511222222222222000115151515151515142020202020202025050505040400000
  | 1, 5 => 0x88888a8a88888a8b54015401541554142828282828280001111111111001100aaaaaaaa00000a0b5554000155555556a802a8000002a800505050515151515
  | 1, 6 => 0xaaaaaaa00000000155551111555400022222222222aa22ad511551155005500aaaaaa880000000014141414141555540000000282828280055005500550000
  | 1, 7 => 0xaaa0aaa0aaa0aaa15555540155555402aaaaaaaaa2a2a2a5050404050504040aaaa0a0aaaaa0a0a1414000014140002aa22aa22aa200005050000000000000
  | 1, 8 => 0xaaaaaaaaaaaaaa004040404040404042a2a00002a2a00005555555555005500000000aa000000ab5541554154015402aaa80002a8000001111000011110000
  | 1, 9 => 0xa000a000a000b4141400141414002aaaaaaaa22200000000000000550055a8a8a0a0a8a8a0a15511540155115402aaaaa2a2aaaaa2a5454444454544444
  | 1, 10 => 0xaaaa0000888800015555010155550102aaaaaaaaaaaa8285540554055405540aaaaaaaaaaaa88895555554155555542aaaa222222222225555555555505550
  | 1, 11 => 0x15540000155400002aaaaa802a802a805550550055505500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x3020130201003
  | 4, 0, 0 => 0x3130e04406040d0040302180840309071740316080440302091540302110840608140040313120440311081040c090f07403060e04402090d0040c030b0140a0908074030605044
  | 4, 0, 1 => 0x3020919403020925403020924403020923403020922403091910402091200402091d0040302210d40306140d40320090841f1a09084031e091d40302091c4031b09124031a09194
  | 4, 0, 2 => 0xc09073040306042c40306122a403090d104032f09194032e082d40c0b010040306121440612040040302092c4032b122a40908100040229080040908072840302270840c0908264
  | 4, 0, 3 => 0x30939074032b1204402091900403063837403091210403060431403091d104030209324030209364130804004350209344030209334030932104030221084030608144030209314
  | 4, 0, 4 => 0x302093d40309083c40309081040302290840302090e40306360440c03093b40313040d4033a090840306082d4350634044030209054
  | 5, 0, 0 => 0xc0309124a50c0309084950c0306450d5034806120750c0309360450c0347084650c0327084550c0309374450c0908430050c0309420750c0341120750c0908403f53e030b09125030608340450c3509340450c03090e075
  | 5, 0, 1 => 0x3060812045030908514b50c0350091250c0908460050c030e074f50c034e070d50c0327070d503020919075091207004b50c03470845535030209085030936454b5030608074d50c03093d07503480907315034c08074b5
  | 5, 0, 2 => 0x3e030608045590306080450c0958370050c0347070d50c090845005030608454b5570908070055603060807503065508045031e09080750c5408070050c0309452c50c030b290850c080753005035209084b50c030b090e5
  | 5, 0, 3 => 0x560309120750c09070d005030908075f50306070d4b55e4847080750c035d080750c0350095c50c030912045032708074b5030b02091950c035b09085030209083750c030b093d50c03091d04557032e080750c03095a075
  | 5, 0, 4 => 0xc0318086550c03091d6453e0309120450c03630807559030912045034708074b50c0309430d5030912454b50c08454f005020908070050309084a0450c0309620750c0309086150c0309600d5031e0b090850c030905045
  | 5, 0, 5 => 0x570309084550c03095c0450c0309086a50c0612070050c0309084a50c2b0807005030b27084b50c0312044f50c0354084550309072c4b557035408075690309120750c0908680050c0309670450c03084553548090807665
  | 5, 0, 6 => 0xc036d091d50c0354070d5030908434b50c0934076c50c03070d5350c0313080450b0209080050c0327360750c0907310050c0309460d56b0302090850c0b090d00503020958085090807004b5350306080450c070d4f005
  | 5, 0, 7 => 0x5903130804503020908455034802090850c097407005730309080750c03084a4f55e4809084650c0309720750c0309450d5570309070d5034809120750c0309071550c030908715700908076f50c03090e045030912076e5
  | 5, 0, 8 => 0xc090814005034812074f50c0306124550c032b08455035408074b50c030807775030807534b55e480908455030908464b50b0908004b55903090e0450327084a4b508074f004b50c0309760757503091207503480905075
  | 5, 0, 9 => 0xc0309226550c0309010750c0309071c5030958374b5030908454b57a0309120750c03090779503480b091250c0308077850c030b09155060807040050c03450d4f50c09360700500031308044030636074b5030209070d5
  | 5, 0, 10 => 0xc09082a00509084a004b5030907312c50c032b070d57e0309072c50c03097d0750c0309077c55e4809070d50c0309680d50c031b090850c030209195700912070050c0327120750c0306072c50c0908647b50c030945315
  | 5, 0, 11 => 0xc034705075355709340750c030b091c5038108074b50c180908005590308044f50c09040d005804809120750308454f4b5030b02090d50c355434075037f09120750c034712075030658080450309070d4b5032708044b5
  | 5, 0, 12 => 0xc03060846503480608045000302091940c0912070050c030936455030612074b50c8609640d50309084a4d5032b08074b50c8685090850c034c08075030908684b50c091d070050c030984835030908048250c350934455
  | 5, 0, 13 => 0xc090889005570309340750c090865005090804004b50c0309220750c0388070d503021a09085030907314b50c0309124350c0905070050c0352090850c020908005030b090d4b50c0309078750c03090851503070d4f4b5
  | 5, 0, 14 => 0x3480912045860908644b55e0302090850c12074f0050c0309190750c0b091d0050c096707005030912078a5030607040d50c030b210d50c0306583750c0309140d50c0309240750c0309581d53e09120700557030608075
  | 5, 0, 15 => 0xc0308538e50309088d4b5035227084b503094a0d4b50c038c090850c03091d4550c035412075350934074b58b0309086550c0309054650c031207535030209081950c0327080750c0309674350c0309124650c0b0912005
  | 5, 1, 0 => 0xc0354088950c0309054550c030b091950c0318090d580480908075030936074b50c030b09245030908144b5030638080750c0309124550c090e0700557030912075000209080040c030b092250c03092a0d50c130807005
  | 5, 1, 1 => 0xc0309674550c0908070050c039108075030209081050302091d0753e0309124550c032b082a5570309088950c030b270851f030209085030912072c50c0309072c50c3509079055e480608075038f09080450c030608685
  | 5, 1, 2 => 0xc03090d6550309040d4b5030285090850c0b2908005030b09364b50c030912945930309120750c0608040050c0392090850336074f4b50c0302090d50c0312454f5030209120750c0306073150309082a4b569030908045
  | 5, 1, 3 => 0x570309082d58b0309080755e4809050750c0395090850c8606086450c032b1207503091d074b50c030b092c50c03130845503020908655860302090855e4809120750c03072c4f50c030912685031809084b50c0309890d5
  | 5, 1, 4 => 0x3090807985750309080450c091204005030905074b50c090897005030209084b5030b0209125270807004b50c350634075030996074b5030209080055e030608045030912074b50c0327084a5030b02091d50c03090e455
  | 5, 1, 5 => 0x312074f4b50c9a0807005030b091d4b50c860912645030967074b557030908075000608040040309364a4b5030908894b50c030636075000302090d4030908654b50c0308079950c0306081450c0313070d53e032b12075
  | 5, 1, 6 => 0x3061207045570308074f50c039c090850c030912145031308074b5030b09089850c0309070d50c0327080450c0306082a50c9b85090850c09084a0050306084a4b503090807105030b09124b50c0308464f58b030b09085
  | 5, 1, 7 => 0x30908079f55e4809080750c034708045030936044b50c0309086855e0908076e5032708454b5000306081440c099e079d50c35093489557030b090850c0306040d5030209080d503090e074b50c5009080050c0358374f5
  | 5, 1, 8 => 0x30608044b50c0309a0075032f02090850327070d4b50c030907315030608040050c030605075030908074b50c0309042c50c0309122a55e7509080750309124a4b5030b09081050c09450d0058603060804548091207005
  | 5, 1, 9 => 0xc0309740750c0302091d5090845004b53e0309073155e480b09085000306040d43e0309122a55e4808074f50c0308684f50c03a4080750c030908a353e0306120750c0306088950c0318091250c0309a2a150c090804005
  | 5, 1, 10 => 0x30912044b50c0309088d50c0352270850c03094a0d50c0309843750c08044f0050c030b093150c35093407503091207a650c03091d6550c030908a550c0307314f50c030209125590908040050c0901070050c0385091d5
  | 5, 1, 11 => 0xc8608644f50ca90807005030608040d50c0354080450c030b210850c0350090d5030936120750c0309360750c03080453509070d004b50c03060e0750c030907a850c030912895034809124550c0309126550c030908a75
  | 5, 1, 12 => 0xc030908ac50c0336074f5030209083450c0308144f5000302091240309084a4b50c350b093450c031312075ab0309080750c3534074f5000302091d49b030209085aa0908078a55703090804570030912075036308074b5
  | 5, 1, 13 => 0x30209081d50c03091207503084a4f4b50309450d4b50c030907b250c0309081050c06084500503093607b150c030807b050c030908af5032736074b50c03ae080750c0309040d50c030907ad5035009084b50c030b09365
  | 5, 1, 14 => 0xc0309364a5030209086450c030908b55030908044b50c06070d0050c03b4090850c03040d4f50c0309050750c030612045030209081250c032b080450c270807005b30309080755e480908045590309040d50c03082a4f5
  | 5, 1, 15 => 0xc09072c0050c03095c075000309081040c8009340750c03b9090850c8009b80753e03020908559030209085b70309080750c470807005093607004b5b60306080450c0912450050c03130e0753e0309120750c030904315
  | 5, 2, 0 => 0x306120443e0312074f5060807004b50c0308894f5036d02090850308044f4b503097d074b50c030b090550c0306084a5b3030b090850c0305074f50cbb0907ba50c030938375032712074b5
  | 6, 0, 0 => 0xc030807644f60c032708074b60c030b09081260cbe0309080460c032109080760c030812074f65e0c030908466bd0c0309080760c030b09081d60c030912073760c030908670760c030908bc0763e030908120763e0c030908076590c030908076000c03090e075
  | 6, 0, 1 => 0xcb60309080460c030908078263e0c030b09086590c030b090860c0309080e076000c0306080450c03c109080760c03090807c063e0c0308074f6590c0308074f65e0c0309084560c03090807b160c030b09086460c030658080760c036d090807603bf0908074b6
  | 6, 0, 2 => 0xc03090834046000c0309120450c090807004b600032708074b50c036d0b090860c030958120760c350309080765e0c0309070d6aa030908074b60c03099e080760c03c20912076000c0908450050c030608074560c034806080760c035009080460c86090807006
  | 6, 0, 3 => 0xc0309084a50c860309084560c0309070d2c60c35030b09086c40c090807006030908074b8a65e030908074b60c350308074f60c030912074560c034809120765e0cbe09080760c030908077b600000306080440c80030912076000c09070d0050c03090807c36
  | 6, 0, 4 => 0xc030b09083763e0c030908046590c0309080460c860309070d60c030807374f60c030908454b60c038f09080760c0309a2070d60c030908450060c56030908076000c0350090850c030955080460c0908070d00600090807004b50c03090812046c40c030908436
  | 6, 0, 5 => 0xc70c030908076000c030908045c40c0309084560c03090807c660c0b0908070060c0309070d4b60c0309c5080766b0c0309080760c090840070060c030958080760c0309070d0060c03c20908076690c030908076000c0309450d50c03bf09120760003480912075
  | 6, 0, 6 => 0x590309080450c035808074f60c030908450d60c03090807ba603480908120760c0348090807600030908454b50cbe0908070065e0c0306080760c0309c8080760c032909080760c090807009d60c030908076e60c8003090807686030908074b60c03098412076
  | 6, 0, 7 => 0xc03480b090860c0309cb080765e0c0309120760c030807454f60c034808074f6000309070d4b50c03ca0908076000c060807005000c0308044f50c350309080466b0c030b090860c750309080760c030b095808603090807004b6c40c0309070d60cc9030908076
  | 6, 0, 8 => 0xc030936074b60c03090807cc6030b0209080767e0c0309070d6030908070d4b60c030b09070d603270908074b60cbe0309084560c09083407006000c091207005700c0908070060c030908076865e0c030905076c4030908074b60c7a0309080760c030b0908456
  | 6, 0, 9 => 0xc0306070d50c03095808046030b0908074b6cd0c0309080760c09081207006000c0327080750c030608074b60c030608070060cbe0309070d60caa030908076000c0306084550c030984080760c860306080760c090807040060c037f09080760c030908076f6
  | 6, 0, 10 => 0xc03090807cf60c034809080460c030912074b6000c0309072c50c030908078a60c030912070065e0c030908076be030908074b63e0c09080700600030936074b50c03090834456590c090807006000c0309124550c030908ce0760c860309120760c09080764006
  | 6, 0, 11 => 0xc40c0309120760c030907040d603093608074b60c0309070da160c030908124565e0c0308074f6000c0309084350c570309080760c090807003f60c030608070d60309084a074b60c030934070d60c030908076c6000c09080700500030608074b50cbb0309070d6
  | 6, 0, 12 => 0xc030209080760c030908a20760c03bf0908046000c0309084650c030912070d6000c0b090800503090834074b600030912074b53e0c030908456590c030908456000c08074f0050c350908070060c099e08070060c030908072c6d00c0309080765e0c030b09086
  | 6, 0, 13 => 0x5e0c4809080763e0c0309070d6590c0309070d6000c03090845500570309080750cd10309080760c030908076560c8603090807603090807044b6930c0309080760c030907640d60c030938080760c03850908076000c030807535c40c0309670760c03091207836
  | 6, 0, 14 => 0xc030b02090860c0309120731603090812074b60c03d409080760c030908074b60c030b09120760c032109070d60c030908074460c090807370060c030908070060c03090845c06d30c0309080760c030b091d0760cd20309080760c03090807906000c030958375
  | 6, 0, 15 => 0x3e030908074b659030908074b6d50c0309080760cbe030912076000c0308454f50c350309084560c030b09086560c86030b09086000302090807535570309080763e0c032b080760c860308074f603090807644b6000c0309070d50c030b85090860c35035408076
  | 6, 1, 0 => 0xc030b090d500030908074b50c09580807006000c03070d4f50c350309070d60c03060834076000c0306120750c030b09084b65e0c0309080460cd60309080760c0308074f4b6005e480908075000c0309086850c030b09080060c0308074f0060c03095808376
  | 6, 1, 1 => 0xc030907370d60c030908400760c03091234076000c8609086450c090807450060c480908070060c030912b80760c290908070060c03d70908076000c0908040050c0306080704600030b0209085000c0309073150c030908070d6030908074bb160c03270908076
  | 6, 1, 2 => 0x3e0c030608076590c0306080765e03480908076000c0309081450c030912070460c030908073160c030608076467e0c030908076000c3509340750c030b09080d600030b09084b50c0308070d4f60c0309084a4b6000308074f4b535030908074b60c03060812076
  | 6, 1, 3 => 0xc350908340760c0309084a076000309084a4b50c03090807a660c030912076460c030908040060cbf090807006030908074b4d603090807374b60c03090845c660c860309080460c030958084563e0c0309082a600030608070450c030908079d6000c030936075
  | 6, 1, 4 => 0xc03091d0750c9b030908076000c0318090850c090807006f60c860309086460c03093608076000c0309040d50c035009080763e0c030912076590c0309120760c03d809080760c034809084560cb60309080760c030908044b60c030958070d6000c0309082a5
  | 6, 1, 5 => 0x30908044b5000c030905075000c0302090855e0c03470807603095808074b60c03090834076000c0309120750cbb0309080760c0309070dba6c40c0309080460c030908b80760c350306080760c030907450d60c034809070d60c35030934076700c030908076
  | 6, 1, 6 => 0xc03060807376000c0312074f50c350309120760c0309081d0760c03090807666000c030b091d5000c0309670750c9b030b09086590c031308076003e0309120750cd90309080760c03bf09084560c030908040d6000c030908895000c0309086550c03090845686
  | 6, 1, 7 => 0x302090840c03da09080760c030b09080460c350309088960c030908050760c030807044f60c030955080760c03bf09070d60c030b09083460c03090812076000c030b091250c030834074f603090807454b603480908074b65e0c090807006590c03090e076
  | 7, 0, 0 => 0xc0309084550c86030908076000c0908070055e0c0309080760c03bf09080760c030908074560c03480908076000c0309080450c030958080760c03090807376000c030b09085000c0308074f50c35030908076000c0309080753e0c030908076590c030908076
  | 7, 0, 1 => 0xc030908076460c030908120760c030908070460c03090834076000c030912075000c0306080750cbe0309080760c030b09080760c030908070d600030908074b5c40c030908076000c0309070d50c030908074b60c03090807006
  | 8, 0, 0 => 0xc030908075
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xb68af2d65818000c3c20016d15800fc83c007fc5e00001c0f3806f87ff
  | 0, 1 => 0x338c831987858633c3d0c7ffff800ff8bffd7e41ffff2c0cfc061e179c
  | 0, 2 => 0xcf0f7ce658180033c2d0c492ea7ffcb03320187840032ddcffe00e87ff
  | 0, 3 => 0xff8bc007ffde000c202f319efe867ff8bfcc7e41e000c20200196ee7e5
  | 0, 4 => 0xcb033ffdafb6694c20200061e1798cf7f7ff987a5e773c3dfc7ff07800
  | 0, 5 => 0xfffbfce64018002d20b0019e1e800cb033c05b4578632dfcffe06f8000
  | 0, 6 => 0x3080b0c18785ffff3cff386101000cf0b400187a5fff3c3dfff98e6f9c
  | 0, 7 => 0x20832d7ffffe70c202f316d159a57985b1cfe41e000c3c20c76df5800
  | 0, 8 => 0xcb030005b45600125d434a920a021b68af2018785ef7200c0016ffdfff
  | 0, 9 => 0x34fcc0fe58181800000cb596067fc00003ffdb457ffd21c4309f907800
  | 0, 10 => 0xfcf3c007f45e002dbebf39900678034fcc007fc5fffeda2bfbdff17fe0
  | 0, 11 => 0x3ce7fffe0032c0cffe6101780ff8bff018785863ffffcb56df5fde
  | 0, 12 => 0x30f0bc000001ffc01d000b6905800cb033f018785e0001d003f6d15842
  | 0, 13 => 0x37c00001be1fffffefffc0618063ffffffd003a0003ffff00092ea000
  | 0, 14 => 0x34f0c0e18785e7ffe0f00061e179cfefbc0018785ffd25d4309fffffff
  | 0, 15 => 0xfc83c007fffe18cc3c2f399e1e84201740d2fe79fe733c3d0fe69f981a
  | 1, 0 => 0xcf0f4307f45f96bf20f0016df5e5a3080800000006972c0cff5f9e7800
  | 1, 1 => 0xfbf38001a446002da2bcb5ff07ff8ffffc0280000002d20bc319e16fe2
  | 1, 2 => 0xb68af2d18785f7b2ddc0016905800fffff0c7e41fe632c3cfc79efefff
  | 1, 3 => 0x30c3ff99fe5ffc01c0f39ff17ff8ff8bffd65859fe8d3f303800007fa
  | 1, 4 => 0xb68af3d8000018eda2bfff96067e549750007fc7f9ee182908461e1000
  | 1, 5 => 0xb78ef3de5819f8f3c3d00092ea1a0ffffc31fe41ffff2c0cfc19e1e9e7
  | 1, 6 => 0xfff3c007f45e002da2bcbf96ee7e0ff8bc006787bffc0000f3869f9800
  | 1, 7 => 0xfbf3bfe7fc1ff83fffffbc6101618ff8fc31e601a003fe2f0006101000
  | 1, 8 => 0xffffff000380612d20b001fffffe0007c00ffdf9df83f20f0009002000
  | 1, 9 => 0x40c40198405e03ffff000000001fb4f2fce7fc1ff83fbeffbd6d15e5a
  | 1, 10 => 0xfc83c007e41f863fffff39f7077f8fffff2d7ff9fff3fa2fcb5ffffffc
  | 1, 11 => 0x7c41c003fe0ffc1f7077e0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa29af2d71901403cfe2f394530410fc47d77f1dc14438ee0f200770510
  | 0, 1 => 0xf04094679fc5c60301d0c7fff8510e3bbffd7e2200038c8cfc1e7f179c
  | 0, 2 => 0xc0494671901e00000d0c4bacfbefe3223a079fc1443fd9ffde388faef
  | 0, 3 => 0xffffffff9fc14438ee2f30388e867e3b8bcc700000038ee0a21fece7e5
  | 0, 4 => 0xe323ff7d0916d2bcfe2f39e7f17981c47d77fffe5e77bc9dfc7c770510
  | 0, 5 => 0xf3f8bce719014028a608201808000e3203c0514c58638eecfe00777fff
  | 0, 6 => 0xa298b0c79fdfffffffffffe08128c00000007ffffffc301f5de1f7ed73
  | 0, 7 => 0x2982087ffe5e73cfe2f3945324b5ae9db1cf1dc1443cfedae7e7f0510
  | 0, 8 => 0xe3233f0514d7969759434a180a021a29a32879fcdef78c8cfc14775f5a
  | 0, 9 => 0x1cdcc0ff1919580000b495c6477ec0003d77d14dfbfd759434bf888000
  | 0, 10 => 0xfffc2887f6e1043cfe2f39c6467e01cdc00871ddfffe8a6bdbdc7767f0
  | 0, 11 => 0x3d77ffffffff8c8cfc1c770790e3bbffd79fc5e73fffbeb5e7f5fde
  | 0, 12 => 0xf3f83c800000000711000b4005a4ae323ff7f9fc5e70711301f4534c52
  | 0, 13 => 0x3b828801ddffffcfefffc0000000ffffffd0e220003fff2f38bac8100
  | 0, 14 => 0x1cdcc0ff9fc7e7ffd90a01e7f0510fffc28879fc5e717590309fff8510
  | 0, 15 => 0xfc449467fffb5cfcfefffe180c84201200807ffe5e70301f0de39b981a
  | 1, 0 => 0xc070307f6ffbff800f5d5e7f5f5aa298208000082978c8ffd5fffffff
  | 1, 1 => 0xf3f8288004c00428a6fdffc777ffafffc28a8001ebbe8a6bcb5c646fe2
  | 1, 2 => 0xa29820879fd7f7bfd90a014535e5afffcb8c71ddffeb8c8cfc01f7ed73
  | 1, 3 => 0x3d77f9fc5e700ee0a21c7777f8ffffffff1dd9fc073720380007aea
  | 1, 4 => 0xa29bf3d8001a18e8a6bcb5c6467e55d650d2d74ff9ec0009085e7f1718
  | 1, 5 => 0xa29af2d7191bf8c301d0c6baca1a0fffc2887e23ebbf8c80a00180e8e7
  | 1, 6 => 0xfffc2887f6ffbfe8a6bcbffece7e0fffc2880603a18c000251839b981f
  | 1, 7 => 0xf3fbbfe7fb3ffbffffbfbde5b169cfc47d778603a18f8eefff5e080000
  | 1, 8 => 0xfffffffa8b00613c10b59dfffe7f0009800879fd9fc3f11c5c0b88a0a5
  | 1, 9 => 0xc04401f9b05e33fffbeb4000180ff3fafef7191ffabfffffffe5b5ede
  | 1, 10 => 0xfc46d257f6ffbfffffffffc7777f8ffffffffffffffffb7bcb5ffff7fc
  | 1, 11 => 0x7821cbb3fd9cfc1e6c77ec
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 219 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 219 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 219 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 219 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 3 => 2
  | 4 => 87
  | 5 => 283
  | 6 => 163
  | 7 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xeec7ae3a930bac3e
  | 4, 0 => 0xc0b61079bf2fcc00be8715b4be2011dfbb5c5f54b759fd9bb2cdfeccb0aa3ae1ac1d2c99a9d72816a85005c3a7e7c184a66e851ba486b10da18dacfe9d5e8f229c32a18f9a45230d98e58be4967bce579010a5fb8f32b3788d52b98a8d4bd1fc867fa6bf7e362ba77bd0b15678db203878075ca06f43d51c6e670d51692456845bbfc42d5b1973ce5268ac274e5bb61f469b1cc445cfaea045ccd52d3ca5021737c1f277374916d0346f58b5317bf0d32e91038a2d5f0ba52d3962b12d33a8582606903f24a935692423b25f208620d4194d80c015a54dd6103b527c0baf4f1b08f1b5b1076f6d850617b1e3052860fb04fb4ee404d863df0211af1d002f7ce4
  | 4, 1 => 0xffe1bfb8ffa04375fe680474fc186b02f2504194f0e3306fefd5ea20ec5caaffebb7e392e902d755e539829fe417ec2ee0d33a91e0b95c3ddb5e50ced38a417bd34880b1d021623fcd625cc5ca7b7f07c9c60672c81ab858c564e051
  | 5, 0 => 0x43894f7742153587414a981e4122006640e2931c3e3348253b24a77e39063f4037f2033736152b5633bd75e8339d4547337d79df32fafaa631ed9f0531cca9f4316304a62e5475312def36912d33a8582aad2bfe2a685aec289078e8261cb16d25b960472423b25f23aa57a9233f3a9821f00b911ecff32c1d91b4fd1c67ee0b1b2faf0a1a3d9d91198afa6519672b1d191a3d1518211c6e14f818671417dcc713bf31a612213490117fa3d5107b046c0f066df00daadb050d44c9fc0c99170a0c1a55ad0a97b53a0924559508295c7307e349b505ca81eb05b44ef004fb4ee404d4737d03f38ac702012d3501c93a4d01c8eb570191b5b20085318b006f2ed4
  | 5, 1 => 0x88ff49d688af9a51886bd748876de1ea874426df8689eef685ec011a858032947f28cd6e7f0950ca7b5fe0e67a60f49278e87533789d004777e11e6476bd52b3761d2a197558f0a27460e194745954d171fceff471df12676d7683046d1ae5d06b6d2e206b50eb9b6add0f6b6a921d916a18ac9a68cfb5286657cf1965354bb862947fc362111c5d6110dec25c62d3585bec82db5b4516035b441153596cacad5898d05a580d53255734617856f4c69e563b4acf55bde37a54899d0d547203385320297752d7e41b52c5a8c25239e3c95137034b512dd5fe4d00c2bb4c93db9b4c44caa54c1dabda4a5df82d4a26b63b49fb52ee482203a6470ef8f4443f4aa0
  | 5, 2 => 0xbcf0050fbb7a2253bae035c9ba626884b9e4e823b94fd1d9b94478c8b8fa4c25b8e94a77b71a63afb70ccda3b6cffbabb548d958b4e09519b43381eeb3662a52b34378edb20a48a7b17f84a2b10656c1af8d38b4af2db92caee52259ae805a22ae62948aac1fffb2abab4b52aade67c1aa137c92a9a85b4fa8a81ed1a7b75b34a6dc3f39a3c9a1faa3475155a012a3fd9f3174549ec973069e7b792b9d075f3b9a44a59199a5797d98985bec985a3fee97e7330a962075dd95bc810195a2cace954f099594cf073694a60a9f93787a54931e2668923449c09070b0a2902ee17e8fa223a08f4240e98e6c59458c69f60a8b2eb7e78afdd2f78a42ac8389216adb
  | 5, 3 => 0xe90d8736e8faf81ae8ad359ce7bec0efe743299de73fdd39e6e30a73e68db108e62da666e53c4c87e4e262eee48dcfade48bc85ee386c55fe31800fde2a07c51e29b83bfe18ea52ddffd913ddd5d5476dc032654dbf77696db4ec04adb1c1704dae7bc75d98acbffd93eb035d82409ead7a932b2d601db27d56ed2a1d530cd1bd406bf1bd3efda67d28fae27d2339be4ce9ea68ecc91f86acc76b31ecb0c6776cae8a161c9a86c2dc91ea8dac8e4d72fc8c66d5fc85d54a0c84d10e4c829fb68c69ed2acc6330426c517b059c4af6c1ac492eaf1c46aab2ec429c6b2c3362fb1c14e5ba3c11668bbc0bde723c022e4a4bf09c304be8715b4be433de0be350009
  | 5, 4 => 0xffa04375fddc0404fda2d6a1fae4853af99c1c09f8e194f5f8c653f8f89158dff825fb64f7131d11f6dacc89f66642b2f5fbaaeaf5f0b983f45ca6aef424b3c6f2644c1ef2325634f152a0f1f0e41255ef86ff57ef332bb4ed4c6e84ebf79582eb817cbfea4b8723e959a300
  | 6, 0 => 0x586bdc5857a83da8547c4b6f54687809528e11454eef1ea54cdf4d914ad47ae34a8681084a7d491049fb52ee499d5af245093d40445e367d41c788de4082b7d03d28e4263a7cbc83364db460345db57f3086dc3c2d4f1bbe2c246c532bcc83902b28e93b2a0c749229a42bec2957f7c728d6cd9d2764099426d2e27b244abdba22dd9ca4227bf98620b8053b209953101f7fc63a1f7c0f2b1ea18bd81e19899d1dec13431c67ee0b1c40c5291b5608241a3d9d9117f6f5f7175bf37813afef9c1355d8d1133c174a12ad228512461eb010c692c60f826c250df60a700d746cc50d603d620d4f12330c99170a0b24fd1a083efdbb0838bf6e040787cf0043396a
  | 6, 1 => 0xccad6bd0c872f5e8c28d1a22c0914c90bea2891abe66fc16bd4a6355bcda4e93bc7c23c6bb3a59e8ba626884b89ae6efb849ed96b6ae9b28b4e09519b29a675cb199e6d8b0c2758faf9bf0daaf3f809fadf8727fac41e629a48f84a6a02e17639e144f3c9cef1a329a44a59199f2e1fe985b0f3a9564aadd94be8dba915cd87791288c2a90cb0ee88f4fdf338d99ad0a8be7ff488973a603889565868759c82787271ee186b9d330861b12ef818518768176b9758159b5297db42a847b5fe0e67aa9ae6b7139adce709df2ce6f018e5f6e2155f26d738d916cd73de56b50eb9b68e55670616ad6cd604830345f32b75e5dce554d5d17c2825c4358d95c33f5de
  | 6, 2 => 0xfeb5ff2afdfd34e7fddc0404fd6d7d12fc761294fc0dce55fafa2682fa9491ecf89ee378f6065acbf4d7710ff438b0cef36c5c33f34d38eeef945754eea04230ee6b2fdeed2bffb1ea4e3e79e959a300e36f554fe276f2b0e171decde106bd8ae0f17148dec720cedb4ec04adaa5b390d98acbffd88a11b3d70f1a9dd6177c6fd1229a47cff6be27ce8156b5
  | 7, 0 => 0xf438b0ce8159b529616ad6cd20b8053b12ad2285
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x61000000002100000000a1000000000000000000e10000000c41000000000001000000410000000c010000240c020000010c020000304c0200003004020000104c020000414c020000214c020000244c0200003408520000000c410100204c0200003008420000300802000040085200003000a20000310c020000300c420000300062000030004200003000e20000048c020000410c0200d440085300
  | 1 => 0x851000000040100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x3851c11cd20520930704b1ca0892012080471850840c2041
  | 4, 1 => 0x14a1134020854851d12041481460840812102081881013c5
  | 4, 2 => 0x72165455070411842021c73503544c5182
  | 5, 0 => 0x71c5d75da3575d86575dc5dc65d71b15a5d765a61a5d9617
  | 5, 1 => 0x65771735c70d69d65d5df65d6577d769971c69771e61979c
  | 5, 2 => 0x74d5d95d735f7175df65775781775771765979771c71b1d7
  | 5, 3 => 0x75c5d96dd7db71f7176977d77cd5de5dc5da7975d75db6d9
  | 5, 4 => 0xd775779965e71b69c5da65d6d865d38d79951c6d77195d9
  | 5, 5 => 0x79765c6576df5db69f69c6596176175dc79e65e5d771c65f
  | 5, 6 => 0x3575d965771d35c5dc71b5dd7db69c6595dd61a5d779765a
  | 5, 7 => 0x5dc5d981769f2596a021c71a5de5df65c71971c5e165b75b
  | 5, 8 => 0x1771e6d75df5da5d709a6d86976176597995df69c
  | 6, 0 => 0x71c71971981c7dc6997175d971e71c66171c6dc71c71b71c
  | 6, 1 => 0x65771c71c65965971771965c69c65971b7195dc71975c65c
  | 6, 2 => 0x71f65975971c65e79c65c71c65c65c65d71771c65c65a71c
  | 6, 3 => 0x6dc71c6dc7dc6597195dc71e65c71f71c79b71971d5dc65c
  | 6, 4 => 0x65a71c75971c71979965a71971c71c71c71c75c71f71c69c
  | 6, 5 => 0x1c7dc
  | 7, 0 => 0x1c71c71c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 1 => checkCutEntry dom_60 roots_60 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 76 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 76 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64)))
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
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_464 : ∀ i, 464 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_496 : ∀ i, 496 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 526 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 512 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 526 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 z5_240)))) (range_split (range_split (range_split (range_split z5_256 z5_272) (range_split z5_288 z5_304)) (range_split (range_split z5_320 z5_336) (range_split z5_352 z5_368))) (range_split (range_split (range_split z5_384 z5_400) (range_split z5_416 z5_432)) (range_split (range_split z5_448 z5_464) (range_split z5_480 (range_split z5_496 z5_512))))))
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
private theorem z6 : ∀ i, 0 ≤ i → i < 384 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split z6_336 (range_split z6_352 z6_368)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 30 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 30 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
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

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 9 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 16), (1, 5), (1, 17), (2, 18), (3, 7), (3, 19), (4, 5), (4, 20), (21, 5), (6, 7), (6, 22), (6, 38), (23, 7), (8, 24), (9, 13), (9, 25), (10, 26), (11, 15), (11, 27), (12, 13), (12, 28), (12, 44), (14, 15), (14, 30), (14, 46), (21, 17), (50, 18), (23, 19), (51, 19), (21, 20), (21, 29), (23, 22), (54, 22), (23, 31), (56, 24), (57, 25), (58, 26), (59, 27), (32, 48), (33, 37), (33, 49), (34, 38), (35, 39), (36, 37), (36, 38), (36, 44), (36, 52), (53, 37), (54, 38), (55, 39), (40, 44), (41, 45), (42, 46), (43, 47), (50, 48), (56, 48), (51, 49), (53, 49), (57, 49), (53, 52), (54, 52), (53, 61), (54, 62), (55, 63), (56, 60), (57, 61), (58, 62), (59, 63)]
def r1sG : List Nat := [0, 1, 1, 2, 3, 3, 4, 4, 21, 6, 6, 6, 23, 8, 9, 9, 10, 11, 11, 12, 12, 12, 14, 14, 14, 21, 50, 23, 51, 21, 21, 23, 54, 23, 56, 57, 58, 59, 32, 33, 33, 34, 35, 36, 36, 36, 36, 53, 54, 55, 40, 41, 42, 43, 50, 56, 51, 53, 57, 53, 54, 53, 54, 55, 56, 57, 58, 59]
def r2sG : List Nat := [16, 5, 17, 18, 7, 19, 5, 20, 5, 7, 22, 38, 7, 24, 13, 25, 26, 15, 27, 13, 28, 44, 15, 30, 46, 17, 18, 19, 19, 20, 29, 22, 22, 31, 24, 25, 26, 27, 48, 37, 49, 38, 39, 37, 38, 44, 52, 37, 38, 39, 44, 45, 46, 47, 48, 48, 49, 49, 49, 52, 52, 61, 62, 63, 60, 61, 62, 63]
def mpG : Nat := 0xfffffffffffffffff
def pool6G : List Nat := [60710286528528]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 3
  | 4 => 21
  | 5 => 124
  | 6 => 470
  | 7 => 671
  | 8 => 192
  | 9 => 17
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa7c144eb89835ff942d89263
  | 4, 0 => 0xe1a1b5f9ddfa641cd6f29ce4d5bdb045cda5377ac9b5248bae74778eabb9aa0486fa69e4830059687b983e5d650edc6e4e7724864b6781ee3fcc86473d081af01c687ddb195d513e15edee7d105ff221019eb15f
  | 5, 0 => 0x822e75998200a59e7dd3da1b78c43dc17395daaf7362d89170cd54626f158f2766348e576240cfe56100b81b5e8507195851ad4c4f96706f4f1bbf104e2415b64dea55244c39cd8c4ba5841b49b6b88f488ea9374559580f4539ecfd4482e253436b87814341613c3f6036833f4143cd3d721b633cf59fa73a4ec49d35a6a5d4349c84be3282ead32f85125b2f09053d29f808d029219dbd27818dc724af2f3f2410a150201083e11ef73f7d1e0705361d55b6571c24fdfd19d43f8717a4f11317431df91393f0ac12bac6250bd61daa0aa36814082ccb06061cd73f05aad1f904f590d7046d7dd6027dfb2601e3d66001a443ad019064a700f57368001d5cce
  | 5, 1 => 0xfe8f1f67fd904738fcedec55fc9693a6fa43068af9ebae8cf8967637f8149fbaeefbd83eecaadd74ec7d5d04eb31eab8e7d6b36ae194d745de0d1067d6aae8c1d2866842d0236e9bc9b5248bc97b9abfc45ecd67c457eadfc1caf614c178162bc0baa106c01330d9bf4dd0fabd038e41bc3ed511bc026b0dbbd32d90bb609462ba826ceeb8ce4d8cb4b7cc88b17c5fc7b168929ab1074fb2af60fb32a99afa21a8e9b8d6a8721746a733d840a2ff17439fd7d3999fa15a5d980300cd974f9686974bdbea97399e8a93cbd59393b4819d8ebad9268d7cf5878c2550a98af2cefd8ababbb7893bdc47874e8aa3864d66b7
  | 6, 0 => 0x205e640f1fe030491e71126b1e6099bb1e40bf711e06cafd1d22afa81b9d562c1a3b601d19f0853419ca548119af0e9618f7b4bb17b8a2fa177170ee1761af98175fc0c41713730917028e261666401416159fab160346691546d7421534539614f661e313ecf139124229c911f191b910d37d620f61709a0f4aea010f47b66e0ef055f90ee048c90e077a7c0d7d8ee90d446dc30cab67d30c6753a70c3b1c200bccdd8b0b368f5c0b1419d90a8560590a3ea53509ec054009c937c90950fac80942b70108eba2d908d7f62e08400b3e06b6b95906b1ddd306071a8105508df0054e9db304dc8ace0424eeca040335f303ecc48203c1d79e020c7536008ef8bf
  | 6, 1 => 0x4cb7f1b74c1b01824bdf236a4afed89d4a6ca5344a23a40847e7a2b847c3ae2e4763922b473265e84707790446d227f145f7fc1c457a83134575de2a443e78e9416a807c4124c9cb400c409e3fe41e243f9cc06c3f313b653df477883d1e19783cf59fa73c13cd5e3acde3bb3ac1ea403a9b6ad83946418237ec5b7936d632f336a6dd2233049af532dfb30932aa63c23225f99e3206e4bc3187159a312251a5302988832e5c26522dd5fe772cfca0b52c705ad02c0c12ae2bedc5d12b2cbe0a2ae135e92a24e02d2a08679c288899a12791efa12718898926ff6e5d265d94b5260bdf7625c887c425b7c6e8259d9ae02329397623186c1a22cd78f9227c8dde
  | 6, 2 => 0x70b02e3b6f64c0556f07b32a6edcc6466e3cbd376dbfd48f6ccdf4066cbe28646b402f5469d4070c69b94643698229126975486a694684f468fcbffe6745f6636569eabc64d7174b64712ca5635ebbd46204959761190f4560890aaa6059dc2c5fb165025f1c9e2a5e8d73da5d39c2045cf85b635b81552f5987f2eb595b41115929e664585e098b57dc9e70571940a0567058c25622c6bb55f2840454bb764b53eb08c252f5b5585238886252030fc051d568b751bee76f51a4f4b6515fcfc251583337512bfdef5128f5ba5105dfe65049e3c35019d2b74ff109394ff0d5544fc732c24f8270bd4f478d574ec582bf4e4c7e254e244a6d4d88d0384cc30de4
  | 6, 3 => 0x91b407999180cfe591658e529107cc8b90bd92a49092080d9061febe90122af38f96905d8f6a7ab58f4176b68f3f99948f3727828ee648d78ca0384e8c1aebb88b392fdd8b0fcf348a3daa5789f7ae2788eaf74788c1f73f8794bf8b86371c0b861e6006860c086c8546c14584e597f384748c578459466c825aade881bdaadf81acc5fc7f85c0f17db3ffd17d910eeb7d8764d97cec619f7cb0de5c7c9bc98f7b31fcdf7a09a79879f1ee44798a809f78cbb87478b75f0d78a303647871eb027846fe1e77ea73027637f2a27625546f76098a2975be51af754c8622752f982f752cf13774e8dd0b745170c37397e2387205640b71c7c50771b4dd1e719850ac
  | 6, 4 => 0xafed6e39afcd1345aee958dfae6eb40dae48495bacb588eeac146625ac0f5de0ab1326a0aab67874aa8e55faaa38ae80a9ef87dea7cf13d7a764d989a6389111a629458ca5c87ad4a5c365efa5a269a9a5781b91a3393f65a2ff1743a2d35713a1dcf61ba1bd1bd1a1806ac99f8e79029f6cd22d9f41cd6a9ee26ec89ea6c2f29e31851a9e2956589d549b989bcdb1869b9687a79b5bad729aa465dd9a4b590199a082ee9958fe1d99428cac99179fc899065e2897fe578a97d3c350979cddac979a14f19769b707964b3b9295b1a72f9597baec95180505944801b093f7343d93cc7aff93ca2cf2938dc2bc9363b98e933cb47192a69b20928e76b3923c2777
  | 6, 5 => 0xd3443281d3225edfd314bda5d2f6df7cd24da9f0d24ce725d1734113d1699588d0a27bbdcf814f21cf61d17cccc92d9cccb67022cc99befecbb7367dca5b9cd8c9a1d3e9c9683370c956d0f2c915bab1c90659b4c8c761bec8357b33c75cace6c703f850c62b8d05c60a7666c5a12d84c52b4f2ac3b3b1e9c36c3c6dc255b933c1dcf752c11a9098c10820e4bfcb92a9bef08d03be4ac341bc691f45bc666679bba463c7bb61a7a0bb301468baf41b99bae3eb25bac40a8dba4aa5d2b9720104b931e345b903f315b8b031a1b8743522b8234123b6e6a108b6a60560b64a8591b619c745b3e4cedcb378c19cb369e4f5b24e850fb1cf5807b1a27f24b01a55f8
  | 6, 6 => 0xf3613bbcf35ff75ef2e76623f2d68140f216356bf09a5574f025fc4fef8239f3ef743514ef715510eddb106ded32669aed04e5beed013a57ec5377bbec13d5a8ebac8da6eafd6f8deaf0ebb9ea77840fea548b26ea43782fe9e6c783e92ab96ae8abfd93e85e37a7e83bb1e0e749c85ce6b6a718e58d3c5ee56dbb38e5614518e5519088e5469d7ee51cfaece50cdcece4dc52b0e47a497ae3e92481e34d3b3ae1f00fbfe1ce3c1de0d94057e054a0c7dfed5a42dfc26d5edf6948c8de0461a9ddac5ce8dd197658dc7bdfd7dc5f14f4dc5c74c5dc37cbabdae60b48daabe456da774895d8e6f50dd746b826d67a91f5d581c8ddd494a32bd3dcdc38d3ca03db
  | 6, 7 => 0xfef23986fed7f13cfe7464c8fe17630efd57161ffd51cb71fd38ae89fc8edb50fbe3fa4cfa14b28bf9eba6c6f9c6f4cff9973a58f7e9730af7c408e9f7bccc32f75a5dc1f64d1d0cf5bd6a64f5851674f42c8a9bf3d97f6c
  | 7, 0 => 0x1b0cee2b1aa51f3a1a700ee019af0e9619587814181b6ec8178afc101783d36c1682538b167e6edb159e41e51585bdc9155737d0150a5ed514f979f214d6879912e6d71512dd25551231c29f120515361194d57e1168de38103915950ffd599a0fee403c0fc58b2c0fb172a50f47b66e0daeef0b0cd3e9650c7d955a0c2d1daa0b8dbacc0b7a8be00b70e1e80b56d81a0b1419d90a82b9610a49c2db0a02080a097b206e090b4afe08cb9ce108bad8740835910107983db606de02a206d33f7406b6b9590687481d065b83bf05ab6a7704e39b7a04d064d1049fa28c04715e160371beab02c7e1c60262b71c02463e4702038aea0097d0320053bc060010041b
  | 7, 1 => 0x30c2219f302c87ea2f20df522ef64b182ec3c8822e8c3ecf2e8223a12e65c3952e3e0f752d4ca52a2ce31b062cba42b42c0efdf22b6d142c2b411ce62aef02c72aed83162ad2a9b42a7f6c962961a883294cfc672920d6ee28e07b21289f0ccc282e0aca282a545327e640272791efa127872db927629bd02737a5c4268316fa2662215c261e0d3026135ace25fd7cc625bbaabe25897d4e25492096252f45e324fe8897249561be245634cc23da46b822a39c5a227289a02254b62c223fc74c21d28361211a35ef1fb5a0c21ecd9e481eb747531e85d81f1e6e6ef41e0058df1df4cffb1de93ccb1c5a69c31c37ab3d1b97141f1b653d0d1b59c8011b52fff3
  | 7, 2 => 0x4c07482c4b5a26174b550f714a04c69849b03c2b492238204910e1cf48fdf2d748f1dfcf489636af483be76747a44d3946f8474e467e11b745d1eda145b2546a45a4de7d457ce1024559b20f452dec8244af6d2d4430796e43ce667f4331e5a842f9159c426dd934414e706240a1669c3f313b653ec264da3ebb1d233e94301c3e294fff3e1a70753c7bdb083c2cf4da3bed95723b9f59253a2919be39f7320a39f5dedb39b1caaf393fefff393a51e6391f6c3e38ac10fc38a2f2913872f20837c41bdf36e6415536419409362670f83604f690356e1204348f27bb339a4d6d337098c03344a17a333fecef31f3ad76318e383a316e3c87315dcac230f8fd81
  | 7, 3 => 0x63d85e41632a33a46272417f61f7222a61ac3cee603fd0125faa2c4f5f7d4ca35f165cf25ef79c135e5c21de5e349bbd5dfc82eb5d8ff6bf5cf326195cb715065c4617e25ba845b75b6f09f15b60eb4b5b26af105aacd4df5a79a54a5a06035559c808ea59825239597840fb595bb8d459342ccf58eb41965896ffd45813abce5791a2b856ee1a7156d73f1f56aa0645561314cb55784b9c556da6c755215ad354cd266353a08b6b5388ee41535d66b753376968532862f0528cf08452652dd5524b30b652131f6c52084b2c51fb152a50d58166509cfade506c24dd4fe884164fbffb174fa06dfc4f0a1a614e42b01a4e10be834d4ce3d44d4c66a74d194e6b
  | 7, 4 => 0x79a458827941415e792a76d378c8bc00789e7b0c776cef35773a9c7c76e2cb02768bd090768b955476010ff07440f11774391d8f73e7ee567372295072a6222271ebea7c7199d05d717d774a70c6591f70827fab7050cc06703bd3727001ac806fc2e55f6fabc8ea6f847fa16f508a4a6f28c94c6eec8df16eb17b956e49775d6de2735a6d72199c6d1b550a6d025b646cfa59176c3d6c836c3bd3fd6bad69396ba3b7796b9b9cb66b54a6466ad5748f6a0ced6c69b06abd697efa2a68ff83c268ddca6367fb7ce467ea980167c5038567b2fdc567adb0e366f87fdc6661719b66606e586653a3d965e93dc0659a5792657a7d48655c4e5a6459fc4764499c76
  | 7, 5 => 0x8ff3586c8facd3798f909c258f6a7ab58f577a9f8f4ddcde8f006ca28ed6728c8d7e646a8d6fa4d48cdd34a38c7cbb378c0b0fa78bd8ba188baa2aad8b55b5f88ac8737d89dcda8889885b40883d2e4d88320b9e882c496a87f02f0b87c248c387a82a1f874a584a87299de48704a199860f74e385bc2eb18569583984278e4983365d708315c73282cf156e825b8c1e823fe56f81c08e9b81704eb88147aab08128a6b180d3e7548080ab1d805199b47fef01ff7fca39d47f80bf6f7f2619507f1dbf9e7eed37017e2a12b67dc7732a7cafc4267c83cce07bd9c1ce7baaeb9d7b477b657b2ee3df7a6fc3027a451b037a2be2bb79fd2fbd79ef6f1079c53e60
  | 7, 6 => 0xa4e99dc1a4d35194a4b1ae6aa4a016b1a45c0285a4461e23a406231da293f09fa23614c8a219d787a190e44aa14a8c27a101dc92a0c6aa12a0ba2447a0b0d0eba006866a9fd92c0e9fb4079d9f67cab99f0f5a519ea6c2f29e7937709e2dbe589d8462029cd4d4749caed7489c8009d79c0841379c029e899bb14be99b9703f59b6c59759b4776929a3963a499428cac9937be1a99179fc8990ffb6b9903f63698f5fe4c98ce462898c30bb0982a83cc98199ee9974fe9e99747c874971329b9970bd5bd95a98430959bf2999539ead69530276094d534a9940116c093e29c4493d933dd93c41c0193593a8c934ff48a91ffdd07919e26829180cfe59033b524
  | 7, 7 => 0xc32e9a76c2c898d9c29ce6f9c240546fc1d9b175c1438dfbc0ae4188c0a7fd53beb770adbeab9042bde1a13ebd801c7dbd481cb7bd3c0851bc55a6dcbb73d55abb61a7a0ba11dfdbb9720104b9238bb6b7f71baab7aa7e56b758a4ccb66db2f5b61a2cefb5ff4747b5449823b369e4f5b3562109b34d471eb320141eb2e61f3db2466a4cb165918ab1200722b0ecdc49b0a8c81dafec201eaf5a27acaf552038ae843760ade7ecf7ad88c7dcad7136f2ad3be70cacebc603ac86f3eeac695f0aac3c988dac2bb3aaac2a5629ab49c28aab04c9ddaadb85f3aa00588ba96554f9a930a090a7ff01ada76b4f4da6ea9da8a697cd48a63f4fafa574db23a54714f0
  | 7, 8 => 0xdbff3966dbace4cedb27b5cbda868036da2fc246da2eb777da211020d9a4f755d95bb36bd88d0844d7dd9946d7db0a89d7c698f7d7c3a15ed6e7a459d6a4388cd6454c3ed5fede1cd57fac65d51f7162d4f28896d4f171c4d4ee9b61d4717dc1d4182d04d342b7c3d2f274dfd257e8b9d1e29601d130e37ad10ba971d0eb3043d068c94ad024b51ecfd785f5ce9c09acce95b829ce01d926cdf8babbcd197cd1cb975c33cb7c3922caea07e8cae7dc61cac3da2ecaac0d7dca546425c9c03996c8357b33c75cace6c746e14dc6d90c65c6af14d6c6357f08c62abf24c58dfe2bc5825014c4f8863fc49fc19cc46e9559c413c02bc405f0aac393d79fc34137aa
  | 7, 9 => 0xf2091ed0f1de31ecf1338859f0ba83bff0b6b375f0aa7ab3f09b91cef0666687f0029d09efdaafc1efafc2ddeeddbb15eed81a63ee80ce0bee6fe928ed454e83ecc5cb2aebffce6feb7e1f2aeb584f55eb295266eaf82623eae36aa4ea4107f8e985868ae984f115e8f7f07fe8b32ee1e84e85b7e84b7d82e818f2fae7baf5ffe77177a8e72b30e1e6029dcae5e1b3ece542f83be4c24696e4a90531e46f7636e44e9058e398d376e37a1297e33d894ae32ad76de2f9a903e2de9862e2d452cfe287ab1be1e4d452e06f8279e054a0c7e02abc3be00dbdb6dffb111edfce52b2df4f26fbdeeb28eddeb1fadbde91cd35ddde2f58dd22f5f6dd06e3d7dc9865f2
  | 7, 10 => 0xfffea3a6ff7f6c7ffecb1094fea4321afe554becfd93ab53fd08c5effccedd08fcaa14ddfc8c7284fc485e58fbc60337fb16a3affabfb2e6faa3a2ccfa4e962df8995312f82e5cddf82aba96f7c46fa3f6af865bf5ae1a73f4c930adf4329316f41c0488f3e6b4a2f2f55546f2cbede1f2a525acf29802e9f25261f5
  | 8, 0 => 0x52652dd55111b384509cfade4cae6cf64b550f714b43cfa048a30f4845d1eda14541e84844aae86241e4c45341817bd4409f8ab43fc0243e3f11611b3ce7d84a3cc117773c8ae61d3a9cdd1a3a2919be387f886f37a8b67b352ef43834bd92e330c2219f2c9d909e2ad2a9b42a5066c52956deea28a5bcb426c74c06250036df24ba3ed622d42c942232fccd2085ba6f1eb180c41d291e511c7f660e1c1a73291ae554351a51558f186b8f5c180f157b17b1544817802805147be17a14755aa7147387c8131d3b5412cd736512b5374512895f3911b6e00f108a262d0ecd7e060e9187990d2e3d660c5bdf350a9f6c03093db68006d33f7402c7e1c600f97fa3
  | 8, 1 => 0xa38fee89a304b735a0c6aa129f57d0349f574e1a9e34edaf9d717a869cee05e09c33cacc9b0132a195ed985c95546bd093a06ffc92e1305c91ffdd0791e23aae911bcb6190c13cd390970119906c6bd98f95124e8d8425078d29a281877f470c860042dd84013fe783b31a7d81f4635f8128f3f3804dee4d7e4db8a97dc3c7c37b9abeb87ab727867a98c065779b444e752fd4817278be206fef2b266d42739e6d16df326a75398c69415288690b8184684ad96a6640f86d65be91746430b85d6371691461fe340660f5b64260c081b7603fd0126001d5a75fecffb25b8b47325a0f56b1595bb8d458bcfd23572b3dcc560409b255fdc57d552f3dc753ad13b6
  | 8, 2 => 0xfffdfc59fc4e4806fabb6945fab21684faa3a2ccf8437cc5f6b00b97f542c7dcf42e45c1f3c7c4c5f28c5bebed6973f8eccf062fec43e29beace13c6eac36ef1e9f6ba3be7baf5ffe6918e0be286305de2760958de53bb01de139a83db27b5cbda70651bd7c3a15ed6a4388cd5f72ec6d5be2d13d20f18d0cedaf033ce63f497cdc8ba32cc3c097fca8c625dca5896e9c98e47ffc8bac5fac6457565c634e73dc5825014c3d7ebcbc2100adec18ac36bbe769f18bdf4d4f6bc41653bbbb7e986bb32f41db96ac126b9653685b7f96484b7aa7e56b1838f47ae9fb3e9ad7136f2acd99b96aba7945fab858806a9ffad1da9bb98f1a832ed7fa6ea9da8a6bea662
  | 9, 0 => 0xfe971ab2f61649e1ee12c54de5f2c308d43a869fc02871debc1d1430b40748eeb03b1c5fa42346308ff96af677cbd18246d957713f5575473d084ce719570811167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf1f0f1f5f5f5f5fffccffff0000ffffff00ffffff00fffff0e0f0e0a0a0a0a00000ffff0000ffffffff0000ffff0000ffecffeca0a0a0a0f000f0f0f000f0f0
  | 0, 1 => 0xfffff0e0ffffa0a0f0e00000a0a00000a0a0a0a0a0a0a0a0ffeeffeeaaaaaaaaf0f0f0f0f0f0f0f0ff00ff00ff00ff00ffccffcc00000000ff1fff1fff5fff5f
  | 0, 2 => 0x300030f0f0f0fff0fff0fff0fff0ffffcfffcf0f0f0f0aaaaaaaaaaaaaaaa0f0ff0f00f0ff0f0ff11ff11ff55ff55fffc0000f0f00000fffcffccf0f00000
  | 0, 3 => 0xafafaaaaafafaaaaffffffff00000000cccccfcfcccccfcffffff0f0fffff0f0f0f00000f0f0000000330033ffffffff0f0f0f0f0f0f0f0ff0f00f0ff0f00f0f
  | 0, 4 => 0xffccffccffccffccffccf0c00000000000110011555555550010001050505050f0f0f0f000000000afafafafa0a0a0a0fffff0f000000000cccccccccccccccc
  | 0, 5 => 0xafafafafafafafaf00000000ffffffffff00ff00ff0fff0f00330030fffff0f0ff00f000ff00f000ffffffccffff0000f0f0f0e0f0f0a0a0ff0fff00ff0fff00
  | 0, 6 => 0xf0f00000f0f0000ff00fff0ff00fff0aaaaafafaaaaafafffff00000000ffffff00ff00ff00ffffffffffffffff0000ffeef0e0aaaaa0a000ff00ff00ff00ff
  | 0, 7 => 0xffefffefafafafaf0f0fffff0f0fffffff0f0000ff0f0000f0f1f0f1f5f5f5f5ff00ff0fff00ff0faaabaaabafafafafaaaaaaaaafafafafffff0f0fffff0f0f
  | 0, 8 => 0xafafafaf00000000ffccffcf00000f0fcccccccccfcfcfcffffefffefafafafaf0f0f0f00f0f0f0fff03ff03ff03ff03aaabaaabaaabaaabffee0000aaaa0000
  | 0, 9 => 0xf0f00000f0fccccccccccccffffff00ff33ff00ffffffffffeeffffaaaaff00ff33ff00ff33ff03ff03ff0fff0f0f0e0f0e0a0a0a0af0f0f0f0a0a0a0a0
  | 0, 10 => 0xfffffffffffff0f000000000fffff0f0ffccffcf00000000ff0fffffff0ffffff0f0fffff0f0ffff0000f0f00000f0f0ffffffff0000ffffffffffff00000f0f
  | 0, 11 => 0xccccc0c0fffff0f0ffff000000000000000000000000ffffffffffff00030003ccccccccccccccff5050555550505555f0f0f0f0fffff0f000000000f0f0f0f0
  | 0, 12 => 0x33003300330033afafafaaafafafaaffccffcfffccffcfaaafaaafaaafaaaf00ff00f000ff00f0ccccccccfffffcfcccccccccffffccccfffffffff0f0f0f0
  | 0, 13 => 0xf0f0f0fff00ff00ff00000000000000fffffff0f0f0f0c0f0f0f0c0afafafafafafaaaaff00ff00f000f000f0f0f0f0f0f00000ff00ff0fff0fff0f
  | 0, 14 => 0xfffcfffcfffcfffcff00ff00f0000000ccccccccfcfcfcfcffffffff0f0f0f0fffafaaaaffafaaaaaaaaafafafafafafffff0000f0f00000afafa0a0afafa0a0
  | 0, 15 => 0xf0f0f0f00000000aaafaaaaaaafaaaaffcfffcf0f0f0f0fff00ff00ff000f00ffcfffcfffcfffcfff00ff00ff00f000fffffffff0f00000f0f0000000000000
  | 1, 0 => 0xccccccccfcfcccccffccf0c0ffccf0c000ff00ff00f000f0ffccffccffcfffcfffffffff00000033ffffffffafafafaf3333333303030303ccccccccffffffff
  | 1, 1 => 0xffffffccffffffcc00ff00ff00f000003333333300003333afafafafaaaaaaaaffffafafffffafafafaf0000afaf0000ffccffccffccffffff00ff00ff0fff00
  | 1, 2 => 0xff00ff00af00af00ff00ff00f000ff00ff00ff00ff00fff00033003000330030fffffff0000000000003000300030003aaaaaaaaaaafaaafff00ff00ff00ff0f
  | 1, 3 => 0xaaaaaaafaaaaaaafaaaaaaaaafafaaaacccccccccccccfcfcccccccfcccccccfcccccfcfcfcfcfcf0000003300000033ffccffffffccffff00000f0fffffffff
  | 1, 4 => 0xfffc0000fffc00000000ffff00000000ff00ff0fff00ffffcccccccccfcffffffffcffccfffcffccfffffffcfffff0f0cccccccccccfcccff0f0f0c0f0f00000
  | 1, 5 => 0xf0f0a0a0f0f0a0a0cccccccccfcfcccc5050505055555555afafaaaaaaaaaaaa00ff00ff00ff00f000ff00ff00ff0000ffff0000fffff0f000000000ffff0000
  | 1, 6 => 0xfff0ff00fff0ff00cccccfcfccccffffffffffff0000000f000000330000fffffffffffcfffffffcff00ff00ff0fffffccccccccccccfcfcaaaaaaaaaaaaafaf
  | 1, 7 => 0xffffffffff00ff00ffffff0fffffff0f00000000000000fffffffff0fffffff0fff00000fff00000ffff0f0f00000000000000000f0f0000fff0fffffff0ffff
  | 1, 8 => 0xf000f000f000fffff00000f0f0000000000000000f0f0f0f0f0f00000f0f0ffff0000ffff0f0ffff0fff0fff0fff0fffffffff0f0f000fffff0f0ffff0000
  | 1, 9 => 0xf0f0f000f0f0f00ffafffafffafffafffffff00ffffff000000ffff0000f0f0fffffffffffffff00000fff00000fff0000000000f0fffff00000000f0f00000
  | 1, 10 => 0xfffff0f0f0f0f0f000000000000f000f000000f0000000f0f0f0ffff0000ffff0f0f0fff0f0f0fff000000ff000000ff0f0f000000000000f0f0f000f0f0f000
  | 1, 11 => 0xf0f0f0f0f0f0000ffffffff0f0ffffff0f0f0fff0f0f0ffffffffff0000f0f0fffffffffff000000000ffff0f0fffffffffff00fff0ff00fffffffff0f0ffff
  | 1, 12 => 0xfffffffffff0ff00ffff000fffff000fffff0f0fffff0000ffffffffff00fffff0f0f0f0f0f0ffffffffffffffff0f0f000f0000000f0000ffffffff0f0f0000
  | 1, 13 => 0xffff0f0f0f0f0f0ff0f0ffff00000000f0f0f0f0f0f0f00000000f0f0f0f0f0f0000000f0000000fffffffffffffff00000fffff000fffffffffffffff0fff0f
  | 1, 14 => 0xf0f0f0f0f0fffff00000f0f0000ffffffffff00f0f0f000f0f0fffff0f0f0f0ffffffff000000ff0000000000000f0f0000f0f000000000000f00ff000f00ff
  | 1, 15 => 0xfff0fff0fff00000ffff0000fff00000ffffffff000f000ffffffffffff0fff0fff0fff0fff0ff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x60504301000330201003
  | 4, 0, 0 => 0x2090a074020916044060a0403402090504402150a074090a1413402060a04402091204402110a04402100a0440f090a0e409000d0340c06050b4020908044090a07034020908074
  | 4, 0, 1 => 0x90a18144150a04034020a041740209000d4090504034
  | 5, 0, 0 => 0x20c090a295020928141951e270a1413502260a1419502150a0b25502090a0b245020a2320225210a18201450a14191a03502090a1b0450905141903502090a1f1951e0a181d1451c0a1b141a50c090a1903502150a0b045
  | 5, 0, 1 => 0x1c02090a04502090a0b0751e182014305090a2f1903509161419035020a0b2f1a50a1820142e500090a0403402160b141a5020c09160b502092d0b145020a0b142c50c060a0b0351e2b201413502150c0a0452a09050b145
  | 5, 0, 2 => 0x2090a0b395020c090a07502090a040e502090a0b355020c0a0b17538090a1437509360b140351e0a182035502090a04075050b141a03534330b201450c09050b0353209050b1451e0a20141350231090a0b5090b0014035
  | 5, 0, 3 => 0x1e2b1820145023f090a0b51c090a143e51e270a1814502150c0a19502093d0b14502090a3c255020c090a3c502093b0b14502090a042551e3b182014502090a0b3a50209330b145150c0a0b0351c260a1b1450209160b2f5
  | 5, 0, 4 => 0x2460a0b145210a2014135090a0b250350002150a044020a434514502090a0b1f5020a2f191a50244090a045021614191a5090a0b040350a43201403502090a04035020c09161950209420b14502090a0b4150240090a045
  | 5, 0, 5 => 0x22d432014502090a19255020905141954c02090a04502094b0b1450209162f1950609050b14502090a0419502100c0a0b502094a0b1450f02090a045020c090a4950209280b145020a48204750c090a040351e0a1820145
  | 5, 0, 6 => 0x260a0b140355109050b14502093d14195020c060a0b5500a1820145090a1b144f50002090a0741e201413305090a0b2f035340a0b4e1450209120b2550a2014132e502094d0b145020c09120b509160b1403502110c0a0b5
  | 5, 0, 7 => 0x209360b1451c0c090a1b502553b0b14502050b141a50209540b145340a2014195020c09050b5090a531452502090b00145023f090a1954c40090a0b5020a4320395
  | 6, 0, 0 => 0x1e020a18201460002150c0a0b55e0a2014195d65c02270a0b1461e380a20143761c211b20143061e020a0b5b14602440c090a0b61e020a205a196020a5920145865702090a0b14602270a2f192e6020a20141956650020a20141961e0a0b4514036020a0b141a036
  | 6, 0, 1 => 0x215090a141961e0a0b1d140361e0b20146303602090a1419376020a0b62142e62102270a1419621020a202f1961e020a61141961e0a0b182014660020a23451461e020a0b203561e02273d0b1460a0b202f032e61e0a201f19036020a0b5f142e61e020a4e14196
  | 6, 0, 2 => 0x1e020a206b1961e026a0b202f61e020a0b2f67602090a0b6914621022b20141960a1b20144f2e6090a0b1b140361e02680b201461e1c270a143e62b0b2014032e61e0b202f300361e02160b146761e020a20661961e02653b0b146020a0b20642e61e020a0b20396
  | 6, 0, 3 => 0x1e0227420b1461e020a0b207261e02270a0b4161e1c2b20143e61e022b0b202f61e1b2014304f61c710a23201462a090a0b140361e020a0b20706020a2320396f63802090a0b1461e02330b201462709050b140361e026e0b4e146020a0b20146d602090a0b6c146
  | 6, 0, 4 => 0x21020a0b1d1460a0b7514032e621020b20146361c1b2014302e61e023b0b20146020a0b14191a61e2d0b20140367402090a0b1461e020a4514196020b2014305661e02730a0b20650020b2014306020a0b4e142e6020c090a0b1961e026e202f19657710a2320146
  | 6, 0, 5 => 0x1e1c7a1b201461e0a1b20354f61e020a1d141961e020a0b202261e022d0b451461e02201419636791c0a78201461e050b146703660022d23201461e02270a0b1f677090a0b140364c020c090a0b61e1c761b20146090a0b140352620141930032e61e020b4e14306
  | 6, 0, 6 => 0x32090a0b140361e02090a2f1961e0227280b146020a0b45142e62a02090a141961e1c0a20143e60a532014522e61e020a0b207e6001e0a20141351e02091614196027d090a0b1461e027c201419650020a0b2035602090a1b14196022b2014192e6027b090a0b146
  | 6, 0, 7 => 0x20a0b1d142e60209160b14196020b2014632e61e022d2014196500a2014190361c0a1b80142e61e020b4514306020a201f192e6020a0b80145661c0a1b2014566501c0a1b201460002090a0b0451e5320143052600020a43201451c090a0b14036740a20147f036
  | 6, 0, 8 => 0x2090a0b25502090a0b2f196000209050b1458302270a0b14682020a0b20476020b202f302e61c21270a1b1461e0227162f1961e02201f193061e3b1b20144f61e020a0b148161e02330b4e1465e330b20145d6020a7514192e60a801419032e60210090a0b146
  | 6, 0, 9 => 0x1e020a0b871460211090a0b1461e020a802f19650023b0b201461e27160b14036001c090a1b1451e0a0b20390361e020b1d143061e860a0b140361e022705141961e0b2014850361e02840a0b1460277090a141961e0a0b20350361e02274b0b1461e02650a0b146
  | 6, 0, 10 => 0x3202090a14196022d0b20142e602270916141961e0a1b20141361e0a208c190361e020a0b4539600020c090a0451e330b20140361e8b0a0b208a660020a23203961e0289330b1461e02880b20146325e330b201461e270a0b2f03600090a14190351c212b1b20146
  | 6, 0, 11 => 0x1e2b1b20144f67902090a0b14602270a0b145665002270a0b1461e3b0b201403621020a0b203560227050b142e60a0b6114032e660090a0b140360a0b4e14032e61e020a0b1d3560227090a2f1961c02090a141961e020b20148e6020a0b148d2e61e270a1b144f6
  | 6, 0, 12 => 0x50022b0b201461e02860a141961e022014198561e1c0a1b1d146020c090a0b1b61e020a20351961e1c1b20146361e02273d14196270a1419032e60a202f19032e61e02900b201461e0a1820144f60206090a0b1461c270a1b142e6020a0b802f2e68f090a0b14036
  | 6, 0, 13 => 0x1e020a2f1967657210a1b201460002090a0b2f5210a2014190361e020a0b209161e202f1930036020a4320146f61e021614196761c2b1b20142e6020a0b1b141a61e020a20391961e0a1d141903602090a0b144f6511e27050b146000209160b145022b0b2014566
  | 6, 0, 14 => 0x380a2014372e61e0a20143e13621023b0b2014602090a530b1461e022b202f1961e020a0b6214602090a0b149261e023b0b1d1461e02270b001461e022d0b203961e020a0b5f1461e020a20701963802090a141961e02332014196325e0a0b202f61e026a202f196
  | 6, 0, 15 => 0x1e960b20140361e0a1b20144f61e0227540b1467402090a14196020a6114192e61e1c6e1b201461e02730a201961e02950b20146020a0b20352e61e2b0b201403600340a0b201456002090a141961e270a531452660020a23202f61e020a0b14946930a0b2014036
  | 6, 1, 0 => 0x1e020b203530602090a0b149a6000c090a0b0351e0227360b1468f02090a141962a090a0b1b1460227160b142e61e6e2014190360299090a0b146020a0b20392e61e1c0a20141361e026a0b451461e382014373060a0b2014039861e02970b202f61e023b2014196
  | 6, 1, 1 => 0x2330b20142e61e020a0b209e61e020a20221961e020b20393061e020a0b9d1461e020a0b9c1461e020a0b205a6000a0b141a0351e2705141903602270a0b2f2e6020a0b201456650020a0b201461e02270a1f1960271090a0b1460009050b140351e020a0b9b146
  | 6, 1, 2 => 0x1e020a0b2066602090a0ba01461e0a0b20141361e0a0b7514036027d090a141961e020a2014136001e0a182014502090a0b143761c210a20143e621020a0b202f6027b090a141961e020a0b209f6210b2014300361e0a0b201f0365102090a0b1461e020a0b4e146
  | 6, 1, 3 => 0x1e02a50b201461e020a0ba41461e1c090a1b1461e02890a0b146020a0b43201461e020a0b206b6023b0b20142e602a3090a0b146a202090a0b1461e02272814196020a4514192e61c020a0b141a61e0209050b1461e020a0ba11461e022b0b1d1461c020c090a0b6
  | 6, 1, 4 => 0x1e0a20143e4f61e1c0a1b2035606090a0b14036020a0b62145661e026e0b202f61e0b2014aa036020a2014199861c5e0a69201461e02272d0b146a90a0b2014a8627050b14032e61e022b20141961e090a141903602a7090a0b146510a201419a6693020a2014196
  | 6, 1, 5 => 0x60020a43201461e27161419036500a1b20144f602090a14190361c090a0b1b14600020a14191a51e0a2035190361c02090a1b146575e0a69201461e020a0b451461e1c860a1b14682020a20471960a232014036f602202f19302e600020c090a1951e0a532014526
  | 6, 1, 6 => 0x1e020a75141961e0a181b20146020c090a0b0461e023b0b203561e0a8014190361e02842d0b1461e020a0b1d1461e020b20146361e020b2014ab61e270a2f19036020a2345146f61e1c0a1b801461e760b20140361c0a20143e2e62102201419306090a0b1419036
  | 6, 1, 7 => 0x5e0a0b4e145d6340a0b20145d674020a202f7f61e020a0bae1461e0a201437526022709050b1461e0a0b20640361e0209160b146090a530b14036022d2014192e61e7a0b20140361e270b00140361e020a20ad1961e020a20ac1961e1c20143e3061e8b0a208a196
  | 6, 1, 8 => 0x20a0b87142e6020a0b201f2e61e38270a14376020a802f192e61e27360b140361e380a202f3761e02201419aa627090a141903699090a0b140361e3b2014190361c27090a1b1461e02090a0b2f61e1c3b1b20146321e27050b146020c090a0b256020a0b14812e6
  | 6, 1, 9 => 0x1e0a0b4e140361e0227160b2f61e020b201f3061e02270a0b396330b2014032e61e020a0b148d602090a0b141760002091614195325e0a0b4e14632340a0b201461e02270a0b3561e022d0b201460a0b201403566500a0b201403602090a0b146f6000002090a044
  | 6, 1, 10 => 0xb302090a0b146022d2320146f615090a0b140361e02050b146761e02b20b201461e022b0b203561e020a0bb11461e0276201419621270a0b140360002090a2f1951e0a0b61140361e026a0b203961e020a0b20b0651090a0b140361e020aaf202f602090a0b14526
  | 6, 1, 11 => 0x1e027a2014196931c0a1b201461e6a2014190361e0a141967036212b0b20140361e09050b140361e0a1b1d144f61e1c6a1b201461e0227330b1461e1c0a1b146761e380a53201461e020a0b802f6325e0a202f1961e1c0a1b202f602090a0b14b4602090a0b145d6
  | 6, 1, 12 => 0x1e0297202f196020c090a0b036b5020a0b201461e2b2014190361c0a1b2014986022709160b1461e1c0a1820146020c40090a0b61c02260a0b14650020a0b1d1461e0a0b208c03602090a0b143e61e380a201f37602340a0b20146210a1b20144f61e020a48202f6
  | 6, 1, 13 => 0x2271614192e60227090a0b2f6020a2039192e60209050b140361e02273b0b1461e020a0bb6146
  | 7, 0, 0 => 0x1e380a2014376791e02270a0b147821e020a202f197020a201419032e71e020a202f8a1971c0a0b1b20142e7601e6a0b2014037025e0a0b20145d7321c5e0a0b20147321e0a0b2014037601e270a0b140371c020a1b20142e71c21022b0b201471e1c02270a141971e1c020a202f19700600a232014036
  | 7, 0, 1 => 0x1e020b20148561e0a530b1b201471e020a2014196f76074020a0b20147001e020a0b2035600270a0b14032e61e1c021b20143071e1c022b20141971e1cb70a1b201471e026e0b1b2014757325e0a0b201471e8f270a0b140370a0b201419032e7020a2014192ea8700020a8014192e61e1c0a0b2014037
  | 7, 0, 2 => 0x210a0b2014036000002090a1419532020a0b2014a871eba020a2014197511e0a2014190371e020a2014195271e0b20141930037601c020a23201471e02270a0b144f7001e0227160b1461e020a0b2014b97001e020a0b203961e02201419300371e1c0b1b20143071e02b80a0b20147571e0a0b2014037
  | 7, 0, 3 => 0x325e0a0b6920147bc21020a0b201471c02270a0b142e7001e02330b201461e022b0b20144f71e020a2014195d71e022d0b20146f700325e0a20141960a530b2014032e71e020a0b202f7f702bb0a0b20142e71e0a201419370375760020a23201471e026a0b20141971e020a0b1419677001e02270a0b2f6
  | 7, 0, 4 => 0x1e380a0b20140371e02270a530b1471e020a5320145271e1c020a0b1d1471e02270a0b149271e530b2014300371e0a0b6920140371ebe020a20141971e1c020b20146371e020a0b2014bd71e020a0b202f2e71e022b0b20141971e3802270a141971e8b020a0b202f7001e020a208c1961e38020a202f197
  | 7, 0, 5 => 0x601e02270a14197601e020a202f19700020a0b61142e61ec3020a0b201471e1cc20a1b201471e02280a0b20147020a0b20142e6f7c11e020a0b201471ec00a0b2014037006002090a0b1461e0a0b1b20143771c022b0b20142e71ebc020a2014197bf79020a0b201471e020a20143e1971e0a530b2014527
  | 7, 0, 6 => 0x8f02090a0b1461e1c020a20141971e02160b2014c771e02c60a2014197001e6e0b20140361ec20a2014190371e020a0b2014c57601e026a20141975721020a0b20147741e02270a14197741e020a202f197001e023b0b20146020b201430032e71e02090a0b1b1471e020a0bc4201471e026e0b20145d7
  | 7, 0, 7 => 0x791e020a0b20147571e020a20141971e0271270a0b147001e27050b14036025e0a0b69201471e02270a0b149a70002270a14192e6741e0a0b201403700020a202f192e61e020b2014306f71e020a0b2014c871e8f02270a141971e020a0b201f197510a0b2014032e7020a0b2014522e71e0299270a0b147
  | 7, 0, 8 => 0x601e020a0b451470021020a2014196001e02202f193061e1c380a2014197511e02270a0b1471e02160a202f197511ecd0a0b201471e020a0b2014cc7511e0b2014300371e020b201430527cb1e020a0b20147020a0b20142e5d71e0a0b201403ca70a0b2014032e5871e02716a0b201471e020a0b2014c97
  | 7, 0, 9 => 0x1e020a201419d171e020a0b1b80147bc020a0b20142e7020a0b20143e2e71e160a0b20140371ebc020ad0201471e020a0b20144f71e020b2014305d71e02270a0b143771e020a0b202f3771e020a201419cf71e1c026e0b201471e1c020a53201471e02ce0a202f1971e027b270a141971e02050a2014197
  | 7, 0, 10 => 0x321e710a0b201471e380a0b20144f71e020a0b2014d571e020ad40b201471e020a0b2014d371e020b20143e3071e1c020ad0201471e02a3270a0b147c20a0b2014032e71e020a6920141971e0a1b2014190371e020a201419d27001e1c0a20143e61e020a23202f19774025e0a0b20147571e026e0b20147
  | 7, 0, 11 => 0x1e0a0b20143e37751020a0b20145d71e020a530b2014757020a0b20142e71e1c710a0b20147020a0b8014032e71e020a0b2014d671ec0020a20141971e02a7270a0b147a9020a0b20142e71e02c2160b20147001e090a0b1403600510a0b2014a661e020a0b20396f71e38020a2014197791e02760b20147
  | 7, 0, 12 => 0x2050a0b20142e71ecd1c0a1b20147571e020b20143071e1c020a20143771e026e0b6920147601e020a20141971e020a0b6114a871ed70a0b20140370227090a0b1b1470000020c090a0b5571e710a0b20147020a590b20142e7020b201419302e71e02c20a0b202f7001e026e20141961ecd02050b20147
  | 7, 0, 13 => 0x1e1c02090a0b1471e02270a14190371e020a0b2014da71e020a202f190371e1c270a0b1b1471ecd0a201419037020a2014192e5870002090a0b140361ed9020a0b201470000020a0b141a51e1c02270a1b147020a201419372e71e020a0b201f3771eb80a0b2014037d81e020a0b20147741e020a2014197
  | 7, 0, 14 => 0x20a0b6920142e71e020a0b7514587dc1e020a0b201471e02201419373070a0b1b2014032e71e023d0a2014197020a0b2014d22e73251020a0b20147325e0a0b20140371e025e0a202f1971e270a0b14190371e02710a0b201471e0a0b202f19037db1e020a0b20147001e020a0b201f61e0a20141903527
  | 7, 0, 15 => 0x1e1c02860a0b1471e0b1b201430037de1e020a0b20147bf1e1c0a1b201471e1c020a0b20357511e020a0b2014738020a0b20142e71e1c2b0b1b201471e0a0b201403a87001e020a0b75146001e0a0b8014036511e050a0b201471e020add0b201471e02330b20145d71e1c022b1b20147601e022d0b20147
  | 7, 1, 0 => 0x600a0b2320140371e026a0b1b201471e020a0b1b146771e270a530b140371e020a202f471971e38020b201430702c20a2014192e774020a0b20147f71e0a5320140352760020a2320140371ebc1c0a1b201471e1c0a1b20143e71e020a0b1b202f7bf1e0a2014190371e020a1b20145271e020b692014307
  | 7, 1, 1 => 0x1e0a0bc42014037321e0a2014190371e020a0b2014e1779020a0b23201471e38020a201437774020a0b20142e7321e02330b201471e210a0b2014037001e02090a141961e020a0b0020147e01e020a0b201471e020a0b2014df7321e1c0a1b2014750020a0b20144f71c210a0b20140371e0a20143e19037
  | 7, 1, 2 => 0xa0b201403522e71e99270a0b140371e1c0a20141903702270a0b14032e71ee6020a0b201471ee5020a2014197001e020b2014aa60027090a0b14036e41e020a0b20147020a0b8014192e71e380a0b2014377cd0a0b2014032e71e022b0b1b201471e020ae30b20147e21e020a0b201471e1c020a0b80147
  | 7, 1, 3 => 0x1ecd020a0b202f71ebcbb0a0b2014721020a0b20140371e026a0b20146f70a0b2014032e5d7791e0a0b2014037e81e020a0b201471e02540a0b201471e02270a0b146f7020a0b20142e5676074020a2014197741e020b201430700020a2320146f61ed7020a2014197571e1c0a1b20147e71e020a0b20147
  | 7, 1, 4 => 0x1e050a2014190371e02050b2014d271e1c023b0b2014732025e0a2014197511e270a0b140371e02270a0b14527321e6e0b20140370002090a0b141961e020a0b2064c771e02360a0b20147001e022716141961e0a0b201403cc7001c210a1b201461e020a201419a671e0b2014300352702160a0b20142e7
  | 7, 1, 5 => 0x1e02270a0b145d71e020a201419a871eb302270a0b147001e020a80141961e0a0b7820140371ecd0a0b20145d71e1cbb0a0b20147ea1e0a0b20140371e020a202f197f71e0a0b2014034f71e020a0b2014e97325e0a0b20141971c0227090a0b1471e1c0a532014037001e02270a2f196020a1b2014192e7
  | 7, 1, 6 => 0x1e020a0b2064660020a0b2014587bf1e020a0b202f7001e6a0b20140361e020a0b2014ec7001e0a0b1467036601e020b201485779025e0a0b201471e0a0b20147f037320a0b2014032e71e021b2014193071e020a202f192e71e8b020a202f197001e0a0b202f0361e020a0b2014eb71e020a0b208c197
  | 7, 1, 7 => 0x20a2014192e6f71e21020a20141971e026e0b2014037001e2b0b20140361e0aee0b2014037321e0b2014300371e0a1b2014193771e020a0bed201471c21020a20141971e02270a0b143e760020a2320141971e380a2014190371e020a20143e5271e0ad40b2014037601e020a0b203971c0a0b2014032e7
  | 7, 1, 8 => 0x20a0b202f192e71e1c020a0b202f702710a0b23201471e0227050b140371e020a0b2014f071eef020a0b20147000227090a14196601e1c0a1b20147bc93020a0b201471ecd050b20140371e1c0b201430037cd020a2014192e71e0a530b2014037321e020a0b202f7001e0a1b20144f61e02280a2014197
  | 7, 1, 9 => 0x791e020a2014197571e02270a0b1471e020a0b202f8a700020a0b2014566d81e0a0b20140370050020a0b20146741e0a2014190371e02c20a0b20647050a0b2014032e71e020a0b1d144f71e38020a1b201471e1c026a0b201471e1c020a0b1467702270a0b14192e7601e0a2014190371e1c0a0b2014527
  | 7, 1, 10 => 0x1e710a0b2014037321e026e201419721020a0b2014197000a201419032e61e020b202f19307001e020a0b4e1461ec00a0b1b20147005e0a0b20145d6571e026a0b2014721020a0b20144f71e0a0bd0201403751020a0b2320147931c020a0b20147001c0a1b20142e6821e020a0b202f71e022d0a0b20147
  | 7, 1, 11 => 0x1e02760b1b201471e020a2014194f7571e022b0b201471e02270a14193771e020a202f19377000215090a0b146001e1c1b20143061c020a0b20149871eb70a0b2014037dc1e0a0b2014037001e020a0b611461e0a0b201403f17020b1b2014302e71e020a0b20146f71e0a0b2014c703732510a0b2014037
  | 7, 1, 12 => 0x1e026a2014196001e020a14196761e020a0b2014f2732020a2014192e71e0a1b2014035271e0a0b20143703779020a0b782014774025e0a20141976002710a23201471e1c0a0b20143e7001e20141930036511e0a0b20140371e160a2014190371e020a7820141971e1c020a20143e7ea1e020a2014197
  | 7, 1, 13 => 0x1e0a0b002014037020a0b20142ec87600a0b2014032e71e3802270a0b1471e38020a0b202f71e0a232014190371c21020b20143071c020a2014192e71e02270a0b6c1471e02090a0b140371e02270a0b691471e020a0b20145d751020a0b2014a671e0a0b2014035871e1c0a231b201471e270a0b1b14037
  | 7, 1, 14 => 0x1e020a0b45146321e050a0b20147001e0a532014526601e0b2014300371e02c20a202f1971e020a0b20143e71e1c02201419307e41e0a0b20140371e026e0b20141971e020a53201419779020a0b20142e7001e022b20141961ebe020a0b20147321e022014193071e020a5320144f71e02c2162014197
  | 7, 1, 15 => 0x1e270a0b1403527321e020b2014aa7020a0b1b80142e7321e0a0b2014d271e360a0b2014037000b201430032e61e020ad020141971e0a20141903a671e02c60a0b20147020a0b20144f2e71e020a201f19377741e02270a0b147791e020b2014307741e020a0b202f7020a0b2014a8587601e020a0b202f7
  | 7, 2, 0 => 0x1e020a0b1d146001e020b20146361e1c5e0a1b201471ed7020a1b201471e020b2014304f71e02b70a201419774020a0b20146f71e1c020a6920147571e020a0b201471e77270a0b140371e020a0b80140371e1c0a1b20140371ea9020a0b201471e02710a201419700020a0b202f2e6001e020a201f196
  | 7, 2, 1 => 0x1e02270a1b141971e020a1b202f197020a530b20142e70002090a0b1b1461e020a0b2014cf71e02ce0a0b202f71e027b270a0b147f31e020a0b20147001e020b202f3061e1c380a0b20147511e020a2014197571e020a69201471e02160a0b202f71e5e0a20141903738020a2014192e71e020a590b20147
  | 7, 2, 2 => 0x227090a0b14037e01e020a20141971e020a201419df760020a2014192e7002a02090a0b1461e02330a0b20147020a0b61142ea871e02090a0b141971e020a0b23202f7325e0a0b1b201471e1c210a1b201471e38022014193071e0af40b20140371c020b2014302e774020a2014197f71e020a201419587
  | 7, 2, 3 => 0xf91e0a0b20140371e020a0b20354f71e38020a0b20147020a0bd020142e71e02f80a0b201471e380a2014193771e020a0b2014f771e020a0b2014f67e21e020a2014197321e270a0b140371ef5020a0b201471e02530b20143071ebb0a0b20140371e020a0b692014774020a2014192e71e0a0b1b2014037
  | 7, 2, 4 => 0x1e020a0b4e145d7e81e020a20141971c21020a1b20147001e022d0b20146020a0b75142e58702b70a0b20142e7fa1e020a0b2014760020a231b201471e1c027a0b20147741e02201419307791e1c0a1b20147020a0b2014c72e702710a0b20142e7601e02201419307020a0b2320146f71e1c270a0b14037
  | 7, 2, 5 => 0x1e0a0b2014036f7000277090a0b1461e1c2b0b20140371e02710b20143070002201419302e651020a0b20142e7571e027a0b2014702160a2014192e71ecd020a202f1970a0b2014032ea8700020a0b75142e61e0227160b14197510a0b2320140371c210a0b1b20147000a0b8014032e61e023b0a0b20147
  | 7, 2, 6 => 0x511e020b20143071e020a0b202f0371e0a201419034f7601e020a69201471e020a0b80141971e1c0a1b20141971e020a0b2014ca702270a0b1b142e71e02fb0a0b201471e1c0a1b78201471e0277270a14197020a0b2014372e71e02270a0b2f197001e0227050b1461e1c0a1b20144f7741e020a0b20147
  | 7, 2, 7 => 0x1e020a0b2014567501e020a0b20147321e020a0b4e147325e0a0b20145d71e020b201437307001e270a141903660020a2320146f7001e0a202f190361e023d0a0b201471c020a0b2014567501c020a0b201470000090a0b140351e025e0a0b202f71e026a0b20140371e020a0b1467037001e1c270a1b146
  | 7, 2, 8 => 0x1e0a0b1b20144f71c2102270a0b1471e0a201419032e71e023b0b20144f71e020a1b20144f7001e1c2b1b201461e022b0b20140371e1c0a1b20142e7bf1e020a202f1971e0a0b2014035d7510a0b201403a671e02fc0a0b201471c020a0b80142e721020a0b1b201471e020a0b45146f71e0a2014197f037
  | 7, 2, 9 => 0xf91e020a20141971eef020a2014197001c02090a0b1461ebc0a0b20140371e0a0b20143e0370074020a20147f61e020a0b202f4770227090a0b141971e0a53201419037321e02270a14197321e020a202f1971e02bb0a2014197321ecd0a2014197003202090a0b1461e020a1b2014197
  | 8, 0, 0 => 0x1e050a0b20140370032025e0a0b20147001e02270a0b14197321e1c020a0b20148001e020a0b202f197f9601e020a0b201481ecd020a0b2014d28001ecd020a20141971ebc1c020a0b20148511e020a0b2014038601e020a0b1b20148bf1e1c020a0b20148001ed7020a0b20147001e1c0a0b201403700321e0a0b201403700001e02090a0b146
  | 8, 0, 1 => 0x1e02c20a0b2014038001c21020a0b201470060020a0b2320147601ecd020a0b2014800bf1e020a2014197601e020a0b20146f8001e020b1b2014307571e1c020a0b2014800001e0a2014190361e020a0b2014192e8001e020a0b2014a8757321e020a0b2014800001e020a0b8014600001e1c0a1b2014600020a0b1b20142e71e020a0b2014197f8
  | 8, 0, 2 => 0x1e0b201430036601e1c020a0b2014800ea1e020a0b20147001e020a0b20144f732601e020a0b201481e020a0b20141937800321e026e0b2014700000a0b2014032e600791e020a0b2014700601e0a0b2014037001e1c020a2014197321e020a0b692014800000227090a0b14600cd020a0b20142e700321e020a20141971e020a0b231b20148
  | 8, 0, 3 => 0x741e020a20141971ecd020a0b201403800601e020a2014197001e1c020b2014307001e020a530b201471e02c20a0b201419800321e020b2014307001e38020a2014197001e0a0b232014037001c020a0b20142e757601e020a0b2014800001e020a0b146760032020a0b20142e71e025e0a0b1b2014800001e020a0b202f61e020a0b1b2014038
  | 8, 0, 4 => 0x1e020a0b1b20141981e020a0b1b7820148bf1e020a0b201403800001e0220141930600511e020a0b20147001e5e0a0b2014037001e02160a2014197001e02b70a0b20147001e020a0b2014c77001e02710a0b201470000020a2014192e6791e020a0b1b20148001e020a0bd020147001e0a0b201403a671e1c020a0b23201481e020a0b201403528
  | 8, 0, 5 => 0x1e1c21020a0b201481e02050a0b20140380000020b2014302e61ecd020a0b2014198ea1ecd020a0b2014800601e020b20143071e1c025e0a0b201481e020a0b1b20142e81e1c020a0b20140380060020a0b20142e7001e020a232014197321e020a0b20140381e02c20a0b2014c78001e020a0b2014587001e02270a0b1b147001e020a0b2014377
  | 8, 0, 6 => 0x1e02bb0a0b201471e1c020a0b20144f81ecd020a0bd02014800321ecd0a0b20147321e020a0b2014198001e0a0b2014032e7ea321e020a0b20148bf1e020a0b201419800001e270a0b14036001e025e0a2014197001e0a0b2014190371e02b70a0b1b20148001e020a201419037001e1c0a0b1b20147001e0277270a0b147001e1c020a1b20147
  | 8, 0, 7 => 0xf91e02c20a0b20148001e020b201430037001e020a0b20146f7001e1c022b0b201471e02c2bb0a0b201481e02c20a0b1b201481e1c020a0b20142e800020a0b20142ea870000020a0b80142e600020a0b2014032e7001e1c02270a0b14700f91e020a0b201471e1c020a0b2014198601e020a0b2014038001e0a530b201403700321e02270a0b147
  | 8, 0, 8 => 0x741e020a0b2014198601e020a0b2014198000060020a2320146001ebc020a0b20147001e020a0b20143e7001e020a2014192e71e38020a0b2014198001e020a0b20145d70000325e0a0b20146001e020a2014197f71e020a0b23201403800001e02270a1419600001e020a202f19600000002090a0b14500511e0a0b2014037001e020a0b2014527
  | 8, 0, 9 => 0x1e02050a0b20147000021020a0b201461ecd020a0b1b20148321e02c20a0b20148001e020b2014193071e02160a0b20141981e025e0a0b20140381ebc02c20a0b2014800571e020a0b20147000002270a0b142e6001e8f02270a0b14700020a0b2014192e7001ec20a0b201403700601e026a0b201471e020a0b201403a6800601e02270a0b147
  | 8, 0, 10 => 0x1e020a0b20141903800741e020a0b201471e1c020a0b1b20148321e020a0b1b20148001e02c20a2014197001ec0020a0b201471e020a0b1b20143e8001e38020a0b20147bf1e020a0b1b20148001e020a0b6920147001e0a0b1b2014037001e020a0b2014d27601e02710a0b201481e020a0b232014198001e020a2014193771e1c02c20a0b20148
  | 8, 0, 11 => 0x321e020a0b20145d80002c20a0b20142e71ecd1c020a0b2014800bf1e0a0b2014037001e020a1b20141971e020a530b2014038321ecd020a0b20148001e02160a0b20147601e02c20a0b201481e020a0b2014032e81ebccd020a0b20148001e0a0b2014035271e025e0a0b2014198001e02270a0b14037001ecd0a0b201403700020a0b20142e587
  | 9, 0, 0 => 0x1e020b201430600020a0b20142e6601e020a0b20147001e020a20141961e1c020a0b20147321e020a0b20147bf1e020a0b20147001e0a0b20140361ecd020a0b201471e020a0b1b201471e02c20a0b201471e020a0b20142e7001e02270a0b1461e020a0b20141971e025e0a0b201471e020a0b2014037
  | 9, 0, 1 => 0x1e020a0b2320147
  | 10, 0, 0 => 0x1e020a0b20146
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 68
  | 9 => 60
  | 10 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf05fc7ffc15ffeefffd5ff7ffd15ffeefff04bc7ffc01ffeeff0fa038003ea0011000003c7fc001ffeefffffc3803ffe001100fffff863ffe00110000000780001f80ec0
  | 0, 1 => 0xfffc3803ffe0011000fa038003ea0011000aa028002ea001100fffff87bffe06d1360fa03f803ebf81fc0f04bc003c01ffe000fd5ff063d14000000f05fc7ffc15ffeeff
  | 0, 2 => 0x1c00007e03ff05fc07fc15ffe03fffffffe3ffff81fc0aaf2a85aafa06d136f05c0783c15f80ec0f04bc787c01ffeec9fffc3803ffe001100fffff863ffe001100
  | 0, 3 => 0xfafea85befe06d136ffffffffd14000000cd17f07f39dc7fe3ffffc3f83ffff81fc00fa038003ea00110002a00f9c2ebfffffff05fc07fc1407e03f0fa3f87c3ea07f13f
  | 0, 4 => 0xfd5ff063f9dfffe38fd5c3003d1400000000000784001f92ec900000780001f80ec00fa03f80100000000faffe87fefe001100fffc3f83d14000000cd17306339dc71e38
  | 0, 5 => 0xfaffe87fefe07f13f000000002ebfffffff04bc003c01ffe03f02a00f802ebf81fc0f0480003c01f80000fffff863ffe0011000fa038003ea001100f05fc003c15ffe000
  | 0, 6 => 0xf05c0003c14000000f04bc783c01ffeec0aaf3e87eafa07f13ffffc3803d15ffeefff04bc003c01ffeeffffffffffffe001100fffc3803ffe0011000fb43ffc3fe001fff
  | 0, 7 => 0xfffff87fffe07f13ff05fc7ffc15ffeefff05c0003c140000000fa03f843ebf93fc9f04bc07fc01ffe03faaf2a85eafa07f13faaf2a85aafa07f13ffffff87fffe07f13f
  | 0, 8 => 0xfaffe87fc14000000fd5ff07fd1407e03fcd17306339dc7fe3ffffffffbffffedff60fa03f8010007e03ff04bc01fc01ffe007aaf2a85eafa06d137fffc3803ffe001100
  | 0, 9 => 0x3c07c00007e03fcd17306339dfffefff04bc79fc01ffeefffffff87bffe06d136f04bc79fc01ffe0c7f04bc01fc01ffe03ff05fc07bc1406c0360fa03f803ea001100
  | 0, 10 => 0xffffffffffff81fc0000000002ebf81fc0fd5ff07fd14000000f05fc7ffc15ffeeff0fa3fffc3ebffffff00000780001f80ec0ffffffffd15ffeeffffffffffd1407e03f
  | 0, 11 => 0xcd1430033fff81fc0fffc3803d1400000000000000001ffeeffffffffffd14000007cd17306339dc71eff050157a4101f92ec90fa03f803ebf81fc0000000002ebf81fc0
  | 0, 12 => 0x2a00f9c0620001c7faffe85befe07f136fd5ff07ff9dfffe3faaf6a87eafe06d13f0fb43f803fe001fc0cd1730633ffff1ff8cd1730633ffc71f38ffffffffffff81fc0
  | 0, 13 => 0x7e03ff04bc003c00000000000000002ebffffc00fa038003ebf81f00faffe87fefe06d136f04bc003c01f800000fa03f803ea001100f04bc07fc01ffe03f
  | 0, 14 => 0xffffffe3ffffffff8f04bc003c00000000cd1730633ffff1ff8ffffffffd1407e03ffafea85befe06d136aaf3e87eafa07f13ffffc3803ffe001100fafc2803efe001100
  | 0, 15 => 0xf05fc07fc14000000aaf6a85aafe06d136fd5ff07fd1407e03ff04bc003c0007e000fd5ff07ff9dfffe3ff04bc003c01f80000ffffffffffe0011000fa03800100000000
  | 1, 0 => 0xcd1730633ffc71f38fd5c3003f9df81e000fb43ffc3fe001fc0fd5ff063f9dfffe3fffffffffd140000c7ffffffffffe07f13f32e8cf9cc0000e007cd1730633ffffffff
  | 1, 1 => 0xfffff863fffffff380fb43ffc3fe00110032e8cf9cc0038e0c7faffe87fefe06d136fffff87fffe07f13ffafc2803efe001100fd5ff063f9dfffefff04bc003c01ffe000
  | 1, 2 => 0xf04bc003c0007e000f04bc003c01ffe000f04bc003c01ffeec002a00f800620001c0ffffff83d140000000000001c000000007aaf2a85aafa06d13ff04bc003c01ffe03f
  | 1, 3 => 0xaaf2a87eafa06d13faaf2a85aafa06d136cd17306339dc7fe3fcd17307f39dc71e3fcd17f07f39dc7fe3f0000079c0000000c7fd5ff7fff9dfffeff0003c07c2ebffffff
  | 1, 4 => 0xfffc3803ffe0011000003c7fc000000000f04bc07fc01ffeeffcd17306339dfffefffffff863fffffff38ffffffe3ffff81fc0cd17306339dc71e3f0fa038003ea001100
  | 1, 5 => 0xfa038003ea001100cd17306339dc71e3805001780101f92ec9fafea85befe06d1360fb43ffc3fe001fc00fb43ffc3fe001100fffc3803ffff81fc0000000002ea001100
  | 1, 6 => 0xffebf803febfff100cd17f07f39dfffeffffffffffd1400003f0000079c001ffeeffffffffe3ffffffff8f04bc003c01ffeeffcd17306339dff1ef8aaf2a85aafa07f13f
  | 1, 7 => 0xffffffffd15ffe000fffff87fffffff13f00000000000000effffffff83fffffffc0ffe83803fea001100fffff87fd1400000000000000000000000ffebfffffebffffff
  | 1, 8 => 0x14007c01400003ffffc3803d1400000000000000001f80ec00fa03f80101f80ec0fffc3803ffe07f13fffebff83febffffc0ffffffffffff81100fffc3f83ffe001100
  | 1, 9 => 0xf05fc003c1407e000faffe87fefffff13ffffff803ffffff1000003c7fc001f80ec0fffffffffffffffc00003c780001ffeec000000000001ffeeff000000002ea001100
  | 1, 10 => 0xfffc3f83ffff81fc00000000000000003f00000780000000ec00fa3fffc101ffeefff05fc7ffc1407eeff000007fc000000efff05c0003c140000000fa038003ebf81100
  | 1, 11 => 0xf05fc07fc14000000ffffffffd15ffeeff0fa03ffc3ebf81fffffffffffd15f80ec0ffffffffffe0011000003c7fc001ffeefffffff803ffffff100fffffffffffffffff
  | 1, 12 => 0xffffffffffffff100fffc387fffe00113ffffff87fffe001100ffffffffd15ffeeff0fa03f803ebffffffffffffffffe07f13f00140000014000000ffffffffd14000000
  | 1, 13 => 0xfffff87fd1407e03f0fa3fffc1000000000fa03f803ebf811000003c07c00007e03f0000007c00000003fffffffffffffff1000017c7fc015ffeeffffffffffd15ffe03f
  | 1, 14 => 0xf05fc07fc15ffeeff0003c07c001ffeefffffff803ffff811000fa3fffc3ebf81fc0ffffffffd14000eff0000000000007e03f00000780000000000001407fc014000eff
  | 1, 15 => 0xffebff83fea001100fffc3803ffe001100ffffffffd1400003ffffffffffffffffc0ffebff83febfff100
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1fc0417dbe95a4adfe03fbe80016a5b52fe03fbebe41fffb52fe03fbe82416a5b520003fbe80016a5b52fffc0417ffe95a4adfe03fbe82416a5b52fe03fbe8241fa5b52
  | 0, 1 => 0xffffffffffffffffffe000000240000000aa02a8c82404a5352fe73fbfaa5b6edb76ff83ffe83e1fa5fd2fe03c203e41ffe000fe03f360001200800ffffc617fffffe4ad
  | 0, 2 => 0x7c0017c1e05a02dfe7fc217e5fffe02dff83ffe83e1fa5fd2aa72a8daa5a4ed376007ffbffc1f6ffb7fff8fc607fe5ffe489ff8004003e0900480ff83f7603e1b00c80
  | 0, 3 => 0xaa7ea8dfe5e4ff37ffffffffc001200800cc03316339dc71e38fffffffffffffffffff8004003e090048001fc0c9fffedff7ff007c0017c1e05a02dff8004003e0900480
  | 0, 4 => 0xfe03f363fddfffe38fe03f360001200800018c04055a4912489018004001a0900480ff83ffe8001200800aa7ea8dc2404a5352fffffffc001200800cc03316339dc71e38
  | 0, 5 => 0xaa7ea8dfe5e4ff37f00000003ffedff7fffe03c203e5fffe02d01fc0c9fffedff7fffe03c203e41ffe000fffff777fffb5acadff83ffe83e1fa5fd2fe7fc217e5fffe02d
  | 0, 6 => 0x7c0017c1e05a02dfe03fbebe41fffb52aa72a8daa5a4ed376fffc04140004a5352fe03c203e41fff352fffffffffffb5acadfe73fbfaa5b6edb7601fc3dfc1be001fff
  | 0, 7 => 0xfe7ffbffe5f6ffb7f007ffbffc1f6ffb7ffe7c0017e5e95a02dff8fffed7e5fb7fdbfe03c203e41ffe000aa7ea8dfe5e4ff37faa72a8dbe5e4ff37ffffc0417ffe95a4ad
  | 0, 8 => 0xaa7ea8dc000000000fe03f360001200800cc033163f9fc7be3dfff3fffabfbfedff6ff83ffebc1f25a82dfe7fc217e43ffe005aa7ea8dea5a4ed377fe700012a5a048024
  | 0, 9 => 0xcc03316339dcf5f7afe03ca8be41fff352ffffffffffffffffffe03ca8be41ffe142fe7fc217e5fffe02d0070001281a048024ff83ffe82416a5b52
  | 0, 10 => 0xfffffffffffffffff00000003ffedff7fffe03f360001200800fe7ffbffe5ffffb7fff83ffe83e1fa5fd20003fbe80016a5b52fffffffc0016a5b52fffffffc001200800
  | 0, 11 => 0xcc033163fffdffffffffc0414000000000000000000004a5352fffffffc003200805cc03316339dc71f7a558157201a1b00c80ff83ffebfffffffff000000003e0da57d2
  | 0, 12 => 0x1fc0c9c0220001c7aa7ea8dfe5e4ff37ffe03f363fddfffe38aa7ea8dea5e4ed37f01fc3dfc1be001fffcc033163fffdfffffcc033163fffd7bebdfffffffc3e1fa5fd2
  | 0, 13 => 0x3c1e05a02dfe03c203e41b5a00000000003ffedff7ffff83f7603e1fa5e90aa7ea8dfe5e4ff37ffe03c200241fa4000ff83ffe83e1b00c80fe03c203e5fffe02d
  | 0, 14 => 0xff83ffebffdfffffafe03c200241b00000cc0331633fddf5ffaffffffffc1f25a82dfe7ea8dfe5edff37faa72a8dbe5e4ff37ffffc04143e0900480aa7ea8dfe5e4ff37f
  | 0, 15 => 0x7c0014000000000aa7ea8dea5e4ed37ffe7ff377c1f25a82dfe03c203e41b5a000fe7ff377fdffffe3dfe03c203e41ffe000fffffffc3e1b00c80ff800400000000000
  | 1, 0 => 0xcc0331633fdd71eb8fe03f363fddfffe3801fc3dfc1a0001fd2fe03f363fdffffe3dfffffffc001200942ffffffffe5f6ffb7f33fcce9cc0220a005cc033163fffdfffff
  | 1, 1 => 0xfffff777ffffffebd01fc3dfc1a0000c8033fcce9c000284142aa7ea8dea5a4ed376fffeacdfffedff7ffaa7c0017e5e05a02dfe03f363fddffff7afe03c203e5fffe02d
  | 1, 2 => 0xfe03c203e416fe000fe03c200241fa4000fe03c203e41fff35201fc0c9c0220001c7fffffffc001200800007c0014002000005aa72a8daa5e4ed37ffe03c203e41ffe000
  | 1, 3 => 0xaa72a8daa5a4ed376aa72a8dbe5e4ff37fcc03316339dc71e38cc03316339dc71e38cc033163f9fc7be3d00000888000000142fe03fbebfddffff7a00000003ffedff7ff
  | 1, 4 => 0xff800403ffc95a4a80003fbe8001200800fe03c203e41fff352cc033163f9fcfff7fff83f763ffdfffeb8fffffffffffffffffcc03316339fc71e3dff83f7603e1b00c80
  | 1, 5 => 0xff82acc83e0da57d2cc033163f9fc7be3d558157215a5b12c89aa7ea8dea5a4ed37601fc3dfc1be001fff01fc3dfc1be000cadfffc0417ffedff7ff00000003ffe95a4ad
  | 1, 6 => 0xff83c603fe1ffe480cc03316339dcf5f7afffffffc001200800000008880004a5352ffffffffffffffffffe03c203e5ffff37fcc03316339dcf5f7aaa72a8daa5a4ed376
  | 1, 7 => 0xffffffffe41ffe800ffffc617fffffe4ad00000000000001352fffffffffffffffffff800403fe095a480fffc041400000000000000003c1e05a02dff83ffebfe1ffffd2
  | 1, 8 => 0x7c001401e00002dfffc0417c1e05a02d000000000004a5352ff83ffe80016a5b52fffc0417ffe95a4adff83ffebfe1ffffd2fffffffc3e1fa4c80fffffffffffb5acad
  | 1, 9 => 0x7c0017c1e05a02dfe7feadfe5ffff37fffffc617fffffe4ad0003fbe80016a5b52fffffffffffffffff0003fbe80016a5b5200000003c1e4ff37f000000003e0900480
  | 1, 10 => 0xfffffffc3e1fa5fd20000000001e00002d000039e8000001b52ff83ffe80016a5b52007c39ffc1e05bb7f000039e8000001b52007c0014000000000ff83c6003e1fa4480
  | 1, 11 => 0x7c0017c1e05a02dffffffffc1f6ffb7fff83ffe83e1fa5fd2fffffffc0016a5b52fffffffffe1b5ac800003fbebc1f6ffb7fffffc617fe1ffe480fffffffc3e1fa5fd2
  | 1, 12 => 0xfffffffffe1ffec80fffc0417ffe95a4adfffc0417ffe95a4adffffffffe41fffb52ff83ffe83e1fa5fd2fffffffffffb5acad007c001401e00002dffffffffc1f25a82d
  | 1, 13 => 0xfffc0417c1e05a02dff83ffe8001200800ff83ffe83e1fa4c8000000003c1e05a02d00000000000000000fffffffffffffecad007ffbfc01f6a5b7fffffffffe5fffe82d
  | 1, 14 => 0x7c0017c1e4ff37f000000000004a5352ffffc6143e1fa4480ff83ffe83e1fa5fd2fffffffc001201b52000000000000000000003fbe8001200800007c39fc01e001b7f
  | 1, 15 => 0xff83ffebfe1b5ac80fffc0417fe095a480fffffffc01f20082dfffffffffe1ffffd2ff83ffebfe1ffec80
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 68 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 68 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 253 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 253 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 253 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 253 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 38
  | 5 => 235
  | 6 => 1196
  | 7 => 2289
  | 8 => 721
  | 9 => 29
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf3cf9af3ebde3e33ea488e7ade0461a9d8662b76d6fd59fed01ccd2bcf87a5c2c6674d18c416ee58bd33bfffbc86f834bc70d830b7e30075b1352a57ab883b8297adffe790e4337f8e1967e58a216a2f75c60a9a7522c2776f51a8746d7a88596b6d426463c748466176cd7c5e7ea57a563b1fa34542992e3907b45f387be22823d5919e1d1c7ab0178102e81192dea30f30b1fc08cd3d92
  | 5, 0 => 0x4c59c6944ad0be594a0237c949eb0b5848f49a64489966514890743b46d0a0ea442a06e041b8d97e3f8d005c3eec4b7d3e0627413dbd11843c0376da3b7ce8863afee2b039a3fb9a3812bafa3803596b3552251132dec13332dcd98932cfe9c12ef185222ecfcc522e49a25d2e1ed5a42be6a4de2ae7c8ea2ae4762d27d2ab0627b8199e26d1541925eaa52c25ccbfef22d136aa229226f91f6c1daa1d7c95011d1c7ab01c5695251bc771ce1b3fa9911a3c3285189759101887422b187139b512dd255511b74f190fcc64f90e0136e50dda61900d4a29a90bf6a8960ac3fcc00a39fae90a1f6b6409b1daf2094a0c3a085356be077e6f4102e354b502412883
  | 5, 1 => 0x90704c3e8faa99408eb887038d1d2caa8c8a52db8c853df68c1898808bef055d8aaf25e88a7216788a1655808971ff9589297307891d0f3b85ea40f8832eeaf68221abcf8179b4c6811c7499805b442a7fbc7f827db3ffd17c9631907ab9eeab78ffad7c78a3036477c0c6b575c60a9a74e432bf7085d37a7033d7eb6f0d08736ce0380d6ccfbe236c9572c26c01423e6a8a5cc1698f628167ef9b1d676591e065b843be656ba74665069d3464dd6dec64a0cd2064032628626cc3a4616debc360f09e906075d3cb6002e11a5fe54da95fe476775f9c368b5d7a4a865c02c3ab59b5ae6b5439c4cc53a08b6b535ade535128f5ba4fa06dfc4ee7332a4d64b2d6
  | 5, 2 => 0xded11505de93d0e2dde63c65ddde2e4fdd35f3a9dcfafcf7dbe75963db300b50da17924dd5635499d3582309d2007e2bd0d63552d01ab1cdce0d196bcc86c393cc61e740cc39fb5ccc182399ca8f857fc8e80d86c832a1b3c759a29cc6dfcd03c5914eb5c527f104c41394ddc340ff26bf224e34be4c4a8ebe139a41be0736b0bd23204ab9da2ec6b88e0661b80eeaacb6c39ac4b4ac6f9fb495432eb38b05a3b11c96eaae7180b8ad1c797baaa3c0b2a917913aa8875953a832ed7fa7a569b3a5b2650aa533709da29094fea191e475a0b894099fa123b19f07a31c9c75142b9b04c12898f98cd397d3c35095719df1950a216293340954930c72b3922cd490
  | 5, 3 => 0xfe97cb98fe23879ffd28181bfcc5d123fbbd7682fb4010c4f962bed9f8572ae5f84ab39bf82eac73f7dae494f7c28bcef75b59abf3105110f28eb592f23fc5ddf20c83abf167ed64f0b89d84efa78a09eeddbb15ee304d30ed0f05c2ec3fe462eb96b7a6eadf3743e9daf750e88a45cae85e37a7e79b0dece763619fe76216ede60dee03e4050773e34d3b3ae321b874e2a8c1d3e24d4238e1af8ebee0edb4c7e06b0fb4df1694acdf092518
  | 6, 0 => 0xffbe5d00fe685b60fc58b2c0fc2b6760f9704d90f92dd450efd143c0ee187360e498ba40e3ab1820df97dcb0d5bd5520d397a6a0cbfa4d10caebfee0c6b58e80c06ba870bc24eb10ba7f0c70b8dbacc0b7126830af145ef09fcb22009f7aaac094c31780923a49709019f53089a6d3008863d40085020220830e6b507a85b4207965299078a44df072b874506de02a20671237806328c6d061e509a05aef8fe057c4297053046fb04d61aa3046f0e03043f890803f245eb03d0493d03b7fa8a037963610366babb0343d3130323ca060302f81802f98344029b3eb601cec63201b4c242012f6d9d01236b360112bf0800f97fa300bf18a70045588c002ce968
  | 6, 1 => 0x1d6309761d1eeeeb1d030f481cbd6dcc1c65fcab1c4478291c3f04a91bd96c7a1bb9f6c01b6f4a6c1b5ce8941ae554351acafc521a2c019b198481e81950e27418cb9912181bce4317c5198217b1544817802805177c24c6176f2cfd17673567174e6e95173f9e601711556516ec4b3516cf7cf016bae15c16a070de1585a089154741531545b17f152134171516332714d8d1fa14d6879914b24482142f9c2c140aa19d13f2ead713b8b95813ace8e21374ab17134452dd1327e2a61326ecd9131137f61307243612e6d71512d0d97412b7be211272996511fb2f4011ddd69611b9ca5911ae9c90114d5de010fabdeb10dcc76910d32c4a1047bcb210449474
  | 6, 2 => 0x2d8527902d34d45d2d0021542c6ef2492c4f8a622bd36dee2bc998c72b95bcd92b6690442b5a38982b2b2be02ab3b97029e4674329e30a452975b2362970b27c2956deea294f5c58294cfc672884ead128623add27f50c6827bf3490271f6d1726ed46ef26135ace25b4900225999f732534fa8b250a0da7249f7c78248226e523ca24ee23c6143323a42b1a23973fb92362f2cb235af79323266b9823118d2522c34837224fd73f220e161921aa0476219bbe5021949e402153f74a2144cd872138dd482118a80e20b0da2a208711d81fde28751f4265011ede71661eb46e121eac3ca61e842b101e2ba7fb1dfc4fb01de661951dbf56bf1daf23d21d733dc4
  | 6, 3 => 0x3b6e973d3af157ad3ad51e693a7620e239f1b16f39bda60439ba7a3d3954b53a38d83c3a38b46c3d38b1aec238ac0472382f066c37ff808f37db1bd137d8f5c837b2520e37b0a8923797596d378758c33780644d3753ef8c36e6415536bacf3036a6195b3646fa2536419409362a2ae435fe3f6335d4876335b93499350488213503a5e834d2968a34bd92e333e5669233b94b8533afc0ba33979bf3337ec188335dbd2c331dd1503309b0e632fc7e7c32b99430327d9442326e36b1322748f031229eae30cc193b30bf0f1130b17a1b30ae2a2e30835c2a301c149b2ff890fc2fe856e12fe43f162ef64b182e69caef2e3e0f752e385d432e16df622e0e2708
  | 6, 4 => 0x48bfad1f486b714547f32e7c47952f3c4746d05a46f8474e46725f14463f24aa45fe3bfc45a5e83045940880456dfb8745646ee3454de987453eb60d4516692744fd82e444d58c3444c35bf244b2ecb544690c9c4438d3484419325743c748e24341cf4143143ea74307efe942bb7d6e42a4af03427ea571427241a541e5cbd541ab9c10419260b741817bd441537feb40b5f7f740b4062740a5283e406566eb403a19023fa9e11b3fa021c53f6eb4ac3f5c52d43f11611b3f082ffe3e6d59643e1fecc83dd607af3da2639c3da224a13d83ec283d3b31793d08f82f3d038d783d01d3cb3ce6c8863cd4ecd23cd207a03cc117773c2d8a3e3c1ca7073b77629b
  | 6, 5 => 0x55ae65f85540d0a65529be78552208ee55215ad354a44b6154703f9a5445a81253c4336b53bb621d538ea922534f1ac55316267e525d74bd522c2f2951974c96518491d050ff8b945098a31b506c9b0f5006eae94fd7e84b4fb7725c4fb3bc0f4f9fa26a4f86457e4f33a5894f3172744f214b274f02fe524ef0e4ea4eed922d4e812cbd4e5aaee34e04689e4df5969d4de6228c4de3d1834dc98a5c4da559464d751c764d701cbc4d3d4c124d2349a24c5641f24c55f1934c52462c4c3b2f7d4bfbcd8a4bd83c1c4bb7caf64bb39ea04b4d31944b0b747d4b093a034a7d3a354a524d514a4f513549fe440d49892cb1494a490148facd0148ecb6bf48c8877a
  | 6, 6 => 0x62767564626cc3a461dc8bbd61dc0e2461d2dd3a61b20d47617883ae6175c9e86108626f60e632c660c081b760a05d56608d99fb602cf47e601c11475f84a60f5f55297b5f152bc75ef79c135ef0c1ed5ec6a52c5e7c2a645e758b225e5c21de5e1f1a8e5e14491f5e0254cb5de30d735ddbf0b55dd275755d541f7a5d013caf5cfeddbf5cedf8dc5cb3d67d5cab6eb25ca6155e5baeffdb5ba47f1b5b7fce8d5b62a2885b2204c45b1d591b5af6467a5ae716df5aa5839b5a6386ee5a1257b059fa5b285947410d5903102858cda01a58cb285558bcfd235896ffd458814a3c57af2afa5789ca12578794ff571d3b9056ef620a566da0f156520c82564657a8
  | 6, 7 => 0x722db30d722061cc71f3d9167193359e716264167146152870dcc44370c7a0b870c44dfb70bdcfe37055ac3270542785703bd3727030e99570000daf6ff9a7576febf5e26fd7a65c6fcecbca6f8052796f64937a6f57b3336f0101ba6efa479c6edb5e3f6e7cbf466e6a02266e15d1006e043c1e6dd94f3a6d8896f16d12f0786c7bac006c470ea66c2e46eb6a9fe40e6a74f2846a0dc06169904ec9698fb10a693eace569134e4268c2c63268453f3d676894d76713a8e7671371bb66427f57659e64f06560ecbf653d59ad652fa13364a4927e642c2a276424d93c63edfd5a63e8e7d063a94b5b63a53a59639bfd76633aab61633801c262d38029628562b1
  | 6, 8 => 0x7d3075cb7cf92a927c6009137c5dcaa07c58d4667c4830117c2cfebf7c19adc17bf795b67be36d2d7baaeb9d7b86ff3f7b63b62d7b6329227b6131c47b3b493a7afe1d137a98c0657a7d21657a6fc3027a5d0efe7a37b68f7a2be2bb79cb499b799ba250793f7bd07907cd9578de302578dc9ab678d2168678d0ba3878cb254c78c7d28f78975a6f7877809e77a7ff5977218df0770682a876fdcc3076c4582a76aaa66f765293bc762b99697603a2dd75a2f91d75984a93754b75e27508c42d74ca074b748ab14274391d8f74297a2b7425000d73f2e4d673e37f4273d192ee73b12bf9737460d073706ce4736872647309e12b72f04f2a72ef6dca72529318
  | 6, 9 => 0x8c95ff338c08f9ec8be983a38b7695df8b510bac8af560b08a3365638a19a66b895f2e508938c820892f0b7388e34eba88b703e6888a752c8845a7ea882b94678805db5f87624bd58745adfe86eeafff86e8b8ef86d2ea698675dfa4864aef5b86373b65860042dd85bc2eb1858f203885753428856cd82a8546a138853b0f77849fc796847d16f284075be383fb1a4a83e5ff0f83e486fe8341e1de82bf8c4482b93f6e82a1f43a825b8c1e821e84ce8201bf0b817a2bf7814aa8b481308e5380fe47ff80ed631c80ebe795807fbcbe806026828034ff6d7f9ffb3f7f80bf6f7e85e9677e8081947e7cd12c7e47523e7e11c1f07d9c6e8c7d8b89a97d818a09
  | 6, 10 => 0x99584a6799084253989494db9894200b9867aa5497df0c33978028ab9768cc429733eb889717f1cc9708b479970687b89687e59d9673d09d96688732962d1d4d961fcc0c96053d6d95c1e2b795929fde9561ce56955f3ded95460f679513ddaf94cc126c94c70af894bd3a2394b1cd8f94a71b9394a06433945026dc944a9fe393f9119793dcdc5a93c8c7bf9363fdba9308ca2793006bfa92f9ae4292a927389298cecd9262988c91c2b1b09095d8ee9095b37490235712901031508f8e9e668f7355108efd6c5c8ee513968ec0d9b48eb887038eaebfef8ea02d678e98b15e8e7de1738e704c098e33b0768e3382d28dd0a36e8d8f1b4a8d705cbe8ceac1a6
  | 6, 11 => 0xa6eeecc1a6508615a62d50d2a5a17c75a59a5c9ea57172c2a50df199a4b0f922a47f26fea47d430ba43e1b6da42d368aa409ce84a361b2ada35db91ea33029baa3074a21a2c78c72a2832d9ea22d3363a1fe2762a190e44aa15c82b1a12be5d4a11bc242a0d462baa0832e6d9fdc3e859f63206d9f2c17d29f254a089efd87539ed944f49eb6930b9ea4745d9ea0f7099e8f9e689e8bc6529e626cf09e2dbe589e28f95e9d62c2819d0fb4a99cfcda189cf72aa59cf1f1ec9cdc04f69ccb545c9cca8f8c9cbba27f9c9e44c79c77d0bf9c723a899c33cacc9c1e5c589c18e74f9bca97099b68e9b19b3a244d9b3150679b05ece89a8ad20e9a2de5e8996eb759
  | 6, 12 => 0xb89ea6acb84f911cb83bc209b7c831ffb7a047d4b7737e2eb6a2ce3ab68ea572b6799960b635f090b5b63d2bb53f6a46b5165039b495432eb431d2f6b385203fb3845d80b2c42d7bb29955e6b22b98efb194ccd3b11b5cd6b0b62913b0af902bb09b0c72b082119db0502006b03b1c5fafc0a0fdaecbdfe5ae873a62ae4bfd07ae21613cadebc02dadcf72ebadc701dfada75d31ad18f4d9acd99b96ac9aef03ac3c988dac3ad73aabfdb7c1ab66b3b5ab4c6bb9aaffe8ebaa98caf0aa93b566aa594a4da9ffad1da9bb98f1a9b43808a99dddb8a977e12ca941e03fa8e44f29a85631f8a84c9b72a832ed7fa8293843a7ea33e4a7e3f13ea7dfc319a74c35e0
  | 6, 13 => 0xc66e9dcdc64d7f97c637a140c62e1294c5e16d39c56c2a25c4c111bbc4229849c421849ec3d7ebcbc3c8bbdec39f6a87c393d79fc375602bc3749dcec34137aac32b8212c3092ca6c2d8af34c2b5fd4bc2a3de9dc23401e8c231ccd5c20bff5ac20a50b2c206fdf5c1f2a3d0c16ddd55c11139d2c10f1ee9c0f1bfacc0f15c2cc0e2e827c07e302bc054c4bbbfcb71c1bf914acfbf5423d8be857965be41e42cbdf559b3bdc4406dbd0d2cf4bc4ec762bc09cf47bc02dad1bbf07120bbece053bb3355c8bb2d04f2bb081eb9badcf0bbbaa31de1ba5aa649ba307d54ba1f2e66ba04a7adb9cb82fdb9b4aec1b9653685b91fed18b917eebeb8b8baf5b8a685d3
  | 6, 14 => 0xd38cc006d37e706ad37e4266d375b4f2d358d1d1d2ffdc7fd2f7eccbd2ef7713d2a224bdd25b0393d2555ac5d227cfcad211e01ed1ee4dc7d1eb2a6dd1cedd2bd1940456d1932a44d18082cad05c9a6ad03a417ad017b26ad009fbe6d002ffaacf816258cf3542c2cf25a3facf104267cf0f0a8fce983530ce931fa6cd997d95cd8addbacd774b6ccd2f9a87cca5a0efcc7d1510cc74acd9cc5411dbcc3c097fcc26c3bdcc2001becc02e23bcc0050b3cb9cc24fcb975c33cb74888acb7135cdcb51babecb3a89eccb23a944ca617ebbca345165ca12230dc9ff6151c9ecaf74c9bb810ac970dd02c951183ac87cad4bc84099e8c82d8d10c7e568fcc7c45c3f
  | 6, 15 => 0xdf8255b1df4468d3df3a5626defa1904dedc5afbde8db718de0b3dd2ddfa6eeadd2400f6dd178c4fdd1354c8dd03c0c0dcb029fddc9c9884dc8730b5dc2d7f28dc266914dc0a0b83db9fb214db7868cbdb492140da814efcda7903a0da2b545ed9fd048ad9a47bd8d970ec51d966fdb3d9656d72d93ed486d8cc9d2ad8972f38d88beba2d881f9bed868713ed849406ad83dd8a1d815797cd8121609d80cac5ed7cccc9cd7bbe7b9d7498b1ed6e4557dd6af8824d6aea5add677fd7ad65b2102d5f6b48ed5ecf8efd5d52a99d5c23bc3d5ace93ed598740cd54c9a81d54afafdd528af09d521ad9dd4f93086d4d1b38dd43a869fd42a4851d3f70a86d3c1526e
  | 6, 16 => 0xeae21cf6ea77d118ea58708dea4a3315e9bc24cae95c6b12e8e3a96be8d22afbe8c56f10e8a73e17e84b7d82e820eedee7a88687e79ed4c7e7825f46e77575aae771bc43e707d935e6fc12ede6d12609e609baf2e5f8406ce5ee6b45e55cb313e558f2b9e5243a57e5155e41e510a412e50d3a86e5074554e4f129ece4896db3e4873a9ee458c67ce43cfb54e40d9017e402cb5de3f3e19be390b50fe37c4e5ce37a1297e3007d28e2f78934e2de9862e2cae4a0e2a22ed1e254ebf9e1dc1dfde1af8ebee1a8b5d0e1a755ebe112c699e1106e34e10d9320e0addab3e0a44614e096fa7ce04f6a3ee028ddf9e0268683e017222ce01030f2e0024511dfb2fc03
  | 6, 17 => 0xf7560a7bf75143c9f741a4cff707d571f6faed9cf6e0b29ef6d978acf6af865bf6aacbabf69c033af582bca8f572ab53f56f445af558a944f524d58ef4be49f6f3d5bc72f395c16cf3250e3af311eb25f2cd0e40f1bfa95ef19ce43df1588bd5f146473ff1208299f11eee7ff08efda6f073f872f06be8eef0666687f04c0ea4f0262dfdef8f1cbfef7540d7ef73f2caef44e89def11cdb6ef07b9f6eef76908eed405d9eed16f34ee807901ee732f25ee70be08ee44bfeeee366141edfbc500edbd5ca7edb5bad5ed91868fed48f9eaed2150faec6f9982ec52cbe9ec4582deec452a34ebe74499eb979a99eb937305eb923cd8eb7d972beb62be9ceb52cea3
  | 6, 18 => 0xffe1f9a0ffcabaaeffbe1585ffaf3288ff6803e3ff63888bff240698ff1222e5fefa5eb2fe0eabd9fdb4a4d3fd93ab53fd705691fd548d0afd367b13fd193dcefc9773acfc87a798fc539f13fc2e4151fbcc36dcfbc354e8fbbb51f9fb2b1a12fb0e0be8fb0992d0fad50a40fab503d2faae0fedfa861961fa7767baf9f61ecef9f277f8f9ec632ff9c1a603f997de4cf98f4b6cf9571130f903a508f890738bf852928cf83f9a69f829b291f77ddaaa
  | 7, 0 => 0x77833fa0776af4d076e1a64074e4c28074e33b2073f3580073a1ca50735b00807341fce073325e0071ebcc6071c2f1f071ae8d306fa2e2406d1977a06d133fa06cf00e606b7bd3b06b619f806b4747606a947f1065b88aa05b8ad5a05b2eac505ab745c059f470e0583d111056404970533fba6052d6e860519782504fa6d9d04ab1eb9046cf47e0431f9f9042978390405c08203f28e3f03e0152903ddb4b703d42f3f03bbfa0b0351243e0342ee7a02e65fec02de5f1b02d02f2d02232361021a30de01be086c019f51af018c5de9015f4010012d94cb0122554d01132d9600ea61a600d48b9a00bcc88900a8eff10048bc1c00252651001c45a100161144
  | 7, 1 => 0xe5684bd0e063d670dde4b6f0db338d30d8473450d80b17a0d403b2c0d37803a0d1b61d20cfdf2310cd494d50c95bf850c405c2c0c3025590c0fe2340bf1fbec0befff770be9eca30bc20ee60bae5b370ba04a110b8161930b501ab50b4787d50af41ab60af1588d0ad3b3c10aa4f3ca0a96e8980a5db90d0a5667000a4e56090a3643350a200d4a0a1c88f409f0a3aa09edd58509d41c9d09baeccb09b635a2099ec7cf097f4255097e4be109691cef095537f909503ad5093db6800931d263091660de090ca4c608f4d4d408c04d1d08a584ed0895d519088ec9d50883b66b08461754082cefe808028ac807c6446507a09209078c48b2078902d307850d32
  | 7, 2 => 0x15c5698315c20c2115b4f3c51599514b15613a261534e5701511ee6314eee25d1473db82147387c81425b19a142333021410a821140467c513ff4d9413fda56313f695b113f3fba01395806b1370e80613678a1a1357233a1345c7c5133bd655133723d71332ca0113181fe312cd736512895f3912863df5122391de119fa92d1182c6e9115a3e571158bc8d113fcc38111a61ba11123ecc10e0ed4510dcc769109959ad1098793310873aff107e292e10661cc41062039810449474101cf3100ff3adc60fd8b3870fb89c5c0fa5885c0f5e8c8c0f549abe0f52f7e70f4cc8470f4650ca0f4449ac0f35025c0f27162b0f250b2c0eeac9300ec14a8e0e5b6182
  | 7, 3 => 0x1c9e7def1c9476741c7504281c5ed9b81c28b2931c0377111c02e4e51bf4b44a1bcba7ce1ba767941b8240731b77905d1b5aa7ce1b50f3c41b070ec61adb9ef91ac4e12f1a939d131a8db47d1a758b3e1a70c1481a6be4b01a528cec1a23412a1a0a201f1a09085a1a0397ba19f8581619f58fc019e2140c19d6e254197692e619729319196c97d4195e483819570811191de64e191c880718b26e2218ac6e2518963f0b186d307c186b8f5c18291c50182077a4181cc8c217bee38a17bc20f017b1544817a485a0178c789d1783a81817803e9d17744cf8175787351747ce4016c2830716b303a416a0d74d167ebc1d1664b132165fb78c1656f99b16432b46
  | 7, 4 => 0x24be376824bc32c9245dbecd2430f65324097eca23e5f4a623dff6a623ca24ee23b0b5072363757d2354fc2822f2103122e4e37422d42c9422c3e59722991da7228611c7227393742272c85322670883222383cc21fcd0dd21da66e8219e81df21701c6821677a512161cccc2146d9af213b8299211d5764210940e420fb4f1320f9197320d26cd220b7d6f22051b98a2016bee32005d6821f682fb21ee037e11eca847c1ec8cee61ea89fbe1e90f7041e84d39d1e835d671e6a8e821e6835c61e0c97d61df5c4f81df24ae61dc7c5df1da1c6791d64beba1d5858811d3526381d2962ec1d2535041d2058981d1a31a91d0e39401cf35bee1cf266f11ca1fc5c
  | 7, 5 => 0x2b4a3e132b4529312b3e9fc02b351a482b3290202b2a190d2b1b995f2b1859872ae868082adf8a5c2ad101ba2ac5b9242abf74ef2ab796802ab7541a2a7ffae22a71ab6e2a71985b2a5af2ea2a335b0a2a1cd3222a13024d29e31ab9297400f8294ed9c1293c0fd529368a8629067f0b28e8dcd028e13c0c28d581f528c3a7c328b9c5e4289b7f932885da4d28563424282ec36b27d6d48b27b860b627533fad2726dd4726f4968826f3a08026e77b1b26b85e482633d6db262231292610be6e260c96da2608b5c725fb5ca025ecd70125eb7b9e25ce8def259918d02586cd15257d279f256a0f8e255eaa50252ce78025271dcb25029ba324fc8f4624e01f0f
  | 7, 6 => 0x33ae2858339a588733513a603326806b32f5b1f632dd0b8732d3e93a32b1144132a1c46d328291a3326f2842322057b63205a7a731eb022d31889bd631506db03146060b313507a6312d78783123b95530f28d1230f1220030da716d30d3ff15308a8d7e307c5741307ad22f306caa7b306461c7304cf6a4303247ff302f8f99302a0ae3300226232fd47d2f2efe754c2ef94f442ef725142ef08d082ed106232ec4ef602ea15e5e2e28a2bd2e1f778a2e1d68462dfd8d012de359502dd5e4112dba570b2db91aba2d7eac952d4fa5152d189d522d0b08af2cbfb75d2cb917f12c3665772c0d41422c03c04f2bc930302bc2ebfb2bb7e6892ba046762b82e577
  | 7, 7 => 0x3a6372fa3a5db2153a5731083a530d4039d4ef2839c2e4c239956045398091993963a4d1395f96ae39591bc138f267cf38e99df938c4dd7b38879a07387cf532382d8f773829b249381d549c37ffa65537c08b4037a5b635379a023e3799ffed379261a3374a944e371be0213705812c36fc68783685a835367a38523622fc1e3620a03035db239335d968a535d91ad335cfe19435c6fc2535b2263035ae06d035ac22d835a8cf6a358231293576bc2135747c403553e225354adb58353f367835389f973532e67c3502d30835017f8434c730bd34c3851934b8e89734b3dda734aeaf243457b94234534f7d34323c71341c5d50341479b433c1281c33b8069c
  | 7, 8 => 0x42774b7a4266f78e426118cd42581b1b424b72b24226eed84224a1e641d3439141be98b94134187f40ff75b740fd5c8940e06b1a40c06580409a68f4403a600a4006d6f13ff1c3053fc6f07c3fb29a3f3faa646c3fa021c53f73c4e33f5575473f5076ed3f4bc00b3f36e8fe3f11611b3f0679063eb53c103e2424c43e098a5f3e066e433e0301fa3dac6b2d3d7b3eea3d75fd263d71fd593d5db2783d39b9683d1bf2473d084ce73cf912473cb7623b3c9e943e3c771e663c4b2c0a3c1fe1e43c061eeb3bfbc27a3bf115ce3bd380ea3bbb8b303ba52a863b9517d93b8c770a3b22fa393b1437703b02a7df3aa128873aa0418d3a9cdd1a3a8927f03a8040e6
  | 7, 9 => 0x4a5567234a48e1604a4801a34a41b4d34a33411b4a0d47474a07ce474a058ddf49eb0b5849e742d549a0cb71492a2f2d4926880b4902b95548eaf00048df894f48d5dd5b48c1dde948acad09489e7dbe486b9cc54869a69c485e935b485d290d483de49e4816b5764808953047ef597b47e55ee647cd22e3473a6d9247308869472f49f74727e3c346d9577146928162465ec409463f6b2245eb319d45e42abb459ded53458c1b08457df04545701e224566e491456621344561370c4508ab2444f3d80d44d2662b447f5f9c4421a80f43ff470e43f9671443ebd263439cec35437f917b42fd434042fc4e1d42dd4d4942c943f742ad945642a809fe428dfa8a
  | 7, 10 => 0x5141b62e513f899f50f73d0950f4e59f50ee0ac550d632f750927dbd50891df2508168075073a025505de6e35013ea854ffb3acc4fdbd8854fcde3704fc12e744fbcfe8d4fb750c94f6848214f5a6fd74f51f5cf4f028d144ee201a54ed160d14e9605f64e5d1adb4e3c11704e3716484e2ff7f04dfc4dfd4df19fb44da559464da171e74d7d314a4d5ffaea4d5415874d1dfa294d121f5c4cefaf374cd1a6274ca9aba14c87034d4c7de44c4c2e2dab4c0ca2c24c09fc864bfbcd8a4bdde6554bd6d2034bb7caf64b7079c84b50da444b2fa7b24b0f0b5f4b0721694afcfe734afc9a304ad286cc4ac7c9004aacdde34aac3dc34a9c663a4a690cf74a601d46
  | 7, 11 => 0x57f9a6c757cfcfc8578e50d8578794ff57378c38571a964856fb2fd856f73cc156f51c3656d76f9056cdf0e356cabbf0569e151f5676aba05664e7135662ddc3565a3d77564724565638135156167a01560409b255fdc57d55f8209255eaa3655593c9de5593c3105580b5de556115e6555df3b95529dc49550f9dbf54abc92154920a80548cc5b55478803b54617bf95431b23f540efd8e53fda5bd53f8e5f453dc75bd53bbb74d53aba0db538a35da5386450a537ad37253561912530f7a3a530f681b5301942652d27e1452bed35b52bc8da352afc2575288c9f2528577355257801552444baf52368d0152083abf51ff788351d54e51519e47455174bdf3
  | 7, 12 => 0x5f13a1b05f0fe0325f0d19ab5f04a3105ee0352e5ede3a695ed1d7c75ec6a52c5ea7c8325e7206805e5d1c555e4f53365e2b0c335df400aa5dd275755da496675d70075f5d2b433d5d068fe35cc5a5c95cb2738c5c8704475c8048ac5c7c04cf5c0102275bd98c4f5bc465f75bb9c0fe5ba4f13f5b996a2d5b96d7675b8b47325b3254e55b1b4a615b04eb6c5af3e0e15aedd26d5acd5e125ac1f24f5ab8a9c85a9fbe915a97e7f35a4eb54a5a1effc559f6299659d8d2e559d8851359c6666559bb281158f9f4ac58d6963f58cd54cf58c7437a58c2ef5958c2049758a7d3995890651d58871ddb58814a3c5874c9ef5831a6b1581447745813e3f4580bc575
  | 7, 13 => 0x65df9c0165dd7ad365a72849659009a4656b230a6541f6776539ae46652e1b4b650131ff64b7656c6499d3346430b85d640b7fc96403261763edfd5a63e9d65163c828b763b72ebb63b60f3d63ae5c09639a5bfb63494b85632afeaa62fec6b962ef45bf62ddcc1362d6318562cd139662bc2e5c62b7c7fd62adb27b62acd9a36296a66b628562b1627d29de626faee762626a1b625d11b46245d4796241b5f7623567bb622d0e0962284e6d6205d88361eea8e661e99ca56175c9e86142d568610ca97860fd5a8260e5b79460d6c19560d357356061a65e6042e57a602ebcf1601407686001d5a75fecffb25fe0e3785fa494c65f79b28e5f6459b65f48864b
  | 7, 14 => 0x6be971366bcc8d236bab642a6b9d21576b9ca6a46b373abd6b19924e6af2f3f26ad9b6196ac4e77d6ac0491a6abb4c916aaf47ce6aa0f8326a74f2846a5e2e496a55e1356a4ef8b06a4628e06a3e19af6a3a5f1d6a38ec4f6a161b426a01125f69b827ee69acb95069904ec9698f8f7769658b746954d60169415288693e0e7b6934120d6930df5d68a3fc9b689eda76684f224c68377a746821124f67fb2dab677efbbb677c92b967796d5c6773c1ad6767de4a6742a7d36740f2976724a555671a23aa670fc65466e0f1df66dcb78966c18c7966c0728d66adcb0366a3ea2066595d0f66531f0b664adcf26640f86d663c2b09663192576625159d662141df
  | 7, 15 => 0x739446207325284772dc9b3e72bb9bcd72b32c5e72b04c037263cae3725cc5e47233e9a8722f6230722b99a1720d40d57209e55f71fe46de71faf0d171ec22a271da6b0e71c29b1c71afb552713d5d89711f8c52711f3d307114f9d670f57a3e70e551cc70d1106770cd5ae470a8fe56708db2d5707653cd704a6590700e5ff36ffedde16fec830e6fc2e2136f8af9066f80d80b6f6efb416efc04706ed13d906eac48236eab821e6ea95dc96e991aae6e6c12e66e6877376e47cf636e411f136e07b1dc6da035b16d6cbf2a6d57c1b96d567dbe6d0f80b76cd4c4926c6b07056c4a4ff06c2842a76c2278c76c195fe56c0f045d6c0ecbaf6bf616126bee9c07
  | 7, 16 => 0x7b36f6787a6bf5b27a666c3c7a6248037a5716df7a5040567a46f2167a3c4e2f79fc07f679c81d30795be1d7795af53879125abc7901098278ebe05e78e67d3978d2168678c9ddb3788c2ff5788a7b697860e639785ddb127844ff227836797478355b0377dfd53c77dbdffd77cbd18277c666a777540ede77496a0976c081a576bcfd9d76bbf7e376883f0f766299e7765f42f57656ea55763327937630f0817607a4ff7603a2dd75fee2c37590c5d1758859847571a8db75580d3b7529db25751cf6b274f8aee274f44fdf74abd54f7480d247747aa90c74730a65743223257419a07b74197fa67412504373ff5c9c73b1119373b0c3c173ad63de73a9b87d
  | 7, 17 => 0x82b0af5c82aa449a829ec21482771924823c15fd823546b78232e664820db74b81c8c2f4819b4b08816cbadd81573a69813535bb8128f3f380c5100980b4f6378092bff08084d4d28079bf36806c43f7806943d18051bfee80231ba0800315897fb81bdb7f8349fe7f348d087f1e13587f1a8fd67eeda02d7ede64a67ec15c8f7eb814087eb20dc27e8081947e7ba7e07e7211e27e1ad5ed7de629e77de5e2f37da917f67d76b7087d752d6f7d6b8e997d5bf3e27d3d964e7d0c8cbb7cf70da37cf49cf17c85f1297c765a027c37e6097c2d2eed7c25581e7c14e1757c14733b7c13b1b47c02c2c77be3a4517bde17317bd8a2127bac4d1a7b8055d47b5f831c
  | 7, 18 => 0x88b87acb88b703e6888486d1887ad6648869664f8856635b883bf9678838fbc38826a03487ef3f0887e29fff87d4a50f87b698fb8778745f874f8de987499d308748b5c58738119c871f3bfe86eeafff86d9bf6186d62f9686cf65c786bb989c86b1a48786a48463869ca762869610ab86519f6a86515ff186453eb98641203785f68da185b2a22d85a4cbd1857bf627857534288574e552851af91e850c1a6a84cdc56e84c9baf484be928784b40e578453f5e7844d3132842e2731841e33b9841371a88402508683f6625883e19bc583b4153a83b31a7d837e28a48363c3f68352a486833e3f82833dca2282e87a7982e3654682dab29782d9947182ba2261
  | 7, 19 => 0x9003d8178ff96af68f7b5de48f6f7fe28f69047f8f422b598f2a5d038f215ec08f176e2d8ed8dd848ed298248ed0cc8d8ecc8e8d8ec7b0ec8ec451bd8eba4fa58ea062728e902fad8e642c978e5910f58e4e62f08e4b49138e3d634f8e26e5f78dfc00748dc02d048dbe8b028d9ebf6c8d96fa418d8425078d7f7abb8d7869e68d3aeff68d0a84aa8cd3a2d48ccae75c8ccad26d8cbb13f68c97eb368c6c2dc88c6c29718c50b5c68c2f1b5c8bf875f98bd6858c8ba432de8ba351498b793b1c8b69ff958b67488a8b620ec88addff2e8aaa1a038aa94f158a7a9db88a5719878a2c7b6989dd480289b8b80d8952d7948949da1a88d4431e88c0ffa388bf6c05
  | 7, 20 => 0x9728c2da96e09d4d96d1ba5096d0132196688732965c9589964ecda7964d7ec8964c72dd962a53c496004b8c95ebf06295d69c0595c3b19895618bf095546bd09530245f94d1869794c496b294b701b2949a118394603ffe943bc596943a86b1941f7fc4941f261e9413c887940e413b93d7cc4393d56e6b93d352ba93cfe37993b9fb7493aa486f93a98caf939314a6938b73e2937ec4bf93384e8a9336a74492fb6e8992f9ae4292ddd80692c5ad5392b684689279fe0e92646ea39247600d923924e7923619c09228b90e922628d291e1923691b813ea91b41eab9167487391327d41911bcb6191111a23910eeaf7907998f8906c0573902f2903900e35ef
  | 7, 21 => 0x9e92180a9e7bfcdb9e7bcd189e796cc19e60f45a9e58602e9e56811f9e500e169e4ff7719e36b0469e0d47ce9e0665df9dfb72369daa7bcd9d4e037f9d2cc9799d1c0c8f9d185a189d15405a9cee05e09ce83a339ce503cd9cd180c69c9eca5f9c89e7f89c89e5a99c65d4a19c420f6c9c3e0b459c33cacc9c2ced709c0be2229c0945a09bd8f2ff9bd4a9df9b5bb1f19b53791e9b4c72869b04c1289b0132a19ae4adc09abfebe59a7d7b9d9a67f3379a43ff8699ba47d099b7a33f99ad2ed5999ca1e999675f0f995d02aa990e95b29909388398e4747098a4197098999b3d9832ad979811ba8397fd6b5a979e95799781008d9778eb8b976c8913972d7091
  | 7, 22 => 0xa593a801a58d63cca5592595a53f8738a4f18a74a4eccd03a4e8a56fa4d4300ea4b8a863a45dfd3ba4374f60a4234630a3fac521a3bd8ff3a3b74bbea3a7b9afa3a3d1d9a39c9fa5a38de0b0a37295e4a3569a00a33be304a333f748a304b735a2d3ea1fa2b19d7ca28a69a4a2785d63a26fa34ca26ac316a241a4fda2012ffda1f4cc24a1c22db6a1bcf586a19e83e6a18ed7a9a1607947a13530fba116a24ca10bf6fba0fdb8f1a0f982e0a0d0a45ea0c6eeada093d74aa0855b69a06e4f59a065f5a7a02c992da01eb416a0069f599fd634209fbed9729fa3366c9f7bf9f09f72a7ea9f536e7d9f4d72d69f439daf9f31eb719efa02b19eb1c3c19eab0023
  | 7, 23 => 0xab5bc0d2ab377bdcab36f3b8ab1ae581ab0e0fa3aae729a5aab955c8aab8de38aaaa4cddaaa3eea3aa9b79a9aa82d705aa72cb2caa6f4d85aa6547cdaa452991a9faaec3a9c2e99ca9bb98f1a99ef500a9925c3da9907e58a9851227a97a258fa9744f92a944cd73a927f774a902b10ca8eb5723a8cd2faea8ca7341a89a1b07a88bf54ea8866956a87daad0a871d3eda86de80da8670020a85cec60a84c9b72a836e0efa826a19ea7c8dcf2a7c8618fa79b69aca75add60a750f76aa74520ada73712f8a71daad5a7153f15a70aed3fa6d7c214a6c2e021a6bea662a6b98ca1a6b0199ca6ae84b7a699bdbfa6768364a5f1ecc4a5e48c4da5b95329a596faba
  | 7, 24 => 0xb258d772b23ccd8fb1f1e989b1ea3e9eb1a9a3eeb1a7c4f6b1a60c98b18896bbb1838f47b177d426b176d427b0e9a2f8b0d25799b0c038ebb0a709b0b08e6291b05f3adcb0502006b03b1c5fafe9653dafd5efccafd1c83bafcf6e61afb5dacfaf9173f6af81c9c5af7c9e01af25680daf196d51af0db67aaedd696eaec69a73aec114e0aeb8f7e5aeacd1bbae89bd2fae7a07f8ae448bcfadf95653adc2f8a6adbb5be8ada685f3ad7ee47aad7290ecad433354ad13ee5aad09eef0acfdeca1acb82031acb391a9aca6d6e2ac9defa9ac8550d0ac671d8fac117481ac0816faabfb59c2abf9e0bdabdb87ebabbc5544aba7945fab7b52adab6b67d5ab65e7fe
  | 7, 25 => 0xb86b004fb867554fb84f911cb83b2fd6b82ebfcdb80decfdb80431b8b7f96484b7d3b0e4b7d2bcfab7a8f6efb7901f62b77e2effb737b8cab6fad8c9b6f1867ab6d59dc0b6c51793b6a9bf74b6a9ab77b675ad37b66e7038b6622457b6376367b6358400b62ba5a1b600f92eb5e1844eb5dcda02b5d096bcb5b77e2ab5a62fd9b558942eb54e2fc3b533f09fb52bb7ccb50a551cb4e4a8ddb4e1de87b4b27f72b485913eb4734b87b46b6fb3b46a988ab4603763b45fa2a1b44176b3b418e17fb40a363cb40748eeb3fa7eaeb3d5df57b3c056acb3aebd22b3686ebfb341a868b3156a73b313de72b2b9b9e5b2a359d7b2a312aab299699db28f99edb27d87b3
  | 7, 26 => 0xc22ee1b1c22b236ac2085c6fc20805b5c1fb6626c1a5528cc18ac36bc157bd32c1216217c105920dc0eb8503c0e7a473c0e46e0dc0b000c2c0933a44c091cb4fc088956fc04179acc0355286c0324461c02871dec0178e5dbfb0bb14bf8fc338bf851e63bf1f539ebe857965bde3f013bdcb34bdbdc4de85bd5c6ceabd411f91bcb48f7ebc821cd9bc7ca571bc57fc22bc3b9256bc1d1430bbfcd59abbf07120bb93a5babb806acdbb6bf353bb245619bb151e4fbaf14e5fbae435a9ba86105bba606b29ba04d7dbb9cdd598b9c476c0b9b16abcb986be7db985498cb97a58bbb954389eb92d4918b91fed18b8f0068bb8d0f0d7b8b8baf5b8997bc3b88ffe7d
  | 7, 27 => 0xcafc3a61cabe2c2bca91b59aca4dfbccca285eb4ca04774ec9c45eccc99664fac98e47ffc932e57dc8f98b0cc8c9026fc8c83ea4c8bad58ec8b38556c85246a6c81b12f1c7b969a6c7a0b93ec78a2c3ec7780d90c76aca4fc76ab8eac75c52b8c758fffbc72fa268c72a8082c722d832c722c4afc6da919fc68f4af9c68acfd0c677c7a3c64c00a3c6363909c6303997c61b879dc614d73bc603f258c5c58b1fc5c197f6c5945edcc57fd30dc55fe387c55ae50bc5545aadc53e8a00c522215ec5108671c4f17c22c4cca2acc4cb891dc4b98e87c4828b8bc45b15b3c43c116bc3d59e60c3c143e6c3b1ebf5c372122ac3583e79c2d317e5c2a56d3fc245b8f5
  | 7, 28 => 0xd1a0f434d18f4277d17225bbd16ca0bed1566dadd1563e9cd1345627d10ff778d0eed897d0c45f67d0b92cb0d0b89242d0b2fbe9d09d5641d092986ed0773d02cffac402cfdd8c9ccfb93b24cf73c5f6cf65523ecf5db29bcf2707bccf104267cee27a34cedaf033ced7dda7ced659c3ceaee3ebce43ae61ce41eb94ce2e0464ce0fb18fce0776ecce07748ecdefb0f9cddd56f8cdc8ba32cdc8a123cd8357a1cd536612cd4223a3cd3ae17acd2585cccd20c72bcd19e6bdcd021b4cccffafb3ccf8b549cc945c56cc86101fcc7d1510cc67d89bcc5e9a47cc3c097fcc0378cbcbd0007ccb7d8f0bcb7d4e04cb76685acb5012d4cb0efcc3cb07ee5acb03cefa
  | 7, 29 => 0xd7899138d788d87ed7809995d7806269d76b15c1d7477d50d74112a8d73f0427d73b93ffd734ab98d71f4540d6c6c233d6a04de8d698d3ddd68847bdd64732f5d63d492cd61a4d78d5d51448d5bb2f15d5a576d8d59f3e98d58fe12cd57f7a4cd558a97bd5443201d4e7262dd4e3be7bd4c47cd6d4a673f0d4a6262ed4957d27d4625fc4d45e380ed456f126d43a869fd430d163d41e742ed41890d1d4138bfad40eda1dd3ff0dd7d3c51035d3b5450fd390de36d37f1829d379eceed3787394d35f5289d342b8ccd33a7929d30d843ad2d9b452d2d79b92d2d4b27bd299ea63d24b7a5fd21a4e1cd2136e84d1f7a631d1c7e360d1c45b80d1bac628d1aafba8
  | 7, 30 => 0xe00f3e87dffc0a28dfce5343dfb96348df99d6a4df8df90ddf604d6adf51b9fedf382235df15b644df02dcfeded551a2deba57b5de579bb4de53bb01de49630fde42884bde25f21addff65f2ddc67908dd9fe76fdd4a50d8dd13c356dce85762dcb029fddca985b1dc8f68bddc851221dc7a461adc47429bdc0d573ddb94eee6db655438db61de09db61cf48db43c94ddb3dab48daf3b57ddae9d0aadab95c9dda803c01da7ab10fda778c38da551605da50817dda4f6143da34e9b4d9e0ee8ed9c736cbd9ae803cd984ba31d96efa81d959f241d94804e8d92fb6e0d8f56457d8d386a4d8a0dad5d897976bd841a5abd809fbf4d7fdd228d7bcbfb8d7b6e0f7
  | 7, 31 => 0xe643d2efe6341ff9e62b425de626c786e601c490e5f2c308e5b161a2e5ae6e8ce59a34f8e57d36abe54e26b3e533ba15e529538ce5181e65e50d3a86e4e40a1fe4af6b02e4a63fcce49a5b9be4966ad9e492a484e48f5f95e4844c2be458c67ce4390518e40d1f0ae40bfd58e3fc2912e3f10501e3c6fa69e3b089eee38f2d78e37f5dabe378c9bae35d3fd8e33999ade32a3eb6e30df211e2fac3e4e2f73a11e2d1c9bae2cae4a0e2c5e4e6e2b50a36e28a04cae283c095e259f54be24c29f7e2435519e1f67791e1f0335ce1b9431ae1abb9bde18f7b56e171d8fde1469ddee1416888e12ddecce1284933e10cd1bde0abb479e0ab69b0e02d5405e010dfba
  | 7, 32 => 0xecc7a8e4ecbae705ecb91f5fecb2ef96ec99ef6dec87d0bfec7da42fec7303baec72facaec452a34ec43e29bec41d777ec323df1ec314009ec182ab0ebf44386ebdf6d91ebc3691beb63c747eb5bbcf8eb222eefeac36ef1eaa78c21ea90d0f0ea8b3a97ea77d118ea5edef2ea4e9f6fea38ae46ea2dda97ea290b9ae9d302b0e9c558dfe9a376e3e9942c9ce983a883e97494e8e96f829be95e41d0e95c5000e93d90ece935373ae8e261d2e8bab8e2e881f5cbe85a7ff3e8336057e8149b85e811424ae80f76f9e7f0ef27e7e7ce24e7deeac6e7de0051e78f22d7e77db511e76c92fde75621b1e73ba6c9e6e489dbe6da59fae6b4c439e69551c9e65553be
  | 7, 33 => 0xf3733036f2df8832f2d187a3f2c6f385f2c6d5c1f2a9e7a4f2945584f27b317ef2543717f2448c8cf2372064f233664cf2099ea7f20136dcf1c80b63f1bbfcddf183f737f15a53caf148351cf1411580f1195156f0ddb18af0d596b7f0be3d76f0a4ef4bf0857a5ff07b02c5f05e0487f0564861f04f03a7f047ce9cf023263cf01156c3effb4bc5efedb01defbc7647efa703a7ef95b2abef7db586ef57b8faef502352ef37b997ef335fc1ef2f1956ef015542eee76e83eec09033ee803053ee7eb29eee58d852ee42fa70ee30b5daee12c54dee091011edc3c90ced8d83bded6973f8ed2d3eceed26731fed2597f2ed115675ed04f324ecf958ccece2a26c
  | 7, 34 => 0xf9fa5aa8f9985f69f98f4b6cf989d721f9611aa0f92e4bd3f91c22e6f9042433f8ff1385f8866667f880c6d4f848f742f833943df8272205f821a1bdf81404faf8037aa5f7f8234bf7f54a0af7c28bcef795dc06f7813a1af7756ad6f7751f32f760f6a9f75ed51bf75b3d8ef739e369f71c2938f6fb34a4f6f4ac3ff6f4507cf6e2d052f6df3c68f68e4a3df67bfea6f67a3bf7f670f085f65e2a99f64e44b1f644b462f63bfaf0f61649e1f60c94a5f5e595ebf5e05daef5c74da0f58eacb7f582bca8f571d971f542c7dcf533c067f4fa9005f4fa5cf0f4b303e2f4a423e9f4a1f9dcf4782ca3f476a742f4468a17f4037259f3f82decf3cb534cf3baeb76
  | 7, 35 => 0xffff0634ffb86463ff945926ff86098aff640b3dff63888bff3d1588ff1f3ecefe971ab2fe7e7e7afe740ce3fe6b2bfffe6ae332fe24198cfe188e5cfde91a7ffd90ee05fd6e64c1fd676c26fd563f8cfd43650bfd0cb047fd00d541fc8bca0cfc7614e9fc697111fc6939e5fc52099dfc3bbf7bfc20dd5afc1ba1ebfbfc5270fbc7748afb9c1d90fb88fb78fb7e7c6afb71c623fb6ae381fb3e6e67fb3732aefb2abd33fb1fc498fb185e60fae284f3fac7c221fac3d065fa9321d7fa546e3bfa350ebb
  | 8, 0 => 0x140ddc32133606d912d88d17126f593f126ac74e122bc8a911c9fc59117fcfcb116979de111d5c611101c9f510dfc44d109989db108cbea20fb8102d0f970d4b0f52f7e70f1c517e0eb2ba8a0de1f81f0db6ae630db3a33c0d359d660d31a8270cf6d6570cd4669f0cd29d6b0cc838990c11c00d0bedd9ed0bacb27f0b8bbf6b0b5d6d290b54aaed0b203b970ae68dfb0a4a180909efeca509d69a7109c8d28f0907828d07f0d0240790ca2a07852a5a0769545207540f0806940e550626d89105a02dba04e56c6204be9b5d0451cc9a0402104d03e5727603be3f610396e73d02f5fddb01c0cf2f019bcd0d01737d880122554d011dc73700f26ece009cec3f
  | 8, 1 => 0x2b5379482b384c9529e93d17293de18527a4a97827928aca26dddbc7268e2ccc2664b32125e008592563fe192547379b25029ba324f1d90e24923197241a19e723f62a9c23ca24ee23a42b1a2238b79e2209c14921f40ce021d460ea21a9023c20bd10b41feb40ca1fbe639e1f96edc61eaec2be1dbf2e791da0f8bb1d43fbd41d3ebfa81d22f2e51d0c61251cc1ea541c9e7def1c4478291c3bd1d81c1160c61c02e4e51bebd8d51b9b06e31b96e8611ad3e37a1acafc521a6beff41a28899f19959b0d1983ef5b196939d2194eea6e1917953718ed5c0818b98c201867ad1418097fbf180356601741648716c885cc167ebc1d167506e1161ad833141724b9
  | 8, 2 => 0x42ed440f42a809fe419260b7414c6349412582f040fd5c8940b9cff8409e34a4408d4406400015073ff9b6cd3ff1a89f3fd89f2f3fd242ec3f521ef63eca17bc3e22f7d83e0da1cd3da2639c3d88f5423d41059b3d0bb5b13d084ce73c79d3023c2d8a3e3c0f54cb3c05e1c63bcc4b8e3b9517d93a4a87f9392a12193889bf7236aa15773661bf2536209e1535e8537e35db239335826157352b3a5934d1c21a33e83ed833dbc03533c0c90033ac494933833edf33513a6032c96d1e3265f799322748f031dfadd331b30d7c315f0dca313507a630b17a1b30a9414830797d6f3069bd2d3015b40f2ff1212a2ee5f83b2dbb214e2d6782ad2cf45da32b7a0cc6
  | 8, 3 => 0x56713ef9563d6c9d563a363755b00d5b559741d6555e780a5514da2a53fc1e2653e9ff78532b31af52c6dafb52b2351452377d0751529dc45123e01950d632f750c1bb7d50a840dd4fed6a864fc5f4ae4f4e6d214e26b9014def43ed4dcff4e94d90f8004d2e4be94d2885244cfebf194cd3f7294c8d80f44c50a0f34c1adfbd4be20cd84bba97004b8b4c2a4b36c4a04b0d46544a93910d49dfd61949c137dd4937a4af490e14d748bfad1f48be36e9480f820f47e56217479295b946f3f1d646d9577146cd9c50465f78f845c5716345a5e830452bb7f644ea4890449d41de4433319843fdcee443cfd02243cc419643cb072843a4cbbe438a0115436b49e5
  | 8, 4 => 0x6ea16f056e3ca8b56d97aec66cd46e566c96dad26bf88c416bf5ec266bee9c076be3cd786b58cb236b3d020a6afb3f026af4746f6ad542766a314b076a0e5a8069fc3c1a69904ec96986998d6952e2d9690b0d3968e6a66067af13ba67360e8c6716b47367108e52660e5a6c6608c413655be55d65508c2c64bb1a686438425e63ff7f4763e033f763e020e463d8096f63ce0236630363cc6257e376621b7fc5620d6f8d61d2dd3a611f66576091d258604bbc7e602cf47e6013f4555eec2d245ebd6c475e4f53365e471a635c6c86d75c5597f65c0fa18f5bf8a09c5bcd8fcd5b919bb95b1760205ab5abb15a9a336259428c4e592b668a58c7da54567ab1f4
  | 8, 5 => 0x859d96c68513d73f84fccbd184d2c17584d0ab2d84135e958402ce37836a9b7e83199136824f20f6824ebd76821d710e8208b7c0816c4ed8811ec7de80b185228077f71980067e947fbb0c1d7f82a65d7f1e4fa97e2a903d7dd7bdf57db0481d7c3a52057b7c8fb07af98ef17ac297f57a5bb7ea7a05332c79fc07f679e86cae7985c0977937382478e4f5a276cf8eee76b73a477651891876374ac775b7bbb0759045d8749a204b745985b3740279ad73f742fa73be14ec73a4843a739f2b397391a15173793d24735a86ea733d135671e530e771801e4471631f67712a2db970e422b0706ffaba705b213270519bba70227bd6700149d46f653f376f36b6b8
  | 8, 6 => 0x9a7af97c9a02cdee9a00e6e399661cd898a7fe4398a6ec6897b3be8397a2ad88979476b89790a9e0977c745d97181da996f519d99668f5c0966087349629213695feb81b95cb9afe95b97c50958aec4594ea215094dbd1b49492ddb294213f909406f9df92c42ceb923c7675917f8e9791505196913e368f90dec3a2909436918f66a91b8f0252678ee513968ed4acb68ea1b5b78e5c135a8e349d828e3118c78dbf9f568d452c7b8c97eb368c8fab938c27a7848b9a7c8c8b3625d88b1d15ca8ae474e18ac1d3288a89889189cc6f6c89941c668969c3558911bc2488c8f86088c3fb858899f1fd881c49d6871dd38d86ac8c48861b4d8585db428985b3ccb1
  | 8, 7 => 0xb14a7c74b0b62913b0b06ff8b0316723afe37ca7af99e6ccaf8e44b8af7aafbbaf359018af1d0a4eae6ff2a8ae5dd3faae08364cad1f9a1cacab5189ab75d046a99d0106a96bd003a9536d8da91c00b9a8fc3611a8f48ae1a8aceb64a88cec01a888922ba7787976a64e8b36a643b4c5a61c3eeda5ef21d7a5dd0329a5c5513da59a5c9ea5938a8ba54975f0a4c92733a451de4ea3d3d878a3ac4ce7a2729855a27129fca184c90da0bdc985a08ce91fa0643912a05927dda039bc459e626cf09df24a1a9deb9d439de491ff9dd97e959dc6e8679d3b975e9cf9c3bc9ccdfc249c4ff64e9c4dfd449c26fc249c0a3ca09b87d20b9b237b579b0e75849a80d3c4
  | 8, 8 => 0xcb78c448cb5da1a9cad7f953ca965058ca94fea2ca93785dca1e5d15c9ad816cc972257ac92fe007c90dcec6c8fabac6c88323f1c87c4895c7fd48dcc7abb727c76b3ee8c75b6fd1c74aa3c2c6579413c629c73fc58557c3c492f2f4c3753fb4c33bcbb0c3101f35c2d474bfc2a56d3fc242cba7c2157f87c1522335c11b76cfc0edcc81c09467eac08ae272c088584ac0716189c0701b3dc026c9e4bfb0bb14bf942fc8be2c3e52bd95ab3dbd880469bb553d6fbab4727abaa031c9ba11faf3b940c30cb93140c9b9046fc8b8db3bf4b8b93da7b806c79fb7794bf6b6c414e4b5f481dbb5e0fc76b535655eb399a266b25ec8e9b1f1f8aeb19e29acb158ad0f
  | 8, 9 => 0xe50d18f3e337d007e2a22ed1e27df1c3e2182b15e1c02f6ee183f5d5e10d9320e0b0bd65e03fa7b4dfcb65f5df890945df0b1436deae0fc1de7c5035de355179ddb2f137dd3b2710dbe0235adb747efcdae1e332dabcacbbdab6ff36da5e734eda025fd3d9f67adfd9e2caf7d99ad6ebd992242bd963f390d7fdd228d7c1c93cd749a837d71460e3d69e5019d676da41d6363344d58f793dd544585fd4c65289d45c4130d3f99519d3f12e28d35f5289d358ca24d304bc80d2cbc550d2c7c583d2b37aa2d277431ed271ba71d175aa0ed118e234d111535ad0ab1f49d09be3c2cff609b7cee4c42bceca0d03cd79adfbcd52d7cdcccd458fcca5cfb7cbdb705f
  | 8, 10 => 0xf9ef9b5ef8efc2edf87f3071f8037aa5f7af6be0f7a272fef779aaaaf75ba0adf6b22f67f6a010b9f5b49804f4fa5cf0f4ed8e48f4da989ff4b6683ef46969daf452118af3f2f90df3b2e47ff36e4cfcf2084b3af1de1c4af1dccc71f179c596f0ef3257f0715766f071128bf05ab396ef2e9b0fef2e4d3def1c2e8feeb98278ee9a4055ee18b783edacebaceda087bded876edbed71f1d3ed69ac1eecf3ebfdece124ddec4ae460ebf3dd49ebeba476ebe13684eb6b0ca8eb5bd121eb5881baeb406b8feb1c83beeacf38b1eaa4dc92e9877a69e95ac8b5e892c0b4e78c552be72b167be7125d9fe6c3db03e68136c5e62388c3e5856fa9e558f2b9e5563db7
  | 8, 11 => 0xffcabaaeffb3f673ff652815fee14d72feceb7ccfebb539efe96364ffdf7bd66fdf4a2a0fd76da79fcd4c3e5fc327fb3fbcfa734fba0a51cfb3c38d9fb1f7172fa359d84
  | 9, 0 => 0xf9554771f92dd199f582bca8eab44034c708d5a6c68acfd0c43bc065c0a94172ba47a138b91fed18b749d50ab158ad0fa0e187959437159c8f8b65ae8302b3d669904ec962a89ff75d017f514e31041e44efaef6448b58423ef2c9303e51fe3b3ba45360358f846f242a74e0196926bf17a485a0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x192821906000606914205004006402c8218000000000041020002a820146001e46081039004006aa080518000181410c8300000000001420800620d5410c0000000000000100188505043006cb10a0a08800000000401880800001a202101711182040640164b10a0a08801c44608103900590c4282822003718850504400c2b088a102802d86214141100000000080710107984450814010f310a0a08800dd6214141100292c4282822003618445081401e43028201c8018962141411001b8c222840a008000004804202
  | 1 => 0x62b108a9888060046081038c058a8c10203200801040280e300000140b2086000041148314c0000c0a0805180000000000e102002304080c6031c20455039007b28202c82a018018450508303002084a81c6009546081019004006482c82180764c4058c54030028264a086000036149410c018a8c10207200b1518204c4401003088a1026020006904038c012a8c10207200801814100e300000008201c401c8464c401900c000000003082765040590540100034a0a08600000000001840a384080c07200f60c5058c4401
  | 2 => 0x3128201c6010546081019007b28602c86a01f15182040e4010032a8219060185460810190040082190071800001a4508130182a304081c8031d31514205004006c0928218000141525043000000000004204c506914205004006c22840980f10d945081401001b282014601d83141631100f0a8c10207200801895050430000230a418a6060025508038c0dbac2a2840a00f64c4058c540140b084a81c8020036504038c00006ca8282180754c545081401eca180b21a8020025508018c0c00c2a2840980800004100a200
  | 3 => 0x230629886060051514204c0400c221a071808000000000003001322a81c6020006416314c04000000005080001944140a303001024a81c60200650c5028c04004080c09180801883140630100218a221a6020000016410800008aa12621818018831406303002320b192606000010d02880228c21aa40a00c70815110d401e42326201c80655460810390040064a0805180000954100e3000031282014601c546081019004000000000002000d8505043008e2b04098a8020032504038c00008219005180000d952504300
  | 4 => 0x10a03024602000001643480c006280c05181800c5454c4303000320301c6060006406048c0c000c9a8031818000a038123010018a6201460600164d4018c04008c8a80718180081254063010018a82988606000280e048c0c000022803100801844540e301002326298860200460c5018c04008280c09180800190590530100230628146060031406048c0c00c418a091808000042006203000aa2a01c60200000c9410800006c90a071818001905905303000aa2a01c6060005406048c04008c98a62181800000540a200
  | 5 => 0x20aa221a6060046081310c04000002c62901800003150420000000000000000031016314c0c000020864100000000180a203000000000000200000c9028800008aa2807180801883140e3030000c070246020006406028c0c000a81c09180800c5310123010000005024400000010941080000002828210000019058853030030a8600c60200650c5028c0c000010203100800000280e203003108281c6060031416310c04000301407181801050180a3010030a8480c6060041406038c0c008c82c42981800d941006303
  | 6 => 0x1aa8a1026020026416414c0c00000000000280105038123030018a05024606000000602880400c2992031818000603812303000000301c40000204c5310c040062988091818010405905301000326a024602000001641480c00ca18a0918180119058c5303000008a1924000036514204c0400001a8031008000001812201002928a18a6060015406038c04000aa2a03181800000000e100003108680c6020041544434c0400c2902071808000035504200000006480c400006150c038c0c00c2a120318080188434c5301
  | 7 => 0x6401c400001640e048c0400c6a120718180115520c53010023203024606000000e04880c008c18a07181801884140e3010018a8a1026020062115314c0c0040a0a0718080188414063030022aa418a6060052144434c04000aa0a0318180119254063030020a8a1026020053548414c04002c9a809180801050280e3030000c050246020020515314c04000c8a809180800060281230300310629886020000000018414008c9880718180000525042000029aa420a606000014142080c004c82c82980800952040e301
  | 8 => 0x20a030246060043406038c0c0082a0807180801183140e30100230629886020026416434c0c000001403100001054100e3030022a8a00c602000010803880c0086a1803181800c5434c43030022a8a00c606006110d028c0400ac10262980801883140e3010021a8a102602000000603880400c290203180800d921412303000aa0501c602006510d028c04008c80c0518180188314c4303002120301c606006150c018c0c006c90a071808018443412301000344081c6020046415018c0c0062a1262181800810180e301
  | 9 => 0x1320b18a602000009501880c00a2a8886980800d91500e303002326480c606000000604880c008c18a0318180000324c82000012a4080c6020052514314c0400c420a03180801884340e3030021a62a1860600001090388000040a0a0318080114520c5303003288281460200054c5018c0c000012a0710180081038123010020a030146060006416314c0c00caa1807181800c50180e301001aa6a00c6020016416434c04008c98803181800d5350063030022a8218860200054c5048c0400c212a071808019443406301
  | 10 => 0x21aa620a606003140a038c04006298805180801193100a303003088a9926020026416314c0c000aa1a0318180000435042000000024a084000006416434c04008602c869808010d0280e3030018a0702460200464d5018c0c008c9880918180189314c4303002300301c60200650c5048c04008c82c6298080104059053030020a62a08606004340e048c0c004c82c8698080019450063030002a8480c60600614c9018c040086a1803180800c4058c5301000006481c4000006915310c0c008ca8886981800003200a200
  | 11 => 0x230628146020031406048c04008aa2807181801190180e30300102a221a602006210d314c0c002a902071808010d018123030018a0b1886060006914314c04002ca28031808005935006303001b2821886020000016414804008aa0807180801884340630300000848144000046149314c04000302c40980800d92141230100310628246060062105314c04006282c409808000032012200000000501c4000062115314c0400c620a82180800060280e30100000070244000045406038c0c00c422a62181801884340e301
  | 12 => 0x18a82988602006150d018c0400c2a1a03181800813140e30100034a221a6020045514314c0400caa086218080115450c53030032a8200c606003140a048c0400620a8071808018d415043010018aa221a602000010d03880000c498a621808018d415043030031a8281c60200000c904880000c2a1a86180800003540a2000031a8281c606006510d028c0c008c9a803181801150280e303002306a90a6060031406028c04000002c62900801854350c303000008a81c4000043406028c0c000d1a8091818018435481301
  | 13 => 0xb2104060036454038c04008c98a051808010d3150c30100228a418a602004140e048c04004098a03180800c503812303000008200c4020036514038c0c008c98a051818011931412301002322a81c60200000162148040040a28629808011931412303002320702460600460d5214c0400a2a9086980801191540e303001022a81c6020021406038c0400621a8031808010c0590d303000342a0246060031485310c0400a2a9086981801192540e303000004a81c4000041406038c04002ca2803181800c50180e303
  | 14 => 0x86a18406000010d430804000020a03100800004540e203000008a10240200000d404880400000008688000000454c5201000008281c402000010942080000000000308080000054062030000007024402000010c01880400001aa0310180081314123010032a6201c6020006914314c0c006ca8a409808000032006200000b28a01c6020046485038c04008c292629818010531504301003108298a606006150c038c04008281407180801192140e303001b28201c606002140e048c0400628140718180000520c5203
  | 15 => 0x2420000000004244000000102829008000000049100000004081c402000005404880c000001409101800005210d2010000086a1840000000c531080c000021a0310180000415042010000062988402000011431480400000140710080000354852010000000190200000000032440000002180710180000058c4201000008601c402000010541080c0000208071008000005412201000008480c40200000d521480c00000008408180000454c4201000000b18840600000c50488040000000820800000043412203
  | 16 => 0xa2902402000010903880c00001a842900800004500e20000000a498a406000014843480c000021a09100800002540e2010000040824402000011531480c000010a031018000035481201000008601c4000000144434804000018a031008000043006203000008a9924020000114038804000022a62101800004140e203000004281c4020000148414804000002c40900800003140a201000000301c406000010d02880c000018a07101800005110d203000004281c406000014c4148040000208621008000052105203
  | 17 => 0x8a00c4060000115018804000022807101800003100e201000004a0244000000016324804000020a051008000052505203000006201c406000001632480c0000102621008000043412200000008280c40600001053148040000288649008000045406203000008201c4060000055038804000022a42901800001540e2030000086814402000010504880400001aa821018000002812201000006a10a40600000d401880c000021a64901800001500e2030000086a0a40600000d5018804000022a0710080000450c5203
  | 18 => 0xa4a1a40600000c401880c000020803101800004140a203000006281c40200001053108040000102869008000045485201000008480c406000005403880400001a80510000000414122030000062a0840200000c903880400000a809100800004340e20300000a2992402000000002840c0000218051000000025406201000000000c20000000c903880c000010a03100800004500a200000008a99240600000c501880c00002928290080000254c4201000006aa08402000008504880c000020a429008000031485203
  | 19 => 0x86a0a402000009531080c000021a62901800003100a2010000062014406000010931480c000021a64900800003101220100000620244060000148314804000019203100800000590d20100000a2a1840600000c901880c000020a6490080000204c52010000062a1840200000c931480c000029262900800003140a20300000a620a406000010d03880400000000908180000000c5100000006a0244060000085048804000018a09101800005150c201000002a824400000010903880400001880310080000214c4201
  | 20 => 0x8698a402000010931480400000002408100000324c5201000008a81440000000c543080c00002100510000000434c420300000a6a0a406000010931080c000028a869008000031504203000008690a406000014543480c000002c42901800004200e200000006a024400000014432480c000020a6490180000414c520300000829884060000109048800000000064081000000000a102000004a01c40000000c5214804000029a829008000032412201000008690a402000010d0188040000192091018000041485203
  | 21 => 0x43040000000008408000000000c41010000000192202000000043040400000006488180000001051030000000014202000000031040c00000008208180000000c5101000000018a2060000000214404000000086081800000010d101000000000c20600000004104040000000408808000000105101000000021a206000000003840c00000004288180000001091010000000212206000000004840400000000708080000514c9203
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x241000c0003c070380500c0e034070300502c000140a01c090200501c03014060140400c0200400
  | 4, 1 => 0x4c0301c0e04811
  | 5, 0 => 0x502a0a4140a02706c250702605c250901408c220842007c140781d0701c06c1a0641805c1605414
  | 5, 1 => 0xf03b0543a07c150dc3908c380dc150d8350a834050140cc2807c150c8310c02f0841e0b82d0b02b
  | 5, 2 => 0x11c400a41705038118140884505c2b110430dc42104140ec400703f0a03905030068140a43e0f432
  | 5, 3 => 0x14c521442a140200504f1384d06c1c0e0280704c088390504b0503712849080321202b06c1b0501a
  | 5, 4 => 0x16c140ac3209422100470ec5a0e454084590542b0b014160570a41c06456154270a454090350782c
  | 5, 5 => 0x10c2b0dc2318c5d09c1b070380502505054188610881c10840138321805f178381744a1703405c25
  | 5, 6 => 0xdc6a08c48070691a0300501a138140501719c1a0503705c290ac3c160321981f160271506519048
  | 5, 7 => 0x141b46c160540f0221ac2b0901f
  | 6, 0 => 0x2148420c82204801fc401f87d1f07b1e8791e077160761d417194740e0731c8711c0220f8251bc6e
  | 6, 1 => 0x2547c250930dc252482524458240401941705c272008f238652348c22c8a2248821c872183e10080
  | 6, 2 => 0x1f0ab200aa0f8a92a0a7054a61f0a5290a3288a1088a00e09f278252749c09c9b268991f09825c96
  | 6, 3 => 0x100b92e0170f8b72d86e2d4172d0b31f0220f8b2094651e8b12c0af05cae20017088762b4ac10073
  | 6, 4 => 0x334cc2dccb328383246e3201531cc61b8c52bcc42004030c402bcc21f8c1300bf2f8bd05cbc2ecba
  | 6, 5 => 0x248dd370790dcdb368d91fcd81941735c3e05c270f8d605c22160d5244ce350d3160d2344d033cce
  | 6, 6 => 0x3b0eb260403a4173a87c294b13a4e839ce62c4bb394e4094bb094e332097388e138015330df194de
  | 6, 7 => 0x94f83dc273d8b7088270dcf52e0383d072380b22a8f33c8650e0f10887e09cf0368bb3bcee100ed
  | 6, 8 => 0x2dcf840d021fd012d037400ff1e4251c0cc0e03e26c15330800dcfe3f4f73f0fa358fb260fa3e4e4
  | 6, 9 => 0x4410f09d0e200381c8e7390da4350c20c6542c15429090f8224201741c7e41905410ba218152b425
  | 6, 10 => 0x468f731015095194607c09440355174591545025054271e41544d122ecd13410f0943e444d43bc15
  | 6, 11 => 0x49897095250f890490bb48d22104aa09d213e9203a11f4383708815478154749a26494194224711b
  | 6, 12 => 0x3e1034c4224c0f708822194b94bd2e3bc404b52c094784ad2a0dcb33347c094b24a4824a08205527
  | 6, 13 => 0x470372e4721f0793113c4ed3a3acf92013a4e5384dd363a5352ecbb100b14d1334c8412b4b710084
  | 6, 14 => 0x530de0554b438ca2dd4a525480dd4746946515441e0f7455431c110509412ed400553f4f93d09cc8
  | 6, 15 => 0x5d4309d540f815201532c038220b9194bb19417194402ed5205cc405d515404053c8c5394d0dc58
  | 6, 16 => 0x574aa104f64fd3457022310d34e8c834d5b568a91f041088b33bc175655855c3e2dd562ec8e55480
  | 6, 17 => 0x59d660556526ce459015269630dd6209c65194a635c9837d370541546d381615810561580c857d5e
  | 6, 18 => 0x4e4b75c8b23f8385c47e05d08209705bd6e100cf4d56d5b0a7054e4054a91dcbb5ac581d56a5a568
  | 6, 19 => 0x5c6542cbe218252b4251f0172d9572ecbb2e4745d8865617505440239672012c438ce5d0cc05573
  | 6, 20 => 0x957a0f825384251e52419567194270948c194150e1382a4a60547c1f0655e4cc21c723257836977
  | 6, 21 => 0x2f92119465270e61e0ad0f8e458d2a2d4da160252d89860d820dd81600375fd7e0897d05c385f17b
  | 6, 22 => 0x3e43e0e0bb100581f0386258805c171e82731d876193819558054b11d98561072210b75c07c2e415
  | 6, 23 => 0x4e0990551a2dc176283e3d18f194650947f2f8586386e2c8153c4d3200156358c218221018b62919
  | 6, 24 => 0x194b105c15650e2554ad0956340938055933959264475330ce43c3e31065640cc0f83e4202209548
  | 6, 25 => 0x9d973a4372c4bc658804c91b1f13438440200655691d195382ecae2ec911c8ed36995095673a458
  | 6, 26 => 0x66d9a1610a0f8f76652f628b73812a194380547e0dd982bc3e2e5382683e3ac25320d42dc152dc25
  | 6, 27 => 0x94ae1f0ed46d00598af3e52c3503e33037160cd674bb4e437088b258817670d6530b92a0250f840
  | 6, 28 => 0x5103759cbc685382451c0e1a0054651f0da440e72b4375dc3867cd02517146c251f19e05d381fcc4
  | 6, 29 => 0x3dc3e05c9b095a8201471f06545da72b48020825699a5055382bcbb6901543da345815561251b9a2
  | 6, 30 => 0x194ac195ae4896105cb03e1033bdad2a4fa6486529c3e05c170e132539ac6ad4d6a91d6a4272b8e4
  | 6, 31 => 0x5952c2e9100dd596c4862d0150e1b005480311922b5af2092705c225bd0955d673e51b4e170568de
  | 6, 32 => 0x4dc153dd88104150dd673a4b9094b12ed606d1b309d1309db2510bb59c176492f218724e15d088a9
  | 6, 33 => 0x5c7c6f422354276f14e6494d1dd3947037055bb6e963344d06e5b8438156dd1637cb86d9b50dc99
  | 6, 34 => 0x8817714747103870cb30f9c24e0175257d559c15543856025361c06fd456f9a80f8172c06519465
  | 6, 35 => 0xe183194bb5906509ce7724861f08072072294651055d2203871c97218ad718d309415571774392e
  | 6, 36 => 0x4e563738272b8274fd8a4d5cd5b5cc055cb34dca4e9631b8f4054370956f2a4ef2a07c4614310037
  | 6, 37 => 0x7410e0dcdf585cf055925f1602b422
  | 7, 0 => 0x2a4bb19479055df1f1df779d9775d9771db19479769d91e5d875dd6054cc755d474dd22dca82edd1
  | 7, 1 => 0x1e5ef055ee7a9ed7b1eb200387a8177a47974caf195e8200257703879de679479791e3789e1195e0
  | 7, 2 => 0x7e4fa7d1f8755f73e9f6795d3764b7330170547c2edf57d1f17cccc1b8227c9ee7c50e2eddc7c1de
  | 7, 3 => 0x81e0b7dcbb82a091960881e06816047da03808152dc65806007fc7c7f9fd765f67f1f07edf97e815
  | 7, 4 => 0x7c41536a13332128347c369f6095ea76dd9844fa8401574e0783de683a0d2a13a785d37b9858307c
  | 7, 5 => 0x547c054c8865ef76065752181f1b27d0cf5ca07054228260285ccc05616096151e4a9754c82a214
  | 7, 6 => 0x879e274deb3696379e1d05479768802a1d4871f17a0bb0561b1961a2ecb805415815d3195d62ee09
  | 7, 7 => 0x85e267522578438368797c8bb4b5ff36a2405d0e88e226ddea751db1f22105cbb7a4158821f194fa
  | 7, 8 => 0x2ddff750bb8b9fc7bc911941559dda2ee17335d92ee2d8b0c87be2b860bb8a9ef8a62889df2764c8
  | 7, 9 => 0x54cc8dc800561e7bdd58d879880c8781f285e352ddee056348ce327fa31820fa7c62d83e308be18
  | 7, 10 => 0x1947c054653e815322128f9db3e9f28f63c825db19465834651953e8ee3a81065776393fc158e20c
  | 7, 11 => 0x70218841d20886509465819d433231839db88a417fe28089ea78815194651941533e401f1d18823f
  | 7, 12 => 0x88151e5f67d0a87f5b2195f30553a809df90cfa4e815330257fa42368d22a6297a5ef05cc876c65
  | 7, 13 => 0x335d92eccc929dc7be24881d489e08926487d9ef32079829e87ce478fa46194158d6452ee442a215
  | 7, 14 => 0x4ea282a1fb2e0171e5d48b24e368158c0158ce4d7fe28056217fdeb785d39310e92c174e8c82eccc
  | 7, 15 => 0x4ea5208a51800bb055d427865750cd2dcbb929fa095d42ec152ddee8fe507863e0e01793c798c0b8
  | 7, 16 => 0x75db77a1f34ea57330152bccc959f177ddf954b81965494dfb36838055e1891f194653919d97aa35
  | 7, 17 => 0x194b8095e88ddf390cb781df60549143a597ec65194658861e9607919617899fb8a9d5095e82e025
  | 7, 18 => 0x1e46574c657b465196223310e054154ea0b36a5d1964c7b8c8970bb799e34c9df4fa5b76e5a1e465
  | 7, 19 => 0x566498e62986609089e78600949ea501ea97e337bde10541587a308f65e7f815915df95c388e5f4
  | 7, 20 => 0x3693a881dc76dde99e4a758151e53a7a220056661947978650874158fcb7321f0055439941580dd4
  | 7, 21 => 0x7ec79055d709415701db9426a7fe567e5d52ecc892c799622876e69245f69a1ef1e5dc74c651f07c
  | 7, 22 => 0x5605994a82e1ee76c7c8307c195f3055727f8bb87e6d2dc7974e6c96df39a86581de97ed3a9ae16
  | 7, 23 => 0x5480195dc8bdef2ee739ca717a0b71e6701965b089e1054657bc387e50e8a0152e26f9b92d7cc15
  | 7, 24 => 0x7d022096097de267edd3054a9321f4194b82a4254b4b70e2647bdd21947c7bcbb1f10e095fb1e5db
  | 7, 25 => 0x368bb1f065055f2768bb055e59d4c805de12dcc87fa297a81777a722be6c882201967476df53e9ef
  | 7, 26 => 0x8dcc8320b7194a974c179dd2d055dd05636814157ca241f1df439ea750c805c389327608a6374d38
  | 7, 27 => 0x6ca1d8b9ff7be7a7da799a4c82a4cd9e218835e19a25b812302a0179316875d3e055db7c65459dde
  | 7, 28 => 0x86e211f207195f31e5da5be09759de7c5f97a065745f37be118b8d233e5985c1597a5195dd999c17
  | 7, 29 => 0x542288c15439e87fa3e194c87465c9c1fb43a109120b8a4152ee7b9621a7547c2ddff924bb089f4
  | 7, 30 => 0x321ea74c653225f1e67f2da63055f67f6157a1e72ee759fa7d7f9fb78e571f2092ddf49f0fa2ec15
  | 7, 31 => 0x2f4158c9d5194bb7c9e82eccc7cdf0196078e9ff7d5f4768657f1e12dde81f272a060a881ff08a80
  | 7, 32 => 0x858cc055d4a0682616836dcc82a50e5c9e0056637b938776637d538a09db7da762a1f47e6178c0bb
  | 7, 33 => 0x9768793a11830cf76e8632065890bb844658a1db320c891a0b2e1679ce85a11678ce667c4c81964a
  | 7, 34 => 0x332892ee0d85e51195f681220818bb0541580e8876d639921475cbb7ca4b2a4151962a2ee2195a70
  | 7, 35 => 0xe1b7194fa77de89d1ee1e5de0968a4f90e095e298cb719626245e49dc657c81505dd47b9de054a9
  | 7, 36 => 0x7ecb705415919d37520987a767e1d9055d31e4bb095db1f2391950e76ccc2edd999a1a789f8055fb
  | 7, 37 => 0x820bb639e581e47a2ddf9eccf2f5de846842edee094c8751dd201f2794da05e1e76a5e631e133025
  | 7, 38 => 0x7c9df76dd4055f0755ec4e1f11964b3e9da889f4054da75038766812a20d83e0e61567939ff9edee
  | 7, 39 => 0x9a6788022e74ddb194b7195fa9ac158a9ea1e6502a4a8195e0926193e9f4320157ba078e1d3785f1
  | 7, 40 => 0x7f92d74dd17463c82cbb8bc797ea0582815995e97e56395a8881d6395065055ef824a97f6508653a
  | 7, 41 => 0x7b8a985239056068adff331d4056171f065889fe9cde97a87c58df4321e20546505465054158dcb7
  | 7, 42 => 0x81c654b4791e465785d38ba728ba6c76183971ec848b794a2c348157da178acb8322070e0797c68c
  | 7, 43 => 0x564b7507c2eccd8cdf2368152edff59dd80e1d4438c8195da320fa1e61f20249a3438821e882480
  | 7, 44 => 0x8fa0b1f22078a3c1e4bb855f2322208aa282be774b5dd8c24175c381950e7ec79994b73224ba20cc
  | 7, 45 => 0x8c60e70228195db1968f19667196847928e8f620054cd321f62de47095f1751e1860171f0cd3e865
  | 7, 46 => 0x54bb8327b1e4151f0cc7fe66a4415880159b1f67c9f69ac1581c65958a9088da0553a77ddb19690
  | 7, 47 => 0x1947905644a4a171963a81e572de0719465320a889838755b2821f6054653327e320a880a578e47c
  | 7, 48 => 0x758652ddfe2e1de770bb7b53e201d4849fe79838055f11969384815194657ec1576cc8089e41963c
  | 7, 49 => 0x1f13a4e226835ea9a865330da3e82576c157ee22a54da74e224ea94884c87ac15931c0859e108a20
  | 7, 50 => 0x992357fdff752069a1a31e6167d5d82ee232ec652de627ea86335d9330c890e307d4c8194382e1ea
  | 7, 51 => 0xa30bb8c07995205765ee58e5e3322c98649974bb8b6467fcc8765e199a002bcc887cfa786512bde8
  | 7, 52 => 0x834158f9f31f2741e41576c223693e19465909d583a2a7cdd819480054a874e962de6c6dcb72be0c
  | 7, 53 => 0x7a2568e465779db331f1869fb1f0794e8fa32217194227525c78815056529446584865772979d415
  | 7, 54 => 0x95de0563e2f4651966392538056618522089465245f02ee981e4fa3e865775df194a91961a82658
  | 7, 55 => 0x7cd0ea68658a24c0e299369d759cc805df62a1f919605195e80546591e5b7ce182bdd9941e891cbb
  | 7, 56 => 0x1964e7d8b787cc8320657cc658d8657f64c2e02276e022a2337e4a8055f38c10e7d93a8a1e11e5d4
  | 7, 57 => 0x2ec1799e079e1d98be661e465a210e36a6582cc82a5f34ea629860a7981581ccd055d4751e076ddb
  | 7, 58 => 0x7562d4f8cc4387c7e465880792dc79748152e2218a10e7addb76df4778bb7a1f37fe7005dd184277
  | 7, 59 => 0x9a8652ddde7862c1e5d3196847bc65a6c22196068822e7fddba087c7ed0e056287d297194a989206
  | 7, 60 => 0x56764b4653e8cc87c150e22e1952d860b7a153a2ee7b8a21e9f1de76e2595a6c1f1ef194bb2e015
  | 7, 61 => 0x7f6799622c99a597d1d79e0c819627972300560705625990653221774c65055eb8ccbb7f8c891a5b
  | 7, 62 => 0x7ccc87ca4b0562d320da58cbb784177bc177660a27a8e8f66277e2e964b7795f78b9d47ee1da70bb
  | 7, 63 => 0x194c86150ea45728e5f276e709ae0019415942584e967861d31e5920e01587df87d26376e8e7a275
  | 7, 64 => 0x7a0bb7ce691f0798827a9e218194fa4e93a2dc797bdd905422778152a67e196169f10e7e5e81e654
  | 7, 65 => 0x9465094b87c417769e81e65b7edf3771fe8a9ed4f9e82f6117d65199dd38a07c5c8173229d98e17
  | 7, 66 => 0xa79e12a5dd43a4b865d30541780c158b276054d285e5c9186574dd3089ff959da99c8070065439f6
  | 7, 67 => 0x79df69c065089e17c5f3055ef7c9fa7f4151e691202091967c7fcbb054a8944b87fcb85c82281e26
  | 7, 68 => 0x7c9e87a415884911f25681e698a1f19950e094251f2201e65d9f5e8989dc7de241e60a9b46578465
  | 7, 69 => 0x702512a61a8fe638847c2ec65932074fa9f3ea657c465321db7ca2b195d4320157c5d2924657d038
  | 7, 70 => 0x95e84825ef0567481e732ddde7a2767ce097c87905682a81ef76ccc2449e7a1f61e4157cddfa4865
  | 7, 71 => 0x1d37d211438c88b93a7b9e958c65971ff831db9b1de
  | 8, 0 => 0xaaaa9a8ea1aa2a6a9cb7755eea96a2a96a61947c055efa90bb2edd9a96a42dea32eea2054bba8415
  | 8, 1 => 0xa8aa7a8aadaac15754bbaa6b22eeb0aa2b1ac2a6055d5a92af938c83207cabaac196ad2dea8ab2ab
  | 8, 2 => 0xa8deeac2af194b79a6b31e6b2a8865ac07caadd5764bb19415766a2a8aabaa9d5abeaca86a1196a9
  | 8, 3 => 0xaadff756aaab865ad6afaa4bb9a6b5055d5aa8bbaa5d52de69acaaba89d5acc15acab2aaea67bab4
  | 8, 4 => 0xaa07caaeb17fea8a8cb7ad6b4ad6b49a4bbadaae2eeae1e6a61e4bb2eeab196b5a85d57fa4e1f2a2
  | 8, 5 => 0x7f8792eeafa8415ad6a82eea6a8e69a9ab8adaa21f1efa8ab7a9eb4756a1a9aa9056690566919465
  | 8, 6 => 0xa9ea77fc7c7feb8ab87c054152eea2a9e4e9a6aba8ab3ae6b6ace69aaaa5056b693aa3abaa3055fe
  | 8, 7 => 0x2dcbb1f2b1056ab196b7196a5abab72ecbb05415aceadabeafaaaaa2eea62eea5acaa2ae2aeac6af
  | 8, 8 => 0xaac65a92ab055d5938bbae07cae865a8aaba84bbadcc8322aeab2b9ae015ae6ae2ddeeaaaa8aa5d5
  | 8, 9 => 0xa91eea9aa22ecbbab015056b2a96acae2a1766b6aa4b7a86ae2eeb6756a1ad2ada86b3acaa9ae2a6
  | 8, 10 => 0xad5feadebaab2baadeb4ad2b8aaeb6322a8ac2a6ac8c8056b8ad2a2abea1a96adab6b6adeb0ac669
  | 8, 11 => 0xa9865a85d51e5d5a9ab2056a11e46593865ae0b7a9ea4ac6b5ade699a669a86a1056b0aea69320bb
  | 8, 12 => 0xa8ea4aa5d57feb1ac6ac756b7756b6ac2a6a8465196abac4bbad2a3acaa4adea3ab0bbaa2a493a4e
  | 8, 13 => 0xab479aa415a92a8756a6ad6a2a9eac2eea219415adaa8056afac2a19a6ab7f87cac2a7056aeab2a2
  | 8, 14 => 0x2deb1ab6b07fdffa9aaea9aa2ab2a8aaa697547c9a6a22ec15abab5054bb2eea77fc65abeb02dc79
  | 8, 15 => 0x2ecbbacea12deaba9ead756a5aa815a92a3ae479aaeb8a9aad756ada8865a96a3756a6a9ab3196a2
  | 8, 16 => 0xaa07c2dc15196aaa88152eeabadeacad2a8ae2a2abeaa055d52eea8ad2a5ae2aba9eaf2eea8aaeb3
  | 8, 17 => 0x93815aceaa2eea8adea19a6b6a8aababaa29a6abaeaaeacaa11f2a53226905669a88652eeb3ad1d5
  | 8, 18 => 0xac2a69a669a86ac2ecbb196b1ad865aaaa79a6a3a8aae7fe4ea86b3aa815abea5adea4aaeabaacbb
  | 8, 19 => 0x2eeaa2eea1ab2a19a4bbae0c8196b8ad2a42eeb4acaa3056b5a8669acc7ca92b1a9ab0aaab42edef
  | 8, 20 => 0x2eeb6755d5195ef2edef756b52ecbba9ab6056a3a8479ac2b893aa2a86a69a6b2ab065ac2a4aaab6
  | 8, 21 => 0xaa6a5a90c8ac5d5abcb7a8815054157feb7ab6b3adab9adea7ac6a6ad6a1a9dd90541593aa9196ad
  | 8, 22 => 0x2a1ab6a8756b72dc65adaa62ecbbac0bb1f2b5a85d5
  | 9, 0 => 0x7c1f07c1f0bb2ecb71f0b72dc7c2ec7c2dcb72dcb71f07c2dc7c2dc7c2dcb72dcb72dcbb
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 8 s ws hint
  | 1 => checkCutEntry dom_62 roots_62 9 s ws hint
  | 2 => checkCutEntry dom_29 roots_29 6 s ws hint
  | 3 => checkCutEntry dom_61 roots_61 9 s ws hint
  | 4 => checkCutEntry dom_21 roots_21 5 s ws hint
  | 5 => checkCutEntry dom_54 roots_54 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 21 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 21 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 124 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 112 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 124 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112)))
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
private theorem z6_464 : ∀ i, 464 ≤ i → i < 470 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 464 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 470 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224)))) (range_split (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336))) (range_split (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400)) (range_split (range_split z6_416 z6_432) (range_split z6_448 z6_464)))))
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
private theorem z7_656 : ∀ i, 656 ≤ i → i < 671 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 656 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 671 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split z7_288 (range_split z7_304 z7_320))))) (range_split (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 (range_split z7_384 z7_400))) (range_split (range_split z7_416 z7_432) (range_split z7_448 (range_split z7_464 z7_480)))) (range_split (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560))) (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split z7_624 (range_split z7_640 z7_656))))))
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
private theorem z8 : ∀ i, 0 ≤ i → i < 192 → Z 8 i = true := (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 17 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 17 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (17299435442808004768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [10, 6]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [11]⟩, ⟨.and, [10, 12]⟩, ⟨.and, [14, 2]⟩, ⟨.or, [13, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_126470__k11_aux

theorem PEqualNP.Outside.V_meta_126470__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17299435442808004768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17299435442808004768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126470__k11_aux.upper, PEqualNP.Outside.V_meta_126470__k11_aux.lower⟩
