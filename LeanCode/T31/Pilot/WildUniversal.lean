module
public import T31.Pilot.WildBank
import all T31.Fold31
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace T31.Search.Packed.Wild.Settle.Check
private theorem block0_172 : Checked master.faces master.cost.stride 0 172 :=
  piece (by decide +kernel)
private theorem block172_173 : Checked master.faces master.cost.stride 172 173 :=
  piece (by decide +kernel)
private theorem block0_345 : Checked master.faces master.cost.stride 0 345 :=
  join block0_172 block172_173
private theorem block345_172 : Checked master.faces master.cost.stride 345 172 :=
  piece (by decide +kernel)
private theorem block517_173 : Checked master.faces master.cost.stride 517 173 :=
  piece (by decide +kernel)
private theorem block345_345 : Checked master.faces master.cost.stride 345 345 :=
  join block345_172 block517_173
private theorem block0_690 : Checked master.faces master.cost.stride 0 690 :=
  join block0_345 block345_345
private theorem block690_172 : Checked master.faces master.cost.stride 690 172 :=
  piece (by decide +kernel)
private theorem block862_173 : Checked master.faces master.cost.stride 862 173 :=
  piece (by decide +kernel)
private theorem block690_345 : Checked master.faces master.cost.stride 690 345 :=
  join block690_172 block862_173
private theorem block1035_173 : Checked master.faces master.cost.stride 1035 173 :=
  piece (by decide +kernel)
private theorem block1208_173 : Checked master.faces master.cost.stride 1208 173 :=
  piece (by decide +kernel)
private theorem block1035_346 : Checked master.faces master.cost.stride 1035 346 :=
  join block1035_173 block1208_173
private theorem block690_691 : Checked master.faces master.cost.stride 690 691 :=
  join block690_345 block1035_346
private theorem block0_1381 : Checked master.faces master.cost.stride 0 1381 :=
  join block0_690 block690_691
private theorem block1381_172 : Checked master.faces master.cost.stride 1381 172 :=
  piece (by decide +kernel)
private theorem block1553_173 : Checked master.faces master.cost.stride 1553 173 :=
  piece (by decide +kernel)
private theorem block1381_345 : Checked master.faces master.cost.stride 1381 345 :=
  join block1381_172 block1553_173
private theorem block1726_172 : Checked master.faces master.cost.stride 1726 172 :=
  piece (by decide +kernel)
private theorem block1898_173 : Checked master.faces master.cost.stride 1898 173 :=
  piece (by decide +kernel)
private theorem block1726_345 : Checked master.faces master.cost.stride 1726 345 :=
  join block1726_172 block1898_173
private theorem block1381_690 : Checked master.faces master.cost.stride 1381 690 :=
  join block1381_345 block1726_345
private theorem block2071_172 : Checked master.faces master.cost.stride 2071 172 :=
  piece (by decide +kernel)
private theorem block2243_173 : Checked master.faces master.cost.stride 2243 173 :=
  piece (by decide +kernel)
private theorem block2071_345 : Checked master.faces master.cost.stride 2071 345 :=
  join block2071_172 block2243_173
private theorem block2416_173 : Checked master.faces master.cost.stride 2416 173 :=
  piece (by decide +kernel)
private theorem block2589_173 : Checked master.faces master.cost.stride 2589 173 :=
  piece (by decide +kernel)
private theorem block2416_346 : Checked master.faces master.cost.stride 2416 346 :=
  join block2416_173 block2589_173
private theorem block2071_691 : Checked master.faces master.cost.stride 2071 691 :=
  join block2071_345 block2416_346
private theorem block1381_1381 : Checked master.faces master.cost.stride 1381 1381 :=
  join block1381_690 block2071_691
private theorem block0_2762 : Checked master.faces master.cost.stride 0 2762 :=
  join block0_1381 block1381_1381
private theorem block2762_172 : Checked master.faces master.cost.stride 2762 172 :=
  piece (by decide +kernel)
private theorem block2934_173 : Checked master.faces master.cost.stride 2934 173 :=
  piece (by decide +kernel)
private theorem block2762_345 : Checked master.faces master.cost.stride 2762 345 :=
  join block2762_172 block2934_173
private theorem block3107_172 : Checked master.faces master.cost.stride 3107 172 :=
  piece (by decide +kernel)
private theorem block3279_173 : Checked master.faces master.cost.stride 3279 173 :=
  piece (by decide +kernel)
private theorem block3107_345 : Checked master.faces master.cost.stride 3107 345 :=
  join block3107_172 block3279_173
private theorem block2762_690 : Checked master.faces master.cost.stride 2762 690 :=
  join block2762_345 block3107_345
private theorem block3452_172 : Checked master.faces master.cost.stride 3452 172 :=
  piece (by decide +kernel)
private theorem block3624_173 : Checked master.faces master.cost.stride 3624 173 :=
  piece (by decide +kernel)
private theorem block3452_345 : Checked master.faces master.cost.stride 3452 345 :=
  join block3452_172 block3624_173
private theorem block3797_173 : Checked master.faces master.cost.stride 3797 173 :=
  piece (by decide +kernel)
private theorem block3970_173 : Checked master.faces master.cost.stride 3970 173 :=
  piece (by decide +kernel)
private theorem block3797_346 : Checked master.faces master.cost.stride 3797 346 :=
  join block3797_173 block3970_173
private theorem block3452_691 : Checked master.faces master.cost.stride 3452 691 :=
  join block3452_345 block3797_346
private theorem block2762_1381 : Checked master.faces master.cost.stride 2762 1381 :=
  join block2762_690 block3452_691
private theorem block4143_172 : Checked master.faces master.cost.stride 4143 172 :=
  piece (by decide +kernel)
private theorem block4315_173 : Checked master.faces master.cost.stride 4315 173 :=
  piece (by decide +kernel)
private theorem block4143_345 : Checked master.faces master.cost.stride 4143 345 :=
  join block4143_172 block4315_173
private theorem block4488_173 : Checked master.faces master.cost.stride 4488 173 :=
  piece (by decide +kernel)
private theorem block4661_173 : Checked master.faces master.cost.stride 4661 173 :=
  piece (by decide +kernel)
private theorem block4488_346 : Checked master.faces master.cost.stride 4488 346 :=
  join block4488_173 block4661_173
private theorem block4143_691 : Checked master.faces master.cost.stride 4143 691 :=
  join block4143_345 block4488_346
private theorem block4834_172 : Checked master.faces master.cost.stride 4834 172 :=
  piece (by decide +kernel)
private theorem block5006_173 : Checked master.faces master.cost.stride 5006 173 :=
  piece (by decide +kernel)
private theorem block4834_345 : Checked master.faces master.cost.stride 4834 345 :=
  join block4834_172 block5006_173
private theorem block5179_173 : Checked master.faces master.cost.stride 5179 173 :=
  piece (by decide +kernel)
private theorem block5352_173 : Checked master.faces master.cost.stride 5352 173 :=
  piece (by decide +kernel)
private theorem block5179_346 : Checked master.faces master.cost.stride 5179 346 :=
  join block5179_173 block5352_173
private theorem block4834_691 : Checked master.faces master.cost.stride 4834 691 :=
  join block4834_345 block5179_346
private theorem block4143_1382 : Checked master.faces master.cost.stride 4143 1382 :=
  join block4143_691 block4834_691
private theorem block2762_2763 : Checked master.faces master.cost.stride 2762 2763 :=
  join block2762_1381 block4143_1382
private theorem block0_5525 : Checked master.faces master.cost.stride 0 5525 :=
  join block0_2762 block2762_2763
private theorem block5525_172 : Checked master.faces master.cost.stride 5525 172 :=
  piece (by decide +kernel)
private theorem block5697_173 : Checked master.faces master.cost.stride 5697 173 :=
  piece (by decide +kernel)
private theorem block5525_345 : Checked master.faces master.cost.stride 5525 345 :=
  join block5525_172 block5697_173
private theorem block5870_172 : Checked master.faces master.cost.stride 5870 172 :=
  piece (by decide +kernel)
private theorem block6042_173 : Checked master.faces master.cost.stride 6042 173 :=
  piece (by decide +kernel)
private theorem block5870_345 : Checked master.faces master.cost.stride 5870 345 :=
  join block5870_172 block6042_173
private theorem block5525_690 : Checked master.faces master.cost.stride 5525 690 :=
  join block5525_345 block5870_345
private theorem block6215_172 : Checked master.faces master.cost.stride 6215 172 :=
  piece (by decide +kernel)
private theorem block6387_173 : Checked master.faces master.cost.stride 6387 173 :=
  piece (by decide +kernel)
private theorem block6215_345 : Checked master.faces master.cost.stride 6215 345 :=
  join block6215_172 block6387_173
private theorem block6560_173 : Checked master.faces master.cost.stride 6560 173 :=
  piece (by decide +kernel)
private theorem block6733_173 : Checked master.faces master.cost.stride 6733 173 :=
  piece (by decide +kernel)
private theorem block6560_346 : Checked master.faces master.cost.stride 6560 346 :=
  join block6560_173 block6733_173
private theorem block6215_691 : Checked master.faces master.cost.stride 6215 691 :=
  join block6215_345 block6560_346
private theorem block5525_1381 : Checked master.faces master.cost.stride 5525 1381 :=
  join block5525_690 block6215_691
private theorem block6906_172 : Checked master.faces master.cost.stride 6906 172 :=
  piece (by decide +kernel)
private theorem block7078_173 : Checked master.faces master.cost.stride 7078 173 :=
  piece (by decide +kernel)
private theorem block6906_345 : Checked master.faces master.cost.stride 6906 345 :=
  join block6906_172 block7078_173
private theorem block7251_172 : Checked master.faces master.cost.stride 7251 172 :=
  piece (by decide +kernel)
private theorem block7423_173 : Checked master.faces master.cost.stride 7423 173 :=
  piece (by decide +kernel)
private theorem block7251_345 : Checked master.faces master.cost.stride 7251 345 :=
  join block7251_172 block7423_173
private theorem block6906_690 : Checked master.faces master.cost.stride 6906 690 :=
  join block6906_345 block7251_345
private theorem block7596_172 : Checked master.faces master.cost.stride 7596 172 :=
  piece (by decide +kernel)
private theorem block7768_173 : Checked master.faces master.cost.stride 7768 173 :=
  piece (by decide +kernel)
private theorem block7596_345 : Checked master.faces master.cost.stride 7596 345 :=
  join block7596_172 block7768_173
private theorem block7941_173 : Checked master.faces master.cost.stride 7941 173 :=
  piece (by decide +kernel)
private theorem block8114_173 : Checked master.faces master.cost.stride 8114 173 :=
  piece (by decide +kernel)
private theorem block7941_346 : Checked master.faces master.cost.stride 7941 346 :=
  join block7941_173 block8114_173
private theorem block7596_691 : Checked master.faces master.cost.stride 7596 691 :=
  join block7596_345 block7941_346
private theorem block6906_1381 : Checked master.faces master.cost.stride 6906 1381 :=
  join block6906_690 block7596_691
private theorem block5525_2762 : Checked master.faces master.cost.stride 5525 2762 :=
  join block5525_1381 block6906_1381
private theorem block8287_172 : Checked master.faces master.cost.stride 8287 172 :=
  piece (by decide +kernel)
private theorem block8459_173 : Checked master.faces master.cost.stride 8459 173 :=
  piece (by decide +kernel)
private theorem block8287_345 : Checked master.faces master.cost.stride 8287 345 :=
  join block8287_172 block8459_173
private theorem block8632_172 : Checked master.faces master.cost.stride 8632 172 :=
  piece (by decide +kernel)
private theorem block8804_173 : Checked master.faces master.cost.stride 8804 173 :=
  piece (by decide +kernel)
private theorem block8632_345 : Checked master.faces master.cost.stride 8632 345 :=
  join block8632_172 block8804_173
private theorem block8287_690 : Checked master.faces master.cost.stride 8287 690 :=
  join block8287_345 block8632_345
private theorem block8977_172 : Checked master.faces master.cost.stride 8977 172 :=
  piece (by decide +kernel)
private theorem block9149_173 : Checked master.faces master.cost.stride 9149 173 :=
  piece (by decide +kernel)
private theorem block8977_345 : Checked master.faces master.cost.stride 8977 345 :=
  join block8977_172 block9149_173
private theorem block9322_173 : Checked master.faces master.cost.stride 9322 173 :=
  piece (by decide +kernel)
private theorem block9495_173 : Checked master.faces master.cost.stride 9495 173 :=
  piece (by decide +kernel)
private theorem block9322_346 : Checked master.faces master.cost.stride 9322 346 :=
  join block9322_173 block9495_173
private theorem block8977_691 : Checked master.faces master.cost.stride 8977 691 :=
  join block8977_345 block9322_346
private theorem block8287_1381 : Checked master.faces master.cost.stride 8287 1381 :=
  join block8287_690 block8977_691
private theorem block9668_172 : Checked master.faces master.cost.stride 9668 172 :=
  piece (by decide +kernel)
private theorem block9840_173 : Checked master.faces master.cost.stride 9840 173 :=
  piece (by decide +kernel)
private theorem block9668_345 : Checked master.faces master.cost.stride 9668 345 :=
  join block9668_172 block9840_173
private theorem block10013_173 : Checked master.faces master.cost.stride 10013 173 :=
  piece (by decide +kernel)
private theorem block10186_173 : Checked master.faces master.cost.stride 10186 173 :=
  piece (by decide +kernel)
private theorem block10013_346 : Checked master.faces master.cost.stride 10013 346 :=
  join block10013_173 block10186_173
private theorem block9668_691 : Checked master.faces master.cost.stride 9668 691 :=
  join block9668_345 block10013_346
private theorem block10359_172 : Checked master.faces master.cost.stride 10359 172 :=
  piece (by decide +kernel)
private theorem block10531_173 : Checked master.faces master.cost.stride 10531 173 :=
  piece (by decide +kernel)
private theorem block10359_345 : Checked master.faces master.cost.stride 10359 345 :=
  join block10359_172 block10531_173
private theorem block10704_173 : Checked master.faces master.cost.stride 10704 173 :=
  piece (by decide +kernel)
private theorem block10877_173 : Checked master.faces master.cost.stride 10877 173 :=
  piece (by decide +kernel)
private theorem block10704_346 : Checked master.faces master.cost.stride 10704 346 :=
  join block10704_173 block10877_173
private theorem block10359_691 : Checked master.faces master.cost.stride 10359 691 :=
  join block10359_345 block10704_346
private theorem block9668_1382 : Checked master.faces master.cost.stride 9668 1382 :=
  join block9668_691 block10359_691
private theorem block8287_2763 : Checked master.faces master.cost.stride 8287 2763 :=
  join block8287_1381 block9668_1382
private theorem block5525_5525 : Checked master.faces master.cost.stride 5525 5525 :=
  join block5525_2762 block8287_2763
private theorem block0_11050 : Checked master.faces master.cost.stride 0 11050 :=
  join block0_5525 block5525_5525
private theorem block11050_172 : Checked master.faces master.cost.stride 11050 172 :=
  piece (by decide +kernel)
private theorem block11222_173 : Checked master.faces master.cost.stride 11222 173 :=
  piece (by decide +kernel)
private theorem block11050_345 : Checked master.faces master.cost.stride 11050 345 :=
  join block11050_172 block11222_173
private theorem block11395_172 : Checked master.faces master.cost.stride 11395 172 :=
  piece (by decide +kernel)
private theorem block11567_173 : Checked master.faces master.cost.stride 11567 173 :=
  piece (by decide +kernel)
private theorem block11395_345 : Checked master.faces master.cost.stride 11395 345 :=
  join block11395_172 block11567_173
private theorem block11050_690 : Checked master.faces master.cost.stride 11050 690 :=
  join block11050_345 block11395_345
private theorem block11740_172 : Checked master.faces master.cost.stride 11740 172 :=
  piece (by decide +kernel)
private theorem block11912_173 : Checked master.faces master.cost.stride 11912 173 :=
  piece (by decide +kernel)
private theorem block11740_345 : Checked master.faces master.cost.stride 11740 345 :=
  join block11740_172 block11912_173
private theorem block12085_173 : Checked master.faces master.cost.stride 12085 173 :=
  piece (by decide +kernel)
private theorem block12258_173 : Checked master.faces master.cost.stride 12258 173 :=
  piece (by decide +kernel)
private theorem block12085_346 : Checked master.faces master.cost.stride 12085 346 :=
  join block12085_173 block12258_173
private theorem block11740_691 : Checked master.faces master.cost.stride 11740 691 :=
  join block11740_345 block12085_346
private theorem block11050_1381 : Checked master.faces master.cost.stride 11050 1381 :=
  join block11050_690 block11740_691
private theorem block12431_172 : Checked master.faces master.cost.stride 12431 172 :=
  piece (by decide +kernel)
private theorem block12603_173 : Checked master.faces master.cost.stride 12603 173 :=
  piece (by decide +kernel)
private theorem block12431_345 : Checked master.faces master.cost.stride 12431 345 :=
  join block12431_172 block12603_173
private theorem block12776_172 : Checked master.faces master.cost.stride 12776 172 :=
  piece (by decide +kernel)
private theorem block12948_173 : Checked master.faces master.cost.stride 12948 173 :=
  piece (by decide +kernel)
private theorem block12776_345 : Checked master.faces master.cost.stride 12776 345 :=
  join block12776_172 block12948_173
private theorem block12431_690 : Checked master.faces master.cost.stride 12431 690 :=
  join block12431_345 block12776_345
private theorem block13121_172 : Checked master.faces master.cost.stride 13121 172 :=
  piece (by decide +kernel)
private theorem block13293_173 : Checked master.faces master.cost.stride 13293 173 :=
  piece (by decide +kernel)
private theorem block13121_345 : Checked master.faces master.cost.stride 13121 345 :=
  join block13121_172 block13293_173
private theorem block13466_173 : Checked master.faces master.cost.stride 13466 173 :=
  piece (by decide +kernel)
private theorem block13639_173 : Checked master.faces master.cost.stride 13639 173 :=
  piece (by decide +kernel)
private theorem block13466_346 : Checked master.faces master.cost.stride 13466 346 :=
  join block13466_173 block13639_173
private theorem block13121_691 : Checked master.faces master.cost.stride 13121 691 :=
  join block13121_345 block13466_346
private theorem block12431_1381 : Checked master.faces master.cost.stride 12431 1381 :=
  join block12431_690 block13121_691
private theorem block11050_2762 : Checked master.faces master.cost.stride 11050 2762 :=
  join block11050_1381 block12431_1381
private theorem block13812_172 : Checked master.faces master.cost.stride 13812 172 :=
  piece (by decide +kernel)
private theorem block13984_173 : Checked master.faces master.cost.stride 13984 173 :=
  piece (by decide +kernel)
private theorem block13812_345 : Checked master.faces master.cost.stride 13812 345 :=
  join block13812_172 block13984_173
private theorem block14157_172 : Checked master.faces master.cost.stride 14157 172 :=
  piece (by decide +kernel)
private theorem block14329_173 : Checked master.faces master.cost.stride 14329 173 :=
  piece (by decide +kernel)
private theorem block14157_345 : Checked master.faces master.cost.stride 14157 345 :=
  join block14157_172 block14329_173
private theorem block13812_690 : Checked master.faces master.cost.stride 13812 690 :=
  join block13812_345 block14157_345
private theorem block14502_172 : Checked master.faces master.cost.stride 14502 172 :=
  piece (by decide +kernel)
private theorem block14674_173 : Checked master.faces master.cost.stride 14674 173 :=
  piece (by decide +kernel)
private theorem block14502_345 : Checked master.faces master.cost.stride 14502 345 :=
  join block14502_172 block14674_173
private theorem block14847_173 : Checked master.faces master.cost.stride 14847 173 :=
  piece (by decide +kernel)
private theorem block15020_173 : Checked master.faces master.cost.stride 15020 173 :=
  piece (by decide +kernel)
private theorem block14847_346 : Checked master.faces master.cost.stride 14847 346 :=
  join block14847_173 block15020_173
private theorem block14502_691 : Checked master.faces master.cost.stride 14502 691 :=
  join block14502_345 block14847_346
private theorem block13812_1381 : Checked master.faces master.cost.stride 13812 1381 :=
  join block13812_690 block14502_691
private theorem block15193_172 : Checked master.faces master.cost.stride 15193 172 :=
  piece (by decide +kernel)
private theorem block15365_173 : Checked master.faces master.cost.stride 15365 173 :=
  piece (by decide +kernel)
private theorem block15193_345 : Checked master.faces master.cost.stride 15193 345 :=
  join block15193_172 block15365_173
private theorem block15538_173 : Checked master.faces master.cost.stride 15538 173 :=
  piece (by decide +kernel)
private theorem block15711_173 : Checked master.faces master.cost.stride 15711 173 :=
  piece (by decide +kernel)
private theorem block15538_346 : Checked master.faces master.cost.stride 15538 346 :=
  join block15538_173 block15711_173
private theorem block15193_691 : Checked master.faces master.cost.stride 15193 691 :=
  join block15193_345 block15538_346
private theorem block15884_172 : Checked master.faces master.cost.stride 15884 172 :=
  piece (by decide +kernel)
private theorem block16056_173 : Checked master.faces master.cost.stride 16056 173 :=
  piece (by decide +kernel)
private theorem block15884_345 : Checked master.faces master.cost.stride 15884 345 :=
  join block15884_172 block16056_173
private theorem block16229_173 : Checked master.faces master.cost.stride 16229 173 :=
  piece (by decide +kernel)
private theorem block16402_173 : Checked master.faces master.cost.stride 16402 173 :=
  piece (by decide +kernel)
private theorem block16229_346 : Checked master.faces master.cost.stride 16229 346 :=
  join block16229_173 block16402_173
private theorem block15884_691 : Checked master.faces master.cost.stride 15884 691 :=
  join block15884_345 block16229_346
private theorem block15193_1382 : Checked master.faces master.cost.stride 15193 1382 :=
  join block15193_691 block15884_691
private theorem block13812_2763 : Checked master.faces master.cost.stride 13812 2763 :=
  join block13812_1381 block15193_1382
private theorem block11050_5525 : Checked master.faces master.cost.stride 11050 5525 :=
  join block11050_2762 block13812_2763
private theorem block16575_172 : Checked master.faces master.cost.stride 16575 172 :=
  piece (by decide +kernel)
private theorem block16747_173 : Checked master.faces master.cost.stride 16747 173 :=
  piece (by decide +kernel)
private theorem block16575_345 : Checked master.faces master.cost.stride 16575 345 :=
  join block16575_172 block16747_173
private theorem block16920_172 : Checked master.faces master.cost.stride 16920 172 :=
  piece (by decide +kernel)
private theorem block17092_173 : Checked master.faces master.cost.stride 17092 173 :=
  piece (by decide +kernel)
private theorem block16920_345 : Checked master.faces master.cost.stride 16920 345 :=
  join block16920_172 block17092_173
private theorem block16575_690 : Checked master.faces master.cost.stride 16575 690 :=
  join block16575_345 block16920_345
private theorem block17265_172 : Checked master.faces master.cost.stride 17265 172 :=
  piece (by decide +kernel)
private theorem block17437_173 : Checked master.faces master.cost.stride 17437 173 :=
  piece (by decide +kernel)
private theorem block17265_345 : Checked master.faces master.cost.stride 17265 345 :=
  join block17265_172 block17437_173
private theorem block17610_173 : Checked master.faces master.cost.stride 17610 173 :=
  piece (by decide +kernel)
private theorem block17783_173 : Checked master.faces master.cost.stride 17783 173 :=
  piece (by decide +kernel)
private theorem block17610_346 : Checked master.faces master.cost.stride 17610 346 :=
  join block17610_173 block17783_173
private theorem block17265_691 : Checked master.faces master.cost.stride 17265 691 :=
  join block17265_345 block17610_346
private theorem block16575_1381 : Checked master.faces master.cost.stride 16575 1381 :=
  join block16575_690 block17265_691
private theorem block17956_172 : Checked master.faces master.cost.stride 17956 172 :=
  piece (by decide +kernel)
private theorem block18128_173 : Checked master.faces master.cost.stride 18128 173 :=
  piece (by decide +kernel)
private theorem block17956_345 : Checked master.faces master.cost.stride 17956 345 :=
  join block17956_172 block18128_173
private theorem block18301_172 : Checked master.faces master.cost.stride 18301 172 :=
  piece (by decide +kernel)
private theorem block18473_173 : Checked master.faces master.cost.stride 18473 173 :=
  piece (by decide +kernel)
private theorem block18301_345 : Checked master.faces master.cost.stride 18301 345 :=
  join block18301_172 block18473_173
private theorem block17956_690 : Checked master.faces master.cost.stride 17956 690 :=
  join block17956_345 block18301_345
private theorem block18646_172 : Checked master.faces master.cost.stride 18646 172 :=
  piece (by decide +kernel)
private theorem block18818_173 : Checked master.faces master.cost.stride 18818 173 :=
  piece (by decide +kernel)
private theorem block18646_345 : Checked master.faces master.cost.stride 18646 345 :=
  join block18646_172 block18818_173
private theorem block18991_173 : Checked master.faces master.cost.stride 18991 173 :=
  piece (by decide +kernel)
private theorem block19164_173 : Checked master.faces master.cost.stride 19164 173 :=
  piece (by decide +kernel)
private theorem block18991_346 : Checked master.faces master.cost.stride 18991 346 :=
  join block18991_173 block19164_173
private theorem block18646_691 : Checked master.faces master.cost.stride 18646 691 :=
  join block18646_345 block18991_346
private theorem block17956_1381 : Checked master.faces master.cost.stride 17956 1381 :=
  join block17956_690 block18646_691
private theorem block16575_2762 : Checked master.faces master.cost.stride 16575 2762 :=
  join block16575_1381 block17956_1381
private theorem block19337_172 : Checked master.faces master.cost.stride 19337 172 :=
  piece (by decide +kernel)
private theorem block19509_173 : Checked master.faces master.cost.stride 19509 173 :=
  piece (by decide +kernel)
private theorem block19337_345 : Checked master.faces master.cost.stride 19337 345 :=
  join block19337_172 block19509_173
private theorem block19682_172 : Checked master.faces master.cost.stride 19682 172 :=
  piece (by decide +kernel)
private theorem block19854_173 : Checked master.faces master.cost.stride 19854 173 :=
  piece (by decide +kernel)
private theorem block19682_345 : Checked master.faces master.cost.stride 19682 345 :=
  join block19682_172 block19854_173
private theorem block19337_690 : Checked master.faces master.cost.stride 19337 690 :=
  join block19337_345 block19682_345
private theorem block20027_172 : Checked master.faces master.cost.stride 20027 172 :=
  piece (by decide +kernel)
private theorem block20199_173 : Checked master.faces master.cost.stride 20199 173 :=
  piece (by decide +kernel)
private theorem block20027_345 : Checked master.faces master.cost.stride 20027 345 :=
  join block20027_172 block20199_173
private theorem block20372_173 : Checked master.faces master.cost.stride 20372 173 :=
  piece (by decide +kernel)
private theorem block20545_173 : Checked master.faces master.cost.stride 20545 173 :=
  piece (by decide +kernel)
private theorem block20372_346 : Checked master.faces master.cost.stride 20372 346 :=
  join block20372_173 block20545_173
private theorem block20027_691 : Checked master.faces master.cost.stride 20027 691 :=
  join block20027_345 block20372_346
private theorem block19337_1381 : Checked master.faces master.cost.stride 19337 1381 :=
  join block19337_690 block20027_691
private theorem block20718_172 : Checked master.faces master.cost.stride 20718 172 :=
  piece (by decide +kernel)
private theorem block20890_173 : Checked master.faces master.cost.stride 20890 173 :=
  piece (by decide +kernel)
private theorem block20718_345 : Checked master.faces master.cost.stride 20718 345 :=
  join block20718_172 block20890_173
private theorem block21063_173 : Checked master.faces master.cost.stride 21063 173 :=
  piece (by decide +kernel)
private theorem block21236_173 : Checked master.faces master.cost.stride 21236 173 :=
  piece (by decide +kernel)
private theorem block21063_346 : Checked master.faces master.cost.stride 21063 346 :=
  join block21063_173 block21236_173
private theorem block20718_691 : Checked master.faces master.cost.stride 20718 691 :=
  join block20718_345 block21063_346
private theorem block21409_172 : Checked master.faces master.cost.stride 21409 172 :=
  piece (by decide +kernel)
private theorem block21581_173 : Checked master.faces master.cost.stride 21581 173 :=
  piece (by decide +kernel)
private theorem block21409_345 : Checked master.faces master.cost.stride 21409 345 :=
  join block21409_172 block21581_173
private theorem block21754_173 : Checked master.faces master.cost.stride 21754 173 :=
  piece (by decide +kernel)
private theorem block21927_173 : Checked master.faces master.cost.stride 21927 173 :=
  piece (by decide +kernel)
private theorem block21754_346 : Checked master.faces master.cost.stride 21754 346 :=
  join block21754_173 block21927_173
private theorem block21409_691 : Checked master.faces master.cost.stride 21409 691 :=
  join block21409_345 block21754_346
private theorem block20718_1382 : Checked master.faces master.cost.stride 20718 1382 :=
  join block20718_691 block21409_691
private theorem block19337_2763 : Checked master.faces master.cost.stride 19337 2763 :=
  join block19337_1381 block20718_1382
private theorem block16575_5525 : Checked master.faces master.cost.stride 16575 5525 :=
  join block16575_2762 block19337_2763
private theorem block11050_11050 : Checked master.faces master.cost.stride 11050 11050 :=
  join block11050_5525 block16575_5525
private theorem block0_22100 : Checked master.faces master.cost.stride 0 22100 :=
  join block0_11050 block11050_11050
public theorem universal : Checked master.faces master.cost.stride 0 master.nfaces :=
  block0_22100
public theorem allPrices : ∀ k f, printed master.faces master.nfaces k f → Good 115764 k f :=
  lines universal
end T31.Search.Packed.Wild.Settle.Check
