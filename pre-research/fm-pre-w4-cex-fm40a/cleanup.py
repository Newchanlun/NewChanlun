from pathlib import Path
import subprocess,shutil
root=Path('/var/tmp/fm40a.dRYG5M9B')
package=root/'formal_math/.lake/packages'
assert root.resolve()==root and root.parent==Path('/var/tmp') and (root/'ready').is_file()
assert subprocess.check_output(['findmnt','--mountpoint',str(package),'-n','-o','OPTIONS'],text=True).split(',')[0]=='ro'
subprocess.run(['sudo','-n','umount',str(package)],check=True)
mounts=subprocess.check_output(['findmnt','-rn','-o','TARGET'],text=True).splitlines()
assert not any(m==str(root) or m.startswith(str(root)+'/') for m in mounts)
shutil.rmtree(root)
print('本任务原生源码、绑定挂载与构建产物已清理。')

